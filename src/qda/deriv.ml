(* Derivations: the type and its checked constructors are those of
   [Kernel.Derivation] (trusted); here are the helpers built on them (not
   trusted).

   References are those of doc/qda/README.md. *)

include Kernel.Derivation

(** Apply a kernel rule and derive the premises with [k]. *)
let by (s : Seq.t) (a : Kernel.app) (k : Seq.t list -> t list) = rule s a (k (List.map (fun (p, _, _) -> p) a.prems))

(** Apply a one-premise rule. *)
let by1 s a (k : Seq.t -> t) = by s a (function [ p ] -> [ k p ] | _ -> raise (Mismatch (a.Kernel.name ^ ": one premise expected")))

(* ------------------------------------------------------------------------- *)
(* Traversals                                                                *)
(* ------------------------------------------------------------------------- *)

let rec fold f acc d =
  let acc = f acc d in
  match d.step with Rule (_, ks) -> List.fold_left (fold f) acc ks | _ -> acc

let open_leaves d = fold (fun acc n -> match n.step with Open -> n.seq :: acc | _ -> acc) [] d |> List.rev
let size d = fold (fun n _ -> n + 1) 0 d

let kinds d =
  fold (fun acc n -> match n.step with Rule (a, _) -> a.kind :: acc | _ -> acc) [] d

let lemmas_used d =
  List.sort_uniq compare (List.filter_map (function Kernel.Lemma n -> Some n | _ -> None) (kinds d))

let uses_program d = List.exists (fun k -> k = Kernel.Program) (kinds d)

(* ------------------------------------------------------------------------- *)
(* Printing                                                                  *)
(* ------------------------------------------------------------------------- *)

let rec pp_lines ?(indent = 0) buf (d : t) =
  let pad = String.make indent ' ' in
  let lbl = match d.label with Some l -> " [" ^ l ^ "]" | None -> "" in
  (match d.step with
  | Open -> Printf.bprintf buf "%s%s%s (open)\n" pad (Seq.to_string d.seq) lbl
  | Bud l -> Printf.bprintf buf "%s%s%s (back-link to %s)\n" pad (Seq.to_string d.seq) lbl l
  | Rule (a, _) -> Printf.bprintf buf "%s%s%s (%s)\n" pad (Seq.to_string d.seq) lbl a.name);
  match d.step with Rule (_, ks) -> List.iter (pp_lines ~indent:(indent + 2) buf) ks | _ -> ()

let to_string d =
  let b = Buffer.create 4096 in
  pp_lines b d;
  Buffer.contents b
