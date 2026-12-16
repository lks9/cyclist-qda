(* Derivations: trees of rule applications of [Kernel], with buds (leaves
   with a back-link to a companion) and open leaves.

   A node is only created from a kernel application whose premises equal
   the sequents of the children, so every derivation is made of kernel rule
   applications. [check] converts a derivation into a Cyclist proof and lets
   Cyclist check the global thread condition (Def. 6.8 of Graetz 2027).

   References are those of doc/qda/README.md. *)

open Generic

exception Mismatch of string

type t = { seq : Seq.t; label : string option; step : step }

and step =
  | Open
  | Bud of string  (** back-link to the node with this label; equal sequents *)
  | Rule of Kernel.app * t list

let open_ s = { seq = s; label = None; step = Open }

(** A node from a kernel application and the derivations of its premises. *)
let rule (s : Seq.t) (a : Kernel.app) (kids : t list) =
  if not (Seq.equal a.conc s) then raise (Mismatch (a.name ^ ": applied to another sequent"));
  if List.length kids <> List.length a.prems then raise (Mismatch (a.name ^ ": number of premises"));
  List.iter2
    (fun (p, _, _) k -> if not (Seq.equal p k.seq) then raise (Mismatch (a.name ^ ": premise differs:\n  " ^ Seq.to_string p ^ "\n  " ^ Seq.to_string k.seq)))
    a.prems kids;
  { seq = s; label = None; step = Rule (a, kids) }

(** Apply a kernel rule and derive the premises with [k]. *)
let by (s : Seq.t) (a : Kernel.app) (k : Seq.t list -> t list) = rule s a (k (List.map (fun (p, _, _) -> p) a.prems))

(** Apply a one-premise rule. *)
let by1 s a (k : Seq.t -> t) = by s a (function [ p ] -> [ k p ] | _ -> raise (Mismatch (a.Kernel.name ^ ": one premise expected")))

let axiom s a = if a.Kernel.prems <> [] then raise (Mismatch "axiom with premises") else rule s a []
let with_label l d = { d with label = Some l }
let bud s l = { seq = s; label = None; step = Bud l }

(* ------------------------------------------------------------------------- *)
(* Traversals                                                                *)
(* ------------------------------------------------------------------------- *)

let rec fold f acc d =
  let acc = f acc d in
  match d.step with Rule (_, ks) -> List.fold_left (fold f) acc ks | _ -> acc

let open_leaves d = fold (fun acc n -> match n.step with Open -> n.seq :: acc | _ -> acc) [] d |> List.rev
let size d = fold (fun n _ -> n + 1) 0 d
let backlinks d = fold (fun n x -> match x.step with Bud _ -> n + 1 | _ -> n) 0 d

let kinds d =
  fold (fun acc n -> match n.step with Rule (a, _) -> a.kind :: acc | _ -> acc) [] d

let lemmas_used d =
  List.sort_uniq compare (List.filter_map (function Kernel.Lemma n -> Some n | _ -> None) (kinds d))

let uses_program d = List.exists (fun k -> k = Kernel.Program) (kinds d)

(** Replace every open leaf by [f seq] (which may be open again). *)
let rec map_open (f : Seq.t -> t) d =
  match d.step with
  | Open ->
      let d' = f d.seq in
      if not (Seq.equal d'.seq d.seq) then raise (Mismatch "map_open: sequent changed");
      { d' with label = (match d.label with Some l -> Some l | None -> d'.label) }
  | Bud _ -> d
  | Rule (a, ks) -> { d with step = Rule (a, List.map (map_open f) ks) }

(* ------------------------------------------------------------------------- *)
(* Conversion to Cyclist proofs                                              *)
(* ------------------------------------------------------------------------- *)

module Proof = Proof.Make (Seq)

(** The Cyclist proof of a closed derivation. Buds become back-links to the
    labeled node (their sequents are equal). *)
let to_proof (d : t) : Proof.t =
  let labels = Hashtbl.create 16 in
  let buds = ref [] in
  let prf = ref (Proof.mk d.seq) in
  let rec go idx (n : t) =
    (match n.label with Some l -> Hashtbl.replace labels l idx | None -> ());
    match n.step with
    | Open -> raise (Mismatch "open leaf")
    | Bud l -> buds := (idx, l, n.seq) :: !buds
    | Rule (a, []) -> prf := Proof.add_axiom idx a.name !prf
    | Rule (a, ks) ->
        let idxs, p = Proof.add_inf idx a.name a.prems !prf in
        prf := p;
        List.iter2 go idxs ks
  in
  go 0 d;
  List.iter
    (fun (idx, l, s) ->
      match Hashtbl.find_opt labels l with
      | Some target ->
          let tps = Tagpairs.mk (Seq.tags s) in
          prf := Proof.add_backlink idx ("back-link to " ^ l) target tps !prf
      | None -> raise (Mismatch ("bud without companion " ^ l)))
    !buds;
  !prf

(** A derivation is a proof if it is closed and satisfies the global thread
    condition (checked by Cyclist). *)
let check (d : t) =
  match to_proof d with
  | prf -> if backlinks d = 0 then true else Proof.check prf
  | exception Mismatch _ -> false

(** Register the sequent of a proof [d] as the lemma [name]. *)
let register_lemma name (d : t) =
  if not (check d) then raise (Mismatch ("lemma " ^ name ^ " is not proved"));
  Kernel.register_lemma name d.seq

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
