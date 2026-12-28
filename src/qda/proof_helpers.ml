(* Small steps of derivations, shared by the modules of the cyclic prover.

   A prover gets a sequent and returns its derivation, or None. The steps take
   as their last argument [k], which proves what is left. Only logical rules
   are used here. *)

open Ast
module K = Derived
module D = Deriv
module FS = Seq.FS

(** With --trace: what module [who] does. *)
let trace = ref false

let trace_as who fmt =
  Printf.ksprintf
    (fun s -> if !trace then prerr_endline ("[" ^ who ^ "] " ^ s))
    fmt

let try_ f =
  try Some (f ()) with
  | K.Inapplicable _ | Kernel.Inapplicable _ -> None
  | D.Mismatch m ->
      (* a derivation that does not fit its rules: a bug of a prover *)
      Warn.report "a derivation does not fit: %s" m;
      None

let ( |? ) a b = match a with Some _ -> a | None -> b ()
let fresh = Symex_prover.fresh
let lab = K.lab
let sv v = { base = SV v; path = [] }

(** The rule [a], its premises proved by [k], which gets their number. *)
let rule (s : Seq.t) (a : K.app) k =
  let rec go i ds = function
    | [] -> Some (D.rule s a (List.rev ds))
    | (p, _, _) :: ps -> Option.bind (k i p) (fun d -> go (i + 1) (d :: ds) ps)
  in
  go 0 [] a.prems

let weaken (s : Seq.t) (p : Seq.t) k =
  if Seq.equal s p then k s else rule s (K.wk s p) (fun _ -> k)

(** By an axiom of logic. One that needs the program is a question to
    [Symex_prover]. *)
let by_axiom (s : Seq.t) =
  match Symex_prover.by_axiom s with
  | Some d when not (D.uses_program d) -> Some d
  | _ -> None

(** The rule [a], all its premises proved by [k]. *)
let all (s : Seq.t) a k = rule s a (fun _ -> k)

(** A step as its premises and the derivation from theirs: a rule, or a lemma
    (Derived.lemma). *)
let of_app (s : Seq.t) (a : K.app) =
  (List.map (fun (p, _, _) -> p) a.prems, D.rule s a)

(** The step, all its premises proved by [k]. *)
let all_of ((ps, mk) : Seq.t list * (D.t list -> D.t)) k =
  let rec go ds = function
    | [] -> Some (mk (List.rev ds))
    | p :: ps -> Option.bind (k p) (fun d -> go (d :: ds) ps)
  in
  go [] ps

(** The rule [rule] at [s], if it applies, its premises proved by [k]. *)
let step_by (s : Seq.t) rule k =
  match try_ (fun () -> rule s) with Some a -> all s a k | None -> None

(** cut F where Gamma => F is closed by [first]. *)
let cut_with (s : Seq.t) f ~first k =
  if FS.mem f s.ante then k s
  else
    let a = K.cut s f in
    match a.prems with
    | [ (p1, _, _); (p2, _, _) ] -> (
        match first p1 with
        | Some d1 -> (
            match k p2 with
            | Some d2 -> Some (D.rule s a [ d1; d2 ])
            | None -> None)
        | None -> None)
    | _ -> None

(** The antecedent of a contract at x, split into its parts. *)
let rec antecedent x (s : Seq.t) k =
  let part = function
    | Lab (_, And _) as f when is_rigid_sf f -> None
    | Lab (t, And _) as f when t = x -> try_ (fun () -> K.prop_l s f)
    | Lab (t, Dia (RLet (L 0), _)) as f when t = x ->
        try_ (fun () -> K.binder_l ~fresh:(fresh s "r") s f)
    | _ -> None
  in
  match List.find_map part (Seq.ante s) with
  | Some a -> all s a (fun s -> antecedent x s k)
  | None -> k s
