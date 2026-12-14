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
let trace_as who fmt = Printf.ksprintf (fun s -> if !trace then prerr_endline ("[" ^ who ^ "] " ^ s)) fmt

let try_ f = try Some (f ()) with K.Inapplicable _ | Kernel.Inapplicable _ | D.Mismatch _ -> None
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

let weaken (s : Seq.t) (p : Seq.t) k = if Seq.equal s p then k s else rule s (K.wk s p) (fun _ -> k)

(** By an axiom of logic. *)
let by_axiom (s : Seq.t) = try_ (fun () -> K.id s) |? (fun () -> try_ (fun () -> K.mem_ax s)) |> Option.map (D.axiom s)

(** By an axiom of logic or by arithmetic. *)
let close (s : Seq.t) = by_axiom s |? fun () -> if Seq.rigid s.succ = [] then None else Option.map (D.axiom s) (try_ (fun () -> K.arith s))

(** The rule [a], all its premises proved by [k]. *)
let all (s : Seq.t) a k = rule s a (fun _ -> k)

(** The rule [rule] at [s], if it applies, its premises proved by [k]. *)
let step_by (s : Seq.t) rule k = match try_ (fun () -> rule s) with Some a -> all s a k | None -> None

(** cut F where Gamma => F is closed by [first]. *)
let cut_with (s : Seq.t) f ~first k =
  if FS.mem f s.ante then k s
  else
    let a = K.cut s f in
    match a.prems with
    | [ (p1, _, _); (p2, _, _) ] -> (
        match first p1 with
        | Some d1 -> ( match k p2 with Some d2 -> Some (D.rule s a [ d1; d2 ]) | None -> None)
        | None -> None)
    | _ -> None

(** A rigid consequence F of the rigid formulas, added by cut and arith. *)
let cut_arith (s : Seq.t) f k =
  cut_with s f ~first:(fun p1 -> Option.map (D.axiom p1) (try_ (fun () -> K.arith ~goals:[ (match f with Lab (_, g) -> g | _ -> Tru) ] p1))) k

(** prefix: Q of the syntactic prefixes and of the sources of memberships. *)
let prefix_step (s : Seq.t) =
  FS.elements s.ante
  |> List.find_map (fun f ->
         match destQ f with
         | Some x -> (
             let syn = match K.split_last x with Some (t, _) when not (Seq.hasQ s t) -> try_ (fun () -> K.prefix s x t) | _ -> None in
             syn
             |? fun () ->
             FS.elements s.ante
             |> List.find_map (function
                  | Mem (a, b, _) when a = x && not (Seq.hasQ s b) -> try_ (fun () -> K.prefix s x b)
                  | _ -> None))
         | None -> None)

(** The antecedent of a contract at x, split into its parts. *)
let rec antecedent x (s : Seq.t) k =
  let part = function
    | Lab (_, And _) as f when is_rigid_sf f -> None
    | Lab (t, And _) as f when t = x -> try_ (fun () -> K.prop_l s f)
    | Lab (t, Dia (RLet (L 0), _)) as f when t = x -> try_ (fun () -> K.binder_l ~fresh:(fresh s "r") s f)
    | _ -> None
  in
  match List.find_map part (Seq.ante s) with Some a -> all s a (fun s -> antecedent x s k) | None -> k s
