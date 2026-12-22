(* The order of the attempts, and the run over the assertions of a file (see
   assertion_prover.mli). *)

open Ast
open Proof_helpers
module K = Derived
module D = Deriv
module FS = Seq.FS

(** [=> @x f] from the general lemma [Q(w) => @w f] of [name], where Q(x)
    follows from the antecedent of f (by <0>, Q(x.0), and prefix; or, from
    @x &tar == F, by tar-Q in a basic dependent assertion). *)
let instance_at name (f : form) (x : st) : D.t option =
  let s = Seq.mk [] [ Lab (x, f) ] in
  match f with
  | Imp (_, _) -> (
      match try_ (fun () -> K.imp_r s (List.hd (Seq.succ s))) with
      | None -> None
      | Some app ->
          all s app (fun p ->
              let q = mkQ x in
              cut_with p q
                ~first:(Basic_assertions.prove ~focus:[ q ] ~label:".state")
                (fun p2 ->
                  Lemmas.apply p2 name [ (Lemmas.wv, x) ] (function
                    | [ p3 ] -> (
                        let h = lab x f in
                        match try_ (fun () -> K.imp_l p3 h) with
                        | Some a -> all p3 a by_axiom |> Option.map (fun d -> [ d ])
                        | None -> None)
                    | [] -> Some []
                    | _ -> None))))
  | _ -> None

(** Q(w) => @w f by logic, from the assertions [known] at w. *)
let from known (f : form) =
  let w = sv Lemmas.wv and s = Lemmas.general f in
  let prove (s : Seq.t) = Lemmas.add_hypotheses s (List.map (fun name -> (name, [ (Lemmas.wv, w) ])) (known s)) (Cyclic_tableau.prover Basic_assertions.values w) in
  match f with
  | Imp _ -> step_by s (fun s -> K.imp_r s (List.hd (Seq.succ s))) (fun s -> antecedent w s prove)
  | _ -> prove s

(** From now on, f can be used: the lemma [name] is Q(w) => @w f. For the calls,
    the contract => @w f is better: it is usable at frames not known to be
    reached. If f joins several contracts, each of them is used instead. *)
let rec offer ?(by_logic = false) ?source name f =
  let source = Option.value source ~default:name in
  match Contract_prover.joined f with
  | [] ->
      let call = "call." ^ name in
      let known = match instance_at name f (sv Lemmas.wv) with Some d -> Lemmas.register_cyclic call d | None -> false in
      Lemmas.add_assertion ~source name f ~by_logic ~call:(if known then call else name)
  | contracts ->
      List.iteri
        (fun i g ->
          let part = Printf.sprintf "%s.%d" name (i + 1) in
          match from (fun _ -> [ name ]) g with Some d when Lemmas.register_cyclic part d -> offer ~by_logic ~source part g | _ -> ())
        contracts

(** Q(w) => @w f by logic, from what was proved or assumed before at w. *)
let by_logic =
  from (fun s ->
      (* not those about another procedure: their antecedent is false *)
      let here (_, proc) = match (proc, K.tar_of s (sv Lemmas.wv)) with Some p, Some q -> p = q | _ -> true in
      List.map fst (List.filter here (Lemmas.assertions ())))

(** Q(w) => @w f with the program. *)
let by_program name (f : form) =
  if !K.prog.procs = [] && !K.prog.externs = [] then None
  else
    (* a variant assertion is about one iteration or call *)
    (if Plan.is_variant f then None else Contract_prover.prove name f) |? fun () ->
    if Iteration_prover.has_iterations f then Iteration_prover.prove f else Basic_assertions.question (Lemmas.general f)

(** f for any frame, which makes it usable for the next assertions, and then for
    the root: => @eps f. *)
let prove name (f : form) : D.t option =
  let logic = by_logic f in
  match logic |? fun () -> by_program name f with
  | Some d when Lemmas.register_cyclic name d ->
      offer ~by_logic:(logic <> None) name f;
      let root = Seq.mk [] [ Lab (eps, f) ] in
      step_by root K.root (fun p -> Lemmas.apply p name [ (Lemmas.wv, eps) ] (function [] -> Some [] | _ -> None))
  | _ -> None

let assume name (f : form) =
  Lemmas.register name (Lemmas.general f) Assumed;
  offer name f

let progress () =
  let entered =
    Hashtbl.fold (fun g (n, loop) acc -> (n, (Program.find_proc !K.prog g).name, loop) :: acc) Symex_prover.entered []
    |> List.sort (fun a b -> compare b a)
    |> List.map (fun (n, name, loop) -> Printf.sprintf "%s %s: entered again %d times" (if loop then "loop" else "recursion") name n)
  in
  let goal =
    match !Symex_prover.current with
    | Some s -> [ "goal: " ^ String.concat ", " (List.map string_of_sf (List.filter (fun f -> not (isQ f)) (FS.elements s.Seq.succ))) ]
    | None -> []
  in
  let hits =
    match List.sort compare (List.of_seq (Hashtbl.to_seq Smt.hits)) with
    | [] -> []
    | l -> [ "limits hit: " ^ String.concat ", " (List.map (fun (k, n) -> Printf.sprintf "%s %d" k n) l) ]
  in
  ("proving: " ^ !Symex_prover.assertion) :: entered @ hits @ goal

type outcome = Proved of D.t | Failed | Timed_out of string list
type cost = { time : float; steps : int; rlimit : int; hit : (string * int) list }

let run ?steps ?timeout (goals : Parse.goal list) ~report =
  let measure name f =
    Hashtbl.reset Smt.hits;
    Hashtbl.reset Symex_prover.entered;
    Symex_prover.assertion := name;
    Symex_prover.current := None;
    let t0 = Unix.gettimeofday () and s0 = !Smt.steps_count and r0 = !Smt.rlimit_used in
    let x = f () in
    (x, { time = Unix.gettimeofday () -. t0; steps = !Smt.steps_count - s0; rlimit = !Smt.rlimit_used - r0; hit = List.of_seq (Hashtbl.to_seq Smt.hits) })
  in
  Contract_prover.edges := Plan.rely_edges !K.prog goals;
  let outcome (g : Parse.goal) () =
    match Smt.with_budget ?secs:timeout steps (fun () -> prove g.gname g.gform) with
    | Some d -> Proved d
    | None -> Failed
    | exception Smt.Timeout -> Timed_out (progress ())
  in
  List.iter
    (fun (g : Parse.goal) ->
      if g.gassume then assume g.gname g.gform
      else (
        (* the assertion itself and the earlier assumptions and assertions
           its by names; no others *)
        Lemmas.only := Some (g.gname :: g.gusing);
        let outcome, cost = Fun.protect ~finally:(fun () -> Lemmas.only := None) (fun () -> measure g.gname (outcome g)) in
        (* one not proved is used by its statement by those that name it,
           which then do not count as proved (Prove) *)
        (match outcome with Proved _ -> () | _ -> if Lemmas.find g.gname = None then assume g.gname g.gform);
        report g outcome cost))
    goals
