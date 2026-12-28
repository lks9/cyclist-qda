(* The proof steps for an assertion (see assertion_prover.mli). *)

open Ast
open Proof_helpers
module K = Derived
module D = Deriv
module FS = Seq.FS

(** [=> \@x f] from the general lemma [Q(w) => \@w f] of [name], where Q(x)
    follows from the antecedent of f (by <0>, Q(x.0), and prefix; or, from \@x
    &tar == F, by tar-Q in a basic dependent assertion). *)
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
                  Lemmas.apply p2 name
                    [ (Lemmas.wv, x) ]
                    (function
                      | [ p3 ] -> (
                          let h = lab x f in
                          match try_ (fun () -> K.imp_l p3 h) with
                          | Some a ->
                              all p3 a by_axiom |> Option.map (fun d -> [ d ])
                          | None -> None)
                      | [] -> Some []
                      | _ -> None))))
  | _ -> None

(** Q(w) => \@w f by logic, from the assertions [known m s] at w. With [below],
    they hold at the other states m of the tableau as well, as global
    assumptions: those that name no procedure are added at each new node, and
    those about a procedure F once m is known to be a frame of F. *)
let from ?(below = false) known (f : form) =
  let w = sv Lemmas.wv and s = Lemmas.general f in
  let at m names = List.map (fun name -> (name, [ (Lemmas.wv, m) ])) names in
  let about_proc name =
    Option.join (List.assoc_opt name (Lemmas.assertions ())) <> None
  in
  let add moment s k =
    match moment with
    | Cyclic_tableau.Node (m, _) when below && m <> w ->
        Lemmas.add_hypotheses s
          (at m (List.filter (fun n -> not (about_proc n)) (known m s)))
          k
    | Cyclic_tableau.Frame m when below && m <> w && K.tar_of s m <> None ->
        Lemmas.add_hypotheses s (at m (List.filter about_proc (known m s))) k
    | _ -> k s
  in
  let theory = { Basic_assertions.values with add } in
  let prove (s : Seq.t) =
    Lemmas.add_hypotheses s (at w (known w s)) (Cyclic_tableau.prover theory w)
  in
  match f with
  | Imp _ ->
      step_by s
        (fun s -> K.imp_r s (List.hd (Seq.succ s)))
        (fun s -> antecedent w s prove)
  | _ -> prove s

(** From now on, f can be used: the lemma [name] is Q(w) => \@w f. For the
    calls, the contract => \@w f is better: it is usable at frames not known to
    be reached. If f joins several contracts, each of them is used instead. *)
let rec offer ?source name f =
  let source = Option.value source ~default:name in
  match Contract_prover.joined f with
  | [] ->
      let call = "call." ^ name in
      let known =
        match instance_at name f (sv Lemmas.wv) with
        | Some d -> Lemmas.register_cyclic call d
        | None -> false
      in
      Lemmas.add_assertion ~source name f ~call:(if known then call else name)
  | contracts ->
      List.iteri
        (fun i g ->
          let part = Printf.sprintf "%s.%d" name (i + 1) in
          match from (fun _ _ -> [ name ]) g with
          | Some d when Lemmas.register_cyclic part d -> offer ~source part g
          | _ -> ())
        contracts

(* The lemmas that [offer] derives rest on the assertion alone: they are
   derived with only it visible, whatever the proof that offers it names. *)
let offer_alone name f =
  let only = !Lemmas.only and proving = !Kernel.proving in
  Lemmas.only := Some [ name ];
  Kernel.proving := Some (name, []);
  Fun.protect
    ~finally:(fun () ->
      Lemmas.only := only;
      Kernel.proving := proving)
    (fun () -> offer name f)

(** Q(w) => \@w f by logic, from what was proved or assumed before at w. *)
let by_logic =
  from ~below:true (fun m s ->
      (* not those about another procedure: their antecedent is false *)
      let here (_, proc) =
        match (proc, K.tar_of s m) with Some p, Some q -> p = q | _ -> true
      in
      List.map fst (List.filter here (Lemmas.assertions ())))

(** After a proof [d] of Q(w) => \@w f: f can be used from now on (its lemma,
    contracts and parts), and => \@eps f, the root form. *)
let accept name (f : form) (d : D.t) : D.t option =
  if not (Lemmas.register_cyclic ~root:true name d) then None
  else (
    offer_alone name f;
    let root = Seq.mk [] [ Lab (eps, f) ] in
    step_by root K.root (fun p ->
        Lemmas.apply p name
          [ (Lemmas.wv, eps) ]
          (function [] -> Some [] | _ -> None)))

let assume name (f : form) =
  Lemmas.register name (Lemmas.general f) Assumed;
  offer_alone name f
