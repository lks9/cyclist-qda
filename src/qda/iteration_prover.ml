(* Assertions about iterations (see iteration_prover.mli): the program as the theory
   of the tableau.

   [Cyclic_tableau] only knows modal logic. What it needs to know about the
   program is chosen here, and each question is a basic dependent assertion:

   - before the step from m: does the goal hold at the next place of z? For z
     in t.r*, this is t. If t is not known either, as it is y.w for a y in
     t'.r'*, it is t'.w. A goal that waits at a state below m is asked with no
     iteration ([r*]p as p): this is the first place. So the goal is the
     invariant at the places where z can be. If there is a loop on the way
     from one to the next, it needs an invariant of its own: an assertion
     proved before, [r]p on the left;
   - which procedure is executed at the next state?
   - exists<w> e on the right: is there a state m.w? It is e then.

   What was proved before about the iterations of a procedure is assumed where
   this procedure is entered. When no goal about iterations is left, the rest
   is one question; this includes what is said of all frames below ([any*]p). *)

open Ast
open Proof_helpers
module K = Derived
module D = Deriv
module FS = Seq.FS
module CT = Cyclic_tableau

let tr fmt = trace_as "iterations" fmt

(** A formula about iterations; those about all frames below a state (any* ) are
    not, they are left to [Symex_prover]. *)
let has_iterations f =
  let rec star = function
    | RStar RAny -> false
    | RStar _ -> true
    | RSeq (a, b) | RAlt (a, b) -> star a || star b
    | _ -> false
  in
  let rec go = function
    | Dia (r, p) | Box (r, p) | ExB (r, _, p) | AllB (r, _, p) -> star r || go p
    | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> go a || go b
    | Not a | At (_, a) | ExI (_, a) | AllI (_, a) -> go a
    | _ -> false
  in
  go f

(** The theory has all formulas that are not about iterations. *)
let owns f = not (has_iterations f)

(** The body of a formula about iterations, without its modalities; and those of
    all such formulas in f. *)
let rec body_of = function
  | Box (_, g) | AllB (_, _, g) | Dia (_, g) | ExB (_, _, g) | At (_, g) ->
      body_of g
  | g -> g

let rec bodies_in f =
  match f with
  | Box (_, g) | AllB (_, _, g) | Dia (_, g) | ExB (_, _, g) ->
      body_of f :: bodies_in g
  | At (_, g) | Not g | ExI (_, g) | AllI (_, g) -> bodies_in g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) ->
      bodies_in a @ bodies_in b
  | _ -> []

(* ------------------------------------------------------------------------- *)
(* What is assumed                                                           *)
(* ------------------------------------------------------------------------- *)

(** The invariants of the procedure executed at x, whose antecedent holds there,
    are added. *)
let assume_invariants ~hyps (x : st) (s : Seq.t) k =
  (* an antecedent: each part is there, or is proved without links *)
  let implied (s : Seq.t) =
    by_axiom s |? fun () -> Basic_assertions.prove ~hyps s
  in
  let invariant (s : Seq.t) ({ name = n; form = f; _ } : Lemmas.about) =
    match (f, try_ (fun () -> K.lemma s n ~st:[ (Lemmas.wv, x) ] ~lv:[])) with
    | Imp (a, _), Some ([ p ], lemma) -> (
        match try_ (fun () -> K.imp_l p (lab x f)) with
        | Some ({ prems = [ (p1, _, _); (p2, _, _) ]; _ } as imp) ->
            let q = Seq.mk (Seq.ante s) [ lab x a ] in
            Option.map
              (fun d ->
                let d =
                  if Seq.equal q p1 then d else D.rule p1 (K.wk p1 q) [ d ]
                in
                let p2' = Seq.rem_ante (lab x f) p2 in
                ( p2',
                  fun d2 ->
                    lemma
                      [
                        D.rule p imp
                          [
                            d;
                            (if Seq.equal p2 p2' then d2
                             else D.rule p2 (K.wk p2 p2') [ d2 ]);
                          ];
                      ] ))
              (implied q)
        | _ -> None)
    | _ -> None
  in
  let rec go ls (s : Seq.t) =
    match ls with
    | [] -> k s
    | l :: ls -> (
        match invariant s l with
        | Some (p, wrap) -> Option.map wrap (go ls p)
        | None -> go ls s)
  in
  go
    (List.filter
       (fun (i : Lemmas.about) -> K.tar_of s x = Some i.proc)
       (Lemmas.invariants ()))
    s

(* ------------------------------------------------------------------------- *)
(* The questions                                                             *)
(* ------------------------------------------------------------------------- *)

(** What is to be proved about z, as a formula of the state t of z; that a state
    z.w exists is an assumption. *)
let goal_about (s : Seq.t) z =
  let about_z f = List.exists (fun (t : st) -> t.base = z.base) (st_occ_sf f) in
  let forms side =
    List.filter_map (function
      | Lab (t, g) as f
        when about_z f && f <> mkQ z && not (CT.has_goal ~owns side g) ->
          Some (At (t, g))
      | _ -> None)
  in
  let all op = function
    | [] -> None
    | f :: fs -> Some (List.fold_left op f fs)
  in
  match
    ( all (fun a b -> And (a, b)) (forms L (Seq.ante s)),
      all (fun a b -> Or (a, b)) (forms R (Seq.succ s)) )
  with
  | _, None -> None
  | None, Some g -> Some g
  | Some p, Some g -> Some (Imp (p, g))

(** The goals [r*]p that wait, with no iteration: p. *)
let first_goals (s : Seq.t) m =
  let rec none = function
    | RStar _ -> REps
    | RSeq (a, b) -> (
        match (none a, none b) with
        | REps, r | r, REps -> r
        | a, b -> RSeq (a, b))
    | RAlt (a, b) -> RAlt (none a, none b)
    | r -> r
  in
  let rec go = function
    | Box (r, p) -> ( match none r with REps -> go p | r -> Box (r, p))
    | p -> p
  in
  List.filter_map
    (function
      | Lab (t, g)
        when t <> m
             && List.mem t (CT.known s)
             && t.base = m.base && CT.under s m t && CT.has_goal ~owns R g ->
          let g = go g in
          if CT.has_goal ~owns R g then None else Some (norm_sf (Lab (t, g)))
      | _ -> None)
    (Seq.succ s)

(** The goals at the next places, for z in t.r*. *)
let next_goals (s : Seq.t) =
  let source (x : st) =
    List.find_map
      (fun (y, t, r) -> match r with RStar _ when y = x -> Some t | _ -> None)
      (CT.positions s)
  in
  let rec place (t : st) =
    match source { t with path = [] } with
    | Some t' -> place (st_append t' t.path)
    | None -> t
  in
  let known = CT.known s in
  (* t.w, if this state exists: t is known *)
  let rec split (t : st) w =
    if List.mem t known then Some (t, w)
    else
      match K.split_last t with
      | Some (t', l) -> split t' (l :: w)
      | None -> None
  in
  List.filter_map
    (fun (z, t, r) ->
      match (r, z) with
      | RStar _, { base = SV v; path = [] } ->
          Option.bind (goal_about s z) (fun g ->
              Option.map
                (fun (t, w) ->
                  let at t = subst_form ~st:[ (v, t) ] g in
                  if w = [] then norm_sf (Lab (t, at t))
                  else
                    let x = CT.fresh "n" in
                    let r =
                      List.fold_right
                        (fun l r ->
                          if r = REps then RLet l else RSeq (RLet l, r))
                        w REps
                    in
                    norm_sf (Lab (t, AllB (r, x, at (sv x)))))
                (split (place t) []))
      | _ -> None)
    (CT.positions s)

(* ------------------------------------------------------------------------- *)
(* The theory                                                                *)
(* ------------------------------------------------------------------------- *)

(** The theory of the program, for the goal s. *)
let theory ~hyps (s : Seq.t) : CT.theory =
  (* the invariants assumed are not for [Symex_prover], as formulas: it would use them
     at all iterations that it can reach. What they say of a state, the tableau
     adds. *)
  let own =
    List.concat_map
      (function Lab (_, f) -> bodies_in f | Mem _ -> [])
      (Seq.succ s)
  in
  let mine = function
    | Lab (_, g) ->
        (not (has_iterations g))
        || List.exists (fun b -> List.mem b own) (bodies_in g)
    | Mem _ -> true
  in
  let asked prove (s : Seq.t) =
    weaken s { s with ante = FS.filter mine s.ante } prove
  in
  (* f is added, if it is proved *)
  let ask f (s : Seq.t) k =
    if FS.mem f s.ante then k s
    else
      let q = Seq.mk (Seq.ante s) [ f ] in
      match asked (Basic_assertions.prove ~hyps) q with
      | Some d ->
          tr "  yes: %s" (string_of_sf f);
          cut_with s f ~first:(fun p -> weaken p q (fun _ -> Some d)) k
      | None ->
          tr "  no: %s" (string_of_sf f);
          k s
  in
  let rec ask_all fs s k =
    match fs with [] -> k s | f :: fs -> ask f s (fun s -> ask_all fs s k)
  in
  let callee (s : Seq.t) u =
    Option.bind (K.split_last u) (fun (m, a) ->
        Option.bind (K.cur_proc s m) (fun p ->
            match a with
            | L i -> K.callee_at p i
            | Dollar -> Some p.id
            | Hash -> None))
  in
  let add moment (s : Seq.t) k =
    match (moment : CT.moment) with
    | Node _ | Frame _ -> k s
    | Exists f -> ask f s k
    | Leave m -> ask_all (first_goals s m @ next_goals s) s k
    | Enter (m, u) ->
        let procedure = List.map (K.tar_eq u) (Option.to_list (callee s u)) in
        ask_all procedure s (fun s ->
            if K.tar_of s u <> K.tar_of s m then assume_invariants ~hyps u s k
            else k s)
  in
  { owns; add; prove = asked (Basic_assertions.question ~hyps); modal = true }

let prove f =
  let s = Lemmas.general f and w = sv Lemmas.wv in
  (* the invariants are not for [Symex_prover] as contracts, either *)
  let is_invariant (c : Lemmas.contract) =
    List.exists
      (fun (i : Lemmas.about) -> c.cname = i.name || c.cname = "call." ^ i.name)
      (Lemmas.invariants ())
  in
  let hyps =
    List.filter (fun c -> not (is_invariant c)) (Lemmas.contracts ())
  in
  let prove s0 = assume_invariants ~hyps w s0 (CT.prover (theory ~hyps s) w) in
  match Seq.succ s with
  | [ (Lab (_, Imp _) as f) ] when CT.goal_left ~owns s ->
      step_by s (fun s -> K.imp_r s f) (fun s -> antecedent w s prove)
  | _ -> CT.prover (theory ~hyps s) w s
