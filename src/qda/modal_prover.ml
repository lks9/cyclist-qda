(* The cyclic tableau for the modal part of QDA, the modalities over paths and
   named states: formulas are decomposed at the current state, the tableau
   steps from state to state, until a node is reached again. All cycles of
   every proof are made here, also for the provers built on it (see
   modal_prover.mli). Nothing is known here about programs: this is left to a
   theory (4.).

   A node has a current state m, a state term. A branch only grows: nothing is
   forgotten, and states are not renamed. The part of a node about m and the
   states below it (with the memberships from there) is its active part; the
   rest is about the states above, the history.

   1. The rules at m. A formula about m is decomposed by the rules of the
      calculus. What says that there is a state (<a>p, exists<r> z on the
      left, [a]p, forall[r] z on the right) gives a new state z with z in m.a
      (exists-alpha-L), or m.w if a is a word w. A membership z in m.a of a new state is decomposed by the left
      membership rules (in-.-L, in-a-L, in-eps-L, and at m in-u-L and in-*-L,
      which branch: each case is a node). What is said of all states ([a]p,
      forall[r] z on the left; <a>p, exists<r> z on the right are [a]!p,
      forall[r] z. !p on the left) is used at the known states at or below m,
      wherever it is said, at those in its states (exists-alpha-R, with the
      membership from the atoms); it stays. The branch keeps the formulas it
      has decomposed: one that comes again is not decomposed again.
      The order: first what does not branch, then what does; and first /\, \/,
      ->, before the modalities in them are opened. If A or B is known, A -> B
      and A \/ B do not branch ([Derived.known]). Last comes forall[r] z on the
      left, if r is not a word.
   2. Step to a state u next to m: m.a, or a z in m.a for a letter a; first
      to one below which a goal waits. The others are alternatives. What is
      said of all states is used at u first, as far as it goes, so that it
      belongs to the node of u: [r]p at m gives [r']p at u, for r' the
      derivative of r by the step ([box_step]); then the instances at u.
   3. Link to a node n whose active part is repeated, moved to the state of
      this one (the bud), if every endless path, with this link, still gets
      closer to some state again and again ([progress]): a z with a position
      at both ends of a link is closer, as there was a step. So is a value t',
      if the antecedent at the step has t' < t for a value t (t' <= t: not
      farther), both not negative: the thread pairs of the kernel
      ([compared]). If the state of n is a variable and all of n is contained
      in the bud, the link is a substitution instance. Otherwise n is
      generalized ([Generalize]): its state becomes a new variable x; its
      active part stays, and of the history what holds in the bud. n follows
      from this node by substitution, and the tableau goes on from it, where
      the bud is an instance. A node whose active part is repeated without a link
      fails. (The kernel checks the condition of the cycles again, for the
      whole proof.) No node is proved twice.

   4. The theory. What is not modal logic is left to a theory ([theory]), as
      in an SMT solver. It owns formulas, which are not split into cases here;
      it adds facts at some moments, also about the next states; and it proves
      what is left when there is no goal about iterations any more, or, if it
      opens no modalities itself, where no step proves the sequent. At a new
      node, it can have facts about states below proved by the tableau, at
      new nodes or by links, and say which values get smaller on the way
      ([Node]). A path with a value that gets smaller again and again is
      allowed, too. Once no rule applies at m, it can add facts about m, now
      that the procedure of m may be known ([Frame]); then m is looked at
      again. The theory of a program is in [Iteration_prover] and
      [Contract_prover]; without a program, the proof by logic
      ([Assertion_prover]) adds the assertions proved or assumed before.

   The active part of a node is made of parts of the formulas of the first
   one, about the state of the node, of which there are finitely many up to
   the names of states. So the search ends: a node whose active part is
   repeated without a link fails. *)

open Ast
open Proof_helpers
module K = Derived
module D = Deriv
module FS = Seq.FS
module Lazy_list = Stdlib.Seq

let tr fmt = trace_as "tableau" fmt
let ctr = ref 0

(* state variables by [Ast.fresh_state]; the names of nodes by [ctr] *)
let fresh v =
  if v = "node." then (
    incr ctr;
    v ^ string_of_int !ctr)
  else fresh_state v

(* ------------------------------------------------------------------------- *)
(* Formulas and states                                                       *)
(* ------------------------------------------------------------------------- *)

type side = L | R

let on side (s : Seq.t) = match side with L -> s.Seq.ante | R -> s.Seq.succ

let formulas (s : Seq.t) =
  List.map (fun f -> (L, f)) (Seq.ante s)
  @ List.map (fun f -> (R, f)) (Seq.succ s)

let known (s : Seq.t) = List.filter_map destQ (Seq.ante s)

let positions (s : Seq.t) =
  List.filter_map
    (function Mem (x, t, r) -> Some (x, t, r) | _ -> None)
    (Seq.ante s)

let rec is_prefix a b =
  match (a, b) with
  | [], _ -> true
  | x :: a, y :: b -> x = y && is_prefix a b
  | _ -> false

(** t is u, or below it. *)
let rec under s (u : st) (t : st) =
  (u.base = t.base && is_prefix u.path t.path)
  || List.exists
       (fun (x, y, _) -> x = { t with path = [] } && x <> y && under s u y)
       (positions s)

(** f is about m: it does not wait for a state below. *)
let about s m f =
  match f with
  | Mem _ -> false
  | Lab (t, _) when not (is_rigid_sf f) -> t = m && not (isQ f)
  | Lab _ ->
      let ts = st_occ_sf f in
      List.mem m ts || not (List.exists (under s m) ts)

type smaller = (term * term * bool) list
(** Values that get smaller on the way to a new node: (t, t', strict) if t'
    there is smaller than t here, or at least not larger. Both are not negative.
*)

(** The moments at which the theory may add facts. *)
type moment =
  | Node of st * (st -> smaller -> Seq.t -> D.t option)
      (** at a new node m; a fact about a state below can be proved there, at a
          new node or by a link: this function does it *)
  | Exists of sf  (** Q(m.w), a state that the goal names: does it hold? *)
  | Leave of st  (** before the step from m *)
  | Enter of st * st  (** before the step from m to u *)
  | Frame of st
      (** at m, once, when no rule applies there any more: facts about m, now
          that it may be known as a frame of a procedure (@m &tar == F) *)

type theory = {
  owns : form -> bool;
  add : moment -> Seq.t -> (Seq.t -> D.t option) -> D.t option;
  prove : Seq.t -> D.t option;
  modal : bool;
}
(** What is not modal logic is left to a theory, as in an SMT solver. With a
    program, this is the program ([Iteration_prover], [Contract_prover]);
    without it, the values at the states known ([Basic_assertions.values]).
    - [owns f]: f is not split into cases, as the theory handles it;
    - [add]: facts that the theory proves, added to a sequent;
    - [prove]: the proof of a sequent by the theory;
    - [modal]: the theory opens modalities itself. It is asked as soon as no
      goal about iterations is left. Otherwise the tableau opens them, and the
      theory is asked where no step of the tableau proves the sequent. *)

(** The theory of the sequent being proved ([prover]). *)
let theory =
  ref
    {
      owns = (fun _ -> false);
      add = (fun _ s k -> k s);
      prove = (fun _ -> None);
      modal = false;
    }

let owns f = !theory.owns f
let add moment s k = !theory.add moment s k

let rec has_star = function
  | RStar _ -> true
  | RSeq (a, b) | RAlt (a, b) -> has_star a || has_star b
  | _ -> false

(** A star in r that the theory does not own. *)
let iterates ~owns r = has_star r && not (owns (Box (r, Tru)))

(** <r>p on the left and [r]p on the right: there is a state in m.r. *)
let exists_state side = function
  | Dia (r, p) when side = L -> Some (r, p)
  | Box (r, p) when side = R -> Some (r, p)
  | _ -> None

(** There is a state in m.r with p, for a star in r. *)
let rec star_goal ~owns side g =
  match exists_state side g with
  | Some (r, p) -> iterates ~owns r || star_goal ~owns side p
  | None -> false

(** There is a star goal in the formula g. *)
let rec has_goal ~owns side g =
  let star_goal = star_goal ~owns and has_goal = has_goal ~owns in
  star_goal side g
  ||
  let other = match side with L -> R | R -> L in
  match g with
  | And (a, b) | Or (a, b) -> has_goal side a || has_goal side b
  | Imp (a, b) -> has_goal other a || has_goal side b
  | Iff (a, b) -> has_goal L a || has_goal R a || has_goal L b || has_goal R b
  | Not a -> has_goal other a
  | Dia (_, a)
  | Box (_, a)
  | ExB (_, _, a)
  | AllB (_, _, a)
  | At (_, a)
  | ExI (_, a)
  | AllI (_, a) ->
      has_goal side a
  | _ -> false

(** What is to be proved has a star goal. *)
let goal_left ~owns (s : Seq.t) =
  List.exists
    (function
      | side, Lab (_, g) ->
          if side = R then has_goal ~owns R g else star_goal ~owns L g
      | _ -> false)
    (formulas s)

(* ------------------------------------------------------------------------- *)
(* 1. The rules at m                                                         *)
(* ------------------------------------------------------------------------- *)

type split = { f : side * sf; app : K.app; parts : (side * sf) list list }
(** The rule for f, and what becomes of f in each premise. *)

(** <r>p on the left, [r]p on the right: p at m.r, if r is a word, or at a new
    state; with this state. *)
let open_state (s : Seq.t) (side, f) =
  match f with
  | Lab (t, g) ->
      Option.bind (exists_state side g) (fun (r, p) ->
          let x = fresh "x" in
          let u =
            match K.word_of r with Some w -> st_append t w | None -> sv x
          in
          try_ (fun () ->
              ( {
                  f = (side, f);
                  app =
                    (if side = L then K.binder_l else K.binder_r) ~fresh:x s f;
                  parts = [ [ (side, K.lab u p) ] ];
                },
                u )))
  | Mem _ -> None

let split (s : Seq.t) (side, f) =
  let l g t = (L, K.lab t g) and r g t = (R, K.lab t g) in
  let mk app parts = Some { f = (side, f); app; parts } in
  let new_ v =
    if side = L then K.binder_l ~fresh:(fresh v) s f
    else K.binder_r ~fresh:(fresh v) s f
  in
  match f with
  | Lab (t, g) -> (
      let mk_at app parts = mk app (List.map (List.map (fun p -> p t)) parts) in
      match K.known s (if side = L then `L else `R) f with
      | Some (app, rest) ->
          mk app
            [
              List.map
                (fun (side, f) -> ((match side with `L -> L | `R -> R), f))
                (Option.to_list rest);
            ]
      | None -> (
          match (g, side) with
          | Nom _, _ -> mk (K.nom s f) [ [] ]
          | And (a, b), L -> mk_at (K.prop_l s f) [ [ l a; l b ] ]
          | And (a, b), R -> mk_at (K.prop_r s f) [ [ r a ]; [ r b ] ]
          | Or (a, b), L -> mk_at (K.prop_l s f) [ [ l a ]; [ l b ] ]
          | Or (a, b), R -> mk_at (K.prop_r s f) [ [ r a; r b ] ]
          | Not a, L -> mk_at (K.prop_l s f) [ [ r a ] ]
          | Not a, R -> mk_at (K.prop_r s f) [ [ l a ] ]
          | Iff (a, b), L ->
              mk_at (K.prop_l s f) [ [ l (Imp (a, b)); l (Imp (b, a)) ] ]
          | Iff (a, b), R ->
              mk_at (K.prop_r s f) [ [ r (Imp (a, b)) ]; [ r (Imp (b, a)) ] ]
          | Imp (a, b), L -> mk_at (K.imp_l s f) [ [ r a ]; [ l b ] ]
          | Imp (a, b), R -> mk_at (K.imp_r s f) [ [ l a; r b ] ]
          | ExB (r, x, p), R
            when (not (isQ f))
                 &&
                 match K.word_of r with
                 | Some w -> Seq.hasQ s (st_append t w)
                 | None -> false ->
              let u = st_append t (Option.get (K.word_of r)) in
              mk (K.witness_r s f u)
                [ [ (R, norm_sf (Lab (t, subst_form ~st:[ (x, u) ] p))) ] ]
          | (Dia _ | ExB _), R when not (isQ f) ->
              let app, g = K.dual_r s f in
              mk app [ [ (L, g) ] ]
          | (Dia _ | Box _), _ -> Option.map fst (open_state s (side, f))
          | ExB _, L | AllB _, R -> mk (new_ "z") [ [] ]
          | (ExI _, L | AllI _, R) when not (is_rigid_sf f) ->
              mk (new_ "k") [ [] ]
          | AllI _, L when not (is_rigid_sf f) -> (
              (* the one-point rule: nothing is lost *)
              match try_ (fun () -> K.one_point s f) with
              | Some ({ prems = [ (p, _, _) ]; _ } as app) ->
                  mk app
                    [
                      List.map
                        (fun g -> (L, g))
                        (FS.elements (FS.diff p.ante s.ante));
                    ]
              | _ -> None)
          | _ -> None))
  | Mem _ -> None

(** A position z in m.r, taken apart by the left membership rules. If z is in
    t.eps, it is replaced by t: with [z, t], and the atom z in t.eps, which then
    says nothing more, is removed. [branch]: also the rules that branch. *)
let position ~branch m (s : Seq.t) =
  let a app = Some (app, []) in
  let one (x, t, r) =
    let f = Mem (x, t, r) in
    match (x, t, r) with
    (* the states of positions are known *)
    | { base = SV y; path = [] }, _, _ when not (Seq.hasQ s x) ->
        a (K.q_var s y)
    | _, { base = SV y; path = [] }, _ when not (Seq.hasQ s t) ->
        a (K.q_var s y)
    | { base = SV v; path = [] }, _, REps when x <> t ->
        Some (K.rep s f, [ (v, t) ])
    | _, _, REps -> a (K.wk s (Seq.rem_ante f s))
    | _, _, (RSeq _ | RLet _) -> a (K.mem_l ~fresh:(fresh "y") s f)
    | _, _, RAlt _ when t = m && branch -> a (K.mem_l s f)
    | _, _, RStar _ when t = m && branch && iterates ~owns r ->
        a (K.star_l ~fresh:(fresh "y") s f)
    | _ -> None
  in
  let next (t : st) =
    (* m.a for a state m.a.w *)
    match st_suffix ~prefix:m t with
    | Some (l :: _ :: _) when not (Seq.hasQ s (m +/ l)) ->
        Some (K.prefix s t (m +/ l), [])
    | _ -> None
  in
  List.find_map (fun p -> Option.join (try_ (fun () -> one p))) (positions s)
  |? fun () ->
  List.find_map (fun t -> Option.join (try_ (fun () -> next t))) (known s)

(* ------------------------------------------------------------------------- *)
(* Memberships                                                               *)
(* ------------------------------------------------------------------------- *)

let atoms (s : Seq.t) =
  List.filter (function Mem _ -> true | _ -> false) (Seq.ante s)

(** x in t.r follows from the atoms of s by the right membership rules. *)
let member (s : Seq.t) = function
  | Mem (x, t, r) -> K.match_member (atoms s) x t r <> None
  | _ -> false

(** The proof of s, which has the membership g in its succedent, by the right
    membership rules. *)
let member_proof (s : Seq.t) g =
  let q = Seq.mk (Seq.ante s) [ g ] in
  weaken s q @@ fun q ->
  Option.bind (try_ (fun () -> K.mem_ax q)) (fun a -> all q a (fun _ -> None))

(* ------------------------------------------------------------------------- *)
(* Nodes                                                                     *)
(* ------------------------------------------------------------------------- *)

type threads = (string * string * bool) list
(** What gets smaller on a way from a node to another one: (x, y, strict) if y
    there is smaller than x here, or at least not larger. x and y are the states
    with a position (the way to them is shorter after a step) and the values t
    with 0 <= t. *)

type node = {
  name : string;
  seq : Seq.t;
  m : st;
  into : threads;
  smaller : (string * term * bool) list;
  mutable tried : Seq.t list;
}
(** [into]: the threads from the node above; [smaller]: the values here that are
    smaller than those above, of which [into] is made; [tried]: the
    generalizations of the node tried so far (as their instances at m). *)

(** The nodes to link to: those of the derivation so far, and the complete ones.
    A node is complete if its proof has no link to a node outside; it is a lemma
    then. *)
let nodes : node list ref = ref []

let complete n = Kernel.find_lemma n.name <> None

type link = { above : node list; target : node; threads : threads }
(** A link to a node that is not complete: the nodes above it, the next one
    first, and the threads from that one to the target. *)

let links : link list ref = ref []

(** f belongs to the active part of s at m: it is about m or a state below it,
    or a membership from there; a rigid formula, if all its states are there. *)
let is_active (s : Seq.t) m f =
  match f with
  | Mem (_, t, _) -> under s m t
  | Lab (t, _) when not (is_rigid_sf f) -> under s m t
  | Lab _ -> List.for_all (under s m) (List.filter (( <> ) eps) (st_occ_sf f))

(** The active part of s at m as a sequent. *)
let active_seq (s : Seq.t) m =
  {
    Seq.ante = FS.filter (is_active s m) s.ante;
    succ = FS.filter (is_active s m) s.succ;
  }

(** The part of s that a question to the theory is about, at m: the formulas
    about m and the states below, the memberships from there, and the rigid
    formulas, but for those that say which procedure runs at a state above. The
    branch keeps the rest; only the question is restricted to it. *)
let local (s : Seq.t) m =
  let here f =
    match f with
    | Mem (_, t, _) -> under s m t
    | Lab (t, _) when not (is_rigid_sf f) -> under s m t
    (* which procedure runs at a state above: a fact about that frame *)
    | Lab
        ( { base = Eps; path = [] },
          (Cmp (Eq, Num _, LocTar x) | Cmp (Eq, LocTar x, Num _)) ) ->
        under s m x
    | Lab _ -> true
  in
  { Seq.ante = FS.filter here s.ante; succ = FS.filter here s.succ }

(** One way after the other. *)
let compose (r : threads) (r' : threads) : threads =
  let all =
    List.concat_map
      (fun (x, y, a) ->
        List.filter_map
          (fun (y', z, b) -> if y = y' then Some (x, z, a || b) else None)
          r')
      r
    |> List.sort_uniq compare
  in
  List.filter
    (fun (x, y, strict) -> strict || not (List.mem (x, y, true) all))
    all

(** On every endless path, something gets smaller again and again. A path goes
    from the target of a link down to the source of a link, and on from its
    target; these parts are composed until nothing new comes. The condition is
    that of size-change termination (Lee, Jones and Ben-Amram 2001; references
    in doc/qda/README.md): a part that can be repeated without a change of its
    threads has a thread from some x to itself that gets smaller. *)
let progress ls =
  let is_target n = List.exists (fun l -> l.target.name = n.name) ls in
  let parts =
    List.concat_map
      (fun l ->
        List.fold_left
          (fun (parts, r) n ->
            ( (if is_target n then (n.name, l.target.name, r) :: parts else parts),
              compose n.into r ))
          ([], l.threads) l.above
        |> fst)
      ls
  in
  let seen = Hashtbl.create 16 in
  let rec go = function
    | [] -> true
    | ((a, b, r) as part) :: rest ->
        if Hashtbl.mem seen part then go rest
        else (
          Hashtbl.add seen part ();
          if
            a = b
            && compose r r = r
            && not (List.exists (fun (x, y, strict) -> x = y && strict) r)
          then false
          else
            go
              (List.filter_map
                 (fun (b', c, r') ->
                   if b = b' then Some (a, c, compose r r') else None)
                 parts
              @ rest))
  in
  go parts

(** The alternative [k]; if it fails, its nodes that are not complete are
    forgotten. *)
let attempt k =
  let before = !nodes and links_before = !links in
  match k () with
  | None ->
      nodes := List.filter (fun n -> complete n || List.memq n before) !nodes;
      links := links_before;
      None
  | d -> d

(** The node n is proved by d. *)
let finished n d =
  let d = D.with_label n.name d in
  let labels = D.fold (fun l (x : D.t) -> Option.to_list x.label @ l) [] d in
  if
    D.fold
      (fun b (x : D.t) ->
        b || match x.step with D.Bud l -> not (List.mem l labels) | _ -> false)
      false d
  then Some d
  else
    match try_ (fun () -> Lemmas.register n.name d.D.seq (Cyclic d)) with
    | None ->
        Warn.report "modal tableau: a cycle without progress";
        None
    | Some () ->
        nodes :=
          List.filter
            (fun x -> complete x || not (List.mem x.name labels))
            !nodes;
        links := List.filter (fun l -> not (List.memq n l.above)) !links;
        Some (D.lemma n.seq n.name ~st:[] ~lv:[])

(** The body of a rigid formula. *)
let rigid_body = function Lab (t, g) when t = eps -> Some g | _ -> None

(** The substitutions under which the node n is contained in s: one variable
    after the other, as long as the formulas with these variables are in s. They
    are computed when they are needed: mostly the first is enough. *)
let instances (s : Seq.t) m n =
  let fs =
    List.map (fun (side, f) -> (side, f, fst (fv_sf f))) (formulas n.seq)
  in
  (* there, or for a rigid formula, by arith *)
  let holds e (side, f, vs) =
    List.exists (fun v -> not (List.mem_assoc v e)) vs
    ||
    let f' = norm_sf (subst_sf ~st:e f) in
    FS.mem f' (on side s)
    ||
    match (side, rigid_body f') with
    | L, Some g -> Smt.valid (Seq.rigid s.ante) [ g ]
    | R, Some g -> Smt.valid (g :: Seq.rigid s.ante) (Seq.rigid s.succ)
    | _ -> false
  in
  let assign es v =
    let fs = List.filter (fun (_, _, vs) -> List.mem v vs) fs in
    let states =
      if sv v = n.m then [ m ]
      else sv v :: List.filter (( <> ) (sv v)) (known s)
    in
    Lazy_list.concat_map
      (fun e -> Lazy_list.map (fun t -> (v, t) :: e) (List.to_seq states))
      es
    |> Lazy_list.filter (fun e -> List.for_all (holds e) fs)
  in
  if not (List.for_all (holds []) fs) then Lazy_list.empty
  else
    (* the variable n.m first, then the states with a position from there *)
    let rec order vs = function
      | [] -> List.rev vs
      | rest ->
          let near v =
            sv v = n.m
            || List.exists
                 (fun (x, y, _) ->
                   x = sv v && List.exists (fun v -> sv v = y) vs)
                 (positions n.seq)
          in
          let v =
            Option.value ~default:(List.hd rest) (List.find_opt near rest)
          in
          order (v :: vs) (List.filter (( <> ) v) rest)
    in
    List.fold_left assign (Lazy_list.return [])
      (order [] (Seq.state_vars n.seq))
    |> Lazy_list.map (List.filter (fun (v, t) -> t <> sv v))

(** The formulas of c that s lacks: in the antecedent, they must follow from s
    (a membership from the atoms, a rigid formula by arith), in the succedent,
    they must be refuted by s (a rigid formula, by arith). Then a link to c is a
    weakening. *)
let missing (s : Seq.t) (c : Seq.t) =
  ( List.filter (fun f -> not (FS.mem f s.ante)) (Seq.ante c),
    List.filter (fun f -> not (FS.mem f s.succ)) (Seq.succ c) )

let follows (s : Seq.t) (c : Seq.t) =
  let ante, succ = missing s c in
  List.for_all
    (fun f ->
      match (rigid_body f, f) with
      | Some g, _ -> Smt.valid (Seq.rigid s.ante) [ g ]
      | None, Mem _ -> member s f
      | None, _ -> false)
    ante
  && List.for_all
       (fun f ->
         match rigid_body f with
         | Some g -> Smt.valid (g :: Seq.rigid s.ante) (Seq.rigid s.succ)
         | None -> false)
       succ

(** The formulas of c that s lacks, cut in (each a membership from the atoms, or
    by arith), then [k]. *)
let rec cut_missing (s : Seq.t) (c : Seq.t) k =
  let by_arith p =
    match try_ (fun () -> K.arith p) with
    | Some a -> all p a (fun _ -> None)
    | None -> None
  in
  match missing s c with
  | (Mem _ as f) :: _, _ ->
      rule s (K.cut s f) (fun i p ->
          if i = 0 then member_proof p f else cut_missing p c k)
  | f :: _, _ ->
      rule s (K.cut s f) (fun i p ->
          if i = 0 then by_arith p else cut_missing p c k)
  | [], g :: _ ->
      rule s (K.cut s g) (fun i p ->
          if i = 0 then cut_missing p c k else by_arith p)
  | [], [] -> k s

let link (s : Seq.t) (n, e) =
  tr "  link to %s" n.name;
  cut_missing s (Seq.subst ~st:e ~lv:[] n.seq) @@ fun s ->
  if complete n then Some (D.lemma s n.name ~st:e ~lv:[])
  else
    weaken s (Seq.subst ~st:e ~lv:[] n.seq) @@ fun s ->
    if e = [] then Some (D.bud s n.name)
    else
      rule s (K.subst s n.seq ~st:e ~lv:[]) (fun _ p -> Some (D.bud p n.name))

(** The values t with 0 <= t. *)
let values (s : Seq.t) =
  List.filter_map
    (function
      | Lab ({ base = Eps; path = [] }, Cmp (Le, Num 0, t)) when rt t -> Some t
      | _ -> None)
    (Seq.ante s)

(** The states with a position in s: on the way to a later node, they get
    closer, until they are reached or left. *)
let waiting s m =
  List.filter_map
    (function
      | { base = SV v; path = [] }, t, _ when under s m t -> Some v | _ -> None)
    (positions s)
  |> List.sort_uniq compare

(* ------------------------------------------------------------------------- *)
(* 3. Generalization                                                         *)
(* ------------------------------------------------------------------------- *)

(** The states t of [abs] replaced by their variables. *)
let abstract abs (s : Seq.t) =
  let g =
    map_st_sf (fun t ->
        match List.assoc_opt t abs with Some y -> sv y | None -> t)
  in
  Seq.mk (List.map g (Seq.ante s)) (List.map g (Seq.succ s))

(** t with the prefix c replaced by u: the states at and below c moved to u. *)
let shift (c : st) (u : st) (t : st) =
  match st_suffix ~prefix:c t with Some w -> st_append u w | None -> t

let shift_seq c u (s : Seq.t) =
  let g = map_st_sf (shift c u) in
  Seq.mk (List.map g (Seq.ante s)) (List.map g (Seq.succ s))

(** The substitutions under which the active part of n, moved to m, is contained
    in s: the bud s repeats n. The states above n.m in the active part become
    variables ([abs]): in the bud, the formulas about m may name other states
    above. *)
let repeats (s : Seq.t) m n =
  let act = active_seq n.seq n.m in
  (* the states above n.m in its active part (in the values of the formulas
     about n.m): each a new variable, a state of the bud *)
  let older =
    List.sort_uniq compare
      (List.concat_map
         (fun (_, f) ->
           List.filter
             (fun (t : st) ->
               t <> eps && t.path <> []
               && (not (under n.seq n.m t))
               && Seq.hasQ n.seq t)
             (st_occ_sf f))
         (formulas act))
  in
  let abs = List.map (fun t -> (t, fresh "o")) older in
  let seq = shift_seq n.m m (abstract abs act) in
  Lazy_list.map (fun e -> (e, abs)) (instances s m { n with seq; m })

let is_var (t : st) =
  t.path = [] && match t.base with SV _ -> true | Eps -> false

(** Of [abs], the older states that stand for another state in the bud: one that
    stands for itself stays, with its relation to the states above. *)
let moved e abs = List.filter (fun (t, y) -> List.assoc_opt y e <> Some t) abs

(** The generalization of n for the bud s at m, under e: the state of n becomes
    a new variable x, and the states above it in its active part the variables
    of [abs]. Its active part stays, and of the history what holds in the bud
    (under e, n.m moved to m): what is there, a membership from the atoms, a
    rigid formula by arith, as for a link. *)
let general (s : Seq.t) m n (e, abs) =
  let x = fresh "x" in
  let n = { n with seq = abstract (moved e abs) n.seq } in
  let act = active_seq n.seq n.m in
  let image f = norm_sf (subst_sf ~st:e (map_st_sf (shift n.m m) f)) in
  (* what holds in the bud, as for a link ([follows]) *)
  let kept side f =
    (not (FS.mem f (on side act)))
    &&
    let f' = image f in
    FS.mem f' (on side s)
    ||
    match (side, f', rigid_body f') with
    | L, Mem _, _ -> member s f'
    | L, _, Some g -> Smt.valid (Seq.rigid s.ante) [ g ]
    | R, _, Some g -> Smt.valid (g :: Seq.rigid s.ante) (Seq.rigid s.succ)
    | _ -> false
  in
  let to_x = map_st_sf (shift n.m (sv x)) in
  let g =
    Seq.mk
      (List.map to_x (Seq.ante act @ List.filter (kept L) (Seq.ante n.seq)))
      (List.map to_x (Seq.succ act @ List.filter (kept R) (Seq.succ n.seq)))
  in
  (g, x)

exception Generalize of { target : string; g : Seq.t; st : (string * st) list }
(** The node n generalized: a node g at the new state x. *)

(** n.seq from g: weakened to the instance of g under st (x := n.m, and the
    states above back), which follows from g by subst. Then [k] proves g. *)
let from_general n g st k =
  let inst = Seq.subst ~st ~lv:[] g in
  weaken n.seq inst @@ fun inst ->
  rule inst (K.subst inst g ~st ~lv:[]) (fun _ p -> k p)

(* ------------------------------------------------------------------------- *)
(* 4. The theory                                                             *)
(* ------------------------------------------------------------------------- *)

(** exists<w> e on the right, for a word w. *)
let names_state = function
  | R, (Lab (_, ExB (r, _, _)) as f) -> (not (isQ f)) && K.word_of r <> None
  | _ -> false

let label = function Lab (t, _) | Mem (t, _, _) -> t

(** The state t.w that such a formula names, if t is known, but t.w is not:
    whether it exists is left to the theory. *)
let unknown_state (s : Seq.t) sf =
  match sf with
  | _, Lab (t, ExB (r, x, _))
    when owns (ExB (r, x, Tru)) && names_state sf && Seq.hasQ s t ->
      (* the state of the first letter: a binder goes letter by letter *)
      let first =
        match (K.word_of r, r) with
        | Some (l :: _), _ | _, RSeq (RLet l, _) -> Some (st_append t [ l ])
        | _ -> None
      in
      Option.bind first (fun u -> if Seq.hasQ s u then None else Some (mkQ u))
  | _ -> None

(* ------------------------------------------------------------------------- *)
(* The search                                                                *)
(* ------------------------------------------------------------------------- *)

(** The values compared in s: (t, t', strict) for t' < t (strict) or t' <= t in
    the antecedent, both values (0 <= t, 0 <= t'). On a path through the step
    from s, t' is smaller than t, or not larger, as in the thread pairs of the
    kernel ([Kernel.tp_rule], which checks them again). *)
let compared (s : Seq.t) : smaller =
  let vs = values s in
  List.concat_map
    (fun t ->
      List.filter_map
        (fun t' ->
          if t' = t then None
          else if FS.mem (Lab (eps, Cmp (Lt, t', t))) s.ante then
            Some (t, t', true)
          else if FS.mem (Lab (eps, Cmp (Le, t', t))) s.ante then
            Some (t, t', false)
          else None)
        vs)
    vs

let rec nullable = function
  | REps | RStar _ | RMeta _ -> true
  | RLet _ | RAny | RInner | REmpty -> false
  | RSeq (a, b) -> nullable a && nullable b
  | RAlt (a, b) -> nullable a || nullable b

(** The derivative of r by a step e: a letter, or any or inner, read as the set
    of their letters; r' with e.r' in r for every letter of e. *)
let rec derivative e r =
  let seq a b =
    match (a, b) with
    | REmpty, _ | _, REmpty -> REmpty
    | REps, b -> b
    | a, REps -> a
    | a, b -> RSeq (a, b)
  in
  let alt a b =
    match (a, b) with
    | REmpty, b -> b
    | a, REmpty -> a
    | a, b -> if a = b then a else RAlt (a, b)
  in
  match r with
  | REps | REmpty | RMeta _ -> REmpty
  | RLet a -> ( match e with RLet l when l = a -> REps | _ -> REmpty)
  | RAny -> ( match e with RLet _ | RAny | RInner -> REps | _ -> REmpty)
  | RInner -> ( match e with RLet (L _) | RInner -> REps | _ -> REmpty)
  | RSeq (a, b) ->
      alt
        (seq (derivative e a) b)
        (if nullable a then derivative e b else REmpty)
  | RAlt (a, b) -> alt (derivative e a) (derivative e b)
  | RStar a -> seq (derivative e a) r

(** What [r]p (or forall[r] z. p) at t says of a state u that the step e reaches
    from t (u = t.l for e = l, or u in t.e as an atom): [r']p at u, r' the
    derivative of r by e. With the proof of a sequent that has it in the
    succedent: [r']p is opened at u (a new state z in u.r', or u.w for a word
    w), the membership of z is taken apart by the left membership rules (in-.-L,
    in-a-L, in-u-L, in-eps-L), [r]p is used at z (z in t.r from the atoms), and
    the instance closes the sequent. *)
let box_step (s : Seq.t) f (u : st) e =
  let built =
    match f with
    (* for r' = eps, the instance at u *)
    | Lab (t, Box (r, p)) ->
        Some
          ( t,
            r,
            fun r' ->
              if r' = REps then K.lab u p else norm_sf (Lab (u, Box (r', p))) )
    | Lab (t, AllB (r, z, p)) ->
        Some
          ( t,
            r,
            fun r' ->
              if r' = REps then K.lab t (subst_form ~st:[ (z, u) ] p)
              else norm_sf (Lab (u, AllB (r', z, At (t, p)))) )
    | _ -> None
  in
  Option.bind built (fun (_, r, mk) ->
      let r' = derivative e r in
      if r' = REmpty then None
      else
        let h = mk r' in
        (* the instance of f at a known state that closes s *)
        let close (s : Seq.t) =
          List.find_map
            (fun y ->
              match
                match f with
                | Lab (_, Box (_, p)) -> Some (K.lab y p)
                | Lab (t, AllB (_, z, p)) ->
                    Some (K.lab t (subst_form ~st:[ (z, y) ] p))
                | _ -> None
              with
              | Some i when FS.mem i s.succ -> (
                  match try_ (fun () -> K.witness_l s f y) with
                  | Some a ->
                      rule s a (fun _ p ->
                          step_by p (fun p -> Kernel.id p) (fun _ -> None))
                  | None -> None)
              | _ -> None)
            (known s)
        in
        (* the memberships of the new states taken apart, then [close] *)
        let rec apart vars (s : Seq.t) =
          let step =
            List.find_map
              (function
                | Mem (({ base = SV x; path = [] } as xs), t, r) as m
                  when List.mem x vars -> (
                    match r with
                    | _ when not (Seq.hasQ s xs) ->
                        Option.map
                          (fun a -> (a, vars, None))
                          (try_ (fun () -> K.q_var s x))
                    | RSeq _ ->
                        let y = fresh "y" in
                        Option.map
                          (fun a -> (a, y :: vars, None))
                          (try_ (fun () -> K.mem_l ~fresh:y s m))
                    | RLet _ | RAlt _ ->
                        Option.map
                          (fun a -> (a, vars, None))
                          (try_ (fun () -> K.mem_l s m))
                    | REps when xs <> t ->
                        (* x is replaced by t; the atom says nothing more *)
                        Option.map
                          (fun a -> (a, List.filter (( <> ) x) vars, Some m))
                          (try_ (fun () -> K.rep s m))
                    | REmpty ->
                        Option.map
                          (fun a -> (a, vars, None))
                          (try_ (fun () -> Kernel.mem_empty_l s))
                    | _ -> None)
                | _ -> None)
              (Seq.ante s)
          in
          match step with
          | Some (a, vars, replaced) ->
              rule s a (fun _ p ->
                  match replaced with
                  | Some m -> weaken p (Seq.rem_ante m p) (apart vars)
                  | None -> apart vars p)
          | None -> close s
        in
        let first (s1 : Seq.t) =
          if
            FS.mem h s1.succ
            && not
                 (match h with Lab (_, (Box _ | AllB _)) -> true | _ -> false)
          then close s1
          else
            let z = fresh "z" in
            match try_ (fun () -> K.binder_r ~fresh:z s1 h) with
            | Some a -> rule s1 a (fun _ p -> apart [ z ] p)
            | None -> None
        in
        Some (h, first))

(** The parents t of u, with the step e from t to u: u = t.l (e = l), or u in
    t.e as an atom (e a letter, any or inner). *)
let parents (s : Seq.t) (u : st) =
  (match K.split_last u with Some (t, l) -> [ (t, RLet l) ] | None -> [])
  @ List.filter_map
      (fun (x, t, r) -> if x = u && K.is_letter r then Some (t, r) else None)
      (positions s)

let instance_of m = function
  | Lab (_, Box (_, p)) -> Some (K.lab m p)
  | Lab (t, AllB (_, z, p)) -> Some (K.lab t (subst_form ~st:[ (z, m) ] p))
  | _ -> None

(** The boxes of s whose instance at a known state below m is there: used there.
*)
let used_at m (s : Seq.t) =
  List.concat_map
    (fun x ->
      List.filter_map
        (fun f ->
          match instance_of x f with
          | Some i when FS.mem i s.ante -> Some (f, x)
          | _ -> None)
        (Seq.ante s))
    (known s)

(** [r]p, forall[r] z on the left, wherever it is said, at a known state x in
    t.r (from the atoms): at or below m, or elsewhere if the instance is rigid
    (a formula about another state waits for it, and the tableau does not come
    back there); [last] if r is not a word. Not if only the program says that x
    fits (a program rule), nor if the instance is there. *)
let use_rule ~last m used (s : Seq.t) =
  let xs = known s in
  List.find_map
    (function
      | Lab (_, g) as f
        when last
             = match g with AllB (r, _, _) -> K.word_of r = None | _ -> false ->
          List.find_map
            (fun x ->
              if List.mem (f, x) used then None
              else
                match instance_of x f with
                | Some i
                  when (not (FS.mem i s.ante)) && (under s m x || is_rigid_sf i)
                  -> (
                    match try_ (fun () -> K.witness_l s f x) with
                    | Some a when a.kind <> Kernel.Program -> Some (a, (f, x))
                    | _ -> None)
                | _ -> None)
            xs
      | _ -> None)
    (Seq.ante s)

(** 3. The node s at m. *)
let rec node ?(smaller = []) ?(used = []) ?(seen = []) stack m (s : Seq.t) :
    D.t option =
  tr "node %d at %s: %s" (List.length stack) (string_of_st m) (Seq.to_string s);
  (* the positions from m on: those of the states above stay on the branch,
     but they are no thread here *)
  let here = waiting s m in
  let above = match stack with [] -> [] | n :: _ -> waiting n.seq n.m in
  (* the link to n: its state moved to m, then the substitution e *)
  let link_to (n, (e, abs)) =
    let img (t : st) =
      match shift n.m m t with
      | { base = SV v; path = [] } as t ->
          Option.value ~default:t (List.assoc_opt v e)
      | t -> t
    in
    let threads =
      List.filter_map
        (fun x ->
          match img (sv x) with
          | { base = SV y; path = [] } when List.mem y here && List.mem y above
            ->
              Some (y, x, true)
          | _ -> None)
        (waiting n.seq n.m)
    in
    let target t =
      match
        norm_sf
          (subst_sf ~st:e
             (map_st_sf (shift n.m m)
                (List.hd
                   (Seq.ante
                      (abstract abs (Seq.mk [ Lab (eps, le (Num 0) t) ] []))))))
      with
      | Lab (_, Cmp (Le, Num 0, t')) -> t'
      | _ -> t
    in
    let of_values =
      List.concat_map
        (fun v ->
          List.filter_map
            (fun (t, t', strict) ->
              if target v = t' then Some (t, string_of_term v, strict) else None)
            smaller)
        (values n.seq)
    in
    {
      above = stack;
      target = n;
      threads = List.sort_uniq compare (threads @ of_values);
    }
  in
  let repeated ns =
    Lazy_list.concat_map
      (fun n -> Lazy_list.map (fun e -> (n, e)) (repeats s m n))
      (List.to_seq ns)
  in
  let allowed (n, e) =
    complete n || (stack <> [] && progress (link_to (n, e) :: !links))
  in
  (* a substitution instance to a node on the branch (or a complete one): the
     state of n is a variable, all of n is in s;
     the older states of [repeats] stand for themselves, so that its threads
     are those of the link *)
  let direct (n, ((e, abs) as ea)) =
    match n.m.base with
    | SV v
      when (complete n || List.memq n stack)
           && is_var n.m
           && List.for_all
                (fun (t, y) ->
                  match List.assoc_opt y e with
                  | None -> true
                  | Some t' -> t' = t)
                abs ->
        let e =
          List.filter
            (fun (y, _) -> not (List.exists (fun (_, z) -> z = y) abs))
            e
        in
        let e' = if n.m = m then e else (v, m) :: e in
        if allowed (n, ea) && follows s (Seq.subst ~st:e' ~lv:[] n.seq) then
          Some (n, ea, e')
        else None
    | _ -> None
  in
  (* a node above on the branch, generalized *)
  let general_link (n, ((_, abs) as ea)) =
    if complete n || not (allowed (n, ea)) then None
    else
      let g, x = general s m n ea in
      let st =
        (x, n.m) :: List.map (fun (t, y) -> (y, t)) (moved (fst ea) abs)
      in
      let inst = Seq.subst ~st ~lv:[] g in
      if List.exists (Seq.equal inst) n.tried then None else Some (n, g, x, st)
  in
  match Lazy_list.find_map direct (repeated !nodes) with
  | Some (n, ea, e') ->
      if not (complete n) then links := link_to (n, ea) :: !links;
      link s (n, e')
  | None -> (
      match Lazy_list.find_map general_link (repeated stack) with
      | Some (n, g, x, st) ->
          tr "  generalize %s at %s" n.name x;
          raise (Generalize { target = n.name; g; st })
      | None ->
          (* a node above on the branch whose active part is repeated, as the
             active part here: the branch repeats without a link *)
          let act = active_seq s m in
          let again (n, (e, abs)) =
            let moved =
              Seq.subst ~st:e ~lv:[]
                (shift_seq n.m m (abstract abs (active_seq n.seq n.m)))
            in
            FS.equal moved.ante act.ante && FS.equal moved.succ act.succ
          in
          if Lazy_list.exists again (repeated stack) then (
            tr "  no progress";
            None)
          else
            let into =
              List.filter_map
                (fun x -> if List.mem x above then Some (x, x, true) else None)
                here
              @ List.map
                  (fun (t, t', strict) -> (t, string_of_term t', strict))
                  smaller
            in
            let n =
              { name = fresh "node."; seq = s; m; into; smaller; tried = [] }
            in
            let nodes_before = !nodes and links_before = !links in
            let stack' = n :: stack in
            let prove u smaller s =
              attempt (fun () -> enter ~smaller ~seen stack' u s)
            in
            let rec go () =
              nodes := n :: nodes_before;
              links := links_before;
              try
                Option.bind
                  (add
                     (Node (m, prove))
                     s
                     (state stack' m (used @ used_at m s) seen))
                  (finished n)
              with Generalize gz when gz.target = n.name -> (
                nodes := nodes_before;
                links := links_before;
                n.tried <- Seq.subst ~st:gz.st ~lv:[] gz.g :: n.tried;
                let x = fst (List.hd gz.st) in
                (* the values that get smaller on the way here, renamed as n
                   is: the generalized node takes the place of n *)
                let renamed (t : st) =
                  match
                    List.find_map
                      (fun (v, u) ->
                        if v = x then
                          Option.map (st_append (sv x)) (st_suffix ~prefix:u t)
                        else if u = t then Some (sv v)
                        else None)
                      gz.st
                  with
                  | Some t' -> t'
                  | None -> t
                in
                let smaller =
                  List.map
                    (fun (t, t', strict) -> (t, map_st_term renamed t', strict))
                    smaller
                in
                match
                  from_general n gz.g gz.st (node ~smaller stack (sv x))
                with
                | Some d -> Some d
                | None -> go ())
            in
            go ())

(** The rule for a formula, which is replaced by its parts. *)
and apply { f; app; parts } (s : Seq.t) k =
  rule s app (fun i p ->
      let fs = List.nth parts i in
      let p' =
        if List.mem f fs then p
        else if fst f = L then Seq.rem_ante (snd f) p
        else Seq.rem_succ (snd f) p
      in
      weaken p p' k)

(** 1. The formulas at m; [used] are those used at a state, [seen] those
    decomposed on the branch: one that comes again is not decomposed again. *)
and state stack m used seen (s : Seq.t) : D.t option =
  Smt.step ();
  by_axiom s |? fun () ->
  (* no goal about iterations is left: no star goal, and no position with a
     star from m or below *)
  let waits =
    List.exists (fun (_, t, r) -> under s m t && iterates ~owns r) (positions s)
  in
  if !theory.modal && (not waits) && not (goal_left ~owns s) then
    weaken s (local s m) !theory.prove
  else
    let one sp = List.length sp.parts <= 1 in
    let propositional sp =
      match snd sp.f with
      | Lab (_, (And _ | Or _ | Imp _ | Iff _ | Not _)) -> true
      | _ -> false
    in
    (* an assumption that the theory owns is not split into cases *)
    let owned (side, f) =
      side = L && match f with Lab (_, g) -> owns g | Mem _ -> false
    in
    let splits =
      List.filter_map
        (fun (side, f) ->
          let now =
            about s m f || is_rigid_sf f
            || (names_state (side, f) && under s m (label f))
          in
          if
            unknown_state s (side, f) <> None
            || (not now)
            || List.mem (side, f) seen
          then None
          else
            match Option.join (try_ (fun () -> split s (side, f))) with
            | Some sp when one sp || (about s m f && not (owned (side, f))) ->
                Some sp
            | _ -> None)
        (formulas s)
    in
    let go sp = apply sp s (state stack m used (sp.f :: seen)) in
    let go_position ?(branch = false) (a, e) =
      let replaced = List.map (fun (z, t) -> Mem (sv z, t, REps)) e in
      (* after a split that branches (in-*-L, the source of descent, or in-u-L),
         each case is a node: it may link to a node above, also to this one *)
      let go =
        if branch then node ~used ~seen stack m else state stack m used seen
      in
      rule s a (fun _ p ->
          weaken p (List.fold_right Seq.rem_ante replaced p) go)
    in
    let use ~last () = use_rule ~last m used s in
    let go_use (a, u) = rule s a (fun _ -> state stack m (u :: used) seen) in
    (* exists<w> e on the right: is there a state m.w? *)
    let state_asked () =
      List.find_opt
        (fun q -> not (List.mem (q, m) used))
        (List.filter_map (unknown_state s) (formulas s))
    in
    (* the theory is asked once at m for facts about the frame m *)
    let asked_frame () =
      let f = (Lab (m, Tru), m) in
      if List.mem f used then None else Some f
    in
    let first rules = List.find_map (fun r -> r ()) rules in
    let ( => ) find go () = Option.map (fun x () -> go x) (find ()) in
    match
      first
        [
          (fun () ->
            List.find_opt (fun sp -> one sp && propositional sp) splits)
          => go;
          (fun () -> List.find_opt one splits) => go;
          (fun () -> position ~branch:false m s) => go_position;
          use ~last:false => go_use;
          ( state_asked => fun f ->
            add (Exists f) s (fun s -> state stack m ((f, m) :: used) seen s) );
          (fun () -> position ~branch:true m s) => go_position ~branch:true;
          (fun () -> List.nth_opt splits 0) => go;
          use ~last:true => go_use;
          ( asked_frame => fun f ->
            add (Frame m) s (fun s' ->
                if Seq.equal s' s then step stack m seen s'
                else state stack m (f :: used) seen s') );
        ]
    with
    | Some continue -> continue ()
    | None -> step stack m seen s

(** 2. The step to a state next to m. *)
and step stack m seen (s : Seq.t) =
  let next (t : st) =
    (match st_suffix ~prefix:m t with Some [ _ ] -> true | _ -> false)
    || List.exists
         (fun (x, y, r) -> x = t && y = m && K.is_letter r)
         (positions s)
  in
  let nexts = List.filter next (known s) in
  let waiting =
    List.find_map
      (function
        | _, Lab (t, _) ->
            if List.exists (fun u -> under s u t) nexts then Some t else None
        | _ -> None)
      (List.filter
         (function R, Lab (_, g) -> has_goal ~owns R g | _ -> false)
         (formulas s))
  in
  let first, others =
    List.partition
      (fun u -> match waiting with Some t -> under s u t | None -> false)
      nexts
  in
  add (Leave m) s @@ fun s ->
  List.find_map
    (fun u ->
      attempt (fun () -> add (Enter (m, u)) s (fun s -> enter ~seen stack u s)))
    (first @ others)
  |? fun () ->
  if !theory.modal then None else weaken s (local s m) !theory.prove

(** The node of the state u. *)
and enter ?smaller ?(seen = []) stack u (s : Seq.t) =
  (* the values that get smaller: those the theory names, or else those
     compared in the sequent of the node (with the instances at u) *)
  let smaller s =
    List.map
      (fun (t, t', strict) -> (string_of_term t, t', strict))
      (match smaller with Some l -> l | None -> compared s)
  in
  (* what is said of all states is used at u first, as far as it goes: it
     belongs to the node. [r]p at a parent t of u gives [r']p at u, then the
     instances at u *)
  let ts = parents s u in
  let carried failed (s : Seq.t) =
    List.find_map
      (function
        | Lab (t, (Box _ | AllB _)) as f -> (
            match List.assoc_opt t ts with
            | Some e -> (
                match box_step s f u e with
                | Some (h, first)
                  when not
                         (Seq.equal (Seq.add_ante [ h ] s) s
                         || List.mem h failed) ->
                    Some (h, first)
                | _ -> None)
            | None -> None)
        | _ -> None)
      (Seq.ante s)
  in
  let rec at_u ?(failed = []) used s =
    match carried failed s with
    | Some (h, first) -> (
        let a = K.cut s h in
        match a.prems with
        | [ (p1, _, _); (p2, _, _) ] -> (
            match first p1 with
            | Some d1 ->
                Option.map
                  (fun d2 -> D.rule s a [ d1; d2 ])
                  (at_u ~failed used p2)
            (* what cannot be carried stays at the parent *)
            | None -> at_u ~failed:(h :: failed) used s)
        | _ -> None)
    | None -> (
        match use_rule ~last:false u used s with
        | Some (a, x) -> rule s a (fun _ -> at_u (x :: used))
        | None -> node ~smaller:(smaller s) ~used ~seen stack u s)
  in
  at_u [] s

let prover th =
  let kept = ref [] in
  fun w s ->
    let saved = !theory in
    nodes := !kept;
    links := [];
    theory := th;
    Fun.protect ~finally:(fun () -> theory := saved) @@ fun () ->
    let d = enter [] w s in
    kept := List.filter complete !nodes;
    d
