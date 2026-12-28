(* The cyclic tableau for the modal part of QDA, the modalities over paths and
   named states: the modalities are unfolded letter by letter, from state to
   state, until a node is reached again. All cycles of every proof are made
   here, also for the provers built on it (see modal_prover.mli). Nothing is
   known here about programs: this is left to a theory (5.).

   A node has a current state m, a variable. It contains
   - formulas about m;
   - other states below m: m.a, or a variable z with its position z in m.r;
   - formulas about these, which wait until the state is reached (but without
     modalities, they are split now, if this does not branch: a
     contradiction is seen at once);
   - of states that are not below m, only values (@z x).

   1. Split. A formula about m is split by its first letter ([a*]p is p and
      [a][a*]p, [Derived.by_letter]). What says that there is a state (<a>p,
      exists<r> z on the left, [a]p, forall[r] z on the right) gives a state
      below m: m.a, or a new z in m.r. A position z in m.r is split by the
      first letter, too. What is said of all states ([a]p, forall[r] z on
      the left; <a>p, exists<r> z on the right are [a]!p, forall[r] z. !p on
      the left) is used at every state known.
      The order: first what does not branch, then what does; and first /\, \/,
      ->, before the modalities in them are opened. If A or B is known, A -> B
      and A \/ B do not branch ([Derived.known]): what says nothing here costs
      no case distinction. Last comes
      forall[r] z on the left, if r is not a word: what it says of one state
      can give new states, for which it is used again, without end.
      Nothing is lost by this: the premises hold if the conclusion does, but
      for forall[r] z on the left, used only at the states known.
   2. Follow. One state z is followed until it is reached or left. The next
      one is a z with a star in its position that is there already (named by
      exists<r>, forall[r]), or else the oldest star goal [r]p is opened: p
      waits at a new z in m.r. Again, nothing is lost.
   3. Step to a state next to m, first to the one on the way to the z that is
      followed, or else to where the oldest star goal waits. What is not about
      this state or below it is forgotten. This is the only choice: after 1,
      the formulas about different next states have nothing to do with each
      other.
   4. Link to a node that is contained in this one, if it is completely
      proved, or if every endless path, with this link, still gets closer to
      some state again and again ([progress]): a z with a position at both
      ends of a link is closer, as there was a step. So is a value t', if the
      antecedent at the step has t' < t for a value t (t' <= t: not farther),
      both not negative: the thread pairs of the kernel ([compared]).
      Different paths may get closer to different states. A link that is not
      allowed now is not allowed later either, as further links only add
      paths. (The kernel checks the condition again, for the whole proof.) No
      node is proved twice.

   5. The theory. What is not modal logic is left to a theory ([theory]), as
      in an SMT solver. It owns formulas, which are not split into cases here;
      it adds facts at some moments, also about the next states; and it proves
      what is left when there is no goal about iterations any more, or, if it
      opens no modalities itself, where no step proves the sequent. At a new
      node, it can have facts about states below proved by the tableau, at
      new nodes or by links, and say which values get smaller on the way
      ([Node]). A path with a value that gets smaller again and again is
      allowed, too. Once no rule applies at m, it can add facts about m, now
      that the procedure of m may be known ([Frame]); then m is looked at
      again. Without a theory, nothing is known about the values in the next
      states. The theory of a program is in [Iteration_prover] and
      [Contract_prover]; without a program, the proof by logic
      ([Assertion_prover]) adds the assertions proved or assumed before.

   Without names of states, the formulas of a node are parts of those of the
   first one, of which there are finitely many. So this ends: a node that is
   reached again and may not be linked fails. As the goals are followed in
   turn (their order is part of the node), each goal that can be reached is
   followed until then. *)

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

let is_goal = function side, Lab (_, g) -> star_goal ~owns side g | _ -> false

(** The star goals of s, those of [old] first. *)
let star_goals old (s : Seq.t) =
  let all = List.filter is_goal (formulas s) in
  let old =
    List.fold_left
      (fun l g -> if List.mem g l || not (List.mem g all) then l else l @ [ g ])
      [] old
  in
  old @ List.filter (fun g -> not (List.mem g old)) all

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
          | (Dia (a, _) | Box (a, _)), _
            when iterates ~owns a
                 || (not (owns (Box (a, Tru))))
                    && exists_state side g = None
                    && not (K.is_letter a) ->
              let app, parts = K.by_letter s f in
              mk app (List.map (List.map (fun p -> (side, p))) parts)
          | (Dia _ | Box _), _ -> Option.map fst (open_state s (side, f))
          | ExB _, L | AllB _, R -> mk (new_ "z") [ [] ]
          | (ExI _, L | AllI _, R) when not (is_rigid_sf f) ->
              mk (new_ "k") [ [] ]
          | _ -> None))
  | Mem _ -> None

(** A position z in m.r by the first letter of r. If z is m itself, it is
    replaced: with [z, m], and z in m.eps is to be forgotten. [branch]: also the
    rules that branch. *)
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
    match t.path with
    | l :: _ :: _ when t.base = m.base && not (Seq.hasQ s (m +/ l)) ->
        Some (K.prefix s t (m +/ l), [])
    | _ -> None
  in
  List.find_map (fun p -> Option.join (try_ (fun () -> one p))) (positions s)
  |? fun () ->
  List.find_map (fun t -> Option.join (try_ (fun () -> next t))) (known s)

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
  goals : (side * sf) list;
  into : threads;
}
(** [into]: the threads from the node above. *)

(** The nodes to link to: those of the derivation so far, and the complete ones.
    A node is complete if its proof has no link to a node outside; it is a lemma
    then. *)
let nodes : node list ref = ref []

let complete n = Kernel.find_lemma n.name <> None

type link = { above : node list; target : node; threads : threads }
(** A link to a node that is not complete: the nodes above it, the next one
    first, and the threads from that one to the target. *)

let links : link list ref = ref []

(** The values t with 0 <= t. *)
let values (s : Seq.t) =
  List.filter_map
    (function
      | Lab ({ base = Eps; path = [] }, Cmp (Le, Num 0, t)) when rt t -> Some t
      | _ -> None)
    (Seq.ante s)

(** The states with a position in s: on the way to a later node, they get
    closer, until they are reached or left. *)
let waiting s =
  List.filter_map
    (function { base = SV v; path = [] }, _, _ -> Some v | _ -> None)
    (positions s)
  |> List.sort_uniq compare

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

(** The substitutions under which the node n is contained in s: one variable
    after the other, as long as the formulas with these variables are in s. They
    are computed when they are needed: mostly the first is enough. *)
let instances (s : Seq.t) m n =
  let fs =
    List.map (fun (side, f) -> (side, f, fst (fv_sf f))) (formulas n.seq)
  in
  let holds e (side, f, vs) =
    List.exists (fun v -> not (List.mem_assoc v e)) vs
    || FS.mem (norm_sf (subst_sf ~st:e f)) (on side s)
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

let link (s : Seq.t) (n, e) =
  tr "  link to %s" n.name;
  if complete n then Some (D.lemma s n.name ~st:e ~lv:[])
  else
    weaken s (Seq.subst ~st:e n.seq) @@ fun s ->
    if e = [] then Some (D.bud s n.name)
    else
      rule s (K.subst s n.seq ~st:e ~lv:[]) (fun _ p -> Some (D.bud p n.name))

(* ------------------------------------------------------------------------- *)
(* 5. The theory                                                             *)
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
      Option.bind (K.word_of r) (fun w ->
          let u = st_append t w in
          if Seq.hasQ s u then None else Some (mkQ u))
  | _ -> None

(* ------------------------------------------------------------------------- *)
(* The search                                                                *)
(* ------------------------------------------------------------------------- *)

let general_sf general f = norm_sf (map_st_sf general f)

(** What is said of the state u and the states below, and the values of the
    other states named there, which become variables, as u. [k] gets the new
    names. *)
let leave (u : st) (s : Seq.t) k =
  let below = under s u in
  let states f = List.filter (( <> ) eps) (st_occ_sf f) in
  let here f =
    match f with
    | Mem (_, t, _) -> below t
    | Lab (t, _) when not (is_rigid_sf f) -> below t
    | Lab _ -> List.exists below (states f)
  in
  let names =
    List.concat_map (fun (_, f) -> if here f then states f else []) (formulas s)
    |> List.sort_uniq compare
    |> List.filter (fun t -> not (below t))
  in
  let named f =
    (isQ f || is_rigid_sf f)
    && List.for_all (fun t -> below t || List.mem t names) (states f)
  in
  let keep f = here f || match f with Mem _ -> false | _ -> named f in
  weaken s
    {
      Seq.ante = FS.filter keep s.ante;
      succ = FS.filter (function Mem _ -> false | f -> keep f) s.succ;
    }
  @@ fun s ->
  let vars =
    List.filter_map
      (fun (t : st) -> if t.path = [] then None else Some (t, fresh "m"))
      (u :: names)
  in
  let vars =
    List.sort
      (fun ((a : st), _) ((b : st), _) ->
        compare (List.length b.path) (List.length a.path))
      vars
  in
  let general (t : st) =
    match
      List.find_opt
        (fun ((c : st), _) -> c.base = t.base && is_prefix c.path t.path)
        vars
    with
    | Some (c, v) ->
        {
          base = SV v;
          path = List.filteri (fun i _ -> i >= List.length c.path) t.path;
        }
    | None -> t
  in
  let gen = general_sf general in
  let p = Seq.mk (List.map gen (Seq.ante s)) (List.map gen (Seq.succ s)) in
  if vars = [] then k general s
  else
    Option.bind
      (try_ (fun () ->
           K.subst s p ~st:(List.map (fun (c, v) -> (v, c)) vars) ~lv:[]))
      (fun a -> rule s a (fun _ -> k general))

(** The state followed: z, until it is reached or left, then another one with a
    star in its position. *)
let followed z (s : Seq.t) =
  if List.exists (fun (x, _, _) -> Some x = z) (positions s) then z
  else
    List.find_map
      (fun (x, _, r) -> if iterates ~owns r then Some x else None)
      (positions s)

(** 4. The node s at m; the state z is followed. *)
let rec node ?(smaller = []) stack m z goals (s : Seq.t) : D.t option =
  let goals = star_goals goals s in
  let z = followed z s in
  tr "node %d at %s: %s" (List.length stack) (string_of_st m) (Seq.to_string s);
  let contained ns =
    Lazy_list.concat_map
      (fun n -> Lazy_list.map (fun e -> (n, e)) (instances s m n))
      (List.to_seq ns)
  in
  let here = waiting s in
  let above = match stack with [] -> [] | n :: _ -> waiting n.seq in
  let link_to (n, e) =
    let threads =
      List.filter_map
        (fun x ->
          match Option.value ~default:(sv x) (List.assoc_opt x e) with
          | { base = SV y; path = [] } when List.mem y here && List.mem y above
            ->
              Some (y, x, true)
          | _ -> None)
        (waiting n.seq)
    in
    let target t =
      match norm_sf (subst_sf ~st:e (Lab (eps, le (Num 0) t))) with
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
  let allowed (n, e) =
    complete n || (stack <> [] && progress (link_to (n, e) :: !links))
  in
  match Lazy_list.find allowed (contained !nodes) with
  | Some (n, e) ->
      if not (complete n) then links := link_to (n, e) :: !links;
      link s (n, e)
  | None ->
      let again (n, e) =
        Seq.size n.seq = Seq.size s
        && List.map
             (fun (side, f) -> (side, norm_sf (subst_sf ~st:e f)))
             n.goals
           = goals
      in
      if Lazy_list.exists again (contained stack) then (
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
        let n = { name = fresh "node."; seq = s; m; goals; into } in
        nodes := n :: !nodes;
        let stack = n :: stack in
        let prove u smaller s =
          attempt (fun () -> enter ~smaller stack u None [] s)
        in
        Option.bind
          (add (Node (m, prove)) s (state stack m z [] goals))
          (finished n)

(** The rule for a formula, which is replaced by its parts, also in the goals.
*)
and apply { f; app; parts } goals (s : Seq.t) k =
  rule s app (fun i p ->
      let fs = List.nth parts i in
      let p' =
        if List.mem f fs then p
        else if fst f = L then Seq.rem_ante (snd f) p
        else Seq.rem_succ (snd f) p
      in
      weaken p p' (fun s ->
          k
            (star_goals
               (List.concat_map (fun g -> if g = f then fs else [ g ]) goals)
               s)
            s))

(** 1. The formulas at m; [used] are those used at a state. *)
and state stack m z used goals (s : Seq.t) : D.t option =
  Smt.step ();
  by_axiom s |? fun () ->
  let z = followed z s in
  (* 5. no goal about iterations is left *)
  if !theory.modal && z = None && not (goal_left ~owns s) then !theory.prove s
  else
    (* 2. the oldest star goal at m, opened with all its modalities; the last
     new state is followed (p may be at z.w for a word w) *)
    let goal () =
      if z <> None then None
      else List.find_opt (fun (_, f) -> about s m f) (star_goals goals s)
    in
    let rec follow z g goals s =
      match open_state s g with
      | Some (sp, u) ->
          apply sp goals s
            (follow (Some { u with path = [] }) (List.hd (List.hd sp.parts)))
      | None -> state stack m z used goals s
    in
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
            (about s m f && not (z = None && is_goal (side, f)))
            || is_rigid_sf f
            || (names_state (side, f) && under s m (label f))
          in
          if unknown_state s (side, f) <> None || not now then None
          else
            match Option.join (try_ (fun () -> split s (side, f))) with
            | Some sp when one sp || (about s m f && not (owned (side, f))) ->
                Some sp
            | _ -> None)
        (formulas s)
    in
    let go sp = apply sp goals s (state stack m z used) in
    let go_position (a, e) =
      let replaced = List.map (fun (z, t) -> Mem (sv z, t, REps)) e in
      let goals =
        List.map (fun (side, f) -> (side, norm_sf (subst_sf ~st:e f))) goals
      in
      rule s a (fun _ p ->
          weaken p
            (List.fold_right Seq.rem_ante replaced p)
            (state stack m z used goals))
    in
    (* [a]p, forall[r] z on the left, at a state known; [last] if r is not a word.
     Not if only the program says that the state fits (a program rule) *)
    let use ~last () =
      let at f t =
        if List.mem (f, t) used || not (under s m t) then None
        else
          match try_ (fun () -> K.witness_l s f t) with
          | Some a when a.kind <> Kernel.Program -> Some (a, (f, t))
          | _ -> None
      in
      List.find_map
        (function
          | Lab (_, g) as f
            when about s m f
                 && last
                    =
                    match g with
                    | AllB (r, _, _) -> K.word_of r = None
                    | _ -> false ->
              List.find_map (at f) (known s)
          | _ -> None)
        (Seq.ante s)
    in
    let go_use (a, u) = rule s a (fun _ -> state stack m z (u :: used) goals) in
    (* 5. exists<w> e on the right: is there a state m.w? *)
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
            add (Exists f) s (fun s -> state stack m z ((f, m) :: used) goals s)
          );
          (goal => fun g -> follow z g goals s);
          (fun () -> position ~branch:true m s) => go_position;
          (fun () -> List.nth_opt splits 0) => go;
          use ~last:true => go_use;
          ( asked_frame => fun f ->
            add (Frame m) s (fun s' ->
                if Seq.equal s' s then step stack m z goals s'
                else state stack m z (f :: used) goals s') );
        ]
    with
    | Some continue -> continue ()
    | None -> step stack m z goals s

(** The values compared in s: (t, t', strict) for t' < t (strict) or t' <= t in
    the antecedent, both values (0 <= t, 0 <= t'). On a path through the step
    from s, t' is smaller than t, or not larger, as in the thread pairs of the
    kernel ([Kernel.tp_rule], which checks them again). *)
and compared (s : Seq.t) : smaller =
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

(** 3. The step to a state next to m. *)
and step stack m z goals (s : Seq.t) =
  let next (t : st) =
    (t.base = m.base && List.length t.path = 1)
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
      (goals
      @ List.filter
          (function R, Lab (_, g) -> has_goal ~owns R g | _ -> false)
          (formulas s))
  in
  let first, others =
    List.partition
      (fun u ->
        match z |? fun () -> waiting with
        | Some t -> under s u t
        | None -> false)
      nexts
  in
  add (Leave m) s @@ fun s ->
  List.find_map
    (fun u ->
      attempt (fun () ->
          add
            (Enter (m, u))
            s
            (fun s -> enter ~smaller:(compared s) stack u z goals s)))
    (first @ others)
  |? fun () -> if !theory.modal then None else !theory.prove s

(** The node of the state u. *)
and enter ?(smaller = []) stack u z goals (s : Seq.t) =
  leave u s @@ fun general s ->
  let value t =
    match general_sf general (Lab (eps, le (Num 0) t)) with
    | Lab (_, Cmp (Le, Num 0, t)) -> t
    | _ -> t
  in
  let smaller =
    List.map
      (fun (t, t', strict) -> (string_of_term t, value t', strict))
      smaller
  in
  node ~smaller stack (general u) z
    (List.map (fun (side, f) -> (side, general_sf general f)) goals)
    s

let prover th =
  let kept = ref [] in
  fun w s ->
    let saved = !theory in
    nodes := !kept;
    links := [];
    theory := th;
    Fun.protect ~finally:(fun () -> theory := saved) @@ fun () ->
    let d = enter [] w None [] s in
    kept := List.filter complete !nodes;
    d
