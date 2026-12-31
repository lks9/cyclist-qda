(* The symbolic execution prover for basic dependent assertions.

   A basic dependent assertion is a sequent Gamma => Delta. It is proved by
   a derivation without back-links (a finite tree) from the logical and the
   program rules of [Kernel]: the program is executed forwards from the
   states in Gamma (one row of Table 1 of Graetz 2027 at a time), assumed
   states (from [w]R) are explained backwards by the predecessor rules, and
   hypotheses about callee frames in Gamma (contracts, loop contracts) are
   applied by ->L when their antecedent holds. A loop or recursion without
   such a hypothesis is unrolled; this succeeds only if the branches decide
   the number of iterations, and otherwise it does not end, unless --unroll
   limits it ([max_iterations]).

   References are those of doc/qda/README.md. *)

open Ast
open Program
module K = Derived
module D = Deriv
module FS = Seq.FS

(** The most frames of a procedure that symbolic execution enters again (next
    iterations and recursive calls, per procedure; [iterations]): cyclist qda
    prove --unroll, no limit by default. *)
let max_iterations = ref max_int

(** The number of frames of a procedure entered again at which a warning is
    printed (--unroll-warn; 0: none). It does not limit the search. *)
let warn_default = 10

let warn_iterations = ref warn_default

(* the search nodes of the basic dependent assertion, for --stats *)
let nodes = ref 0

(** Where the execution is, for the report of a run that is stopped: the
    assertion, the most frames entered again per procedure (with whether they
    are iterations of a loop), and the sequent being executed. *)
let assertion = ref ""

let entered : (int, int * bool) Hashtbl.t = Hashtbl.create 8
let current : Seq.t option ref = ref None
let trace = ref false

let tr fmt =
  Printf.ksprintf (fun s -> if !trace then prerr_endline ("[symex] " ^ s)) fmt

(* ------------------------------------------------------------------------- *)
(* Helpers                                                                   *)
(* ------------------------------------------------------------------------- *)

(** A fresh state variable ([Ast.fresh_state]). *)
let fresh (_ : Seq.t) role = fresh_state role

(** A logic variable not free in [s]: [base] with the smallest number that is
    not used. *)
let fresh_lv (s : Seq.t) base =
  let used = Seq.logic_vars s in
  let rec go i =
    let v = base ^ string_of_int i in
    if List.mem v used then go (i + 1) else v
  in
  go 1

(** Order of the trace (Def. 4.1 of Graetz 2027): letters 0 < 1 < ... < $ < #,
    prefixes first. States with different bases are ordered by the base. *)
let rank = function L i -> i | Dollar -> max_int - 1 | Hash -> max_int

let st_cmp (a : st) (b : st) =
  match compare a.base b.base with
  | 0 ->
      let rec go p q =
        match (p, q) with
        | [], [] -> 0
        | [], _ -> -1
        | _, [] -> 1
        | x :: p', y :: q' ->
            if x = y then go p' q' else compare (rank x) (rank y)
      in
      go a.path b.path
  | c -> c

let try_ f = try Some (f ()) with K.Inapplicable _ -> None

let qs (s : Seq.t) =
  FS.fold
    (fun f acc -> match destQ f with Some t -> t :: acc | None -> acc)
    s.ante []

(** [f] of the sequent of a node, computed once: the search asks the same about
    a node many times (the last sequent is kept, by identity). *)
let per_node f =
  let last = ref None in
  fun (s : Seq.t) ->
    match !last with
    | Some (s', v) when s' == s -> v
    | _ ->
        let v = f s in
        last := Some (s, v);
        v

(** The known states, in order. *)
let known_states = per_node (fun s -> List.sort st_cmp (qs s))

(** The frames with a known procedure: \@tau &tar == F in the antecedent (the
    first for tau, as [K.tar_of]). *)
let frame_procs =
  per_node (fun (s : Seq.t) ->
      FS.fold
        (fun f acc ->
          match f with
          | Lab
              ( { base = Eps; path = [] },
                (Cmp (Eq, Num n, LocTar x) | Cmp (Eq, LocTar x, Num n)) )
            when not (List.mem_assoc x acc) ->
              (x, n) :: acc
          | _ -> acc)
        s.ante [])

(** [K.tar_of] and [K.cur_proc], from [frame_procs]. *)
let tar_of s tau = List.assoc_opt tau (frame_procs s)

let cur_proc s tau =
  match tar_of s tau with
  | Some id when Program.declared !K.prog id ->
      Some (Program.find_proc !K.prog id)
  | _ -> None

(** The word w with tau.w the only state of tau.alpha, for a relation without
    choice and star. *)
let rec cword (s : Seq.t) (t : st) r =
  match r with
  | REps -> Some []
  | RLet a -> Some [ a ]
  | RSeq (a, b) -> (
      match cword s t a with
      | Some w1 -> Option.map (fun w2 -> w1 @ w2) (cword s (st_append t w1) b)
      | None -> None)
  | _ -> None

(** The procedures whose frames are not entered again inside a frame of theirs:
    in the base case of a contract (t < 0 at the entry, no hypothesis about the
    next iteration or recursive call) the group is not unrolled. An argument of
    [prove]. *)
let no_reentry : int list ref = ref []

(** The procedure of a frame t = y.c entered again: c is $, the repeat of the
    procedure F of y (the next iteration, of F), or a call of a procedure G that
    runs in y or in a frame around it (a recursive call, of G). *)
let reentry_of (s : Seq.t) (t : st) =
  match K.split_last t with
  | Some (y, Dollar) -> Option.map (fun (p : proc) -> p.id) (cur_proc s y)
  | Some (y, L c) -> (
      match cur_proc s y with
      | Some p -> (
          match stmt_at p c with
          | Some (Call (h, _)) ->
              let rec around (t : st) =
                (match cur_proc s t with Some q -> q.id = h | None -> false)
                ||
                match K.split_last t with
                | Some (t', _) -> around t'
                | None -> false
              in
              if around y then Some h else None
          | _ -> None)
      | None -> None)
  | _ -> None

let reentry (s : Seq.t) (t : st) = reentry_of s t <> None

(** The frames entered again in the sequent, with their procedure (once per
    sequent). *)
let reentries_memo : (Seq.t * (st * int) list) option ref = ref None

let reentries (s : Seq.t) =
  match !reentries_memo with
  | Some (s', r) when s' == s -> r
  | _ ->
      let r =
        List.filter_map
          (fun t ->
            if Seq.hasQ s (t +/ L 0) then
              Option.map (fun g -> (t, g)) (reentry_of s t)
            else None)
          (qs s)
      in
      reentries_memo := Some (s, r);
      r

(** The number of iterations of the procedure that x would enter again (a next
    iteration or a recursive call), x included: the frames of that procedure
    entered again in the sequent; 0 if x is no such frame. A loop or recursion
    without a hypothesis about its frame is unrolled, with --unroll up to
    [max_iterations] frames per procedure (for a loop, as many iterations; a
    recursion with several calls does not branch beyond it). *)
let iterations (s : Seq.t) (x : st) =
  match reentry_of s x with
  | None -> 0
  | Some g ->
      let r = reentries s in
      List.length (List.filter (fun (_, g') -> g' = g) r)
      + if List.mem_assoc x r then 0 else 1

(** Record that x enters a procedure again, the [it]-th frame of it, and print
    the warning once per assertion and procedure. *)
let note_entered (s : Seq.t) (x : st) it =
  match if it = 0 then None else reentry_of s x with
  | None -> ()
  | Some g ->
      let before =
        match Hashtbl.find_opt entered g with Some (n, _) -> n | None -> 0
      in
      if it > before then (
        let loop =
          match K.split_last x with
          | Some (y, Dollar) -> (
              match cur_proc s y with Some q -> q.id = g | None -> false)
          | _ -> false
        in
        Hashtbl.replace entered g (it, loop);
        if
          !warn_iterations > 0 && before < !warn_iterations
          && it >= !warn_iterations
        then
          Warn.report "%s: %s %s entered again %d times: is %s missing?"
            !assertion
            (if loop then "loop" else "recursion")
            (find_proc !K.prog g).name it
            (if loop then "an invariant" else "a contract"))

(** x is in a frame of a procedure of [no_reentry] entered again (a later
    iteration or a recursive call): it is not executed. *)
let reentered (s : Seq.t) (x : st) =
  !no_reentry <> []
  &&
  let rec go (t : st) path stack =
    match path with
    | [] -> false
    | a :: rest ->
        let p = cur_proc s t in
        let stack = match p with Some p -> p.id :: stack | None -> stack in
        let again =
          match (p, a) with
          | Some p, Dollar -> List.mem p.id !no_reentry
          | Some p, L c -> (
              match stmt_at p c with
              | Some (Call (h, _)) -> List.mem h stack && List.mem h !no_reentry
              | _ -> false)
          | _ -> false
        in
        again || go (t +/ a) rest stack
  in
  go { x with path = [] } x.path []

(** The target states of the succedent, where execution stops: the states
    reached by the words of <w> and exists<w>, and in a rigid formula the last
    state of each base (the earlier ones are values it refers to). *)
let goal_states =
  per_node @@ fun (s : Seq.t) ->
  let maxima sts =
    let bases =
      List.sort_uniq compare (List.map (fun (t : st) -> t.base) sts)
    in
    List.map
      (fun b ->
        List.fold_left
          (fun m (t : st) -> if t.base = b && st_cmp t m > 0 then t else m)
          (List.find (fun (t : st) -> t.base = b) sts)
          sts)
      bases
  in
  let rec of_sf f acc =
    match f with
    (* a conjunction: the targets of its conjuncts *)
    | Lab (tau, And (a, b)) when not (is_rigid_sf f) ->
        of_sf (Lab (tau, a)) (of_sf (Lab (tau, b)) acc)
    | Lab (tau, Dia (r, _)) -> (
        match cword s tau r with
        | Some w -> st_append tau w :: tau :: acc
        | None -> tau :: acc)
    | Lab (tau, ExB (r, _, _)) -> (
        match cword s tau r with
        | Some w -> st_append tau w :: tau :: acc
        | None -> tau :: acc)
    | Lab (_, _) when is_rigid_sf f -> maxima (st_occ_sf f) @ acc
    | Lab (tau, _) -> tau :: acc
    | Mem _ -> acc
  in
  FS.fold of_sf s.succ []

let is_prefix (p : st) (x : st) = st_suffix ~prefix:p x <> None

(** Frames with a hypothesis in the antecedent: an implication labeled with the
    frame. Their bodies are not executed while a hypothesis may apply. *)
let rec entry_antecedent = function
  | Dia (RLet (L 0), _) | ExB (RLet (L 0), _, _) -> true
  | Cmp (Eq, (Tar | LocTar _), Num _) | Cmp (Eq, Num _, (Tar | LocTar _)) ->
      true
  | And (a, b) -> entry_antecedent a || entry_antecedent b
  | _ -> false

(** A hypothesis summarizes its frame (its body is not executed) only if it says
    how the frame ends: its consequent has a diamond. A hypothesis with boxes
    only (such as a variant assertion about the frame being executed) just adds
    facts. *)
let rec into_call = function
  | RLet (L i) -> i > 0
  | RSeq (RStar _, b) -> into_call b
  | RSeq (a, _) -> into_call a
  | RAlt (a, b) -> into_call a && into_call b
  | _ -> false

let rec has_dia ?(ending = false) f =
  let has_dia = has_dia ~ending in
  match f with
  | Dia _ -> true
  (* [any*] summarizes all frames below (doc/qda/strategy.md, "Frames below a
     frame") where the sequent is about how the frame ends ([ending]: no
     goal state strictly inside it but its return), as a loop contract *)
  | (Box (RStar RAny, _) | AllB (RStar RAny, _, _)) when ending -> true
  (* below a path into a call: how the frames there end *)
  | (Box (r, _) | AllB (r, _, _)) when into_call r -> false
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> has_dia a || has_dia b
  | Not a | ExI (_, a) | AllI (_, a) | At (_, a) -> has_dia a
  | ExB (_, _, a) | AllB (_, _, a) | Box (_, a) -> has_dia a
  | _ -> false

let hyp_frames =
  per_node @@ fun (s : Seq.t) ->
  (* the procedure the antecedent fixes (&tar == G); a hypothesis about
     another procedure than the known one of its frame cannot apply there
     (an instance of [any*] at a frame of another procedure) *)
  let rec tar_in = function
    | Cmp (Eq, Tar, Num n) | Cmp (Eq, Num n, Tar) -> Some n
    | And (a, b) -> ( match tar_in a with Some n -> Some n | None -> tar_in b)
    | _ -> None
  in
  let other z a =
    match (tar_in a, tar_of s z) with Some n, Some m -> n <> m | _ -> false
  in
  (* the states the sequent is about, but for its hypotheses: those of its
     rigid formulas, and those the words of its modalities reach from
     their state, on both sides *)
  let about =
    let rec of_form (tau : st) acc = function
      | Dia (r, g) | Box (r, g) | ExB (r, _, g) | AllB (r, _, g) -> (
          match cword s tau r with
          | Some w ->
              let t = st_append tau w in
              of_form t (t :: acc) g
          | None -> acc)
      | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) ->
          of_form tau (of_form tau acc a) b
      | Not a | ExI (_, a) | AllI (_, a) -> of_form tau acc a
      | At (_, a) -> of_form tau acc a
      | _ -> acc
    in
    let hyp = function
      | Lab (_, Imp (a, _)) | Lab (_, Box (_, Imp (a, _))) -> entry_antecedent a
      | _ -> false
    in
    FS.fold
      (fun f acc ->
        if isQ f || hyp f then acc
        else
          match f with
          | Lab (tau, g) ->
              (if is_rigid_sf f then st_occ_sf f else []) @ of_form tau acc g
          | Mem _ -> acc)
      (FS.union s.ante s.succ) []
  in
  let ending z =
    not (List.exists (fun g -> is_prefix z g && g <> z && g <> z +/ Hash) about)
  in
  FS.fold
    (fun f acc ->
      match f with
      | Lab (z, Imp (a, c))
        when entry_antecedent a
             && has_dia ~ending:(ending z) c
             && not (other z a) ->
          z :: acc
      | _ -> acc)
    s.ante []

(* ------------------------------------------------------------------------- *)
(* Closing                                                                   *)
(* ------------------------------------------------------------------------- *)

let qf_formula f =
  let rec qf = function
    | Cmp _ | Tru | Fls | Pred _ -> true
    | Not a -> qf a
    | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> qf a && qf b
    | _ -> false
  in
  qf f

(** The rule [rule], which has no premises. *)
let axiom (s : Seq.t) rule = Option.map (D.axiom s) (try_ rule)

(** By an axiom of logic. *)
let by_axiom (s : Seq.t) =
  List.find_map (axiom s) [ (fun () -> K.id s); (fun () -> K.mem_ax s) ]

(** rho is a return state or a known line that is not a call. *)
let childless (s : Seq.t) (rho : st) =
  K.frame_of_return rho <> None
  || Seq.hasQ s rho
     &&
     match K.split_last rho with
     | Some (tau, L i) -> (
         match cur_proc s tau with
         | Some p -> K.callee_at p i = None
         | None -> false)
     | _ -> false

(** Q(rho.a) where rho is a return state or a line that is not a call: closed by
    no-child or no-call after a cut with rho.a in rho.any, which in-any-R,
    in-a-R and tau in tau derive. *)
let close_child (s : Seq.t) =
  let childless = childless s in
  FS.elements s.ante
  |> List.find_map (fun f ->
      match destQ f with
      | Some t' -> (
          match K.split_last t' with
          | Some (rho, a)
            when childless rho && not (FS.mem (Mem (t', rho, RAny)) s.ante) ->
              let m = Mem (t', rho, RAny) in
              try_ (fun () ->
                  let s2 = Seq.add_ante [ m ] s in
                  let close = D.axiom s2 (K.closing s2) in
                  let s1 = Seq.add_succ [ m ] s in
                  let d1 =
                    D.by1 s1 (K.mem_r ~letter:a s1 m) (fun p ->
                        D.by1 p
                          (K.mem_r p (Mem (t', rho, RLet a)))
                          (fun q -> D.axiom q (K.mem_r q (Mem (t', t', REps)))))
                  in
                  D.rule s (K.cut s m) [ d1; close ])
          | _ -> None)
      | None -> None)

(** \@rho &tar != n for a known state rho without a child that the sequent
    compares with a procedure n: with \@rho &tar == n, frame gives Q(rho.0),
    which [close_child] closes. The first such fact not yet known: the cut and
    the derivation of its first premise. *)
let not_frame (s : Seq.t) =
  let rec cmps g acc =
    match g with
    | Cmp (Eq, Num n, LocTar rho) | Cmp (Eq, LocTar rho, Num n) ->
        (rho, n) :: acc
    | Not a | ExI (_, a) | AllI (_, a) -> cmps a acc
    | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> cmps a (cmps b acc)
    | _ -> acc
  in
  let facts =
    FS.fold
      (fun f acc ->
        match f with Lab (_, g) when is_rigid_sf f -> cmps g acc | _ -> acc)
      (FS.union s.ante s.succ) []
  in
  List.sort_uniq compare facts
  |> List.find_map (fun (rho, n) ->
      let f = rigid (Not (eq (LocTar rho) (Num n))) in
      if FS.mem f s.ante || tar_of s rho <> None || not (childless s rho) then
        None
      else
        try_ (fun () ->
            let a = K.cut s f in
            match a.prems with
            | [ (p1, _, _); (p2, _, _) ] ->
                let d1 =
                  D.by1 p1 (K.prop_r p1 f) (fun q ->
                      D.by1 q (K.step_forward q rho) (fun r ->
                          match close_child r with
                          | Some d -> d
                          | None -> K.fail "not-frame"))
                in
                (a, d1, p2)
            | _ -> K.fail "cut"))

(** By an axiom of logic or the closing rules. *)
let close_trivial (s : Seq.t) =
  match by_axiom s with
  | Some d -> Some d
  | None -> (
      match axiom s (fun () -> K.closing s) with
      | Some d -> Some d
      | None -> close_child s)

(** What is known about the values at the states of s is enough: by an axiom, or
    one question to Z3 about the plain formulas (0 < \@w.# x), also whether they
    contradict each other. Nothing is opened and nothing is executed, so that a
    "no" is quick. *)
let at_known_states (s : Seq.t) =
  match by_axiom s with
  | Some d -> Some d
  | None -> axiom s (fun () -> K.arith s)

(** The antecedent is contradictory (quick check with the quantifier-free
    hypotheses, and those that are quantifier-free below leading existentials:
    in a hypothesis, Z3 only skolemizes them). *)
let contradictory ?(quick = true) (s : Seq.t) =
  let rec ex_qf = function ExI (_, a) -> ex_qf a | f -> qf_formula f in
  let hyps = List.filter ex_qf (Seq.rigid s.ante) in
  if hyps = [] then None
  else
    Option.map (D.axiom s)
      (try_ (fun () -> K.keep_arith ~hyps ~goals:[] ~quick s))

(** Prove the succedent without executing: decomposition of the goals and re*,
    arith. [tried]: the goals whose witnesses a sequent above already searched;
    in the premise of a witness only the goals of the instance are searched (a
    goal that closes the premise alone closes the sequent above as well). *)
let rec close_goals ?(tried = []) (s : Seq.t) : D.t option =
  match close_trivial s with
  | Some d -> Some d
  | None -> (
      let rigid_goals = Seq.rigid s.succ in
      let by_arith () =
        if rigid_goals = [] then None
        else Option.map (D.axiom s) (try_ (fun () -> K.keep_arith s))
      in
      (* each step decomposes a goal: it ends without a bound. These steps lose
         nothing, so that the first one is enough: no other order is tried *)
      let invertible () =
        FS.elements s.succ
        |> List.find_map (fun f ->
            match f with
            | Lab (_, (And _ | Or _ | Not _ | Iff _)) when K.nonrigid f ->
                try_ (fun () -> K.prop_r s f)
            | Lab (_, Imp _) when K.nonrigid f -> try_ (fun () -> K.imp_r s f)
            | Lab (tau, (Dia (r, _) | ExB (r, _, _))) when not (isQ f) ->
                Option.bind (cword s tau r) (fun w ->
                    try_ (fun () -> K.witness_r s f (st_append tau w)))
            | _ -> None)
      in
      (* one of these can fail where another one does not *)
      let others () =
        FS.elements s.succ
        |> List.find_map (fun f ->
            match f with
            | _ when List.mem f tried -> None
            | Lab (_, Box _) when K.nonrigid f ->
                inherit_box s f (close_goals ~tried)
            | Lab (tau, (Dia (r, _) | ExB (r, _, _)))
              when K.nonrigid f && not (isQ f) -> (
                match cword s tau r with
                | Some w when w = [ L 0 ] && not (Seq.hasQ s (st_append tau w))
                  -> (
                    (* the entry of a frame with a known procedure (also of
                          unknown code): frame *)
                    match try_ (fun () -> K.step_forward s tau) with
                    | Some a when tar_of s tau <> None ->
                        all_prems s a (close_goals ~tried)
                    | _ -> None)
                | Some _ -> None
                | None ->
                    (* a known state that matches *)
                    List.find_map
                      (fun t' ->
                        Option.bind
                          (try_ (fun () -> K.witness_r s f t'))
                          (fun a ->
                            all_prems s a
                              (close_goals ~tried:(FS.elements s.succ @ tried))))
                      (qs s))
            | _ -> None)
      in
      match by_arith () with
      | Some d -> Some d
      | None -> (
          match invertible () with
          | Some a -> all_prems s a (close_goals ~tried)
          | None -> others ()))

and all_prems (s : Seq.t) (a : K.app) (k : Seq.t -> D.t option) =
  let kids = List.map (fun (p, _, _) -> k p) a.prems in
  if List.for_all Option.is_some kids then
    Some (D.rule s a (List.map Option.get kids))
  else None

(* ------------------------------------------------------------------------- *)
(* Invertible steps                                                          *)
(* ------------------------------------------------------------------------- *)

(** Decompose the antecedent (/\L, exists-L, <w>L, !L, \/L) and the succedent
    (->R, [w]R, forall-R, \/R, !R): one application. *)

(** A box over the frames below y from the same box over the frames below a
    frame w above (a hypothesis about the frames below, as [$*.1] phi at a loop
    from [1.$*.1] phi at its caller): [alpha]R with a fresh r in y.beta and
    [alpha]L at r, where r in w.alpha is derivable by matching the member (y is
    a word below w). [k] closes the premise with \@r phi. *)
and inherit_box (s : Seq.t) f (k : Seq.t -> D.t option) =
  match f with
  | Lab (y, Box (_, phi)) -> (
      let around =
        FS.elements s.ante
        |> List.filter_map (function
          | Lab (w, Box (_, phi')) as h when phi' = phi && w <> y -> Some h
          | _ -> None)
      in
      if around = [] then None
      else
        match try_ (fun () -> K.binder_r ~fresh:(fresh s "r") s f) with
        | Some ({ prems = [ (p, _, _) ]; _ } as a) ->
            (* the fresh membership decomposed (in-.-L, in-a-L, in-eps-L),
               then [alpha]L at the state the goal is about *)
            let rec settle (p : Seq.t) =
              let step =
                FS.elements p.ante
                |> List.find_map (function
                  | Mem (({ base = SV _; path = [] } as x), _, (RSeq _ | RLet _))
                    as g
                    when Seq.hasQ p x && not (FS.mem g s.ante) ->
                      try_ (fun () -> K.mem_l ~fresh:(fresh p "m") p g)
                  | Mem ({ base = SV _; path = [] }, _, REps) as g
                    when not (FS.mem g s.ante) ->
                      try_ (fun () -> K.rep p g)
                  | _ -> None)
              in
              match step with
              | Some ({ prems = [ (p', _, _) ]; _ } as b) ->
                  Option.map (fun d -> D.rule p b [ d ]) (settle p')
              | _ ->
                  (* the states of the goals: their labels, and the
                     states of a rigid goal (as 11 != @r &tar) *)
                  let targets =
                    FS.fold
                      (fun g acc ->
                        match g with
                        | Lab (y, _) when Seq.hasQ p y -> y :: acc
                        | Lab _ when is_rigid_sf g ->
                            List.filter (Seq.hasQ p) (st_occ_sf g) @ acc
                        | _ -> acc)
                      p.succ []
                  in
                  List.find_map
                    (fun h ->
                      List.find_map
                        (fun y ->
                          match try_ (fun () -> K.witness_l p h y) with
                          | Some a2 -> all_prems p a2 k
                          | None -> None)
                        targets)
                    around
            in
            Option.map (fun d -> D.rule s a [ d ]) (settle p)
        | _ -> None)
  | _ -> None

let invertible (s : Seq.t) : K.app option =
  let ante =
    FS.elements s.ante
    |> List.find_map (fun f ->
        match f with
        | Lab (_, (And _ | Iff _)) -> try_ (fun () -> K.prop_l s f)
        | Lab (_, Not _) when K.nonrigid f -> try_ (fun () -> K.prop_l s f)
        | Lab (_, Nom _) -> try_ (fun () -> K.nom s f)
        | Lab (_, ExB (REps, _, Tru)) -> None
        | Lab (_, (ExB _ | Dia _)) ->
            try_ (fun () -> K.binder_l ~fresh:(fresh s "r") s f)
        | Lab (_, ExI _) when K.nonrigid f ->
            try_ (fun () -> K.binder_l ~fresh:(fresh_lv s "k") s f)
        (* a step x in t.any to a letter of the frame t (in-any-L), then
              x in t.a.eps (in-a-L), then x replaced by t.a (in-eps-L) *)
        | Mem (_, _, RAny) -> try_ (fun () -> K.mem_any_l s f)
        | Mem (_, _, RInner) -> try_ (fun () -> K.mem_inner_l s f)
        | Mem ({ base = SV _; path = [] }, _, RLet _) ->
            try_ (fun () -> K.mem_l s f)
        | Mem ({ base = SV _; path = [] }, _, RSeq _)
          when Seq.hasQ s (List.hd (st_occ_sf f)) ->
            try_ (fun () -> K.mem_l ~fresh:(fresh s "m") s f)
        | Mem ({ base = SV _; path = [] }, _, REps) ->
            try_ (fun () -> K.rep s f)
        | _ -> None)
  in
  match ante with
  | Some a -> Some a
  | None ->
      FS.elements s.succ
      |> List.find_map (fun f ->
          match f with
          | Lab (_, Imp _) when K.nonrigid f -> try_ (fun () -> K.imp_r s f)
          | Lab (_, (Or _ | Not _)) when K.nonrigid f ->
              try_ (fun () -> K.prop_r s f)
          (* a goal tar(x) != G: !R, so that the program rules can
                refute tar(x) = G (frame, then no-call at a line that is
                not a call) *)
          | Lab (_, Not (Cmp (Eq, (Num _ | LocTar _), (Num _ | LocTar _)))) ->
              try_ (fun () -> K.prop_r s f)
          | Lab (_, Nom _) -> try_ (fun () -> K.nom s f)
          | Lab (_, (Box _ | AllB _)) ->
              try_ (fun () -> K.binder_r ~fresh:(fresh s "r") s f)
          | Lab (_, AllI _) when K.nonrigid f ->
              try_ (fun () -> K.binder_r ~fresh:(fresh_lv s "k") s f)
          | Lab (tau, ExB (r, _, _)) when not (isQ f) -> (
              (* a word has one witness: exists-alpha-R is invertible then *)
              match cword s tau r with
              | Some w when Seq.hasQ s (st_append tau w) ->
                  try_ (fun () -> K.witness_r s f (st_append tau w))
              | _ -> None)
          | _ -> None)

(** The one-point rule as a reduction: forall k. (G -> P), where G allows one
    value t of k, is replaced by its instance, which is equivalent to it (the
    rule, then weakening): [(app, f)]. *)
let one_point (s : Seq.t) =
  FS.elements s.ante
  |> List.find_map (fun f ->
      match f with
      | Lab (_, AllI _) when K.nonrigid f ->
          Option.map (fun a -> (a, f)) (try_ (fun () -> K.one_point s f))
      | _ -> None)

(** Branching decompositions of the antecedent (\/L). *)
let branching_ante (s : Seq.t) =
  FS.elements s.ante
  |> List.find_map (fun f ->
      match f with
      | Lab (_, Or _) when K.nonrigid f -> try_ (fun () -> K.prop_l s f)
      | _ -> None)

(** The procedures an antecedent allows at its frame: &tar == F in a conjunct,
    or in every disjunct; None if it does not fix them. *)
let rec tars_of = function
  | Cmp (Eq, Tar, Num n) | Cmp (Eq, Num n, Tar) -> Some [ n ]
  | And (a, b) -> (
      match (tars_of a, tars_of b) with
      | Some x, Some y -> Some (List.filter (fun n -> List.mem n y) x)
      | Some x, None | None, Some x -> Some x
      | None, None -> None)
  | Or (a, b) -> (
      match (tars_of a, tars_of b) with
      | Some x, Some y -> Some (x @ y)
      | _ -> None)
  | _ -> None

(** The antecedent a of a hypothesis at z can be proved only if tar(z) is one of
    the procedures it allows: tar(z) is known (tar_of), or another formula is
    about a term at z (the solver can combine such facts; of tar it knows
    nothing else, so it is not asked otherwise). *)
let tar_possible (s : Seq.t) z a =
  match tars_of a with
  | None -> true
  | Some ns -> (
      match tar_of s z with
      | Some g -> List.mem g ns
      | None ->
          FS.exists
            (fun g ->
              is_rigid_sf g && (not (isQ g)) && List.mem z (st_occ_sf g))
            s.ante)

(** The goal states for hypotheses: those of [goal_states], also at a state
    named by a membership or in a next iteration; and among them the goals at
    such a state, where a contract about the entry of a frame whose entry is
    such a goal is not offered (it would need it). *)
let hyp_goals =
  per_node @@ fun (s : Seq.t) ->
  let goals = goal_states s in
  (* a goal state g below a state variable v with v in t.alpha (alpha not
       #): if alpha is a known word w, the state t.w with the path of g;
       otherwise it is somewhere inside the frame t, here t.0 *)
  let via_mem exact =
    List.concat_map
      (fun (g : st) ->
        FS.fold
          (fun f acc ->
            match f with
            | Mem ({ base; path = [] }, t, r)
              when base = g.base && r <> RLet Hash -> (
                match cword s t r with
                | Some w -> st_append (st_append t w) g.path :: acc
                | None -> if exact then acc else (t +/ L 0) :: acc)
            | _ -> acc)
          s.ante [])
      goals
  in
  (* a goal in a next iteration m.$ (the iteration of an invariant) *)
  let next_iter (g : st) = if List.mem Dollar g.path then Some g else None in
  (* the goals at a state named by a membership or in a next iteration: a
       contract at the frame whose entry is such a goal is not offered
       (below) *)
  let entry_goals = via_mem true @ List.filter_map next_iter goals in
  let goals = goals @ via_mem false @ List.filter_map next_iter goals in
  (entry_goals, goals)

(** The boxes used at a state on the current branch (a stack, as [applied]).
    Once is enough: what the instance says stays, even if it is opened, as <1>p
    of [0]<1>p. *)
let used : (sf * st) list ref = ref []

(** [w]L and forall-w-L for known states: adds the instance, with the box and
    the state. *)
let box_instances (s : Seq.t) =
  let rec star = function
    | RStar _ -> true
    | RSeq (a, b) | RAlt (a, b) -> star a || star b
    | _ -> false
  in
  let adds_nothing (p : Seq.t) =
    FS.subset p.ante s.ante && FS.subset p.succ s.succ
  in
  (* the instance is known: it would add nothing, so the membership need
     not be derived ([K.witness_l] adds only the instance) *)
  let known f y =
    match f with
    | Lab (_, Box (_, phi)) -> FS.mem (norm_sf (Lab (y, phi))) s.ante
    | Lab (tau, AllB (_, sg, phi)) ->
        FS.mem (norm_sf (Lab (tau, subst_form ~st:[ (sg, y) ] phi))) s.ante
    | _ -> false
  in
  let instance f y =
    if List.mem (f, y) !used || known f y then None
    else
      match try_ (fun () -> K.witness_l s f y) with
      | Some a when not (List.exists (fun (p, _, _) -> adds_nothing p) a.prems)
        ->
          Some (a, (f, y))
      | _ -> None
  in
  (* [alpha]L at a state y below tau after in-*-L (doc/qda/strategy.md,
     "Frames below a frame"): y in tau.(any* ) or below a state of such an
     atom, where y in tau.alpha is an atom or derivable from atoms *)
  let below =
    FS.fold
      (fun g acc ->
        match g with
        | Mem (({ base = SV _; path = [] } as y), _, RStar RAny)
          when Seq.hasQ s y && not (List.mem y acc) ->
            y :: acc
        | _ -> acc)
      s.ante []
    (* and the states the succedent is about, below a state variable of a
       membership with a star (a box over iterations, as [$*.1] phi) *)
    @ (FS.fold (fun g acc -> st_occ_sf g @ acc) s.succ []
      (* with their prefixes (x.1 of @x.1.0 n in a rigid goal) *)
      |> List.concat_map (fun (y : st) ->
          List.init (List.length y.path) (fun k ->
              { y with path = List.filteri (fun i _ -> i <= k) y.path }))
      |> List.sort_uniq compare
      |> List.filter (fun (y : st) ->
          match y.base with
          | SV b ->
              Seq.hasQ s y
              && FS.exists
                   (function
                     | Mem ({ base = SV b'; path = [] }, _, r) ->
                         b' = b && star r
                     | _ -> false)
                   s.ante
          | Eps -> false))
  in
  (* [alpha]L at a state y with the atom y in tau.alpha *)
  let exact =
    FS.elements s.ante
    |> List.find_map (fun f ->
        match f with
        | Lab (tau, (Box (r, _) | AllB (r, _, _))) ->
            FS.elements s.ante
            |> List.find_map (function
              | Mem (y, tau', r') when tau' = tau && r' = r && Seq.hasQ s y ->
                  instance f y
              | _ -> None)
        | _ -> None)
  in
  if exact <> None then exact
  else
    let at_atoms =
      if below = [] then None
      else
        FS.elements s.ante
        |> List.find_map (fun f ->
            match f with
            | Lab (tau, (Box (r, _) | AllB (r, _, _))) when star r ->
                List.find_map
                  (fun y -> if y = tau then None else instance f y)
                  below
            | _ -> None)
    in
    if at_atoms <> None then at_atoms
    else
      FS.elements s.ante
      |> List.find_map (fun f ->
          match f with
          | Lab (tau, (Box (r, _) | AllB (r, _, _))) -> (
              match cword s tau r with
              | Some w ->
                  let t' = st_append tau w in
                  if Seq.hasQ s t' then instance f t' else None
              | None when star r -> (
                  (* a relation with a star (as [any*] in the antecedent of a
                    specification of callbacks): the known frames below
                    tau with a known procedure, the first of their
                    procedure on the way from tau (the frames below them
                    are theirs: executing them would not end) *)
                  let tar_of = tar_of s in
                  let first (t' : st) =
                    let g = tar_of t' in
                    (* a frame of a procedure that does not reach itself is
                      the first of its procedure (Plan.recursive) *)
                    match g with
                    | Some g
                      when Program.declared !K.prog g
                           && not
                                (Plan.recursive !K.prog
                                   (Program.find_proc !K.prog g)) ->
                        true
                    | _ ->
                        let rec go (x : st) =
                          match K.split_last x with
                          | Some (y, _) when y <> tau -> tar_of y <> g && go y
                          | _ -> true
                        in
                        go t'
                  in
                  (* also at a state variable sigma of a membership atom
                    with a goal at sigma, where sigma in tau.r is derivable
                    (the rely hypotheses, which the frames inside inherit:
                    [any*] phi at tau gives it at sigma, as sigma.any* is
                    a subset of tau.(any* )) *)
                  let goal_vars =
                    FS.fold
                      (fun g acc ->
                        match g with
                        | Mem (({ base = SV _; path = [] } as t'), _, _)
                          when t' <> tau
                               && FS.exists
                                    (function
                                      | Lab (y, _) -> y = t' | _ -> false)
                                    s.succ
                               && not (List.mem t' acc) ->
                            t' :: acc
                        | _ -> acc)
                      s.ante []
                  in
                  (* only at the frames of a procedure the hypothesis allows
                    (its antecedent &tar == G), as tar_possible in apply_hyp *)
                  let ante =
                    match f with
                    | Lab (_, (Box (_, g) | AllB (_, _, g))) -> (
                        match g with
                        | At (_, Imp (a, _)) | Imp (a, _) -> Some a
                        | _ -> None)
                    | _ -> None
                  in
                  let allowed =
                    match ante with Some a -> tars_of a | None -> None
                  in
                  let allows t' =
                    match (allowed, tar_of t') with
                    | Some ns, Some g -> List.mem g ns
                    | _ -> true
                  in
                  (* not at a frame whose entry is a goal at a named state, if
                    the antecedent is about the entry (as for the
                    contracts at the frames it knows) *)
                  let rec about_entry = function
                    | Dia (RLet (L 0), b) | ExB (RLet (L 0), _, b) -> b <> Tru
                    | And (x, y) -> about_entry x || about_entry y
                    | _ -> false
                  in
                  let entry_ok =
                    match ante with
                    | Some a when about_entry a ->
                        (* also at a frame entered again (a next iteration) *)
                        let eg, goals = hyp_goals s in
                        fun t' ->
                          not
                            (List.mem (t' +/ L 0) eg
                            || (reentry s t' && List.mem (t' +/ L 0) goals))
                    | _ -> fun _ -> true
                  in
                  match
                    frame_procs s
                    |> List.find_map (fun (t', _) ->
                        if
                          t' <> tau && is_prefix tau t' && Seq.hasQ s t'
                          && first t' && allows t' && entry_ok t'
                        then instance f t'
                        else None)
                  with
                  | Some a -> Some a
                  | None -> List.find_map (instance f) goal_vars)
              | None ->
                  (* a relation without a star that is not a word (as
                    inner): the known states below tau it leads to, which
                    are finite *)
                  List.find_map
                    (fun t' ->
                      if t' <> tau && is_prefix tau t' then instance f t'
                      else None)
                    (known_states s))
          | _ -> None)

(* ------------------------------------------------------------------------- *)
(* Hypotheses                                                                *)
(* ------------------------------------------------------------------------- *)

(** The states the antecedent A of a hypothesis \@z (A -> B) refers to. *)
let rec hyp_states s z a =
  match a with
  | Dia (r, _) | ExB (r, _, _) -> (
      match cword s z r with Some w -> [ st_append z w ] | None -> [])
  | And (x, y) -> hyp_states s z x @ hyp_states s z y
  | _ -> []

(** The hypotheses applied on the current branch (a stack, as the search is
    depth first) and the failed attempts (per antecedent). *)
let applied : sf list ref = ref []

let failed : (sf * FS.t, unit) Hashtbl.t = Hashtbl.create 64

(** ->L on a hypothesis whose antecedent is proved now (without execution): the
    first premise closes by [close_goals], the second continues. *)
let apply_hyp (s : Seq.t) : (K.app * D.t * sf) option =
  FS.elements s.ante
  |> List.find_map (fun f ->
      match f with
      | Lab (z, Imp (a, _)) when K.nonrigid f -> (
          if List.mem f !applied || Hashtbl.mem failed (f, s.ante) then None
          else if
            not
              (List.for_all (fun t -> Seq.hasQ s t || t = z) (hyp_states s z a))
          then None
          else if not (tar_possible s z a) then None
          else
            match try_ (fun () -> K.imp_l s f) with
            | Some app -> (
                let p1, _, _ = List.hd app.prems in
                match close_goals p1 with
                | Some d1 ->
                    tr "hypothesis applied at %s" (string_of_st z);
                    Some (app, d1, f)
                | None ->
                    Hashtbl.replace failed (f, s.ante) ();
                    tr "hypothesis at %s: antecedent not proved"
                      (string_of_st z);
                    None)
            | None -> None)
      | _ -> None)

(** The hypotheses A_i -> B_i at one frame, none of which is proved to apply,
    but one of the A_i must hold: these A_i, as few as possible, with the proof
    that one of them holds. *)
let covering (s : Seq.t) : (sf list * D.t) option =
  let unknown =
    List.filter_map
      (function
        | Lab (z, Imp (a, _)) as f
          when K.nonrigid f
               && (not (List.mem f !applied))
               && tar_possible s z a
               && List.for_all
                    (fun t -> Seq.hasQ s t || t = z)
                    (hyp_states s z a) ->
            Some (z, K.lab z a)
        | _ -> None)
      (FS.elements s.ante)
  in
  let one_holds cases =
    close_goals { s with succ = List.fold_right FS.add cases s.succ }
  in
  let rec fewest kept = function
    | [] -> kept
    | a :: rest ->
        if one_holds (kept @ rest) <> None then fewest kept rest
        else fewest (kept @ [ a ]) rest
  in
  List.sort_uniq compare (List.map fst unknown)
  |> List.find_map (fun z ->
      let cases =
        List.sort_uniq compare
          (List.filter_map
             (fun (z', a) -> if z = z' then Some a else None)
             unknown)
      in
      if List.compare_length_with cases 2 < 0 || one_holds cases = None then
        None
      else
        let cases = fewest [] cases in
        Option.map
          (fun d ->
            tr "one of %d hypotheses applies at %s" (List.length cases)
              (string_of_st z);
            (cases, d))
          (one_holds cases))

(* ------------------------------------------------------------------------- *)
(* Execution                                                                 *)
(* ------------------------------------------------------------------------- *)

(** A frame z is summarized if a hypothesis about z is in the antecedent and has
    not failed; its body is not executed. *)
let summarized (s : Seq.t) (unroll : st list) (x : st) =
  (* a return state y.# is not: the return leads to the state after the
     call y, which is checked itself *)
  K.frame_of_return x = None
  && List.exists
       (fun z ->
         (not (List.mem z unroll)) && is_prefix z x && x <> z && x <> z +/ Hash)
       (hyp_frames s)

(** A goal state x = tau.i is still executed if the antecedent says something
    about the return state tau.# of its frame (as <#>chi in the antecedent): the
    way to it is needed. *)
let return_known (s : Seq.t) (x : st) =
  match K.split_last x with
  | Some (tau, L _) ->
      let ret = tau +/ Hash in
      FS.exists
        (fun f -> (not (isQ f)) && is_rigid_sf f && List.mem ret (st_occ_sf f))
        s.ante
  | _ -> false

(** A state x in t.(any* ) that the succedent is about (from [any*]R or
    forall-any*-R of a goal), to be split one level (doc/qda/strategy.md,
    "Frames below a frame"): x = t, or x in t.a.(any* ) for the letters a of the
    frame t (in-*-L, prefix, in-any-L, in-a-L, in-eps-L). Also where a
    hypothesis is a box over the frames below t ([any*] at t): [alpha]L gives
    its instance at x as well, and the split tells where x is. Not in a frame
    entered again in a base case, and not beyond [max_iterations]. *)
let unfold_target (s : Seq.t) =
  (* x matters: the succedent or a formula of the antecedent is about it *)
  let in_succ x =
    FS.exists (fun g -> List.mem x (st_occ_sf g)) s.succ
    || FS.exists
         (function
           | Lab _ as g -> (not (isQ g)) && List.mem x (st_occ_sf g)
           | Mem _ -> false)
         s.ante
  in
  let known_frame (t : st) =
    (* a line of a frame with a known procedure (its own frame, if a call),
       or a frame with a known procedure *)
    tar_of s t <> None
    ||
    match K.split_last t with
    | Some (tau, L i) -> (
        match cur_proc s tau with
        | Some p -> K.callee_at p i = None
        | None -> false)
    | Some (_, Hash) -> true
    | _ -> false
  in
  FS.elements s.ante
  |> List.find_opt (function
    | Mem (({ base = SV _; path = [] } as x), t, RStar RAny) ->
        Seq.hasQ s x && in_succ x && known_frame t
        && (not (reentered s t))
        && iterations s t <= !max_iterations
    | _ -> false)

(** The next non-branching program step: a forward step at the earliest state
    that has none yet (not beyond the goal states, not inside a summarized
    frame), or a predecessor step for an assumed state. *)
let next_step (s : Seq.t) (unroll : st list) : K.app option =
  (* tar-Q: a frame with a known procedure exists *)
  let tar_q =
    FS.elements s.ante
    |> List.find_map (function
      | Lab
          ( { base = Eps; path = [] },
            (Cmp (Eq, Num _, LocTar x) | Cmp (Eq, LocTar x, Num _)) )
        when not (Seq.hasQ s x) ->
          try_ (fun () -> K.tar_q s x)
      | _ -> None)
  in
  match tar_q with
  | Some a -> Some a
  | None -> (
      let goals = goal_states s in
      let states = known_states s in
      let forward =
        List.find_map
          (fun x ->
            (* at a goal state, only the rules about x itself: frame (for a
           frame x that is not a call line, whose states are after x) and
           tar *)
            let at_goal = List.mem x goals && not (return_known s x) in
            let entered_frame =
              match K.split_last x with Some (_, L _) -> false | _ -> true
            in
            let it = iterations s x in
            Smt.note_max "unrolled iterations" it;
            if summarized s unroll x || reentered s x then None
            else (
              note_entered s x it;
              if it > !max_iterations then (
                Smt.hit "--unroll";
                None)
              else
                (* a return state tau.i.#: return to tau.(i+1) *)
                let ret = try_ (fun () -> K.return_ s x) in
                match ret with
                | Some a -> Some a
                | None -> (
                    match try_ (fun () -> K.step_forward s x) with
                    | Some a when a.name = "tar" || a.name = "tar-rep" -> Some a
                    | Some a
                      when (not at_goal) || (a.name = "frame" && entered_frame)
                      ->
                        Some a
                    | _ -> None)))
          states
      in
      match forward with
      | Some a -> Some a
      | None ->
          let pred x =
            match try_ (fun () -> K.pred_line s x) with
            | Some a -> Some a
            | None -> (
                (* pred-call for x = tau.b+ after a call or repeat in tau.b *)
                match K.split_last x with
                | Some (tau, a) -> (
                    match cur_proc s tau with
                    | Some p -> (
                        let b =
                          match a with
                          | Hash -> Dollar
                          | Dollar -> L (n_of p - 2)
                          | L i1 -> L (i1 - 1)
                        in
                        match b with
                        | L i when i < 0 -> None
                        | _ -> try_ (fun () -> K.pred_call s tau b))
                    | None -> None)
                | None -> None)
          in
          (* pred-return with one premise: the frame tau returned and line i
         of tau.i is a call (neither an if nor the end), so line i+1 is
         reached; only for a call whose return is not known (a frame
         summarized by a hypothesis about its return) *)
          let pred_ret (x : st) =
            match K.split_last x with
            | Some (tau, L i)
              when K.return_of s tau <> None
                   && (not (Seq.hasQ s (K.next_st s tau i)))
                   (* a call whose return is not known (a summarized frame) *)
                   && K.return_of s x = None
                   &&
                   match cur_proc s tau with
                   | Some p -> K.callee_at p i <> None
                   | None -> false -> (
                match try_ (fun () -> K.pred_return s tau i) with
                | Some a when List.length a.prems = 1 -> Some a
                | _ -> None)
            | _ -> None
          in
          List.find_map
            (fun x ->
              match pred x with
              | Some a -> Some a
              | None when pred_ret x <> None -> pred_ret x
              | None -> (
                  match K.split_last x with
                  | Some (t, _) when not (Seq.hasQ s t) ->
                      try_ (fun () -> K.prefix s x t)
                  | _ -> None))
            (List.rev states))

(** \@tau tar = n from a conjunct of a rigid fact, by a cut whose first premise
    closes by re*, arith. *)
let tar_candidates (s : Seq.t) =
  let unknown x = if tar_of s x = None then Some x else None in
  FS.fold
    (fun f acc ->
      List.fold_left
        (fun acc g ->
          match g with
          | Lab ({ base = Eps; path = [] }, Cmp (Eq, Num n, LocTar x))
          | Lab ({ base = Eps; path = [] }, Cmp (Eq, LocTar x, Num n)) -> (
              match unknown x with Some tau -> (tau, n) :: acc | None -> acc)
          | _ -> acc)
        acc
        (if is_rigid_sf f then split_conj f else []))
    s.ante []

(** The earliest unresolved if. *)
let next_if (s : Seq.t) (unroll : st list) =
  let goals = goal_states s in
  let return_known = return_known s in
  known_states s
  |> List.find_map (fun x ->
      if
        (List.mem x goals && not (return_known x))
        || summarized s unroll x || reentered s x
        || iterations s x > !max_iterations
        (* decided on this branch: it returned *)
        ||
        match K.split_last x with
        | Some (tau, L i) -> K.succQ s (tau +/ L (i + 1))
        | _ -> false
      then None
      else
        match try_ (fun () -> K.if_ s x) with
        | Some a
          when List.for_all (fun (p, _, _) -> not (Seq.equal p s)) a.prems ->
            Some a
        | _ -> None)

(* ------------------------------------------------------------------------- *)
(* The prover                                                                *)
(* ------------------------------------------------------------------------- *)

(** A diamond over the path r at tau with a known witness t': the membership t'
    in tau.r (if not known) by a cut, derived from the atoms of the antecedent
    ([mem_ax]); k continues without it. *)
let path_witness (s : Seq.t) f tau r t' (k : Seq.t -> D.t option) =
  let m = Mem (t', tau, r) in
  let witness (s : Seq.t) drop =
    Option.bind
      (try_ (fun () -> K.witness_r s f t'))
      (fun a ->
        all_prems s a (fun p ->
            if drop then
              Option.bind
                (try_ (fun () -> K.wk p (Seq.rem_ante m p)))
                (fun b -> all_prems p b k)
            else k p))
  in
  if FS.mem m s.ante then witness s false
  else
    match try_ (fun () -> K.cut s m) with
    | Some ({ prems = [ (p1, _, _); (p2, _, _) ]; _ } as a) -> (
        match try_ (fun () -> K.mem_ax p1) with
        | Some ax ->
            Option.map
              (fun d2 -> D.rule s a [ D.axiom p1 ax; d2 ])
              (witness p2 true)
        | None -> None)
    | _ -> None

(* Every step below except the closing ones and the last one only adds
   formulas (to the antecedent, or decomposes the succedent invertibly), so
   it is invertible: if its premises fail, no other step can succeed where
   the closing steps fail. The search therefore commits to the first
   applicable step; this keeps the failure of a false basic dependent
   assertion linear in the length of the execution instead of exponential.
   The last step chooses a witness among the known states. *)
let rec se (unroll : st list) (s : Seq.t) : D.t option =
  Smt.step ();
  let continue1 (a : K.app) = all_prems s a (se unroll) in
  let soft = function Some d -> Some (Some d) | None -> None in
  let closing () =
    match close_goals s with
    | Some d -> Some d
    | None -> contradictory ~quick:false s
  in
  let attempts =
    [
      (fun () -> soft (close_trivial s));
      (* a goal [beta] phi from the same box at a frame above (before
         [alpha]R decomposes it) *)
      (fun () ->
        soft
          (FS.elements s.succ
          |> List.find_map (function
            | Lab (_, Box _) as f -> inherit_box s f close_trivial
            | _ -> None)));
      (fun () -> Option.map continue1 (invertible s));
      (fun () ->
        Option.map
          (fun (a, f) ->
            all_prems s a (fun p ->
                let p' = Seq.rem_ante f p in
                all_prems p (K.wk p p') (se unroll)))
          (one_point s));
      (fun () ->
        (* quantifiers over values moved inward (Derived.inward): a cut, its
           first premise derived by Derived.inward_tac; the new form is
           equivalent, so it replaces the old one (weakening) *)
        let rec of_pf = function
          | K.PRule (a, ks) -> D.rule a.K.conc a (List.map of_pf ks)
          | _ -> raise (K.Inapplicable "inward: open leaf")
        in
        FS.elements s.ante
        |> List.find_map (fun f ->
            match K.inward s f with
            | Some g when not (FS.mem g s.ante) -> (
                match
                  try_ (fun () ->
                      let a = K.cut s g in
                      let p1, _, _ = List.hd a.prems in
                      (a, of_pf (K.inward_tac (ref 0) [] [] f g p1)))
                with
                | Some (a, d1) ->
                    let p2, _, _ = List.nth a.prems 1 in
                    let p2' = Seq.rem_ante f p2 in
                    Some
                      (Option.map
                         (fun d2 ->
                           D.rule s a [ d1; D.rule p2 (K.wk p2 p2') [ d2 ] ])
                         (se unroll p2'))
                | None -> None)
            | _ -> None));
      (fun () ->
        Option.map
          (fun (a, use) ->
            used := use :: !used;
            let r = continue1 a in
            used := List.tl !used;
            r)
          (box_instances s));
      (fun () ->
        match apply_hyp s with
        | Some (app, d1, f) ->
            let p2, _, _ = List.nth app.prems 1 in
            applied := f :: !applied;
            let r = se unroll p2 in
            applied := List.tl !applied;
            Some (Option.map (fun d2 -> D.rule s app [ d1; d2 ]) r)
        | None -> None);
      (fun () ->
        (* a summarized frame whose hypotheses do not apply is executed *)
        let stuck =
          List.filter
            (fun z ->
              Seq.hasQ s (z +/ L 0)
              && (not (List.mem z unroll))
              && K.return_of s z = None
              (* nor the state after the call z = tau.i in the caller *)
              && (match K.split_last z with
                | Some (tau, L i) -> not (Seq.hasQ s (K.next_st s tau i))
                | _ -> true)
              &&
              match cur_proc s z with
              | Some p -> not (Plan.loops p)
              | None -> false)
            (hyp_frames s)
        in
        match stuck with
        | z :: _ ->
            tr "no hypothesis applies at %s: executed" (string_of_st z);
            Some (se (z :: unroll) s)
        | [] -> None);
      (fun () ->
        match not_frame s with
        | Some (a, d1, p2) ->
            Some (Option.map (fun d2 -> D.rule s a [ d1; d2 ]) (se unroll p2))
        | None -> None);
      (fun () ->
        match tar_candidates s with
        | (tau, n) :: _ -> (
            let f = K.tar_eq tau n in
            let a = K.cut s f in
            match a.prems with
            | [ (p1, _, _); (p2, _, _) ] -> (
                match
                  try_ (fun () ->
                      K.keep_arith
                        ~goals:[ (match f with Lab (_, g) -> g | _ -> Tru) ]
                        p1)
                with
                | Some ax ->
                    Some
                      (Option.map
                         (fun d2 -> D.rule s a [ D.axiom p1 ax; d2 ])
                         (se unroll p2))
                | None -> None)
            | _ -> None)
        | [] -> None);
      (fun () -> Option.map continue1 (next_step s unroll));
      (fun () -> soft (close_goals s));
      (fun () -> Option.map (branch unroll s) (next_if s unroll));
      (fun () ->
        (* prefix for a step x in t.any or a state x in t.(any* ) below t:
           Q(t), which in-any-L needs *)
        FS.elements s.ante
        |> List.find_map (function
          | Mem (x, t, (RAny | RStar RAny))
            when Seq.hasQ s x && not (Seq.hasQ s t) ->
              Option.map continue1 (try_ (fun () -> K.prefix s x t))
          | _ -> None));
      (fun () ->
        match unfold_target s with
        | Some (Mem (x, _, _) as f) -> (
            match try_ (fun () -> K.star_l ~fresh:(fresh s "mu") s f) with
            | Some ({ prems = [ (p1, _, _); (p2, _, _) ]; eig = [ v ]; _ } as a)
              ->
                tr "frames below: %s" (string_of_sf f);
                let d2 =
                  match try_ (fun () -> K.prefix p2 x (sv v)) with
                  | Some b -> all_prems p2 b (se unroll)
                  | None -> se unroll p2
                in
                let d1 =
                  match d2 with Some _ -> se unroll p1 | None -> None
                in
                Some
                  (match (d1, d2) with
                  | Some d1, Some d2 -> Some (D.rule s a [ d1; d2 ])
                  | _ -> None)
            | _ -> None)
        | _ -> None);
      (fun () -> Option.map continue1 (branching_ante s));
      (* the cases A_1, ..., A_n, if one of them must hold: A_i is cut in, and
         [apply_hyp] applies A_i -> B_i *)
      (fun () ->
        Option.map
          (fun (cases, d) ->
            let rec go cases (s : Seq.t) =
              match cases with
              | [] -> Some d
              | a :: cases -> (
                  match K.cut s a with
                  | { prems = [ (p1, _, _); (p2, _, _) ]; _ } as app ->
                      Option.bind (se unroll p2) (fun d2 ->
                          Option.map
                            (fun d1 -> D.rule s app [ d1; d2 ])
                            (go cases p1))
                  | _ -> None)
            in
            go cases s)
          (covering s));
      (fun () -> soft (contradictory ~quick:false s));
      (* a conjunction or an equivalence of goals: each part executed on its
         own (/\R, <->R, invertible; late, as it executes the rest twice) *)
      (fun () ->
        FS.elements s.succ
        |> List.find_map (function
          | Lab (_, (And _ | Iff _)) as g when K.nonrigid g ->
              Option.map continue1 (try_ (fun () -> K.prop_r s g))
          | _ -> None));
      (fun () ->
        (* a diamond over a path that is not a word: one of the known
           states below is the witness. The only step that chooses, so it
           comes last and tries each state (they are finite) *)
        FS.elements s.succ
        |> List.find_map (function
          | Lab (tau, (Dia (r, _) | ExB (r, _, _))) as f
            when (not (isQ f)) && cword s tau r = None -> (
              let below =
                List.filter
                  (fun t' -> t' <> tau && is_prefix tau t')
                  (known_states s)
              in
              (* the conjuncts of the instance, each executed *)
              let rec split (s : Seq.t) =
                match
                  FS.elements s.succ
                  |> List.find_opt (function
                    | Lab (_, And _) as g -> K.nonrigid g
                    | _ -> false)
                with
                | Some g -> (
                    match try_ (fun () -> K.prop_r s g) with
                    | Some a -> all_prems s a split
                    | None -> se unroll s)
                | None -> se unroll s
              in
              match below with
              | [] -> None
              | _ ->
                  Some
                    (List.find_map
                       (fun t' -> path_witness s f tau r t' split)
                       below))
          | _ -> None));
      (fun () ->
        (* a state x in t.a* (from a diamond over the iterations) when the
           frame t is shown to stop before a line j (Q(t.j) to prove) or
           there is a hypothesis about a later iteration: in-*-L, x = t
           or x below an iteration of t *)
        FS.elements s.ante
        |> List.find_map (function
          | Mem (x, t, _)
            when Seq.hasQ s x && (not (Seq.hasQ s t)) && FS.exists isQ s.succ ->
              Option.map continue1 (try_ (fun () -> K.prefix s x t))
          | Mem (x, t, RStar _) as f
            when Seq.hasQ s x
                 && (FS.exists
                       (function
                         | Lab (y, _) as g when isQ g -> (
                             match st_suffix ~prefix:t y with
                             | Some [ L _ ] -> true
                             | _ -> false)
                         | _ -> false)
                       s.succ
                    (* or a hypothesis at a later iteration t.w *)
                    || FS.exists
                         (function
                           | Lab (y, Imp _) -> (
                               match st_suffix ~prefix:t y with
                               | Some (_ :: _) -> true
                               | _ -> false)
                           | _ -> false)
                         s.ante) ->
              Option.map continue1
                (try_ (fun () -> K.star_l ~fresh:(fresh s "mu") s f))
          | _ -> None));
    ]
  in
  let rec first = function
    | [] ->
        tr "stuck: %s" (Seq.to_string s);
        None
    | f :: rest -> (
        match f () with
        | None -> first rest
        | Some (Some d) -> Some d
        | Some None -> closing ())
  in
  incr nodes;
  current := Some s;
  first attempts

(** if: a premise whose condition contradicts the antecedent closes by re*,
    arith; the others are executed. Stops at the first failure. *)
and branch unroll s (a : K.app) =
  let rec kids = function
    | [] -> Some []
    | (p, _, _) :: rest -> (
        match
          match contradictory p with Some d -> Some d | None -> se unroll p
        with
        | Some d -> Option.map (fun ds -> d :: ds) (kids rest)
        | None -> None)
  in
  Option.map (fun ds -> D.rule s a ds) (kids a.prems)

(** Prove a basic dependent assertion. The derivation has no back-links and uses
    only logical and program rules. *)
let prove ?no_reentry:(ids = []) (s : Seq.t) : D.t option =
  no_reentry := ids;
  applied := [];
  Hashtbl.reset failed;
  used := [];
  nodes := 0;
  let r = match at_known_states s with Some d -> Some d | None -> se [] s in
  (* the layers: no lemma in symbolic execution (the cyclic layer checks
     the program rules, Lemmas.register) *)
  (match r with
  | Some d when D.lemmas_used d <> [] ->
      Warn.report "%s: a lemma in symbolic execution" !assertion
  | _ -> ());
  Smt.note_max "symex nodes of a basic dependent assertion" !nodes;
  current := None;
  r
