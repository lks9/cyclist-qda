(* The symbolic execution prover for basic dependent assertions.

   A basic dependent assertion is a sequent Gamma => Delta. It is proved by
   a derivation without back-links (a finite tree) from the logical and the
   program rules of [Kernel]: the program is executed forwards from the
   states in Gamma (one row of Table 1 of [1] at a time), assumed states (from
   [w]R) are explained backwards by the predecessor rules, and hypotheses
   about callee frames in Gamma (contracts, loop contracts) are applied by
   ->L when their antecedent holds. A loop without such a hypothesis is
   unrolled; this terminates only if the branches decide the number of
   iterations. Everything is bounded by [fuel] (rule applications per
   branch) and by the solver limits.

   References [n] are those of src/qda/README.md. *)

open Ast
open Program
module K = Derived
module D = Deriv
module FS = Seq.FS

let fuel_max = ref 3000

(** The most iterations (repeat lines) on the path of a state that symbolic
    execution goes beyond: a loop whose number of iterations the branches
    do not decide is not unrolled forever. *)
let max_iterations = ref 10

(** The most proof search nodes for one basic dependent assertion: an
    unrolled loop branches at every if, so the depth bound alone does not
    bound the work. *)
let max_nodes = ref 2000
let nodes = ref 0
let trace = ref false
let tr fmt = Printf.ksprintf (fun s -> if !trace then prerr_endline ("[symex] " ^ s)) fmt

(* ------------------------------------------------------------------------- *)
(* Helpers                                                                   *)
(* ------------------------------------------------------------------------- *)

(** A variable not free in [s]: [base] with the smallest number that is
    not used, so that equal sequents get equal names (for the caches). *)
let fresh (s : Seq.t) base =
  let used = Seq.state_vars s @ Seq.logic_vars s in
  let rec go i =
    let v = base ^ string_of_int i in
    if List.mem v used then go (i + 1) else v
  in
  go 1

(** Order of the trace (Def. 6.1 of [1]): letters 0 < 1 < ... < $ < #, prefixes
    first. States with different bases are ordered by the base. *)
let rank = function L i -> i | Dollar -> max_int - 1 | Hash -> max_int

let st_cmp (a : st) (b : st) =
  match compare a.base b.base with
  | 0 ->
      let rec go p q =
        match (p, q) with
        | [], [] -> 0
        | [], _ -> -1
        | _, [] -> 1
        | x :: p', y :: q' -> if x = y then go p' q' else compare (rank x) (rank y)
      in
      go a.path b.path
  | c -> c

let try_ f = try Some (f ()) with K.Inapplicable _ -> None

let qs (s : Seq.t) = FS.fold (fun f acc -> match destQ f with Some t -> t :: acc | None -> acc) s.ante []

(** The word w with tau.w the only state of tau.alpha, for a relation
    without choice and star; # and $ by the procedure of the frame. *)
let proc_of (s : Seq.t) (t : st) =
  match K.cur_proc s t with
  | Some p -> Some p
  | None ->
      (* also from a conjunct of a rigid fact *)
      FS.fold
        (fun f acc ->
          match acc with
          | Some _ -> acc
          | None ->
              if is_rigid_sf f then
                List.find_map
                  (function
                    | Lab (_, (Cmp (Eq, Num n, LocTar x) | Cmp (Eq, LocTar x, Num n))) when x = t && declared !K.prog n ->
                        Some (find_proc !K.prog n)
                    | _ -> None)
                  (split_conj f)
              else None)
        s.ante None

let rec cword (s : Seq.t) (t : st) r =
  match r with
  | REps -> Some []
  | RLet a -> Some [ a ]
  (* tau.# is the return state in normal form; tau.$ is tau.(n_F - 1) *)
  | RHash -> Some [ Hash ]
  | RDollar -> (
      match proc_of s t with
      | Some p -> if n_of p >= 1 then Some [ L (n_of p - 1) ] else None
      | None -> Some [ Dollar ])
  | RSeq (a, b) -> (
      match cword s t a with Some w1 -> Option.map (fun w2 -> w1 @ w2) (cword s (st_append t w1) b) | None -> None)
  | _ -> None

(** The number of iterations of loops on the path of x: the prefixes t.c
    with c the repeat line of the procedure of t. *)
let iterations (s : Seq.t) (x : st) =
  let rec go (t : st) path n =
    match path with
    | [] -> n
    | a :: rest ->
        let n = match (K.cur_proc s t, a) with Some p, L c when c = n_of p - 1 && Plan.loops p -> n + 1 | _ -> n in
        go (t +/ a) rest n
  in
  go { x with path = [] } x.path 0

(** The target states of the succedent, where execution stops: the states
    reached by the words of <w> and exists<w>, and in a rigid formula the
    last state of each base (the earlier ones are values it refers to). *)
let goal_states (s : Seq.t) =
  let maxima sts =
    let bases = List.sort_uniq compare (List.map (fun (t : st) -> t.base) sts) in
    List.map (fun b -> List.fold_left (fun m (t : st) -> if t.base = b && st_cmp t m > 0 then t else m) (List.find (fun (t : st) -> t.base = b) sts) sts) bases
  in
  FS.fold
    (fun f acc ->
      match f with
      | Lab (tau, Dia (r, _)) -> (
          match cword s tau r with Some w -> st_append tau w :: tau :: acc | None -> tau :: acc)
      | Lab (tau, ExB (r, _, _)) -> (
          match cword s tau r with Some w -> st_append tau w :: tau :: acc | None -> tau :: acc)
      | Lab (_, _) when is_rigid_sf f -> maxima (st_occ_sf f) @ acc
      | Lab (tau, _) -> tau :: acc
      | Mem _ -> acc)
    s.succ []

let is_prefix (p : st) (x : st) = st_suffix ~prefix:p x <> None

(** Frames with a hypothesis in the antecedent: an implication labelled with
    the frame. Their bodies are not executed while a hypothesis may apply. *)
let rec entry_antecedent = function
  | Dia (RLet (L 0), _) | ExB (RLet (L 0), _, _) -> true
  | Cmp (Eq, (Tar | LocTar _), Num _) | Cmp (Eq, Num _, (Tar | LocTar _)) -> true
  | And (a, b) -> entry_antecedent a || entry_antecedent b
  | _ -> false

(** A hypothesis summarises its frame (its body is not executed) only if it
    says how the frame ends: its consequent has a diamond. A hypothesis with
    boxes only (such as a variant assertion about the frame being executed)
    just adds facts. *)
let rec has_dia = function
  | Dia _ -> true
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> has_dia a || has_dia b
  | Not a | ExI (_, a) | AllI (_, a) | At (_, a) -> has_dia a
  | ExB (_, _, a) | AllB (_, _, a) | Box (_, a) -> has_dia a
  | _ -> false

let hyp_frames (s : Seq.t) =
  FS.fold (fun f acc -> match f with Lab (z, Imp (a, c)) when entry_antecedent a && has_dia c -> z :: acc | _ -> acc) s.ante []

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

(** Close by id, the membership axioms or the closing rules. *)
let close_trivial (s : Seq.t) =
  match try_ (fun () -> K.id s) with
  | Some a -> Some (D.axiom s a)
  | None -> (
      match try_ (fun () -> K.mem_ax s) with
      | Some a -> Some (D.axiom s a)
      | None -> Option.map (D.axiom s) (try_ (fun () -> K.closing s)))

(** The antecedent is contradictory (quick check with the quantifier-free
    hypotheses). *)
let contradictory ?(quick = true) (s : Seq.t) =
  let hyps = List.filter qf_formula (Seq.rigid s.ante) in
  if hyps = [] then None
  else Option.map (D.axiom s) (try_ (fun () -> K.keep_arith ~hyps ~goals:[] ~quick s))

(** Prove the succedent without executing: decomposition of the goals and
    re*, arith. *)
let rec close_goals ?(depth = 6) (s : Seq.t) : D.t option =
  match close_trivial s with
  | Some d -> Some d
  | None -> (
      let rigid_goals = Seq.rigid s.succ in
      let by_arith () = if rigid_goals = [] then None else Option.map (D.axiom s) (try_ (fun () -> K.keep_arith s)) in
      let decomposed () =
        if depth <= 0 then None
        else
          FS.elements s.succ
          |> List.find_map (fun f ->
                 if K.nonrigid f |> not then None
                 else
                   match f with
                   | Lab (_, (And _ | Or _ | Not _ | Iff _)) -> (
                       match try_ (fun () -> K.prop_r s f) with
                       | Some a -> all_prems s a (close_goals ~depth:(depth - 1))
                       | None -> None)
                   | Lab (_, Imp _) -> (
                       match try_ (fun () -> K.imp_r s f) with
                       | Some a -> all_prems s a (close_goals ~depth:(depth - 1))
                       | None -> None)
                   | Lab (tau, (Dia (r, _) | ExB (r, _, _))) when not (isQ f) -> (
                       match cword s tau r with
                       | Some w -> (
                           let t' = st_append tau w in
                           match try_ (fun () -> K.witness_r s f t') with
                           | Some a -> all_prems s a (close_goals ~depth:(depth - 1))
                           | None -> None)
                       | None ->
                           (* a known state that matches *)
                           qs s
                           |> List.find_map (fun t' ->
                                  match try_ (fun () -> K.witness_r s f t') with
                                  | Some a -> all_prems s a (close_goals ~depth:(depth - 1))
                                  | None -> None))
                   | _ -> None)
      in
      match by_arith () with Some d -> Some d | None -> decomposed ())

and all_prems (s : Seq.t) (a : K.app) (k : Seq.t -> D.t option) =
  let kids = List.map (fun (p, _, _) -> k p) a.prems in
  if List.for_all Option.is_some kids then Some (D.rule s a (List.map Option.get kids)) else None

(* ------------------------------------------------------------------------- *)
(* Invertible steps                                                          *)
(* ------------------------------------------------------------------------- *)

(** Decompose the antecedent (/\L, exists-L, <w>L, !L, \/L) and the
    succedent (->R, [w]R, forall-R, \/R, !R): one application. *)
let invertible (s : Seq.t) : K.app option =
  let ante =
    FS.elements s.ante
    |> List.find_map (fun f ->
           match f with
           | Lab (_, (And _ | Iff _)) -> try_ (fun () -> K.prop_l s f)
           | Lab (_, Not _) when K.nonrigid f -> try_ (fun () -> K.prop_l s f)
           | Lab (_, ExB (REps, _, Tru)) -> None
           | Lab (_, (ExB _ | Dia _)) -> try_ (fun () -> K.binder_l ~fresh:(fresh s "r") s f)
           | Lab (_, ExI _) when K.nonrigid f -> try_ (fun () -> K.binder_l ~fresh:(fresh s "k") s f)
           (* a step x in t.any to a letter of the frame t (in-any-L), then
              x in t.a.eps (in-a-L), then x replaced by t.a (in-eps-L) *)
           | Mem (_, _, RAny) -> try_ (fun () -> K.mem_any_l s f)
           (* a return state or last line: in-o-L, then in-eps-L *)
           | Mem ({ base = SV _; path = [] }, _, (RHash | RDollar)) -> try_ (fun () -> K.mem_o_l s f)
           | Mem ({ base = SV _; path = [] }, _, RLet _) -> try_ (fun () -> K.mem_l s f)
           | Mem ({ base = SV _; path = [] }, _, RSeq _) when Seq.hasQ s (List.hd (st_occ_sf f)) ->
               try_ (fun () -> K.mem_l ~fresh:(fresh s "m") s f)
           | Mem ({ base = SV _; path = [] }, _, REps) -> try_ (fun () -> K.rep s f)
           | _ -> None)
  in
  match ante with
  | Some a -> Some a
  | None ->
      FS.elements s.succ
      |> List.find_map (fun f ->
             match f with
             | Lab (_, Imp _) when K.nonrigid f -> try_ (fun () -> K.imp_r s f)
             | Lab (_, (Or _ | Not _)) when K.nonrigid f -> try_ (fun () -> K.prop_r s f)
             | Lab (_, (Box _ | AllB _)) -> try_ (fun () -> K.binder_r ~fresh:(fresh s "r") s f)
             | Lab (_, AllI _) when K.nonrigid f -> try_ (fun () -> K.binder_r ~fresh:(fresh s "k") s f)
             | Lab (tau, ExB (r, _, _)) when not (isQ f) -> (
                 (* a word has one witness: exists-alpha-R is invertible then *)
                 match cword s tau r with
                 | Some w when Seq.hasQ s (st_append tau w) -> try_ (fun () -> K.witness_r s f (st_append tau w))
                 | _ -> None)
             | _ -> None)

(** Branching decompositions of the antecedent (\/L). *)
let branching_ante (s : Seq.t) =
  FS.elements s.ante
  |> List.find_map (fun f -> match f with Lab (_, Or _) when K.nonrigid f -> try_ (fun () -> K.prop_l s f) | _ -> None)

(** [w]L and forall-w-L for known states: adds the instance. *)
let box_instances (s : Seq.t) =
  let rec star = function RStar _ -> true | RSeq (a, b) | RAlt (a, b) -> star a || star b | _ -> false in
  (* an instance is known if its formulas are in the antecedent, also when
     a conjunction among them has been split by /\L *)
  let rec known f =
    FS.mem f s.ante
    || match f with Lab (tau, And (a, b)) -> known (norm_sf (Lab (tau, a))) && known (norm_sf (Lab (tau, b))) | _ -> false
  in
  let adds_nothing (p : Seq.t) = FS.for_all known p.ante && FS.subset p.succ s.succ in
  FS.elements s.ante
  |> List.find_map (fun f ->
         match f with
         | Lab (tau, (Box (r, _) | AllB (r, _, _))) -> (
             match cword s tau r with
             | Some w ->
                 let t' = st_append tau w in
                 if Seq.hasQ s t' then
                   match try_ (fun () -> K.witness_l s f t') with
                   | Some a when not (List.exists (fun (p, _, _) -> adds_nothing p) a.prems) -> Some a
                   | _ -> None
                 else None
             | None when star r ->
                 (* a relation with a star (as [any*] in the antecedent of a
                    specification of callbacks): the known frames below
                    tau with a known procedure, the first of their
                    procedure on the way from tau (the frames below them
                    are theirs: executing them would not end) *)
                 let first (t' : st) =
                   let g = K.tar_of s t' in
                   let rec go (x : st) = match K.split_last x with Some (y, _) when y <> tau -> K.tar_of s y <> g && go y | _ -> true in
                   go t'
                 in
                 qs s
                 |> List.find_map (fun t' ->
                        if t' <> tau && is_prefix tau t' && K.tar_of s t' <> None && first t' then
                          match try_ (fun () -> K.witness_l s f t') with
                          | Some a when not (List.exists (fun (p, _, _) -> adds_nothing p) a.prems) -> Some a
                          | _ -> None
                        else None)
             | None -> None)
         | _ -> None)

(* ------------------------------------------------------------------------- *)
(* Hypotheses                                                                *)
(* ------------------------------------------------------------------------- *)

(** The states the antecedent A of a hypothesis @z (A -> B) refers to. *)
let rec hyp_states s z a =
  match a with
  | Dia (r, _) | ExB (r, _, _) -> ( match cword s z r with Some w -> [ st_append z w ] | None -> [])
  | And (x, y) -> hyp_states s z x @ hyp_states s z y
  | _ -> []

(** The hypotheses applied on the current branch (a stack, as the search is
    depth first) and the failed attempts (per antecedent). *)
let applied : sf list ref = ref []

let failed : (sf * FS.t, unit) Hashtbl.t = Hashtbl.create 64

(** ->L on a hypothesis whose antecedent is proved now (without execution):
    the first premise closes by [close_goals], the second continues. *)
let apply_hyp (s : Seq.t) : (K.app * D.t * sf) option =
  FS.elements s.ante
  |> List.find_map (fun f ->
         match f with
         | Lab (z, Imp (a, _)) when K.nonrigid f ->
             if List.mem f !applied || Hashtbl.mem failed (f, s.ante) then None
             else if not (List.for_all (fun t -> Seq.hasQ s t || t = z) (hyp_states s z a)) then None
             else (
               match try_ (fun () -> K.imp_l s f) with
               | Some app -> (
                   let p1, _, _ = List.hd app.prems in
                   match close_goals p1 with
                   | Some d1 ->
                       tr "hypothesis applied at %s" (string_of_st z);
                       Some (app, d1, f)
                   | None ->
                       Hashtbl.replace failed (f, s.ante) ();
                       tr "hypothesis at %s: antecedent not proved" (string_of_st z);
                       None)
               | None -> None)
         | _ -> None)

(* ------------------------------------------------------------------------- *)
(* Execution                                                                 *)
(* ------------------------------------------------------------------------- *)

(** A frame z is summarised if a hypothesis about z is in the antecedent
    and has not failed; its body is not executed. *)
let summarised (s : Seq.t) (unroll : st list) (x : st) =
  (* a return state y.# is not: the return leads to the state after the
     call y, which is checked itself *)
  K.frame_of_return x = None
  && List.exists (fun z -> (not (List.mem z unroll)) && is_prefix z x && x <> z && x <> z +/ Hash) (hyp_frames s)

(** Entering the call at x = tau.i would start a frame of a procedure that
    is already the procedure of tau or of a frame around it: a recursive
    call. Symbolic execution does not unroll recursion (cycles belong to
    the cyclic prover); such a call is summarised by a hypothesis or not
    executed at all: the call is entered only if a hypothesis is about its
    frame. A repeat is unrolled (up to [max_iterations]). *)
let recursive_entry (s : Seq.t) (x : st) =
  (not (Seq.hasQ s (x +/ L 0)))
  && (not (List.mem x (hyp_frames s)))
  &&
  match K.split_last x with
  | Some (tau, L i) -> (
      match K.cur_proc s tau with
      | Some p -> (
          match stmt_at p i with
          | Some (Call (h, _)) ->
              let rec frames (t : st) =
                t :: (match K.split_last t with Some (t', _) -> frames t' | None -> [])
              in
              List.exists (fun t -> match K.cur_proc s t with Some q -> q.id = h | None -> false) (frames tau)
          | _ -> false)
      | None -> false)
  | _ -> false

(** The next non-branching program step: a forward step at the earliest
    state that has none yet (not beyond the goal states, not inside a
    summarised frame), or a predecessor step for an assumed state. *)
let next_step (s : Seq.t) (unroll : st list) : K.app option =
  (* tar-Q: a frame with a known procedure exists *)
  let tar_q =
    FS.elements s.ante
    |> List.find_map (function
         | Lab ({ base = Eps; path = [] }, (Cmp (Eq, Num _, LocTar x) | Cmp (Eq, LocTar x, Num _))) when not (Seq.hasQ s x) ->
             try_ (fun () -> K.tar_q s x)
         | _ -> None)
  in
  match tar_q with
  | Some a -> Some a
  | None ->
  let goals = goal_states s in
  let states = List.sort st_cmp (qs s) in
  let forward =
    List.find_map
      (fun x ->
        (* at a goal state, only the rules about x itself: frame (for a
           frame x that is not a call line, whose states are after x) and
           tar *)
        let at_goal = List.mem x goals in
        let entered_frame = match K.split_last x with Some (_, L _) -> false | _ -> true in
        (* a recursive call is not entered, but its target is known (tar) *)
        let recursive = recursive_entry s x in
        if summarised s unroll x || iterations s x > !max_iterations then None
        else
          (* a return state tau.i.#: return to tau.(i+1) *)
          let ret = try_ (fun () -> K.return_ s x) in
          match ret with
          | Some a -> Some a
          | None ->
          match try_ (fun () -> K.step_forward s x) with
          | Some a when a.name = "tar" -> Some a
          | Some a when (not recursive) && ((not at_goal) || (a.name = "frame" && entered_frame)) -> Some a
          | _ -> None)
      states
  in
  match forward with
  | Some a -> Some a
  | None ->
      let pred x =
        match try_ (fun () -> K.pred_line s x) with
        | Some a -> Some a
        | None -> (
            (* pred-call for x = tau.(i+1) after a call in tau.i *)
            match K.split_last x with
            | Some (tau, a) -> (
                match K.line_of s tau a with
                | Some i1 when i1 >= 1 -> try_ (fun () -> K.pred_call s tau (i1 - 1))
                | _ -> None)
            | None -> None)
      in
      List.find_map
        (fun x ->
          match pred x with
          | Some a -> Some a
          | None -> (
              match K.split_last x with
              | Some (t, _) when not (Seq.hasQ s t) -> try_ (fun () -> K.prefix s x t)
              | _ -> None))
        (List.rev states)

(** @tau tar = n from a conjunct of a rigid fact, by a cut whose first
    premise closes by re*, arith. *)
let tar_candidates (s : Seq.t) =
  let unknown x = if K.tar_of s x = None then Some x else None in
  FS.fold
    (fun f acc ->
      List.fold_left
        (fun acc g ->
          match g with
          | Lab ({ base = Eps; path = [] }, Cmp (Eq, Num n, LocTar x)) | Lab ({ base = Eps; path = [] }, Cmp (Eq, LocTar x, Num n)) -> (
              match unknown x with Some tau -> (tau, n) :: acc | None -> acc)
          | _ -> acc)
        acc
        (if is_rigid_sf f then split_conj f else []))
    s.ante []

(** The earliest unresolved if. *)
let next_if (s : Seq.t) (unroll : st list) =
  let goals = goal_states s in
  List.sort st_cmp (qs s)
  |> List.find_map (fun x ->
         if
          List.mem x goals || summarised s unroll x || recursive_entry s x
          || iterations s x > !max_iterations
          (* decided on this branch: it returned *)
          || (match K.split_last x with
              | Some (tau, L i) -> K.succQ s (K.line_st s tau (i + 1))
              | _ -> false)
        then None
         else
           match try_ (fun () -> K.if_ s x) with
           | Some a when List.for_all (fun (p, _, _) -> not (Seq.equal p s)) a.prems -> Some a
           | _ -> None)

(* ------------------------------------------------------------------------- *)
(* The prover                                                                *)
(* ------------------------------------------------------------------------- *)

(* Every step below except the closing ones only adds formulas (to the
   antecedent, or decomposes the succedent invertibly), so it is invertible:
   if its premises fail, no other step can succeed where the closing steps
   fail. The search therefore commits to the first applicable step; this
   keeps the failure of a false basic dependent assertion linear in the
   length of the execution instead of exponential. *)
let rec se fuel (unroll : st list) (s : Seq.t) : D.t option =
  let continue1 (a : K.app) = all_prems s a (se (fuel - 1) unroll) in
  let soft = function Some d -> Some (Some d) | None -> None in
  let closing () = match close_goals s with Some d -> Some d | None -> contradictory ~quick:false s in
  let attempts =
    [
      (fun () -> soft (close_trivial s));
      (* the state terms in normal form (tau.#, tau.(n_F - 1)) *)
      (fun () -> Option.map continue1 (try_ (fun () -> K.tar_norm s)));
      (fun () -> Option.map continue1 (invertible s));
      (fun () -> Option.map continue1 (box_instances s));
      (fun () ->
        match apply_hyp s with
        | Some (app, d1, f) ->
            let p2, _, _ = List.nth app.prems 1 in
            applied := f :: !applied;
            let r = se (fuel - 1) unroll p2 in
            applied := List.tl !applied;
            Some (Option.map (fun d2 -> D.rule s app [ d1; d2 ]) r)
        | None -> None);
      (fun () ->
        (* a summarised frame whose hypotheses do not apply is executed *)
        let stuck =
          List.filter
            (fun z ->
              Seq.hasQ s (z +/ L 0) && (not (List.mem z unroll)) && K.return_of s z = None
              (* nor the state after the call z = tau.i in the caller *)
              && (match K.split_last z with Some (tau, L i) -> not (Seq.hasQ s (K.line_st s tau (i + 1))) | _ -> true)
              && match K.cur_proc s z with Some p -> not (Plan.loops p) | None -> false)
            (hyp_frames s)
        in
        match stuck with
        | z :: _ ->
            tr "no hypothesis applies at %s: executed" (string_of_st z);
            Some (se fuel (z :: unroll) s)
        | [] -> None);
      (fun () ->
        match tar_candidates s with
        | (tau, n) :: _ -> (
            let f = K.tar_eq tau n in
            let a = K.cut s f in
            match a.prems with
            | [ (p1, _, _); (p2, _, _) ] -> (
                match try_ (fun () -> K.keep_arith ~goals:[ (match f with Lab (_, g) -> g | _ -> Tru) ] p1) with
                | Some ax -> Some (Option.map (fun d2 -> D.rule s a [ D.axiom p1 ax; d2 ]) (se (fuel - 1) unroll p2))
                | None -> None)
            | _ -> None)
        | [] -> None);
      (fun () -> Option.map continue1 (next_step s unroll));
      (fun () -> soft (close_goals s));
      (fun () -> Option.map (branch fuel unroll s) (next_if s unroll));
      (fun () -> Option.map continue1 (branching_ante s));
      (fun () -> soft (contradictory ~quick:false s));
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
  if fuel <= 0 then (tr "out of fuel"; None)
  else if !nodes > !max_nodes then (tr "node limit"; None)
  else first attempts

(** if: a premise whose condition contradicts the antecedent closes by
    re*, arith; the others are executed. Stops at the first failure. *)
and branch fuel unroll s (a : K.app) =
  let rec kids = function
    | [] -> Some []
    | (p, _, _) :: rest -> (
        match (match contradictory p with Some d -> Some d | None -> se (fuel - 1) unroll p) with
        | Some d -> Option.map (fun ds -> d :: ds) (kids rest)
        | None -> None)
  in
  Option.map (fun ds -> D.rule s a ds) (kids a.prems)

(** Prove a basic dependent assertion. The derivation has no back-links and
    uses only logical and program rules. *)
let prove (s : Seq.t) : D.t option =
  applied := [];
  Hashtbl.reset failed;
  nodes := 0;
  let r = se !fuel_max [] s in
  match r with
  | Some d when D.backlinks d = 0 && not (List.exists (function K.Lemma _ -> true | _ -> false) (D.kinds d)) -> Some d
  | _ -> None
