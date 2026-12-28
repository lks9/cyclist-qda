(* The rule arith: arithmetical validity of a sequent of rigid formulas
   (Def. 4.4 of Graetz 2027), decided by an SMT solver (Z3).

   A rigid sequent is arithmetically valid if it is true for all integer
   values of its free logic variables and of its basic terms @tau x[.]
   (functions Z -> Z) and @tau &tar. Accordingly, every basic array @tau x
   is an SMT constant of sort (Array Int Int) and every @tau &tar an Int
   constant; distinct state terms give independent constants. (&tar occurs
   only as &tar == F for a procedure F, a number, so no equation between two of these
   constants arises.)

   The permutation formula Perm is passed to the solver as an uninterpreted
   predicate together with the axioms (Eq), (Sym), (Trans), (Swap), (Cat) and
   (Wit). The first four make Perm on a segment the smallest equivalence
   relation containing the exchanges of two elements; (Cat) joins two adjacent
   segments; (Wit) gives the bijection. They are sound for Th(Z), see
   Corollaries C.3 and C.5 (Graetz 2027). The first four are as in
   Filliatre and Magaud 1999, and KeY defines permutations by the bijection of
   (Wit) (Schmitt and Bubel 2016). All six are rules in the repository of KeY
   (github.com/KeYProject/key, file seqPerm.key): seqPermRefl, seqPermSym,
   seqPermTrans, seqSwapPreservesSeqPerm, seqPermSplit, and seqPermDefLeft
   with seqNPermRange and seqNPermInjective. The solver also receives (Ext),
   that Perm(A, B, l, m) and A[k] = B[k] for all k in [m, h) give
   Perm(A, B, l, h), and its mirror image; both follow from (Eq) and (Cat).

   Update terms f[t := t'] (Sect. 4.1 of Graetz 2027) are (store f t t') in
   McCarthy's theory of arrays, which Z3 decides natively; with the rewrite
   rules (Fig. 2), no program rule adds an equation between
   values in different states, so the queries contain no quantified copy
   formulas.

   Predicates declared in the input (predicate \R(x, y)) are uninterpreted
   predicates of the solver, and the axioms of the input (closed rigid
   formulas about them) are hypotheses of every query that uses a
   predicate. A sequent proved by the solver is then true in every
   interpretation of the predicates that satisfies the axioms: the
   axioms are trusted assumptions of the input, like the program.

   The names of the solver: a basic array @tau x is |x@tau|, @tau &tar is
   |fn@tau| (fn is a keyword, no variable), a logic variable k is |lv:k|, a
   predicate \R is |pred:R|, and the variables that the theory of Perm
   binds are |@k| and |@i|. Names of variables have neither @ nor :, so no
   two of these coincide, none is a symbol of the solver (|k| would be the
   symbol k, which may be perm, select or true), and the bound variables of
   the theory capture no logic variable of the terms put into it.

   References are those of doc/qda/README.md. *)

open Ast

(** The predicates of the input with their arities, and the axioms: the closed
    assumptions and assertions about the predicates alone that the proof at hand
    names after by (with their names, which key the results of proofs made with
    them). *)
let predicates : (string * int) list ref = ref []

let axioms : form list ref = ref []
let axiom_names : string list ref = ref []

(* \R is |pred:R|: SMT-LIB allows no backslash in a name *)
let pred_sym r =
  let r =
    if String.length r > 1 && r.[0] = '\\' then
      String.sub r 1 (String.length r - 1)
    else r
  in
  "|pred:" ^ r ^ "|"

let z3_cmd = ref "z3"

(** The solver limit of a query: a resource limit (Z3's rlimit), not time, so
    that the results do not depend on the speed of the machine (cyclist qda
    prove --rlimit). Z3 4.16 on the reference machine spends 1 to 4.3 million
    units per second on single queries, the failing ones, which reach the limit,
    1 to 2.5 million. It is the only limit of the search with a default: a query
    that Z3 does not decide must end, so that the search can go on. *)
let rlimit_default = 1_000_000

let rlimit = ref rlimit_default

exception Timeout
(** The budget of an assertion (cyclist qda prove --proof-steps, --timeout): the
    provers call [step] in their loops (a search step, a basic dependent
    assertion, a round of Cyclist's search, a step of symbolic execution) and
    before each solver query, which raises [Timeout] once the steps are spent or
    the deadline has passed. The steps are a resource limit, like the solver
    limit: they do not depend on the speed of the machine; the deadline does. *)

let budget : int option ref = ref None
let steps_used = ref 0
let deadline : float option ref = ref None

(** All steps, with or without a budget (for --stats). *)
let steps_count = ref 0

(** The limits that were hit (by option name), for the assertion being proved
    ([hits]) and in all ([hits_total]), and the largest values seen (for
    --stats). *)
let hits : (string, int) Hashtbl.t = Hashtbl.create 8

let hits_total : (string, int) Hashtbl.t = Hashtbl.create 8
let maxima : (string, int) Hashtbl.t = Hashtbl.create 8

let hit name =
  let add t =
    Hashtbl.replace t name
      (1 + Option.value ~default:0 (Hashtbl.find_opt t name))
  in
  add hits;
  add hits_total

let note_max name v =
  if v > Option.value ~default:min_int (Hashtbl.find_opt maxima name) then
    Hashtbl.replace maxima name v

let step () =
  incr steps_count;
  (match !budget with
  | Some b ->
      incr steps_used;
      if !steps_used > b then raise Timeout
  | None -> ());
  match !deadline with
  | Some d when Unix.gettimeofday () > d -> raise Timeout
  | _ -> ()

(** [f ()] with the budget of [n] steps and [secs] seconds from now (none: no
    limit). *)
let with_budget ?secs n f =
  if n = None && secs = None then f ()
  else
    let saved = (!budget, !steps_used, !deadline) in
    budget := n;
    steps_used := 0;
    deadline := Option.map (fun t -> Unix.gettimeofday () +. t) secs;
    Fun.protect
      ~finally:(fun () ->
        let b, u, d = saved in
        budget := b;
        steps_used := u;
        deadline := d)
      f

(** The rlimit units used by all solver calls (for the search budget). *)
let rlimit_used = ref 0

let dump_dir : string option ref = ref None
let calls = ref 0
let cache_hits = ref 0
let solver_time = ref 0.0
let cache : (string, string) Hashtbl.t = Hashtbl.create 256
let sym_st tau = string_of_st tau
let arr_sym tau x = "|" ^ x ^ "@" ^ sym_st tau ^ "|"
let fn_sym tau = "|fn@" ^ sym_st tau ^ "|"

(* a logic variable k is |lv:k|, not |k|: |k| is the same symbol as k in
   SMT-LIB, so k could be one of the solver (perm, select, true) *)
let lv_sym k = "|lv:" ^ k ^ "|"

exception Untranslatable of string

(* a formula that is not rigid or not distributed reached the oracle: a bug
   of a prover; the query is not valid *)
let untranslatable m =
  Warn.report "z3: not translatable: %s" m;
  false

type decls = {
  mutable arrays : string list;
  mutable ints : string list;
  mutable uses_perm : bool;
  mutable perm_atoms : (string * string * string * string) list;
  mutable indices : string list; (* ground index terms of selects *)
  mutable copies : (string * string) list;
      (* array equalities of the hypotheses *)
  mutable in_hyp : bool;
  mutable uses_pred : bool;
      (* ground perm atoms (A, B, l, h) without bound variables *)
}

let add_uniq l x = if List.mem x l then l else x :: l

let rec tr_t d bound t =
  match t with
  | Num n -> if n < 0 then Printf.sprintf "(- %d)" (-n) else string_of_int n
  | LV k ->
      if not (List.mem k bound) then d.ints <- add_uniq d.ints (lv_sym k);
      lv_sym k
  | Loc (tau, x, i) ->
      let a = arr_sym tau x in
      d.arrays <- add_uniq d.arrays a;
      let is = tr_t d bound i in
      if
        not
          (List.exists
             (fun k -> List.mem k bound)
             (snd (fv_form (Cmp (Le, i, i)))))
      then d.indices <- add_uniq d.indices is;
      Printf.sprintf "(select %s %s)" a is
  | LocTar tau ->
      let f = fn_sym tau in
      d.ints <- add_uniq d.ints f;
      f
  | Add (a, b) -> Printf.sprintf "(+ %s %s)" (tr_t d bound a) (tr_t d bound b)
  | Sub (a, b) -> Printf.sprintf "(- %s %s)" (tr_t d bound a) (tr_t d bound b)
  | Mul (a, b) -> Printf.sprintf "(* %s %s)" (tr_t d bound a) (tr_t d bound b)
  | Div (a, b) -> Printf.sprintf "(div %s %s)" (tr_t d bound a) (tr_t d bound b)
  | Mod (a, b) -> Printf.sprintf "(mod %s %s)" (tr_t d bound a) (tr_t d bound b)
  | Abs a -> Printf.sprintf "(abs %s)" (tr_t d bound a)
  | Neg a -> Printf.sprintf "(- %s)" (tr_t d bound a)
  | Cond f -> Printf.sprintf "(ite %s 1 0)" (tr_f d bound f)
  | Ite (f, a, b) ->
      Printf.sprintf "(ite %s %s %s)" (tr_f d bound f) (tr_t d bound a)
        (tr_t d bound b)
  | Sel (a, i) ->
      let a = tr_d d bound a in
      let is = tr_t d bound i in
      if
        not
          (List.exists
             (fun k -> List.mem k bound)
             (snd (fv_form (Cmp (Le, i, i)))))
      then d.indices <- add_uniq d.indices is;
      Printf.sprintf "(select %s %s)" a is
  | Var _ | Tar | AtT _ -> raise (Untranslatable (string_of_term t))

(* An array designator: a basic array @tau x is a constant, an update term
   f[t := t'] is (store f t t') (McCarthy's theory of arrays, Sect. 4.1 of
   Graetz 2027). *)
and tr_d d bound = function
  | DAt (tau, x) ->
      let a = arr_sym tau x in
      d.arrays <- add_uniq d.arrays a;
      a
  | DUpd (a, i, v) ->
      let is = tr_t d bound i in
      if
        not
          (List.exists
             (fun k -> List.mem k bound)
             (snd (fv_form (Cmp (Le, i, i)))))
      then d.indices <- add_uniq d.indices is;
      Printf.sprintf "(store %s %s %s)" (tr_d d bound a) is (tr_t d bound v)
  | DCur x -> raise (Untranslatable x)

and tr_f d bound f =
  match f with
  (* @tau' y = @tau y, i.e. forall k. @tau' y[k] == @tau y[k]: array equality
     (equivalent by extensionality). *)
  | AllI (k, Cmp (Eq, Loc (t1, x1, LV k1), Loc (t2, x2, LV k2)))
    when k1 = k && k2 = k ->
      let a1 = arr_sym t1 x1 and a2 = arr_sym t2 x2 in
      d.arrays <- add_uniq (add_uniq d.arrays a1) a2;
      if d.in_hyp then d.copies <- (a1, a2) :: d.copies;
      Printf.sprintf "(= %s %s)" a1 a2
  | Cmp (Le, a, b) ->
      Printf.sprintf "(<= %s %s)" (tr_t d bound a) (tr_t d bound b)
  | Cmp (Lt, a, b) ->
      Printf.sprintf "(< %s %s)" (tr_t d bound a) (tr_t d bound b)
  | Cmp (Eq, a, b) ->
      Printf.sprintf "(= %s %s)" (tr_t d bound a) (tr_t d bound b)
  | Tru -> "true"
  | Fls -> "false"
  | Not g -> Printf.sprintf "(not %s)" (tr_f d bound g)
  | And (a, b) -> Printf.sprintf "(and %s %s)" (tr_f d bound a) (tr_f d bound b)
  | Or (a, b) -> Printf.sprintf "(or %s %s)" (tr_f d bound a) (tr_f d bound b)
  | Imp (a, b) -> Printf.sprintf "(=> %s %s)" (tr_f d bound a) (tr_f d bound b)
  | Iff (a, b) -> Printf.sprintf "(= %s %s)" (tr_f d bound a) (tr_f d bound b)
  | ExI (k, g) ->
      Printf.sprintf "(exists ((%s Int)) %s)" (lv_sym k) (tr_f d (k :: bound) g)
  | AllI (k, g) ->
      Printf.sprintf "(forall ((%s Int)) %s)" (lv_sym k) (tr_f d (k :: bound) g)
  | Perm (((DAt _ | DUpd _) as d1), ((DAt _ | DUpd _) as d2), l, h) ->
      d.uses_perm <- true;
      let a1 = tr_d d bound d1 and a2 = tr_d d bound d2 in
      let ls = tr_t d bound l and hs = tr_t d bound h in
      let lv = snd (fv_form f) in
      if not (List.exists (fun k -> List.mem k bound) lv) then
        d.perm_atoms <- add_uniq d.perm_atoms (a1, a2, ls, hs);
      Printf.sprintf "(perm %s %s %s %s)" a1 a2 ls hs
  | Pred (r, []) ->
      d.uses_pred <- true;
      pred_sym r
  | Pred (r, ts) ->
      d.uses_pred <- true;
      Printf.sprintf "(%s %s)" (pred_sym r)
        (String.concat " " (List.map (tr_t d bound) ts))
  | _ -> raise (Untranslatable (string_of_form f))

(* The theory of Perm: Perm is an uninterpreted predicate; the properties
   of Corollary C.3 enter as ground instances for the perm atoms to prove
   (chain_instances), and the elimination property (Wit) of Corollary C.5
   as instances for the perm atoms of the hypotheses, whose witness is the
   Skolem function pw(A, B, l, h) of array sort, with pwinv as its inverse
   (injectivity). The quantified properties themselves are not sent: next to
   the instances they only make the solver slower (by a factor of 10 to 20
   on the Perm goals of QSEL_LOOP), and instead of them they prove less:
   without patterns, not the permutation after two conditional swaps in a
   row, and with patterns for E-matching not all queries of insertion and
   selection sort. *)
let perm_decl =
  "(declare-fun perm ((Array Int Int) (Array Int Int) Int Int) Bool)\n"

let wit_decl =
  "(declare-fun pw ((Array Int Int) (Array Int Int) Int Int) (Array Int Int))\n\
   (declare-fun pwinv ((Array Int Int) (Array Int Int) Int Int) (Array Int Int))\n"

(** Ground instances of the properties of Corollary C.3 (and the derived (Ext)),
    generated backwards from the perm atoms that must be proved: the perm atoms
    of the goals and those in negative position in the hypotheses (e.g. a
    requirement Perm(..) of a contract). From such a target Perm(X, Y, l, h):
    (Eq) directly, and (Swap) (positions from the ground index terms) if one
    array is an update term of the other; (Sym); (Trans) through an array Z that
    a fact (a perm atom in positive position in the hypotheses) relates to X or
    Y, if Z is between X and Y ([between]); (Cat) and (Ext) on both sides with a
    middle bound m of a fact about the same two arrays. The premises become new
    targets, breadth first, each once: there are finitely many, as their arrays
    and bounds are those of the facts and targets. Instances of valid facts with
    any terms are valid, so this is sound; they make the solver independent of
    its instantiation of the quantified axioms (MBQI), and since they are few
    they can be sent together with (Wit). *)

(* Representatives of the classes of arrays that are equal by whole-array
   equalities forall k. A[k] == B[k] among the hypotheses, so that equal
   arrays (e.g. a parameter and its argument) give one target. *)
let canon_of d =
  let parent = Hashtbl.create 16 in
  let rec find x =
    match Hashtbl.find_opt parent x with Some y when y <> x -> find y | _ -> x
  in
  List.iter
    (fun (a, b) ->
      let ra = find a and rb = find b in
      if ra <> rb then
        if compare ra rb < 0 then Hashtbl.replace parent rb ra
        else Hashtbl.replace parent ra rb)
    d.copies;
  let re = Str.regexp "|[^|]*|" in
  fun s -> Str.global_substitute re (fun t -> find (Str.matched_string t)) s

(** The ground perm atoms of [hyps] and [goals] in positive (facts) and negative
    (targets) position. *)
let polar_atoms hyps goals =
  let d =
    {
      arrays = [];
      ints = [];
      uses_perm = false;
      perm_atoms = [];
      indices = [];
      copies = [];
      in_hyp = false;
      uses_pred = false;
    }
  in
  let facts = ref [] and targets = ref [] in
  let rec walk pos bound f =
    match f with
    | Perm (((DAt _ | DUpd _) as d1), ((DAt _ | DUpd _) as d2), l, h) ->
        if not (List.exists (fun k -> List.mem k bound) (snd (fv_form f))) then
          let a =
            (tr_d d bound d1, tr_d d bound d2, tr_t d bound l, tr_t d bound h)
          in
          if pos then facts := a :: !facts else targets := a :: !targets
    | Not a -> walk (not pos) bound a
    | And (a, b) | Or (a, b) ->
        walk pos bound a;
        walk pos bound b
    | Imp (a, b) ->
        walk (not pos) bound a;
        walk pos bound b
    | Iff (a, b) ->
        List.iter
          (fun p ->
            walk p bound a;
            walk p bound b)
          [ true; false ]
    | AllI (k, a) | ExI (k, a) -> walk pos (k :: bound) a
    | _ -> ()
  in
  List.iter (walk true []) hyps;
  List.iter (walk false []) goals;
  (!facts, !targets)

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

let chain_instances d hyps goals =
  let canon = canon_of d in
  let cn (a, b, l, h) = (canon a, canon b, canon l, canon h) in
  let facts, targets = polar_atoms hyps goals in
  let facts = List.sort_uniq compare (List.map cn facts) in
  let targets = List.sort_uniq compare (List.map cn targets) in
  let pair x y (a, b, _, _) = (a = x && b = y) || (a = y && b = x) in
  let related x z = List.exists (pair x z) facts in
  let arrs =
    List.sort_uniq compare
      (List.concat_map (fun (a, b, _, _) -> [ a; b ]) (facts @ targets))
  in
  (* an update term and an array in it (a swap is two updates) *)
  let upd_of u v =
    String.length u > 7 && String.sub u 0 7 = "(store " && contains u v
  in
  (* the graph of the arrays with the facts and updates as edges: the
     component of each array in the graph without v *)
  let component =
    let memo = Hashtbl.create 16 in
    fun v ->
      match Hashtbl.find_opt memo v with
      | Some c -> c
      | None ->
          let c = Hashtbl.create 16 in
          let rec visit root x =
            if x <> v && not (Hashtbl.mem c x) then (
              Hashtbl.replace c x root;
              List.iter
                (fun z ->
                  if z <> x && (related x z || upd_of x z || upd_of z x) then
                    visit root z)
                arrs)
          in
          List.iter (fun x -> visit x x) arrs;
          Hashtbl.replace memo v c;
          c
  in
  let connected v x y =
    match
      (Hashtbl.find_opt (component v) x, Hashtbl.find_opt (component v) y)
    with
    | Some a, Some b -> a = b
    | _ -> false
  in
  (* z is on a path from x to y that visits no array twice: no single array
     v separates z from both (Menger). Otherwise the way from x to y through
     z comes back to an array, and is not needed. All arrays are allowed if
     x and y are not connected: then a step of the way is none of the
     edges, but follows from equal elements (Eq). *)
  let between x y z =
    (not (connected "" x y))
    || List.for_all (fun v -> v = z || connected v z x || connected v z y) arrs
  in
  let eq_on a b l h =
    Printf.sprintf
      "(forall ((|@k| Int)) (=> (and (<= %s |@k|) (< |@k| %s)) (= (select %s \
       |@k|) (select %s |@k|))))"
      l h a b
  in
  let pm (a, b, l, h) = Printf.sprintf "(perm %s %s %s %s)" a b l h in
  let le a b = Printf.sprintf "(<= %s %s)" a b in
  let out = ref [] in
  let add x = out := x :: !out in
  let seen = Hashtbl.create 64 in
  let queue = Queue.create () in
  let push n =
    if not (Hashtbl.mem seen n) then (
      Hashtbl.add seen n ();
      Queue.add n queue)
  in
  List.iter push targets;
  let idx = List.sort_uniq compare d.indices in
  let pairs =
    List.concat_map
      (fun i ->
        List.filter_map (fun j -> if i < j then Some (i, j) else None) idx)
      idx
  in
  while not (Queue.is_empty queue) do
    let ((x, y, l, h) as n) = Queue.pop queue in
    (* (Eq) *)
    add (Printf.sprintf "(=> %s %s)" (eq_on x y l h) (pm n));
    (* (Swap), only between an array and an update term of it *)
    if x <> y && (upd_of x y || upd_of y x) then
      List.iter
        (fun (i, j) ->
          add
            (Printf.sprintf
               "(=> (and (<= %s %s) (< %s %s) (<= %s %s) (< %s %s) (= (select \
                %s %s) (select %s %s)) (= (select %s %s) (select %s %s)) \
                (forall ((|@k| Int)) (=> (and (<= %s |@k|) (< |@k| %s) (not (= \
                |@k| %s)) (not (= |@k| %s))) (= (select %s |@k|) (select %s \
                |@k|))))) %s)"
               l i i h l j j h x i y j x j y i l h i j x y (pm n)))
        pairs;
    if not (List.mem n facts) then (
      (* (Sym) *)
      let ns = (y, x, l, h) in
      add (Printf.sprintf "(=> %s %s)" (pm ns) (pm n));
      push ns;
      (* (Trans) through an array related to x or y by a fact *)
      List.iter
        (fun z ->
          if z <> x && z <> y && (related x z || related z y) && between x y z
          then (
            let n1 = (x, z, l, h) and n2 = (z, y, l, h) in
            add (Printf.sprintf "(=> (and %s %s) %s)" (pm n1) (pm n2) (pm n));
            push n1;
            push n2))
        arrs;
      (* (Cat), (Ext) to the right and to the left, with a middle bound of a
         fact about x and y *)
      let ms =
        List.sort_uniq compare
          (List.concat_map
             (fun ((_, _, fl, fh) as f) ->
               if pair x y f then [ fl; fh ] else [])
             facts)
        |> List.filter (fun m -> m <> l && m <> h)
      in
      List.iter
        (fun m ->
          let nl = (x, y, l, m) and nr = (x, y, m, h) in
          let lmh = le l m ^ " " ^ le m h in
          add
            (Printf.sprintf "(=> (and %s %s %s) %s)" lmh (pm nl) (pm nr) (pm n));
          add
            (Printf.sprintf "(=> (and %s %s %s) %s)" lmh (pm nl) (eq_on x y m h)
               (pm n));
          add
            (Printf.sprintf "(=> (and %s %s %s) %s)" lmh (eq_on x y l m) (pm nr)
               (pm n));
          push nl;
          push nr)
        ms)
  done;
  List.rev !out

(** Ground instances of (Wit) for the perm atoms of the hypotheses: only an
    assumed permutation can be eliminated. *)
let wit_instances atoms =
  List.map
    (fun (a, b, l, h) ->
      let pm = Printf.sprintf "(perm %s %s %s %s)" a b l h in
      let w = Printf.sprintf "(pw %s %s %s %s)" a b l h in
      let winv = Printf.sprintf "(pwinv %s %s %s %s)" a b l h in
      Printf.sprintf
        "(=> %s (forall ((|@i| Int)) (=> (and (<= %s |@i|) (< |@i| %s)) (and \
         (<= %s (select %s |@i|)) (< (select %s |@i|) %s) (= (select %s |@i|) \
         (select %s (select %s |@i|))) (= (select %s (select %s |@i|)) \
         |@i|)))))"
        pm l h l w w h a b w winv w)
    (List.sort_uniq compare atoms)

let query_text ?(theory = true) hyps goals =
  let d =
    {
      arrays = [];
      ints = [];
      uses_perm = false;
      perm_atoms = [];
      indices = [];
      copies = [];
      in_hyp = true;
      uses_pred = false;
    }
  in
  let hyp_forms = hyps and goal_forms = goals in
  let hs = List.map (tr_f d []) hyps in
  d.in_hyp <- false;
  let hyp_atoms = d.perm_atoms in
  let g =
    match goals with
    | [] -> "false"
    | gs -> "(or " ^ String.concat " " (List.map (tr_f d []) gs) ^ ")"
  in
  let b = Buffer.create 4096 in
  Buffer.add_string b (Printf.sprintf "(set-option :rlimit %d)\n" !rlimit);
  if d.uses_perm then (
    Buffer.add_string b perm_decl;
    Buffer.add_string b wit_decl);
  (* the predicates and, if the query uses one, the axioms *)
  if d.uses_pred then (
    List.iter
      (fun (r, n) ->
        Buffer.add_string b
          (Printf.sprintf "(declare-fun %s (%s) Bool)\n" (pred_sym r)
             (String.concat " " (List.init n (fun _ -> "Int")))))
      !predicates;
    Buffer.add_string b "; axioms of the input\n";
    List.iter
      (fun a ->
        Buffer.add_string b (Printf.sprintf "(assert %s)\n" (tr_f d [] a)))
      !axioms);
  List.iter
    (fun a ->
      Buffer.add_string b
        (Printf.sprintf "(declare-const %s (Array Int Int))\n" a))
    (List.rev d.arrays);
  List.iter
    (fun i -> Buffer.add_string b (Printf.sprintf "(declare-const %s Int)\n" i))
    (List.rev d.ints);
  List.iter (fun h -> Buffer.add_string b (Printf.sprintf "(assert %s)\n" h)) hs;
  if d.uses_perm && theory then (
    Buffer.add_string b
      "; instances of (Eq), (Sym), (Trans), (Cat), (Ext), (Swap) for the perm \
       atoms to prove\n";
    List.iter
      (fun i -> Buffer.add_string b (Printf.sprintf "(assert %s)\n" i))
      (chain_instances d hyp_forms goal_forms));
  if d.uses_perm && theory then (
    Buffer.add_string b
      "; instances of (Wit) for the perm atoms of the hypotheses\n";
    List.iter
      (fun i -> Buffer.add_string b (Printf.sprintf "(assert %s)\n" i))
      (wit_instances hyp_atoms));
  Buffer.add_string b (Printf.sprintf "(assert (not %s))\n(check-sat)\n" g);
  Buffer.contents b

(** The file of the query being solved, to be removed if the run is aborted. *)
let query_file : string option ref = ref None

let run_z3 text =
  let file = Filename.temp_file "qda" ".smt2" in
  query_file := Some file;
  let oc = open_out file in
  output_string oc text;
  close_out oc;
  (match !dump_dir with
  | Some dir ->
      let f = Filename.concat dir (Printf.sprintf "q%04d.smt2" !calls) in
      let oc = open_out f in
      output_string oc text;
      close_out oc
  | None -> ());
  let cmd =
    Printf.sprintf "%s -smt2 -st %s 2>&1" !z3_cmd (Filename.quote file)
  in
  let t0 = Unix.gettimeofday () in
  let ic = Unix.open_process_in cmd in
  let line = try input_line ic with End_of_file -> "" in
  let used = ref 0 in
  (* an error of Z3 is a warning (fatal in the tests: --fatal-warnings),
     on whatever line it stands; the query is valid only if the first line
     is unsat *)
  let error l =
    if String.starts_with ~prefix:"(error" (String.trim l) then
      Warn.report "z3: %s" (String.trim l)
  in
  (try
     while true do
       let l = input_line ic in
       error l;
       try
         Scanf.sscanf l " :rlimit-count %d" (fun n ->
             used := n;
             rlimit_used := !rlimit_used + n)
       with _ -> ()
     done
   with End_of_file -> ());
  (match String.trim line with
  | "sat" | "unsat" | "unknown" -> ()
  | answer -> Warn.report "z3: %s" (if answer = "" then "no answer" else answer));
  (* the query gave up at the limit *)
  if String.trim line = "unknown" && !used >= !rlimit * 9 / 10 then
    hit "--rlimit";
  note_max "rlimit of a query" !used;
  ignore (Unix.close_process_in ic);
  solver_time := !solver_time +. (Unix.gettimeofday () -. t0);
  Sys.remove file;
  query_file := None;
  String.trim line

(** [valid hyps goals]: is hyps |- goals (disjunctively) arithmetically valid?
    All formulas must be rigid and distributed. *)
let check3 text =
  match Hashtbl.find_opt cache text with
  | Some r ->
      incr cache_hits;
      r
  | None ->
      step ();
      incr calls;
      let r = run_z3 text in
      Hashtbl.replace cache text r;
      r

let check_text text = check3 text = "unsat"
let trace_fail = ref false

(** Canonical renaming of the state variables, so that the query text does not
    depend on the names of fresh variables (some Z3 versions behave differently
    on alpha-equivalent queries). The hypotheses are sorted by their text with
    all state variables erased, then the state variables are named S0, S1, ...
    in the order of their first occurrence. *)
let canonical (hyps : form list) (goals : form list) =
  let names f =
    List.filter_map
      (fun t -> match t.base with SV n -> Some n | Eps -> None)
      (st_occ_form f)
  in
  let all = List.concat_map names (goals @ hyps) |> List.sort_uniq compare in
  let erase f =
    string_of_form (subst_form ~st:(List.map (fun n -> (n, sv "_")) all) f)
  in
  let hyps =
    List.map (fun h -> (erase h, h)) hyps
    |> List.stable_sort (fun (a, _) (b, _) -> compare a b)
    |> List.map snd
  in
  let order =
    List.fold_left
      (fun acc n -> if List.mem n acc then acc else acc @ [ n ])
      []
      (List.concat_map names (goals @ hyps))
  in
  let ren = List.mapi (fun i n -> (n, sv ("S" ^ string_of_int i))) order in
  (List.map (subst_form ~st:ren) hyps, List.map (subst_form ~st:ren) goals)

let rec valid (hyps : form list) (goals : form list) : bool =
  let r =
    let hyps', goals' = canonical hyps goals in
    valid_ hyps' goals'
  in
  if !trace_fail && not r then
    Printf.eprintf "[smt not proved] goal: %s\n%!"
      (String.concat " | " (List.map string_of_form goals));
  r

(* The theory of Perm on demand. A query with Perm is sent once, with the
   axioms of Perm, the instances of Corollary C.3 for the perm atoms to
   prove (chain_instances) and the instances of (Wit) for the perm atoms of
   the hypotheses. A goal that is a conjunction of conjuncts with and
   without Perm is split (a conjunction is valid iff every conjunct is): the
   conjuncts without Perm are first sent without the theory (perm
   uninterpreted, which is sound: fewer axioms), since the axioms distract
   the solver from them (sortedness in QSORT), and then with it. *)
and valid_ (hyps : form list) (goals : form list) : bool =
  try
    match mixed_split goals with
    | Some (with_p, without_p) ->
        List.for_all
          (fun f ->
            check_text (query_text ~theory:false hyps [ f ])
            || check_text (query_text hyps [ f ]))
          without_p
        && valid_ hyps [ conj with_p ]
    | None when List.length goals > 1 ->
        (* a disjunction: as one query; the split of a goal with and without
           Perm needs it alone *)
        check_text (query_text hyps goals)
        || List.exists
             (fun g -> mixed_split [ g ] <> None && valid_ hyps [ g ])
             goals
    | None -> check_text (query_text hyps goals)
  with Untranslatable m -> untranslatable m

and mixed_split goals =
  match goals with
  | [ g ] ->
      let rec conjs = function And (a, b) -> conjs a @ conjs b | f -> [ f ] in
      let rec has_perm = function
        | Perm _ -> true
        | Not a | AllI (_, a) | ExI (_, a) -> has_perm a
        | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) ->
            has_perm a || has_perm b
        | _ -> false
      in
      let with_p, without_p = List.partition has_perm (conjs g) in
      if with_p <> [] && without_p <> [] then Some (with_p, without_p) else None
  | _ -> None

(** A quick check (for deciding branches): without the theory of Perm; "not
    proved" is always a safe answer. *)
let valid_quick (hyps : form list) (goals : form list) : bool =
  let hyps, goals = canonical hyps goals in
  try check_text (query_text ~theory:false hyps goals)
  with Untranslatable m -> untranslatable m
