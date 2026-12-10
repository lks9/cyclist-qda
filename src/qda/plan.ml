(* Planning: what the assertions say about the loops of the program.

   The assertions are arbitrary QDA formulas. The planner reads them for
   loop invariants and exit assertions, as in the thesis [3, Chapter 10]:
   for an assertion

     A -> ... [w.$*.0] I        (I at the start of every iteration)
     A -> ... [w.#] R           (R at the return of the frame)

   (the iterations of a frame of G are the frames s.$* of a procedure G
   whose last line repeats or calls G, Sect. 3 of [1])

   where A fixes the procedure F of the frame (&tar == F) and w
   leads through call lines (and iterations) into a frame of a procedure G
   with a loop, the record for (A, w) gets the invariant I and the exit
   assertion R. A binder exists<0> e. (or forall[0] e.) directly at the frame
   names its entry; in the record, e is replaced by the entry _z.0 of a free
   frame _z. Other free state variables (such as an entry "old" of an outer
   frame) remain parameters of the record; for one bound by a binder on
   the way, the record keeps its shape (the procedure of the binder's
   frame and the letter it names), which Logic uses to instantiate it.

   From a record, Logic builds the loop lemmas and the basic dependent
   assertions they need. Nothing here is trusted: a wrong plan only makes a
   proof fail.

   References [n] are those of src/qda/README.md. *)

open Ast
open Program

type record = {
  rname : string;  (** the assertion that gave the invariant *)
  g : proc;  (** the procedure with the loop *)
  step : rel;  (** the next iteration: $ *)
  inv : form;  (** I, with the entry of the frame as _z.0 *)
  chi : form;
      (** I /\ frame equations: the invariant used, at the entry x.0 of an
          iteration x, with @x tar = G *)
  ret : form option;  (** R /\ frame equations, with the entry as _z.0 *)
  ret_name : string option;
  params : string list;  (** free state variables other than _z *)
  shapes : (string * (int * letter)) list;
      (** for a parameter bound by a binder of the assertion: the procedure
          of the frame the binder is in, and the letter it names in that
          frame (L 0 for its entry). Only a state of this shape can be a
          useful value of the parameter. *)
  variants : term list;
  frame : bool;
      (** the invariant is about the frames of the iterations ([w.$*] psi):
          chi at the frame x, not at its entry x.0 *)
  hyps : form list;
      (** the hypotheses about the frames below of the assertion's
          antecedent ([alpha] phi), at the frame of G: [beta] phi with beta
          the derivative of alpha by the path to it (as [$*.1] at the frame
          of INSERT from [1.$*.1.$*.1] at SORT, examples/qda/libraries/adt_sort.qda) *)
}

let zv = "_z"
let z_entry = { base = SV zv; path = [ L 0 ] }

(* ------------------------------------------------------------------------- *)
(* Program structure                                                         *)
(* ------------------------------------------------------------------------- *)

(** The procedure called at line i; a repeat calls the procedure itself. *)
let callee_id (p : proc) i =
  match stmt_at p i with
  | Some (Call (h, _)) -> Some h
  | Some Repeat -> Some p.id
  | _ -> None

let callee prog p i =
  match callee_id p i with Some h when declared prog h -> Some (find_proc prog h) | _ -> None

(** The call lines of p with their callees (a repeat calls p itself), in
    the order of the lines. *)
let call_lines (p : proc) : (int * int) list =
  List.filter_map (fun i -> Option.map (fun h -> (i, h)) (callee_id p i)) (List.init (n_of p) Fun.id)

(** p has no lines (unknown code). *)
let empty (p : proc) = n_of p = 0

(** A procedure loops if its last line is a repeat. *)
let loops (p : proc) = n_of p >= 1 && p.body.(n_of p - 1) = Repeat

(** The frames of p iterate if its last line repeats or calls p itself:
    the iterations of a frame s are s.$* (Sect. 3 of [1]). *)
let iterates (p : proc) = n_of p >= 1 && callee_id p (n_of p - 1) = Some p.id

(** [r] names the next iteration of a frame of p: $. *)
let is_step (p : proc) r = iterates p && r = RDollar

(** The lines at which an iteration may end: the ifs. *)
let exit_lines (p : proc) =
  List.filter_map (fun i -> match p.body.(i) with IfRet c -> Some (i, c) | _ -> None) (List.init (n_of p) Fun.id)

(** Parameters that keep their value in every iteration: not assigned and
    not passed by reference (and, for a recursive call, passed as the same
    parameter). *)
let kept_params (p : proc) =
  let same_place y =
    match p.body.(n_of p - 1) with
    | Call (_, args) -> ( match List.nth_opt args (Option.value ~default:(-1) (List.find_index (( = ) y) p.params)) with Some (ByVal y') -> y' = y | _ -> false)
    | _ -> true
  in
  List.filter
    (fun y ->
      same_place y
      && Array.for_all
           (function
             | Assign (x, _, _) -> x <> y
             | Call (_, args) -> not (List.mem (ByRef y) args)
             | _ -> true)
           p.body)
    p.params

(* the program variables of the current state (not under @) *)
let rec cur_vars_t acc = function
  | Var (x, i) -> cur_vars_t (if List.mem x acc then acc else x :: acc) i
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> cur_vars_t (cur_vars_t acc a) b
  | Neg a | Abs a -> cur_vars_t acc a
  | Cond f -> cur_vars_f acc f
  | Ite (f, a, b) -> cur_vars_t (cur_vars_t (cur_vars_f acc f) a) b
  | Sel (d, i) -> cur_vars_t (cur_vars_d acc d) i
  | _ -> acc

and cur_vars_d acc = function
  | DCur x -> if List.mem x acc then acc else x :: acc
  | DAt _ -> acc
  | DUpd (d, i, v) -> cur_vars_t (cur_vars_t (cur_vars_d acc d) i) v

and cur_vars_f acc = function
  | Cmp (_, a, b) -> cur_vars_t (cur_vars_t acc a) b
  | Not g | ExI (_, g) | AllI (_, g) -> cur_vars_f acc g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> cur_vars_f (cur_vars_f acc a) b
  | Perm (a, b, l, h) -> cur_vars_t (cur_vars_t (cur_vars_d (cur_vars_d acc a) b) l) h
  | Pred (_, ts) -> List.fold_left cur_vars_t acc ts
  | _ -> acc

(* the program variable x (a scalar) replaced by e in a program term or condition *)
let rec subst_var_t x e = function
  | Var (y, Num 0) when y = x -> e
  | Var (y, i) -> Var (y, subst_var_t x e i)
  | Add (a, b) -> Add (subst_var_t x e a, subst_var_t x e b)
  | Sub (a, b) -> Sub (subst_var_t x e a, subst_var_t x e b)
  | Mul (a, b) -> Mul (subst_var_t x e a, subst_var_t x e b)
  | Div (a, b) -> Div (subst_var_t x e a, subst_var_t x e b)
  | Mod (a, b) -> Mod (subst_var_t x e a, subst_var_t x e b)
  | Neg a -> Neg (subst_var_t x e a)
  | Abs a -> Abs (subst_var_t x e a)
  | Cond c -> Cond (subst_var_f x e c)
  | Ite (c, a, b) -> Ite (subst_var_f x e c, subst_var_t x e a, subst_var_t x e b)
  | t -> t

and subst_var_f x e = function
  | Cmp (op, a, b) -> Cmp (op, subst_var_t x e a, subst_var_t x e b)
  | Not c -> Not (subst_var_f x e c)
  | And (a, b) -> And (subst_var_f x e a, subst_var_f x e b)
  | Or (a, b) -> Or (subst_var_f x e a, subst_var_f x e b)
  | Imp (a, b) -> Imp (subst_var_f x e a, subst_var_f x e b)
  | Iff (a, b) -> Iff (subst_var_f x e a, subst_var_f x e b)
  | c -> c

(** The condition c of "if c return" in line i in terms of the values at
    the entry: the assignments x = e (to a scalar, before line i, with no
    other assignment to x in between) are substituted backwards. *)
let at_entry (p : proc) i c =
  let rec back j c =
    if j < 0 then c
    else
      match p.body.(j) with
      | Assign (x, Num 0, e) -> back (j - 1) (subst_var_f x e c)
      | Assign (x, _, _) when List.mem x (vars_f [] c) -> c
      | _ -> back (j - 1) c
  in
  back (i - 1) c

(** Candidate variants from the exit conditions. A loop (or call) that
    does not exit at "if a <= b return" or "if a < b return" has a > b or
    a >= b, so 0 <= a - b holds where the variant is needed, and b - a is
    negative there: only a - b is a candidate (the variant needs to be
    non-negative only at the entries of iterations that continue). At
    "if a == b return" the bound may be approached from either side: a - b
    and b - a. *)
let variants (p : proc) =
  let cands =
    List.concat_map
      (fun (_, c) ->
        match c with
        | Cmp ((Le | Lt), a, b) -> [ Sub (a, b) ]
        | Cmp (Eq, a, b) -> [ Sub (a, b); Sub (b, a) ]
        | _ -> [])
      (List.map (fun (i, c) -> (i, at_entry p i c)) (exit_lines p))
  in
  List.fold_left (fun acc t -> if List.mem t acc then acc else acc @ [ t ]) [] (List.map simp_t cands)

(* ------------------------------------------------------------------------- *)
(* Reading the assertions                                                    *)
(* ------------------------------------------------------------------------- *)

(** A step of a path: a letter, # or $ ([I]), or its iteration ([IStar]). *)
type item = I of rel | IStar of rel

let rec items = function
  | (RLet _ | RHash | RDollar) as r -> Some [ I r ]
  | REps -> Some []
  | RStar ((RLet _ | RDollar) as a) -> Some [ IStar a ]
  | RSeq (a, b) -> ( match (items a, items b) with Some x, Some y -> Some (x @ y) | _ -> None)
  | _ -> None

let string_of_items l = String.concat "." (List.map (function I a -> string_of_rel a | IStar a -> string_of_rel a ^ "*") l)

(* The derivative of a relation by a letter (Brzozowski): the words v with
   a.v in the relation. A letter is a line (RLet), or $ (RDollar) for the
   next iteration as the items of a path name it. *)
let rec nullable = function
  | REps -> true
  | RStar _ -> true
  | RSeq (a, b) -> nullable a && nullable b
  | RAlt (a, b) -> nullable a || nullable b
  | _ -> false

let rec simp_rel = function
  | RSeq (a, b) -> ( match (simp_rel a, simp_rel b) with REmpty, _ | _, REmpty -> REmpty | REps, b' -> b' | a', REps -> a' | a', b' -> RSeq (a', b'))
  | RAlt (a, b) -> ( match (simp_rel a, simp_rel b) with REmpty, b' -> b' | a', REmpty -> a' | a', b' when a' = b' -> a' | a', b' -> RAlt (a', b'))
  | RStar a -> ( match simp_rel a with REmpty | REps -> REps | a' -> RStar a')
  | r -> r

let rec deriv (c : rel) r =
  simp_rel
    (match r with
    | REps | REmpty | RMeta _ -> REmpty
    | RLet _ | RDollar | RHash -> if r = c then REps else REmpty
    | RAny -> if c = RDollar then REmpty else REps (* $ is also a letter of any, but not named as such *)
    | RInner -> REmpty
    | RSeq (a, b) -> if nullable a then RAlt (RSeq (deriv c a, b), deriv c b) else RSeq (deriv c a, b)
    | RAlt (a, b) -> RAlt (deriv c a, deriv c b)
    | RStar a -> RSeq (deriv c a, r))

(* the derivative by the items of a path (an item a* : by any number of a,
   if that is a fixpoint after at most two steps), None if unknown *)
let deriv_items r items =
  List.fold_left
    (fun acc it ->
      match (acc, it) with
      | None, _ -> None
      | Some r, I a -> Some (deriv a r)
      | Some r, IStar a ->
          let r1 = simp_rel (RAlt (r, deriv a r)) in
          if r1 = r then Some r else
            let r2 = simp_rel (RAlt (r1, deriv a r1)) in
            if r2 = r1 then Some r1 else None)
    (Some r) items

(** The hypotheses about the frames below of an antecedent: its conjuncts
    [alpha] phi. *)
let frame_hyps_of_ante (a : form) =
  let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
  List.filter_map (function Box (r, phi) -> Some (r, phi) | _ -> None) (conjs a)

(** The procedure F of a precondition: a conjunct &tar == F of A. *)
let rec pre_proc (a : form) =
  match a with
  | Cmp (Eq, Tar, Num n) | Cmp (Eq, Num n, Tar) -> Some n
  | And (x, y) -> ( match pre_proc x with Some n -> Some n | None -> pre_proc y)
  | _ -> None

type found = {
  key : string;
  fproc : proc;
  entry : string option;
  binders : (string * (int * letter)) list;  (** the binders passed on the way *)
  fpath : item list;
  what : [ `Inv of rel * form | `InvF of rel * form | `Ret of form ];
}

(** Walk the conclusion of an assertion through the frames. [bs] collects
    the binders passed on the way, with the procedure of their frame and the
    letter they name. *)
let rec walk ?(bs = []) prog (p : proc) entry path (f : form) acc =
  let walk = walk ~bs in
  match f with
  | ExB (RLet (L 0), x, b) | AllB (RLet (L 0), x, b) -> walk_b ((x, (p.id, L 0)) :: bs) prog p (Some x) path b acc
  | ExB (RLet a, x, b) | AllB (RLet a, x, b) -> walk_b ((x, (p.id, a)) :: bs) prog p entry path b acc
  | And (a, b) -> walk prog p entry path b (walk prog p entry path a acc)
  | Box (r, b) | Dia (r, b) -> (
      match items r with
      | None -> acc
      | Some its ->
          let rec go p entry path its =
            match its with
            | [ IStar a; I (RLet (L 0)) ] when is_step p a ->
                { key = string_of_items path; fproc = p; entry; binders = bs; fpath = path; what = `Inv (a, b) } :: acc
            (* an invariant of the frames of the iterations (Lemma 8.1 with
               chi := tar = G /\ psi) *)
            | [ IStar a ] when is_step p a && iterates p ->
                { key = string_of_items path; fproc = p; entry; binders = bs; fpath = path; what = `InvF (a, b) } :: acc
            | [ I RHash ] -> { key = string_of_items path; fproc = p; entry; binders = bs; fpath = path; what = `Ret b } :: acc
            | [] -> walk prog p entry path b acc
            | I (RLet (L i)) :: rest -> (
                match callee prog p i with
                | Some q -> go q None (path @ [ I (RLet (L i)) ]) rest
                | None -> acc)
            | I RDollar :: rest when iterates p -> go p None (path @ [ I RDollar ]) rest
            | IStar a :: rest when is_step p a -> go p None (path @ [ IStar a ]) rest
            | _ -> acc
          in
          go p entry path its)
  | _ -> acc

and walk_b bs = walk ~bs

let strip_tar f =
  let rec mentions_tar_t = function
    | Tar | LocTar _ -> true
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> mentions_tar_t a || mentions_tar_t b
    | Neg a | Abs a -> mentions_tar_t a
    | _ -> false
  in
  let keep = function Cmp (_, a, b) -> not (mentions_tar_t a || mentions_tar_t b) | _ -> true in
  let rec conjs = function And (a, b) -> conjs a @ conjs b | Tru -> [] | g -> [ g ] in
  conj (List.filter keep (conjs f))

(** A variant assertion: A -> B where A fixes the procedure G (&tar == G)
    and a conjunct of B is exists<0> s. [r](t < @s t), where r is $.0 (the next iteration of a
    loop of G) or i.0 (a recursive call of G at line i). It is an ordinary
    assertion and is proved as such; the term t is the first variant
    candidate for G (the termination proof shows 0 <= t where it needs it). *)
let variant_of (prog : program) (f : form) : (int * term) option =
  match f with
  | Imp (a, b) -> (
      match pre_proc a with
      | Some gid when declared prog gid ->
          let p = find_proc prog gid in
          let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
          List.find_map
            (function
              | ExB (RLet (L 0), x, Box (r, Cmp (Lt, t, t'))) ->
                  let sx = { base = SV x; path = [] } in
                  let rel_ok =
                    match items r with
                    | Some [ I a; I (RLet (L 0)) ] when is_step p a -> true
                    | Some [ I (RLet (L i)); I (RLet (L 0)) ] -> callee_id p i = Some gid
                    | _ -> false
                  in
                  if rel_ok && t <> t' && simp_t (dist_t sx t) = simp_t (dist_t sx t') then Some (gid, simp_t t) else None
              | _ -> None)
            (conjs b)
      | _ -> None)
  | _ -> None

let variant_hints (prog : program) (goals : Parse.goal list) : (int * term) list =
  List.filter_map (fun (g : Parse.goal) -> variant_of prog g.gform) goals

(** The variant candidates of a procedure: the variants of the variant
    assertions, then those from the exit conditions. *)
let candidates prog goals (p : proc) =
  let hinted = List.filter_map (fun (gid, t) -> if gid = p.id then Some t else None) (variant_hints prog goals) in
  List.fold_left (fun acc t -> if List.mem t acc then acc else acc @ [ t ]) [] (hinted @ variants p)

let records (prog : program) (goals : Parse.goal list) : record list =
  let found =
    List.concat_map
      (fun (g : Parse.goal) ->
        match g.gform with
        | Imp (a, b) -> (
            match pre_proc a with
            | Some fid when declared prog fid ->
                walk prog (find_proc prog fid) None [] b []
                |> List.map (fun x -> (g.gname, string_of_form (canon_f a) ^ "|", frame_hyps_of_ante a, x))
            | _ -> [])
        | _ -> [])
      goals
  in
  (* the hypotheses at the frame at the end of the path *)
  let hyps_at fhs path =
    List.filter_map (fun (r, phi) -> match deriv_items r path with Some r' when r' <> REmpty -> Some (Box (r', phi)) | _ -> None) fhs
  in
  let entry_subst entry f = match entry with Some e -> subst_form ~st:[ (e, z_entry) ] f | None -> f in
  List.filter_map
    (fun (name, prefix, fhs, x) ->
      match x.what with
      | `Ret _ -> None
      | `InvF (step, psi) ->
          let g = x.fproc in
          let chi = entry_subst x.entry psi in
          let params = List.filter (fun v -> v <> zv) (fst (fv_form chi)) |> List.sort_uniq compare in
          let shapes = List.filter_map (fun v -> Option.map (fun sh -> (v, sh)) (List.assoc_opt v x.binders)) params in
          Some { rname = name; g; step; inv = chi; chi; ret = None; ret_name = None; params; shapes; variants = candidates prog goals g; frame = true; hyps = hyps_at fhs x.fpath }
      | `Inv (step, i) ->
          let g = x.fproc in
          let inv = entry_subst x.entry i in
          let ret =
            List.find_map
              (fun (n, pre, _, y) ->
                match y.what with
                | `Ret r when pre = prefix && y.key = x.key && y.fproc.id = g.id -> Some (n, strip_tar (entry_subst y.entry r))
                | _ -> None)
              found
          in
          (* for a recursion: R at the return of the caller, if g is called
             in the caller's last line and R is about the variables
             passed by reference to the parameters of the same name (R' :=
             post SORT for SORT_LOOP in Sect. 8.3 of [1]) *)
          let caller_ret () =
            match List.rev x.fpath with
            | I (RLet (L i)) :: rpath when not (loops x.fproc) ->
                let parent = List.rev rpath in
                List.find_map
                  (fun (n, pre, _, y) ->
                    match y.what with
                    | `Ret r when pre = prefix && y.fpath = parent ->
                        let q = y.fproc in
                        let tail = i + 1 = n_of q in
                        let refs = match q.body.(i) with Call (h, args) when h = g.id -> List.filteri (fun k a -> match (a, List.nth_opt g.params k) with ByRef y, Some py -> y = py | _ -> false) args |> List.map arg_var | _ -> [] in
                        if tail && List.for_all (fun v -> List.mem v refs) (cur_vars_f [] r) then Some (n, strip_tar r) else None
                    | _ -> None)
                  found
            | _ -> None
          in
          let ret = match ret with Some r -> Some r | None -> caller_ret () in
          let ret_name, ret =
            match ret with
            | Some (n, r) -> (Some n, Some r)
            | None -> (
                (* the default: the invariant and the exit condition, if the
                   loop exits only at line 0 *)
                match exit_lines g with
                | [ (0, c) ] when loops g -> (None, Some (strip_tar (And (inv, c))))
                | _ -> (None, None))
          in
          let frames = List.map (fun y -> eq (Var (y, Num 0)) (AtT (z_entry, Var (y, Num 0)))) (kept_params g) in
          let chi = conj (strip_tar inv :: frames) in
          (* for a loop, the kept parameters have their entry values at
             the return, too (the repeat passes them by reference, so they
             follow from the return of the last iteration); for a tail
             recursion they are passed by value and the return has R only *)
          let ret = if loops g then Option.map (fun r -> conj (r :: frames)) ret else ret in
          let params =
            List.filter (fun v -> v <> zv) (fst (fv_form chi) @ match ret with Some r -> fst (fv_form r) | None -> [])
            |> List.sort_uniq compare
          in
          let shapes = List.filter_map (fun v -> Option.map (fun sh -> (v, sh)) (List.assoc_opt v x.binders)) params in
          Some { rname = name; g; step; inv; chi; ret; ret_name; params; shapes; variants = candidates prog goals g; frame = false; hyps = hyps_at fhs x.fpath })
    found

(* ------------------------------------------------------------------------- *)
(* The order of the proofs                                                   *)
(* ------------------------------------------------------------------------- *)

(** Body specifications: an assertion or assumption
      &tar == F /\ <0>pre /\ R_1 /\ ... /\ R_k -> psi,
      R_j = exists<0> e. [any*](&tar == G_j /\ <0>c_j -> psi_j)
    is the body (D) of the recursion scheme for F (Sect. 8.2 of [1]) with
    hypotheses at the frames inside: a frame of F keeps the contract
    &tar == F /\ <0>pre -> psi if every frame of G_j inside it that c_j
    admits (c_j is about the entry e of the frame of F) keeps its own. For
    unknown code (extern F) it is all that is known of the body; F may then
    call G_j back. *)
type rely = { rg : int; re : string; rr : rel; rga : form; rc : form; rpsi : form }

type body_spec = { bproc : int; bform : form; bpre : form; bpsi : form; brelies : rely list }

let body_spec_of (prog : program) (f : form) : body_spec option =
  match f with
  | Imp (a, psi) -> (
      let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
      let plain = function Dia (RLet (L 0), _) | Cmp (Eq, (Tar | Num _), (Tar | Num _)) -> true | _ -> false in
      (* R_j over all frames below (any* ), or, for a procedure without a
         body (unknown code), over its calls of G_j by a path (as
         [1.$*.1], examples/qda/libraries/fold_range.qda) *)
      let unknown = match pre_proc a with Some fid -> not (Program.declared prog fid) | None -> false in
      let rely = function
        | ExB (RLet (L 0), e, Box (r, Imp (ga, rpsi))) when r = RStar RAny || unknown -> (
            match pre_proc ga with
            | Some g when List.for_all plain (conjs ga) ->
                let cs = List.filter_map (function Dia (RLet (L 0), c) -> Some c | _ -> None) (conjs ga) in
                Some { rg = g; re = e; rr = r; rga = ga; rc = conj cs; rpsi }
            | _ -> None)
        | Box (r, Imp (ga, rpsi)) when r <> RStar RAny && unknown -> (
            match pre_proc ga with
            | Some g when List.for_all plain (conjs ga) ->
                let cs = List.filter_map (function Dia (RLet (L 0), c) -> Some c | _ -> None) (conjs ga) in
                Some { rg = g; re = "_no_entry"; rr = r; rga = ga; rc = conj cs; rpsi }
            | _ -> None)
        | _ -> None
      in
      let cs = conjs a in
      let relies = List.filter_map rely cs in
      let pres = List.filter_map (function Dia (RLet (L 0), b) -> Some b | _ -> None) cs in
      match pre_proc a with
      | Some fid when relies <> [] && List.for_all (fun c -> plain c || rely c <> None) cs ->
          Some { bproc = fid; bform = f; bpre = conj pres; bpsi = psi; brelies = relies }
      | _ -> None)
  | _ -> None

(** The edges of the call graph through unknown code: the procedures that
    the body specifications of the input let their procedure call. *)
let rely_edges (prog : program) (goals : Parse.goal list) : (int * int) list =
  List.concat_map
    (fun (g : Parse.goal) -> match body_spec_of prog g.gform with Some b -> List.map (fun r -> (b.bproc, r.rg)) b.brelies | None -> [])
    goals

(** The procedures called by [p] (declared ones; a repeat is a call of p
    itself, unless [repeat] is false). *)
let callees ?(repeat = true) (prog : program) (edges : (int * int) list) (p : Program.proc) =
  List.concat_map
    (fun i ->
      match Program.stmt_at p i with
      | Some (Program.Call (h, _)) when Program.declared prog h || List.mem_assoc h edges -> [ h ]
      | Some Program.Repeat when repeat -> [ p.id ]
      | _ -> [])
    (List.init (Program.n_of p) Fun.id)
  @ List.filter_map (fun (f, g) -> if f = p.id then Some g else None) edges

(** The procedures reachable from [fid] by calls. *)
let reachable ?repeat (prog : program) (edges : (int * int) list) fid =
  let rec go seen = function
    | [] -> seen
    | h :: rest -> if List.mem h seen then go seen rest else go (h :: seen) (callees ?repeat prog edges (Program.find_proc prog h) @ rest)
  in
  go [] (callees ?repeat prog edges (Program.find_proc prog fid))

(** Does [f] speak about all iterations or repeated calls (a box over a
    relation with a star, as in [$*.0] chi)? A diamond over such a
    relation (some iteration reaches a state) is a contract. *)
let rec about_iterations (f : form) =
  (* any* is about all frames below, a contract (doc/strategy.md, "Frames
     below a frame"), not about the iterations *)
  let rec star = function RStar RAny -> false | RStar _ -> true | RSeq (a, b) | RAlt (a, b) -> star a || star b | _ -> false in
  match f with
  | Box (r, g) | AllB (r, _, g) -> star r || about_iterations g
  | Dia (_, g) | ExB (_, _, g) -> about_iterations g
  | Not g | At (_, g) | ExI (_, g) | AllI (_, g) -> about_iterations g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> about_iterations a || about_iterations b
  | _ -> false

(** The level of a procedure in the call graph: a procedure comes after the
    procedures it calls (through loop-free procedures; recursion ignored). *)
let level_of (prog : program) (edges : (int * int) list) =
  let reach (p : Program.proc) =
    List.filter_map
      (fun i ->
        match callee prog p i with
        | Some (q : Program.proc) -> Some q.id
        | None -> (
            (* a call of unknown code with a body specification *)
            match Program.stmt_at p i with Some (Program.Call (h, _)) when List.mem_assoc h edges -> Some h | _ -> None))
      (List.init (Program.n_of p) Fun.id)
    (* the procedures that it may call back *)
    @ List.filter_map (fun (f, g) -> if f = p.id then Some g else None) edges
  in
  (* the strongly connected components of the call graph (Tarjan): a
     component (a recursion) has the level 1 + the highest level of the
     components it calls, 0 without calls; within a component the
     procedures come in the order in which the depth-first search finishes
     them (a callee before its caller, the back edge of the cycle
     ignored) *)
  let index = Hashtbl.create 8 and low = Hashtbl.create 8 and on_stack = Hashtbl.create 8 and fin = Hashtbl.create 8 in
  let stack = ref [] and counter = ref 0 and finished = ref 0 and comp = Hashtbl.create 8 and ncomp = ref 0 in
  let rec strong (p : Program.proc) =
    Hashtbl.replace index p.id !counter;
    Hashtbl.replace low p.id !counter;
    incr counter;
    stack := p.id :: !stack;
    Hashtbl.replace on_stack p.id ();
    List.iter
      (fun h ->
        if not (Hashtbl.mem index h) then (
          strong (Program.find_proc prog h);
          Hashtbl.replace low p.id (min (Hashtbl.find low p.id) (Hashtbl.find low h)))
        else if Hashtbl.mem on_stack h then Hashtbl.replace low p.id (min (Hashtbl.find low p.id) (Hashtbl.find index h)))
      (reach p);
    Hashtbl.replace fin p.id !finished;
    incr finished;
    if Hashtbl.find low p.id = Hashtbl.find index p.id then (
      let rec pop () =
        match !stack with
        | h :: rest ->
            stack := rest;
            Hashtbl.remove on_stack h;
            Hashtbl.replace comp h !ncomp;
            if h <> p.id then pop ()
        | [] -> ()
      in
      pop ();
      incr ncomp)
  in
  let clevel = Hashtbl.create 8 in
  (* the components are a DAG: this ends *)
  let rec level_c c =
    match Hashtbl.find_opt clevel c with
    | Some l -> l
    | None ->
        let members = Hashtbl.fold (fun h c' acc -> if c' = c then h :: acc else acc) comp [] in
        let l =
          1
          + List.fold_left
              (fun acc h ->
                List.fold_left
                  (fun a h' -> match Hashtbl.find_opt comp h' with Some c' when c' <> c -> max a (level_c c') | _ -> a)
                  acc
                  (reach (Program.find_proc prog h)))
              (-1) members
        in
        Hashtbl.replace clevel c l;
        l
  in
  fun (p : Program.proc) ->
    if not (Hashtbl.mem index p.id) then strong p;
    (level_c (Hashtbl.find comp p.id), Hashtbl.find fin p.id)


(** The order of the proofs: the loop records and the assertions (not the
    assumptions), each after the procedures it calls (by the levels of the
    call graph, [edges] the calls through unknown code), the variant
    assertions of a procedure first, body specifications before the other
    assertions about the procedures on a cycle with them. *)
let schedule (prog : program) (edges : (int * int) list) (recs : record list) (goals : Parse.goal list) =
  let lvl = level_of prog edges in
  let is_variant (g : Parse.goal) = variant_of prog g.gform <> None in
  (* a body specification is proved before the other assertions about the
     procedures on a cycle with its procedure: they use it *)
  let specified = List.filter_map (fun (g : Parse.goal) -> Option.map (fun b -> b.bproc) (body_spec_of prog g.gform)) goals in
  let on_cycle_with f h = h = f || (List.mem h (reachable prog edges f) && List.mem f (reachable prog edges h)) in
  let goal_level (g : Parse.goal) =
    match g.gform with
    | Imp (a, _) -> (
        match pre_proc a with
        | Some f when Program.declared prog f || List.mem_assoc f edges ->
            let l = lvl (Program.find_proc prog f) in
            (* the assertions about a procedure with a body specification
               on a cycle last: they may need no recursion once the others
               are proved *)
            let on_cycle = List.exists (fun h -> h <> f && List.mem f (reachable prog edges h)) (reachable prog edges f) in
            if body_spec_of prog g.gform <> None then (0, l)
            else if List.mem_assoc f edges && on_cycle then (2, l)
            else if List.exists (on_cycle_with f) specified then (1, l)
            else (0, l)
        | _ -> (3, (0, 0)))
    | _ -> (3, (0, 0))
  in
  (* an invariant of the frames of the iterations (record.frame)
     follows from the contracts of its procedure: its record comes after
     the other assertions of the procedure, and the assertion it comes from
     after it *)
  let frame_rec (g : Parse.goal) = List.exists (fun (r : record) -> r.frame && r.rname = g.gname) recs in
  let items =
    List.map (fun (r : record) -> (((0, lvl r.g), if r.frame then 2 else 0), `Rec r)) recs
    @ List.map (fun g -> ((goal_level g, if is_variant g then -1 else if frame_rec g then 3 else 1), `Goal g)) goals
  in
  List.map snd (List.stable_sort (fun (a, _) (b, _) -> compare a b) items)

(** q reaches itself by calls (a loop or a recursion). *)
let recursive prog (q : proc) =
  let rec go seen = function
    | [] -> false
    | (h : proc) :: rest ->
        let cs = List.filter_map (fun (i, _) -> callee prog h i) (call_lines h) in
        if List.exists (fun (c : proc) -> c.id = q.id) cs then true
        else
          let cs = List.filter (fun (c : proc) -> not (List.mem c.id seen)) cs in
          go (List.map (fun (c : proc) -> c.id) cs @ seen) (cs @ rest)
  in
  loops q || go [ q.id ] [ q ]

(** The procedures called inside p, transitively (not into unknown code). *)
let called_inside prog (p : proc) =
  let callees (p : proc) = List.map snd (call_lines p) in
  let rec go seen = function
    | [] -> seen
    | h :: rest when List.mem h seen -> go seen rest
    | h :: rest -> go (h :: seen) ((if declared prog h then callees (find_proc prog h) else []) @ rest)
  in
  go [] (callees p)

(** The call sites of q into a recursion group: the paths of calls to a
    procedure with [stop] through the procedures of [through]. *)
let call_paths prog ~stop ~through (q : proc) =
  let rec paths_from (q : proc) seen =
    List.concat_map
      (fun (i, h) ->
        if stop h then [ [ i ] ]
        else if List.mem h through && not (List.mem h seen) then List.map (fun path -> i :: path) (paths_from (find_proc prog h) (h :: seen))
        else [])
      (call_lines q)
  in
  paths_from q []
