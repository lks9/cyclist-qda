(* Planning: what the assertions say about the loops of the program.

   The assertions are arbitrary QDA formulas. The planner reads them for
   loop invariants and exit assertions, as in the thesis [3, Chapter 10]:
   for an assertion

     A -> ... [w.$*.0] I        (I at the start of every iteration)
     A -> ... [w.#] R           (R at the return of the frame)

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
  step : letter;  (** the letter of the next iteration: $, or c for a recursive call in line c *)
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
}

let zv = "_z"
let z_entry = { base = SV zv; path = [ L 0 ] }

(* ------------------------------------------------------------------------- *)
(* Program structure                                                         *)
(* ------------------------------------------------------------------------- *)

let callee_id (p : proc) i =
  match stmt_at p i with
  | Some (Call (h, _)) -> Some h
  | _ -> None

let callee prog p i =
  match callee_id p i with Some h when declared prog h -> Some (find_proc prog h) | _ -> None

(** A procedure loops if its implicit repeat at line n can be reached: its
    last statement is not "done" (if true return). *)
let loops (p : proc) = n_of p = 0 || p.body.(n_of p - 1) <> IfRet Tru

let is_done = function IfRet c -> c = Tru || c = tru_c | _ -> false

(** The letter of the iterations of p: $ if the implicit repeat can be
    reached, or c if line c calls p itself and is followed by done (the
    recursion of Theorem 8.1 of [1]: the frames s, s.c, s.c.c, ...). *)
let iter_letter (p : proc) =
  let n = n_of p in
  if n = 0 || not (is_done p.body.(n - 1)) then Some Dollar
  else if n >= 2 then match p.body.(n - 2) with Call (g, _) when g = p.id -> Some (L (n - 2)) | _ -> None
  else None

(** The lines at which an iteration may end: the ifs, except the done after
    a recursive call. *)
let exit_lines (p : proc) =
  let last = match iter_letter p with Some (L c) -> Some (c + 1) | _ -> None in
  List.filter_map (fun i -> match p.body.(i) with IfRet c when Some i <> last -> Some (i, c) | _ -> None) (List.init (n_of p) Fun.id)

(** Parameters that keep their value in every iteration: not assigned and
    not passed by reference (and, for a recursive call, passed as the same
    parameter). *)
let kept_params (p : proc) =
  let same_place y =
    match iter_letter p with
    | Some (L c) -> (
        match p.body.(c) with
        | Call (_, args) -> ( match List.nth_opt args (Option.value ~default:(-1) (List.find_index (( = ) y) p.params)) with Some (ByVal y') -> y' = y | _ -> false)
        | _ -> false)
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
  | Add (a, b) | Sub (a, b) | Mul (a, b) -> cur_vars_t (cur_vars_t acc a) b
  | Neg a -> cur_vars_t acc a
  | Cond f -> cur_vars_f acc f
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
  | Neg a -> Neg (subst_var_t x e a)
  | Cond c -> Cond (subst_var_f x e c)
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

type item = ILet of letter | IStar of letter

let rec items = function
  | RLet a -> Some [ ILet a ]
  | REps -> Some []
  | RStar (RLet a) -> Some [ IStar a ]
  | RSeq (a, b) -> ( match (items a, items b) with Some x, Some y -> Some (x @ y) | _ -> None)
  | _ -> None

let string_of_items l = String.concat "." (List.map (function ILet a -> string_of_letter a | IStar a -> string_of_letter a ^ "*") l)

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
  what : [ `Inv of form | `Ret of form ];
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
            | [ IStar a; ILet (L 0) ] when iter_letter p = Some a ->
                { key = string_of_items path; fproc = p; entry; binders = bs; fpath = path; what = `Inv b } :: acc
            | [ ILet Hash ] -> { key = string_of_items path; fproc = p; entry; binders = bs; fpath = path; what = `Ret b } :: acc
            | [] -> walk prog p entry path b acc
            | ILet (L i) :: rest -> (
                match callee prog p i with
                | Some q -> go q None (path @ [ ILet (L i) ]) rest
                | None -> acc)
            | IStar a :: rest when iter_letter p = Some a -> go p None (path @ [ IStar a ]) rest
            | _ -> acc
          in
          go p entry path its)
  | _ -> acc

and walk_b bs = walk ~bs

let strip_tar f =
  let rec mentions_tar_t = function
    | Tar | LocTar _ -> true
    | Add (a, b) | Sub (a, b) | Mul (a, b) -> mentions_tar_t a || mentions_tar_t b
    | Neg a -> mentions_tar_t a
    | _ -> false
  in
  let keep = function Cmp (_, a, b) -> not (mentions_tar_t a || mentions_tar_t b) | _ -> true in
  let rec conjs = function And (a, b) -> conjs a @ conjs b | Tru -> [] | g -> [ g ] in
  conj (List.filter keep (conjs f))

(** A variant assertion: A -> B where A fixes the procedure G (&tar == G)
    and a conjunct of B is exists<0> s. [r](0 <= @s t && t < @s t), where r is $.0 (the next
    iteration of a loop of G) or i.0 (a recursive call of G at line i). It is an ordinary assertion and is proved as such; the term t
    is the first variant candidate for G. *)
let variant_of (prog : program) (f : form) : (int * term) option =
  match f with
  | Imp (a, b) -> (
      match pre_proc a with
      | Some gid when declared prog gid ->
          let p = find_proc prog gid in
          let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
          List.find_map
            (function
              | ExB (RLet (L 0), x, Box (r, And (Cmp (Le, Num 0, b), Cmp (Lt, t, t')))) ->
                  let sx = { base = SV x; path = [] } in
                  let bound_ok = simp_t (dist_t sx b) = simp_t (dist_t sx t') in
                  let rel_ok =
                    match items r with
                    | Some [ ILet a; ILet (L 0) ] when iter_letter p = Some a -> true
                    | Some [ ILet (L i); ILet (L 0) ] -> callee_id p i = Some gid
                    | _ -> false
                  in
                  if bound_ok && rel_ok && t <> t' && simp_t (dist_t sx t) = simp_t (dist_t sx t') then Some (gid, simp_t t) else None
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
                |> List.map (fun x -> (g.gname, string_of_form (canon_f a) ^ "|", x))
            | _ -> [])
        | _ -> [])
      goals
  in
  let entry_subst entry f = match entry with Some e -> subst_form ~st:[ (e, z_entry) ] f | None -> f in
  List.filter_map
    (fun (name, prefix, x) ->
      match (x.what, iter_letter x.fproc) with
      | `Ret _, _ | _, None -> None
      | `Inv i, Some step ->
          let g = x.fproc in
          let inv = entry_subst x.entry i in
          let ret =
            List.find_map
              (fun (n, pre, y) ->
                match y.what with
                | `Ret r when pre = prefix && y.key = x.key && y.fproc.id = g.id -> Some (n, strip_tar (entry_subst y.entry r))
                | _ -> None)
              found
          in
          (* for a recursion: R at the return of the caller, if g is called
             in its last line before done and R is about the variables
             passed by reference to the parameters of the same name (R' :=
             post SORT for SORT_LOOP in Sect. 8.2 of [1]) *)
          let caller_ret () =
            match (step, List.rev x.fpath) with
            | L _, ILet (L i) :: rpath ->
                let parent = List.rev rpath in
                List.find_map
                  (fun (n, pre, y) ->
                    match y.what with
                    | `Ret r when pre = prefix && y.fpath = parent ->
                        let q = y.fproc in
                        let tail = i + 2 = n_of q && is_done q.body.(i + 1) in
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
                match (step, exit_lines g) with
                | Dollar, [ (0, c) ] -> (None, Some (strip_tar (And (inv, c))))
                | _ -> (None, None))
          in
          let frames = List.map (fun y -> eq (Var (y, Num 0)) (AtT (z_entry, Var (y, Num 0)))) (kept_params g) in
          let chi = conj (strip_tar inv :: frames) in
          (* the kept parameters have their entry values at the return, too
             (of the loop; the return of a recursive call is another frame) *)
          let ret = if step = Dollar then Option.map (fun r -> conj (r :: frames)) ret else ret in
          let params =
            List.filter (fun v -> v <> zv) (fst (fv_form chi) @ match ret with Some r -> fst (fv_form r) | None -> [])
            |> List.sort_uniq compare
          in
          let shapes = List.filter_map (fun v -> Option.map (fun sh -> (v, sh)) (List.assoc_opt v x.binders)) params in
          Some { rname = name; g; step; inv; chi; ret; ret_name; params; shapes; variants = candidates prog goals g })
    found
