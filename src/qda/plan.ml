(* Planning: what the assertions say about the loops of the program.

   The assertions are arbitrary QDA formulas. The planner reads them for
   loop invariants and exit assertions, as in the thesis [3, Chapter 10]:
   for an assertion

     A -> ... [w.$*.0] I        (I at the start of every iteration)
     A -> ... [w.#] R           (R at the return of the frame)

   where A fixes the procedure F of the root frame (&fn == F at <0>) and w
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
  inv : form;  (** I, with the entry of the frame as _z.0 *)
  chi : form;  (** I /\ &fn == G /\ frame equations: the invariant used *)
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
  | Some (Call (e, _)) -> ( match simp_t e with Num h -> Some h | _ -> None)
  | _ -> None

let callee prog p i =
  match callee_id p i with Some h when declared prog h -> Some (find_proc prog h) | _ -> None

(** A procedure loops if its implicit repeat at line n can be reached: its
    last statement is not "done" (if true return). *)
let loops (p : proc) = n_of p = 0 || p.body.(n_of p - 1) <> IfRet Tru

let exit_lines (p : proc) =
  List.filter_map (fun i -> match p.body.(i) with IfRet c -> Some (i, c) | _ -> None) (List.init (n_of p) Fun.id)

(** Parameters that keep their value in every iteration: not assigned and
    not passed by reference. *)
let kept_params (p : proc) =
  List.filter
    (fun y ->
      Array.for_all
        (function
          | Assign (x, _, _) -> x <> y
          | Call (_, args) -> not (List.mem (ByRef y) args)
          | _ -> true)
        p.body)
    p.params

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
      (exit_lines p)
  in
  List.fold_left (fun acc t -> if List.mem t acc then acc else acc @ [ t ]) [] (List.map simp_t cands)

(* ------------------------------------------------------------------------- *)
(* Reading the assertions                                                    *)
(* ------------------------------------------------------------------------- *)

type item = ILet of letter | IStar

let rec items = function
  | RLet a -> Some [ ILet a ]
  | REps -> Some []
  | RStar (RLet Dollar) -> Some [ IStar ]
  | RSeq (a, b) -> ( match (items a, items b) with Some x, Some y -> Some (x @ y) | _ -> None)
  | _ -> None

let string_of_items l = String.concat "." (List.map (function ILet a -> string_of_letter a | IStar -> "$*") l)

(** The procedure F of a precondition: &fn == F in a <0> of A. *)
let rec pre_proc (a : form) =
  let rec fn_eq = function
    | Cmp (Eq, Fn, Num n) | Cmp (Eq, Num n, Fn) -> Some n
    | And (x, y) -> ( match fn_eq x with Some n -> Some n | None -> fn_eq y)
    | _ -> None
  in
  match a with
  | Dia (RLet (L 0), b) -> fn_eq b
  | And (x, y) -> ( match pre_proc x with Some n -> Some n | None -> pre_proc y)
  | _ -> None

type found = {
  key : string;
  fproc : proc;
  entry : string option;
  binders : (string * (int * letter)) list;  (** the binders passed on the way *)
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
            | [ IStar; ILet (L 0) ] when loops p ->
                { key = string_of_items path; fproc = p; entry; binders = bs; what = `Inv b } :: acc
            | [ ILet Hash ] when loops p -> { key = string_of_items path; fproc = p; entry; binders = bs; what = `Ret b } :: acc
            | [] -> walk prog p entry path b acc
            | ILet (L i) :: rest -> (
                match callee prog p i with
                | Some q -> go q None (path @ [ ILet (L i) ]) rest
                | None -> acc)
            | IStar :: rest -> go p None (path @ [ IStar ]) rest
            | _ -> acc
          in
          go p entry path its)
  | _ -> acc

and walk_b bs = walk ~bs

let strip_fn f =
  let rec mentions_fn_t = function
    | Fn | LocFn _ -> true
    | Add (a, b) | Sub (a, b) | Mul (a, b) -> mentions_fn_t a || mentions_fn_t b
    | Neg a -> mentions_fn_t a
    | _ -> false
  in
  let keep = function Cmp (_, a, b) -> not (mentions_fn_t a || mentions_fn_t b) | _ -> true in
  let rec conjs = function And (a, b) -> conjs a @ conjs b | Tru -> [] | g -> [ g ] in
  conj (List.filter keep (conjs f))

(** A variant assertion: A -> B where A fixes the procedure G (&fn == G at
    <0>) and a conjunct of B is exists<0> s. [r](t < @s t) or
    exists<0> s. [r](0 <= @s t && t < @s t), where r is $.0 (the next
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
              | ExB (RLet (L 0), x, Box (r, (Cmp (Lt, _, _) | And (Cmp (Le, Num 0, _), Cmp (Lt, _, _)) as body))) ->
                  let sx = { base = SV x; path = [] } in
                  let t, t', bound_ok =
                    match body with
                    | Cmp (_, t, t') -> (t, t', true)
                    | And (Cmp (_, _, b), Cmp (_, t, t')) -> (t, t', simp_t (dist_t sx b) = simp_t (dist_t sx t'))
                    | _ -> (Num 0, Num 0, false)
                  in
                  let rel_ok =
                    match items r with
                    | Some [ ILet Dollar; ILet (L 0) ] -> loops p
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
                |> List.map (fun x -> (g.gname, string_of_form (canon_f a) ^ "|" ^ x.key, x))
            | _ -> [])
        | _ -> [])
      goals
  in
  let entry_subst entry f = match entry with Some e -> subst_form ~st:[ (e, z_entry) ] f | None -> f in
  List.filter_map
    (fun (name, key, x) ->
      match x.what with
      | `Ret _ -> None
      | `Inv i ->
          let g = x.fproc in
          let inv = entry_subst x.entry i in
          let ret =
            List.find_map
              (fun (n, k, y) -> match y.what with `Ret r when k = key && y.fproc.id = g.id -> Some (n, strip_fn (entry_subst y.entry r)) | _ -> None)
              found
          in
          let ret_name, ret =
            match ret with
            | Some (n, r) -> (Some n, Some r)
            | None -> (
                (* the default: the invariant and the exit condition, if the
                   loop exits only at line 0 *)
                match exit_lines g with
                | [ (0, c) ] -> (None, Some (strip_fn (And (inv, c))))
                | _ -> (None, None))
          in
          let frames = List.map (fun y -> eq (Var (y, Num 0)) (AtT (z_entry, Var (y, Num 0)))) (kept_params g) in
          let chi = conj ((inv :: eq Fn (Num g.id) :: frames)) in
          (* the kept parameters have their entry values at the return, too *)
          let ret = Option.map (fun r -> conj (r :: frames)) ret in
          let params = List.filter (fun v -> v <> zv) (fst (fv_form chi)) in
          let shapes = List.filter_map (fun v -> Option.map (fun sh -> (v, sh)) (List.assoc_opt v x.binders)) params in
          Some { rname = name; g; inv; chi; ret; ret_name; params; shapes; variants = candidates prog goals g })
    found
