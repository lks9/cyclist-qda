(* Programs of the language Repeat_arr (Sect. 2, Def. 2.1 and 2.2 of [1]).

   References [n] are those of src/qda/README.md. *)

open Ast

type arg = ByVal of string | ByRef of string

let arg_var = function ByVal y | ByRef y -> y

(** Statements. Program expressions and conditions are represented by QDA
    terms/formulas that use only Num, Var, Add, Sub, Mul, Div, Mod, Neg,
    Abs, Cond, Ite and boolean combinations of comparisons. *)
type stmt =
  | Call of int * arg list  (** call G(a1..am), G the number of a procedure (names) *)
  | Assign of string * term * term  (** x[e1] = e2 *)
  | IfRet of form  (** if c return *)
  | Pass  (** pass: no effect (an extension of [1], doc/calculus.md) *)
  | Repeat
      (** repeat, only as the last line: like a call of the procedure itself
          with every variable passed by reference (an extension of [1],
          doc/calculus.md) *)

type proc = {
  name : string;
  id : int;
  params : string list;
  body : stmt array;
      (** F[0..n-1]; the frame returns in line n (end). The body of a
          declared procedure has a line, and its last line ($) is a call, a
          repeat or a pass (Parse). *)
}

type program = {
  procs : proc list;
  vars : string list;
  externs : proc list;  (** extern F(p1..pm): parameters, no body (unknown code) *)
  names : (string * int) list;
      (** Proc: every procedure (fn and extern), with the number that
          represents it in Call, &tar == F and Exec *)
}

let n_of p = Array.length p.body

(** F[i] for i < n_F; [None] (end) otherwise. *)
let stmt_at p i = if 0 <= i && i < n_of p then Some p.body.(i) else None

(** A call or repeat at line i: the line has a callee frame. *)
let is_call_like = function Call _ | Repeat -> true | _ -> false

(** A procedure declared by extern F(p1..pm) is unknown code (App. K of
    [1]: a procedure without description of its body): its parameters are
    known, so the rewrite rules for parameters and arguments apply at its
    calls, but no program rule applies in its frames; the call need not
    return, and its parameters are arbitrary at the return. A proved
    assertion thus holds for every program that gives the extern
    procedures some bodies (input, output and other unknown code are calls
    of such procedures). [declared] means: declared with a body (fn). *)
let declared prog id = List.exists (fun p -> p.id = id) prog.procs

let is_extern prog id = List.exists (fun p -> p.id = id) prog.externs

(** A procedure with known parameters: fn or extern. *)
let has_params prog id = declared prog id || is_extern prog id

let find_proc prog id =
  match List.find_opt (fun p -> p.id = id) (prog.procs @ prog.externs) with
  | Some p -> p
  | None -> { name = string_of_int id; id; params = []; body = [||] }

let rec vars_t acc = function
  | Var (x, i) -> vars_t (if List.mem x acc then acc else x :: acc) i
  | Num _ | LV _ | Tar | LocTar _ -> acc
  | AtT (_, t) | Neg t | Abs t -> vars_t acc t
  | Loc (_, x, i) -> vars_t (if List.mem x acc then acc else x :: acc) i
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> vars_t (vars_t acc a) b
  | Cond f -> vars_f acc f
  | Ite (f, a, b) -> vars_t (vars_t (vars_f acc f) a) b
  | Sel (d, i) -> vars_t (vars_d acc d) i

and vars_d acc = function
  | DCur x | DAt (_, x) -> if List.mem x acc then acc else x :: acc
  | DUpd (d, i, v) -> vars_t (vars_t (vars_d acc d) i) v

and vars_f acc = function
  | Cmp (_, a, b) -> vars_t (vars_t acc a) b
  | Tru | Fls | Nom _ -> acc
  | Not g | At (_, g) | ExB (_, _, g) | AllB (_, _, g) | ExI (_, g) | AllI (_, g)
  | Dia (_, g) | Box (_, g) ->
      vars_f acc g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> vars_f (vars_f acc a) b
  | Perm (a, b, l, h) ->
      let d = vars_d in
      vars_t (vars_t (d (d acc a) b) l) h
  | Meta (_, _, ts) | Pred (_, ts) -> List.fold_left vars_t acc ts

let find_proc_by_name prog name = List.find_opt (fun p -> p.name = name) prog.procs

let program_vars procs =
  let add acc x = if List.mem x acc then acc else x :: acc in
  List.fold_left
    (fun acc p ->
      let acc = List.fold_left add acc p.params in
      Array.fold_left
        (fun acc s ->
          match s with
          | Call (_, args) -> List.fold_left add acc (List.map arg_var args)
          | Assign (x, e1, e2) -> vars_t (vars_t (add acc x) e1) e2
          | IfRet c -> vars_f acc c
          | Repeat | Pass -> acc)
        acc p.body)
    [] procs
  |> List.rev

let string_of_stmt ?(names = []) = function
  | Call (n, args) ->
      let target = match List.find_opt (fun (_, v) -> v = n) names with Some (x, _) -> x | None -> string_of_int n in
      "call " ^ target ^ "("
      ^ String.concat ", "
          (List.map (function ByVal y -> y | ByRef y -> "ref " ^ y) args)
      ^ ")"
  | Assign (x, Num 0, e) -> x ^ " = " ^ string_of_term e
  | Assign (x, i, e) -> x ^ "[" ^ string_of_term i ^ "] = " ^ string_of_term e
  | IfRet c -> "if " ^ string_of_form c ^ " return"
  | Repeat -> "repeat"
  | Pass -> "pass"

(** The label of line i: $ for the last line. *)
let label p i = if i = n_of p - 1 then "$" else string_of_int i

let string_of_proc ?(names = []) p =
  let b = Buffer.create 256 in
  Buffer.add_string b (Printf.sprintf "fn %s(%s)\n" p.name (String.concat ", " p.params));
  Array.iteri
    (fun i s -> Buffer.add_string b (Printf.sprintf "  %s %s\n" (label p i) (string_of_stmt ~names s)))
    p.body;
  Buffer.contents b

(** The whole program in the input syntax. *)
let string_of_program prog =
  String.concat "" (List.map (fun p -> Printf.sprintf "extern %s(%s)\n" p.name (String.concat ", " p.params)) prog.externs)
  ^ (if prog.externs = [] then "" else "\n")
  ^ String.concat "\n" (List.map (string_of_proc ~names:prog.names) prog.procs)
