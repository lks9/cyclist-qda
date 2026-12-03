(* Programs of the language Repeat_arr (Sect. 2, Def. 2.1 and 2.2 of [1]).

   References [n] are those of src/qda/README.md. *)

open Ast

type arg = ByVal of string | ByRef of string

let arg_var = function ByVal y | ByRef y -> y

(** Statements. Program expressions and conditions are represented by QDA
    terms/formulas that use only Num, Var, Add, Sub, Neg, Cond and boolean
    combinations of comparisons. *)
type stmt =
  | Call of term * arg list
  | Assign of string * term * term  (** x[e1] = e2 *)
  | IfRet of form  (** if c return *)
  | Repeat

type proc = {
  name : string;
  id : int;
  params : string list;
  body : stmt array;  (** F[0..n-1]; F[n] = repeat is implicit *)
}

type program = {
  procs : proc list;
  vars : string list;
  consts : (string * int) list;  (** declared constants and procedure identifiers *)
}

let n_of p = Array.length p.body

(** The positional argument &n (n >= 1) of a frame: in a frame of a declared
    procedure with at least n parameters it is parameter n; otherwise it is
    set to the n-th argument by the call and not changed by the program,
    except that in a frame of unknown code (an undeclared procedure) it is
    arbitrary at the return. At the return, the n-th
    argument by reference gets &n (for a declared procedure with at least n
    parameters: parameter n). Programs cannot name &n. *)
let positional (z : string) =
  let l = String.length z in
  if l >= 2 && z.[0] = '&' && String.for_all (fun c -> c >= '0' && c <= '9') (String.sub z 1 (l - 1)) then
    match int_of_string_opt (String.sub z 1 (l - 1)) with Some n when n >= 1 -> Some n | _ -> None
  else None

(** F[i] for i <= n_F; [None] if i > n_F. *)
let stmt_at p i =
  if i < n_of p then Some p.body.(i) else if i = n_of p then Some Repeat else None

(** An undeclared identifier denotes fn F() done (Sect. 2 of [1]), but the prover
    treats its call as unknown code (App. K of [1]): the placeholder has no
    parameters and no body, so no program rule applies in its frames; the
    call need not return, and the variables passed by reference are
    arbitrary afterwards. A proved assertion thus holds for every program
    that extends P by declarations of the undeclared identifiers (input,
    output and other unknown code are calls of such procedures). *)
let default_proc id = { name = string_of_int id; id; params = []; body = [||] }

let declared prog id = List.exists (fun p -> p.id = id) prog.procs

let find_proc prog id =
  match List.find_opt (fun p -> p.id = id) prog.procs with
  | Some p -> p
  | None -> default_proc id

let rec vars_t acc = function
  | Var (x, i) -> vars_t (if List.mem x acc then acc else x :: acc) i
  | Num _ | LV _ | Fn | LocFn _ -> acc
  | AtT (_, t) | Neg t -> vars_t acc t
  | Loc (_, x, i) -> vars_t (if List.mem x acc then acc else x :: acc) i
  | Add (a, b) | Sub (a, b) | Mul (a, b) -> vars_t (vars_t acc a) b
  | Cond f -> vars_f acc f
  | Sel (d, i) -> vars_t (vars_d acc d) i

and vars_d acc = function
  | DCur x | DAt (_, x) -> if List.mem x acc then acc else x :: acc
  | DUpd (d, i, v) -> vars_t (vars_t (vars_d acc d) i) v

and vars_f acc = function
  | Cmp (_, a, b) -> vars_t (vars_t acc a) b
  | Tru | Fls -> acc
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
          | Call (e, args) -> List.fold_left add (vars_t acc e) (List.map arg_var args)
          | Assign (x, e1, e2) -> vars_t (vars_t (add acc x) e1) e2
          | IfRet c -> vars_f acc c
          | Repeat -> acc)
        acc p.body)
    [] procs
  |> List.rev

let string_of_stmt ?(names = []) = function
  | Call (e, args) ->
      let target =
        match e with
        | Num n -> ( match List.find_opt (fun (_, v) -> v = n) names with Some (x, _) -> x | None -> string_of_int n)
        | _ -> "(" ^ string_of_term e ^ ")"
      in
      "call " ^ target ^ "("
      ^ String.concat ", "
          (List.map (function ByVal y -> y | ByRef y -> "ref " ^ y) args)
      ^ ")"
  | Assign (x, Num 0, e) -> x ^ " = " ^ string_of_term e
  | Assign (x, i, e) -> x ^ "[" ^ string_of_term i ^ "] = " ^ string_of_term e
  | IfRet c -> "if " ^ string_of_form c ^ " return"
  | Repeat -> "repeat"

let string_of_proc ?(names = []) p =
  let b = Buffer.create 256 in
  Buffer.add_string b (Printf.sprintf "fn %s(%s)\n" p.name (String.concat ", " p.params));
  Array.iteri
    (fun i s -> Buffer.add_string b (Printf.sprintf "  %d %s\n" i (string_of_stmt ~names s)))
    p.body;
  Buffer.add_string b (Printf.sprintf "  %d repeat\n" (n_of p));
  Buffer.contents b

(** The whole program, with its constants, in the input syntax. *)
let string_of_program prog =
  let names = List.map (fun p -> (p.name, p.id)) prog.procs in
  String.concat ""
    (List.map (fun (x, v) -> Printf.sprintf "const %s = %d\n" x v) prog.consts)
  ^ "\n"
  ^ String.concat "\n" (List.map (string_of_proc ~names) prog.procs)
