(* Parsers (ASCII only) for Repeat_arr programs (.repeat files) and for QDA
   specifications (.qda.md files).

   Lexical syntax: identifiers [A-Za-z_][A-Za-z0-9_']*, integers, strings in
   double quotes, and in programs comments // ... and /* ... */ (formulas
   are explained by the text around their code blocks). Any non-ASCII byte
   is rejected.

   References are those of doc/qda/README.md. *)

open Ast
open Program

exception Parse_error of string

(* ------------------------------------------------------------------------- *)
(* Lexer                                                                     *)
(* ------------------------------------------------------------------------- *)

type tok = INT of int | ID of string | STR of string | SYM of string | EOF
type token = { tok : tok; line : int; col : int }

let string_of_tok = function
  | INT n -> string_of_int n
  | ID s -> s
  | STR s -> "\"" ^ s ^ "\""
  | SYM s -> s
  | EOF -> "end of input"

let symbols =
  (* longest first *)
  [
    "<->";
    "&tar";
    "&state";
    "->";
    "<=";
    ">=";
    "==";
    "!=";
    "&&";
    "||";
    ":=";
    "(";
    ")";
    "[";
    "]";
    "{";
    "}";
    ",";
    ";";
    ":";
    ".";
    "@";
    "=";
    "<";
    ">";
    "+";
    "-";
    "*";
    "/";
    "%";
    "!";
    "$";
    "#";
    "|";
    "?";
  ]

let lex ?(comments = true) (file : string) (s : string) : token array =
  let n = String.length s in
  let toks = ref [] in
  let line = ref 1 and bol = ref 0 in
  let err i msg =
    raise
      (Parse_error (Printf.sprintf "%s:%d:%d: %s" file !line (i - !bol + 1) msg))
  in
  let i = ref 0 in
  let push tok start =
    toks := { tok; line = !line; col = start - !bol + 1 } :: !toks
  in
  let is_id_start c =
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
  in
  let is_id c = is_id_start c || (c >= '0' && c <= '9') || c = '\'' in
  (* in formulas (not in programs), a name starts with a letter: the
     expansion of an abbreviation renames its bound names k to _k_N
     (subst_ex), and no name of the input may be one of them *)
  let no_underscore st =
    if (not comments) && s.[st] = '_' then
      err st
        "_ at the start of a name is reserved for the renamed bound names of \
         abbreviations"
  in
  while !i < n do
    let c = s.[!i] in
    if Char.code c > 127 then
      err !i "non-ASCII character (only ASCII input is accepted)"
    else if c = '\n' then (
      incr i;
      incr line;
      bol := !i)
    else if c = ' ' || c = '\t' || c = '\r' then incr i
    else if comments && c = '/' && !i + 1 < n && s.[!i + 1] = '/' then
      while !i < n && s.[!i] <> '\n' do
        if Char.code s.[!i] > 127 then
          err !i "non-ASCII character (only ASCII input is accepted)";
        incr i
      done
    else if comments && c = '/' && !i + 1 < n && s.[!i + 1] = '*' then (
      i := !i + 2;
      while !i + 1 < n && not (s.[!i] = '*' && s.[!i + 1] = '/') do
        if Char.code s.[!i] > 127 then
          err !i "non-ASCII character (only ASCII input is accepted)";
        if s.[!i] = '\n' then (
          incr line;
          bol := !i + 1);
        incr i
      done;
      i := !i + 2)
    else if c >= '0' && c <= '9' then (
      let st = !i in
      while !i < n && s.[!i] >= '0' && s.[!i] <= '9' do
        incr i
      done;
      push (INT (int_of_string (String.sub s st (!i - st)))) st)
    else if is_id_start c then (
      let st = !i in
      while !i < n && is_id s.[!i] do
        incr i
      done;
      no_underscore st;
      push (ID (String.sub s st (!i - st))) st
      (* an abbreviation \Name: one token, the name with its backslash *))
    else if c = '\\' then (
      let st = !i in
      if not (!i + 1 < n && is_id_start s.[!i + 1]) then
        err !i "\\ starts an abbreviation \\Name";
      incr i;
      while !i < n && is_id s.[!i] do
        incr i
      done;
      no_underscore (st + 1);
      push (ID (String.sub s st (!i - st))) st)
    else if c = '"' then (
      let st = !i in
      incr i;
      while !i < n && s.[!i] <> '"' do
        incr i
      done;
      if !i >= n then err st "unterminated string";
      push (STR (String.sub s (st + 1) (!i - st - 1))) st;
      incr i)
    else
      match
        List.find_opt
          (fun sym ->
            let l = String.length sym in
            !i + l <= n && String.sub s !i l = sym)
          symbols
      with
      | Some sym ->
          push (SYM sym) !i;
          i := !i + String.length sym
      | None -> err !i (Printf.sprintf "unexpected character '%c'" c)
  done;
  push EOF !i;
  Array.of_list (List.rev !toks)

(* ------------------------------------------------------------------------- *)
(* Parser state                                                              *)
(* ------------------------------------------------------------------------- *)

type ps = {
  toks : token array;
  mutable pos : int;
  file : string;
  mutable params : string list;
      (** the parameters of the define being read: names allowed in paths *)
}

let peek p = p.toks.(p.pos).tok

let peek2 p =
  if p.pos + 1 < Array.length p.toks then p.toks.(p.pos + 1).tok else EOF

let advance p = if p.pos < Array.length p.toks - 1 then p.pos <- p.pos + 1

(* the line of each definition and predicate, by file and name, for
   messages (a file may not define a predicate that it declares) *)
let decl_lines : (string * string, int) Hashtbl.t = Hashtbl.create 64

let fail p msg =
  let t = p.toks.(p.pos) in
  raise
    (Parse_error
       (Printf.sprintf "%s:%d:%d: %s (found '%s')" p.file t.line t.col msg
          (string_of_tok t.tok)))

let expect p sym =
  if peek p = SYM sym then advance p
  else fail p (Printf.sprintf "expected '%s'" sym)

(* the words that mean something in a formula or a program: no names, neither
   of variables, procedures, states and numbers nor of abbreviations,
   predicates and assertions *)
let keywords =
  [
    "here";
    "exists";
    "forall";
    "TRUE";
    "FALSE";
    "abs";
    "Perm";
    "any";
    "inner";
    "eps";
    "empty";
    "fn";
    "extern";
    "include";
    "if";
    "call";
    "return";
    "repeat";
    "ref";
  ]

let fail_keyword p x =
  let t = p.toks.(p.pos) in
  raise
    (Parse_error
       (Printf.sprintf "%s:%d:%d: %s is a keyword, not a name" p.file t.line
          t.col x))

let is_abbr x = String.length x > 1 && x.[0] = '\\'

(* a name (not an abbreviation) *)
let expect_id p =
  match peek p with
  | ID x when List.mem x keywords -> fail_keyword p x
  | ID x when is_abbr x -> fail p "expected a name, not an abbreviation"
  | ID x ->
      advance p;
      x
  | _ -> fail p "expected a name"

(* the name of an abbreviation or a predicate: \Name *)
let expect_abbr p =
  match peek p with
  | ID x when is_abbr x ->
      advance p;
      x
  | ID x when not (List.mem x keywords) ->
      fail p ("an abbreviation is written \\" ^ x)
  | _ -> fail p "expected an abbreviation \\Name"

let expect_kw p kw =
  if peek p = ID kw then advance p
  else fail p (Printf.sprintf "expected '%s'" kw)

let accept p sym =
  if peek p = SYM sym then (
    advance p;
    true)
  else false

(* ------------------------------------------------------------------------- *)
(* Pre-expressions                                                           *)
(* ------------------------------------------------------------------------- *)

(* the state variable after '@' *)
type stx = string

(* a relation; a parameter of an abbreviation may stand for one *)
type rx =
  | XRel of rel
  | XParam of string
  | XAlt of rx * rx
  | XSeq of rx * rx
  | XStar of rx

type ex =
  | EInt of int
  | EId of string
  | EIdx of string * ex
  | ETar
  | EState
  | ETrue
  | EFalse
  | EApp of string * ex list
  | EAt of stx * ex
  | EBin of string * ex * ex
  | ETern of ex * ex * ex  (** c ? t : t' *)
  | ENeg of ex
  | ENot of ex
  | EQuant of string * string * ex
  | EBind of string * rx * string * ex
  | EDia of rx * ex
  | EBox of rx * ex
  | ERel of rx  (** only as the argument of an abbreviation *)

(* relations *)
let rec p_rel p = p_alt p

and p_alt p =
  let a = p_seq p in
  if accept p "|" then XAlt (a, p_alt p) else a

and p_seq p =
  let a = p_star p in
  if peek p = SYM "." then (
    advance p;
    XSeq (a, p_seq p))
  else a

and p_star p =
  let a = p_ratom p in
  let r = ref a in
  while peek p = SYM "*" do
    advance p;
    r := XStar !r
  done;
  !r

and p_ratom p =
  match peek p with
  | INT n ->
      advance p;
      XRel (RLet (L n))
  | SYM "$" ->
      advance p;
      XRel (RLet Dollar)
  | SYM "#" ->
      advance p;
      XRel (RLet Hash)
  | ID "any" ->
      advance p;
      XRel RAny
  | ID "inner" ->
      advance p;
      XRel RInner
  | ID "eps" ->
      advance p;
      XRel REps
  | ID "empty" ->
      advance p;
      XRel REmpty
  | ID x when List.mem x p.params ->
      advance p;
      XParam x
  | SYM "(" ->
      advance p;
      let r = p_rel p in
      expect p ")";
      r
  | _ ->
      fail p "expected a relation (letter, $, #, any, inner, eps, empty or '(')"

(* after '@': a state variable (Def. 3.1 of Graetz 2027); state terms with a
   base eps or a path occur only in sequents *)
let p_stx p =
  let b = expect_id p in
  if
    peek p = SYM "."
    && match peek2 p with INT _ | SYM "$" | SYM "#" -> true | _ -> false
  then fail p "expected a state variable after @";
  b

(* expressions, from the weakest operator (<->) to the atoms *)
let rec p_expr p = p_iff p

and p_iff p =
  let a = p_imp p in
  if accept p "<->" then EBin ("<->", a, p_iff p) else a

and p_imp p =
  let a = p_tern p in
  if accept p "->" then EBin ("->", a, p_imp p) else a

(* c ? t : t', between -> and || (as in C, which has no -> and <->):
   a -> c ? t : t' is a -> (c ? t : t'); right-associative *)
and p_tern p =
  let c = p_or p in
  if accept p "?" then (
    let t = p_expr p in
    expect p ":";
    ETern (c, t, p_tern p))
  else c

and p_or p =
  let a = ref (p_and p) in
  while accept p "||" do
    a := EBin ("||", !a, p_and p)
  done;
  !a

and p_and p =
  let a = ref (p_not p) in
  while accept p "&&" do
    a := EBin ("&&", !a, p_not p)
  done;
  !a

and p_not p =
  match peek p with
  | SYM "!" ->
      advance p;
      ENot (p_not p)
  | ID (("exists" | "forall") as q) ->
      (* exists<alpha> s. phi and forall[alpha] s. phi (a state variable,
         like <alpha> and [alpha]), or exists k. phi and forall k. phi *)
      advance p;
      let opn, cls = if q = "exists" then ("<", ">") else ("[", "]") in
      if accept p opn then (
        let r = p_rel p in
        expect p cls;
        let s = expect_id p in
        expect p ".";
        EBind (q, r, s, p_expr p))
      else
        let k = expect_id p in
        expect p ".";
        EQuant (q, k, p_expr p)
  | ID "here" ->
      advance p;
      let s = expect_id p in
      expect p ".";
      EBind ("exists", XRel REps, s, p_expr p)
  | SYM "<" ->
      advance p;
      let r = p_rel p in
      expect p ">";
      EDia (r, p_not p)
  | SYM "[" ->
      advance p;
      let r = p_rel p in
      expect p "]";
      EBox (r, p_not p)
  | _ -> p_cmp p

and p_cmp p =
  let a = p_sum p in
  match peek p with
  | SYM (("<=" | "<" | ">=" | ">" | "==" | "!=") as op) ->
      advance p;
      EBin (op, a, p_sum p)
  | _ -> a

and p_sum p =
  let a = ref (p_prod p) in
  let continue = ref true in
  while !continue do
    match peek p with
    | SYM (("+" | "-") as op) ->
        advance p;
        a := EBin (op, !a, p_prod p)
    | _ -> continue := false
  done;
  !a

and p_prod p =
  let a = ref (p_unary p) in
  let continue = ref true in
  while !continue do
    match peek p with
    | SYM (("*" | "/" | "%") as op) ->
        advance p;
        a := EBin (op, !a, p_unary p)
    | _ -> continue := false
  done;
  !a

and p_unary p =
  match peek p with
  | SYM "-" ->
      advance p;
      ENeg (p_unary p)
  | SYM "!" ->
      advance p;
      ENot (p_unary p)
  | _ -> p_atom p

and p_atom p =
  match peek p with
  | INT n ->
      advance p;
      EInt n
  | SYM "&tar" ->
      advance p;
      ETar
  | SYM "&state" ->
      advance p;
      EState
  | SYM "@" ->
      advance p;
      let s = p_stx p in
      EAt (s, p_atom p)
  | SYM "(" ->
      advance p;
      let e = p_expr p in
      expect p ")";
      e
  | ID "TRUE" ->
      advance p;
      ETrue
  | ID "FALSE" ->
      advance p;
      EFalse
  | ID x
    when List.mem x keywords
         && not (List.mem x [ "abs"; "Perm" ] && peek2 p = SYM "(") ->
      fail_keyword p x
  | ID x -> (
      advance p;
      match peek p with
      | SYM "[" when is_abbr x -> fail p "an abbreviation has no index"
      | SYM "[" ->
          advance p;
          let i = p_expr p in
          expect p "]";
          EIdx (x, i)
      | SYM "(" ->
          advance p;
          let args = ref [] in
          if peek p <> SYM ")" then (
            args := [ p_arg p ];
            while accept p "," do
              args := p_arg p :: !args
            done);
          expect p ")";
          EApp (x, List.rev !args)
      | _ when is_abbr x -> EApp (x, [])
      | _ -> EId x)
  | _ -> fail p "expected an expression"

(* the argument of an abbreviation: an expression, or else a relation (a
   letter or a name is read as an expression, see rx_of_ex) *)
and p_arg p =
  let start = p.pos in
  let ends () = match peek p with SYM ("," | ")") -> true | _ -> false in
  match p_expr p with
  | e when ends () -> e
  | e -> (
      let stop = p.pos in
      p.pos <- start;
      match p_rel p with
      | r when ends () -> ERel r
      | _ | (exception Parse_error _) ->
          p.pos <- stop;
          e)
  | exception (Parse_error _ as err) -> (
      p.pos <- start;
      match p_rel p with
      | r when ends () -> ERel r
      | _ | (exception Parse_error _) -> raise err)

(* ------------------------------------------------------------------------- *)
(* Conversion of pre-expressions                                             *)
(* ------------------------------------------------------------------------- *)

type macro = { mparams : string list; mbody : ex }

type env = {
  procs : (string * int) list;
      (** the procedures (Proc): names and their internal numbers *)
  macros : (string, macro) Hashtbl.t;
  lvars : string list;
  in_program : bool;
  file : string;
  preds : (string * int) list;  (** predicate symbols and their arities *)
  svars : string list;  (** the bound state variables *)
}

(* a name as in the file, without the number that subst_ex adds *)
(* the name as written: _k_N (renamed in an abbreviation) is k *)
let user_name x =
  if String.length x > 1 && x.[0] = '_' then
    match String.rindex_opt x '_' with
    | Some i when i > 0 -> String.sub x 1 (i - 1)
    | _ -> x
  else x

let cerr env msg = raise (Parse_error (env.file ^ ": " ^ msg))

(* the state s of @s and &state == s: a bound state variable *)
let st_of_stx env s =
  if List.mem s env.svars then sv s
  else
    cerr env (user_name s ^ " is not a state here (no binder names a state so)")

(* a state variable is no value (a binder hides a variable of the same name) *)
let no_state env x =
  if List.mem x env.svars then
    cerr env
      (user_name x ^ " is a state here: write @" ^ user_name x
     ^ " x for a value there, &state == " ^ user_name x
     ^ " for the current state")

let fresh_ctr = ref 0

(* the argument for a parameter that stands for a relation *)
let rx_of_ex x = function
  | ERel r -> r
  | EInt n when n >= 0 -> XRel (RLet (L n))
  | EId y ->
      XParam
        y (* a parameter of the abbreviation around it, or an error in to_rel *)
  | _ ->
      raise
        (Parse_error
           ("the argument for the parameter " ^ x ^ " must be a relation"))

let rec subst_rx m = function
  | XRel _ as r -> r
  | XParam x as r -> (
      match List.assoc_opt x m with Some a -> rx_of_ex x a | None -> r)
  | XAlt (a, b) -> XAlt (subst_rx m a, subst_rx m b)
  | XSeq (a, b) -> XSeq (subst_rx m a, subst_rx m b)
  | XStar a -> XStar (subst_rx m a)

let rec to_rel env = function
  | XRel r -> r
  | XParam x -> cerr env (x ^ " is not a relation")
  | XAlt (a, b) -> RAlt (to_rel env a, to_rel env b)
  | XSeq (a, b) -> RSeq (to_rel env a, to_rel env b)
  | XStar a -> RStar (to_rel env a)

(* Substitute macro parameters; rename bound logic/state variables of the
   body apart. *)
let rec subst_ex (m : (string * ex) list) e =
  let s = subst_ex m in
  match e with
  | EInt _ | ETar | EState | ETrue | EFalse -> e
  | EId x -> ( match List.assoc_opt x m with Some a -> a | None -> e)
  | EIdx (x, i) -> (
      match List.assoc_opt x m with
      | None -> EIdx (x, s i)
      | Some (EId y) -> EIdx (y, s i)
      | Some (EAt (st, EId y)) -> EAt (st, EIdx (y, s i))
      | Some _ ->
          raise
            (Parse_error
               ("macro argument for array parameter " ^ x
              ^ " must be a designator x or @s x")))
  | EApp (f, args) -> EApp (f, List.map s args)
  | EAt (b, e) ->
      let b' =
        match List.assoc_opt b m with
        | Some (EId y) -> y
        | Some _ ->
            raise (Parse_error "state parameter must be a state variable")
        | None -> b
      in
      EAt (b', s e)
  | EBin (op, a, b) -> EBin (op, s a, s b)
  | ENeg a -> ENeg (s a)
  | ENot a -> ENot (s a)
  | EQuant (q, k, b) ->
      incr fresh_ctr;
      let k' = "_" ^ k ^ "_" ^ string_of_int !fresh_ctr in
      EQuant (q, k', subst_ex ((k, EId k') :: m) b)
  | EBind (q, r, sv, b) ->
      incr fresh_ctr;
      let sv' = "_" ^ sv ^ "_" ^ string_of_int !fresh_ctr in
      EBind (q, subst_rx m r, sv', subst_ex ((sv, EId sv') :: m) b)
  | EDia (r, b) -> EDia (subst_rx m r, s b)
  | EBox (r, b) -> EBox (subst_rx m r, s b)
  | ERel r -> ERel (subst_rx m r)
  | ETern (c, a, b) -> ETern (s c, s a, s b)

(* the names free in e: program variables, logic variables and states,
   also a parameter of a relation; not the procedure F of &tar == F and not
   the abbreviations applied *)
let rec free_ex (bound : string list) (e : ex) : string list =
  let f = free_ex bound in
  let name x = if List.mem x bound then [] else [ x ] in
  match e with
  | EInt _ | ETar | EState | ETrue | EFalse -> []
  | EBin (("==" | "!="), ((ETar | EAt (_, ETar)) as t), EId _)
  | EBin (("==" | "!="), EId _, ((ETar | EAt (_, ETar)) as t)) ->
      f t
  | EId x -> name x
  | EIdx (x, i) -> name x @ f i
  | EApp (_, args) -> List.concat_map f args
  | EAt (s, a) -> name s @ f a
  | EBin (_, a, b) -> f a @ f b
  | ETern (c, a, b) -> f c @ f a @ f b
  | ENeg a | ENot a -> f a
  | EQuant (_, k, b) -> free_ex (k :: bound) b
  | EBind (_, r, s, b) -> free_rx bound r @ free_ex (s :: bound) b
  | EDia (r, b) | EBox (r, b) -> free_rx bound r @ f b
  | ERel r -> free_rx bound r

(* the names applied in e: abbreviations, predicates, Perm and abs *)
and apps (e : ex) : string list =
  match e with
  | EInt _ | ETar | EState | ETrue | EFalse | EId _ | ERel _ -> []
  | EApp (g, args) -> g :: List.concat_map apps args
  | EIdx (_, a)
  | EAt (_, a)
  | ENeg a
  | ENot a
  | EQuant (_, _, a)
  | EBind (_, _, _, a)
  | EDia (_, a)
  | EBox (_, a) ->
      apps a
  | EBin (_, a, b) -> apps a @ apps b
  | ETern (c, a, b) -> apps c @ apps a @ apps b

and free_rx bound = function
  | XRel _ -> []
  | XParam x -> if List.mem x bound then [] else [ x ]
  | XAlt (a, b) | XSeq (a, b) -> free_rx bound a @ free_rx bound b
  | XStar a -> free_rx bound a

let expand env name args =
  match Hashtbl.find_opt env.macros name with
  | None -> None
  | Some mac ->
      if List.length args <> List.length mac.mparams then
        cerr env
          (Printf.sprintf "macro %s expects %d arguments" name
             (List.length mac.mparams));
      Some (subst_ex (List.combine mac.mparams args) mac.mbody)

let is_formula_ex = function
  | EBin
      ( ("<=" | "<" | ">=" | ">" | "==" | "!=" | "&&" | "||" | "->" | "<->"),
        _,
        _ )
  | ENot _ | ETrue | EFalse | EQuant _ | EBind _ | EDia _ | EBox _ ->
      true
  | EApp ("Perm", _) -> true
  | _ -> false

let rec to_term env e : term =
  match e with
  | EInt n -> Num n
  | EId x ->
      no_state env x;
      if List.mem x env.lvars then LV x
      else if List.mem_assoc x env.procs then
        cerr env
          ("the procedure " ^ x ^ " occurs only in &tar == " ^ x
         ^ " and as a call target")
      else Var (x, Num 0)
  | EIdx (x, i) ->
      no_state env x;
      Var (x, to_term env i)
  | ETar -> cerr env "&tar occurs only in &tar == F, F a procedure"
  | EState -> cerr env "&state occurs only in &state == s, s a state"
  | EAt (s, e) ->
      if env.in_program then cerr env "@ may not occur in programs";
      AtT (st_of_stx env s, to_term env e)
  | EBin ("+", a, b) -> Add (to_term env a, to_term env b)
  | EBin ("-", a, b) -> Sub (to_term env a, to_term env b)
  | EBin ("*", a, b) -> Mul (to_term env a, to_term env b)
  | EBin ("/", a, b) -> Div (to_term env a, to_term env b)
  | EBin ("%", a, b) -> Mod (to_term env a, to_term env b)
  | ENeg a -> Neg (to_term env a)
  | ETern (c, a, b) -> Ite (to_form env c, to_term env a, to_term env b)
  | EApp (f, args) -> (
      match expand env f args with
      | Some e' -> to_term env e'
      | None ->
          if f = "Perm" then Cond (to_form env e)
          else if f = "abs" then
            match args with
            | [ a ] -> Abs (to_term env a)
            | _ -> cerr env "abs takes one argument"
          else cerr env ("unknown macro " ^ f))
  | ETrue -> Cond tru_c
  | EFalse -> Cond (Cmp (Le, Num 1, Num 0))
  | ERel _ ->
      cerr env "a relation is used where a term or a formula is expected"
  | _ -> Cond (to_form env e)

(* the description tar = F: &tar == F with F a procedure; internally the
   number of F (Program.proc_names) *)
and tar_eq env c =
  if env.in_program then cerr env "&tar may not occur in programs";
  match c with
  | EId f when List.mem_assoc f env.procs ->
      Cmp (Eq, Tar, Num (List.assoc f env.procs))
  | EId f ->
      cerr env ("&tar == " ^ f ^ ": " ^ f ^ " is not a procedure of the program")
  | _ -> cerr env "&tar occurs only in &tar == F, F a procedure"

(* the nominal s: &state == s with s a bound state (no comparison of values) *)
and state_eq env c =
  match c with
  | EId s -> Nom (st_of_stx env s)
  | _ -> cerr env "&state occurs only in &state == s, s a state"

and to_form env e : form =
  let tt = to_term env and tf = to_form env in
  match e with
  | EBin ("<=", a, b) -> Cmp (Le, tt a, tt b)
  | EBin ("<", a, b) -> Cmp (Lt, tt a, tt b)
  | EBin (">=", a, b) -> Cmp (Le, tt b, tt a)
  | EBin (">", a, b) -> Cmp (Lt, tt b, tt a)
  | EBin ("==", ETar, c) | EBin ("==", c, ETar) -> tar_eq env c
  (* @s &tar == F, the description @s (tar = F) *)
  | EBin ("==", EAt (s, ETar), c) | EBin ("==", c, EAt (s, ETar)) ->
      At (st_of_stx env s, tar_eq env c)
  | EBin ("!=", EAt (s, ETar), c) | EBin ("!=", c, EAt (s, ETar)) ->
      At (st_of_stx env s, Not (tar_eq env c))
  | EBin ("!=", ETar, c) | EBin ("!=", c, ETar) -> Not (tar_eq env c)
  | EBin ("==", EState, c) -> state_eq env c
  | EBin ("!=", EState, c) -> Not (state_eq env c)
  | EBin ("==", EAt (s, EState), c) -> At (st_of_stx env s, state_eq env c)
  | EBin ("!=", EAt (s, EState), c) -> At (st_of_stx env s, Not (state_eq env c))
  | EBin ("==", a, b) -> Cmp (Eq, tt a, tt b)
  | EBin ("!=", a, b) -> Not (Cmp (Eq, tt a, tt b))
  | EBin ("&&", a, b) -> And (tf a, tf b)
  | EBin ("||", a, b) -> Or (tf a, tf b)
  | EBin ("->", a, b) -> Imp (tf a, tf b)
  | EBin ("<->", a, b) -> Iff (tf a, tf b)
  | ENot a -> Not (tf a)
  | ETrue -> if env.in_program then tru_c else Tru
  | EFalse -> if env.in_program then Cmp (Le, Num 1, Num 0) else Fls
  | EQuant (q, k, b) ->
      if env.in_program then cerr env "quantifiers may not occur in programs";
      let b' =
        to_form
          {
            env with
            lvars = k :: env.lvars;
            svars = List.filter (( <> ) k) env.svars;
          }
          b
      in
      if q = "exists" then ExI (k, b') else AllI (k, b')
  | EBind (q, r, s, b) ->
      if env.in_program then cerr env "binders may not occur in programs";
      let b' =
        to_form
          {
            env with
            svars = s :: env.svars;
            lvars = List.filter (( <> ) s) env.lvars;
          }
          b
      in
      if q = "exists" then ExB (to_rel env r, s, b')
      else AllB (to_rel env r, s, b')
  | EDia (r, b) -> Dia (to_rel env r, tf b)
  | EBox (r, b) -> Box (to_rel env r, tf b)
  | EAt (s, b)
    when is_formula_ex b || match b with EApp _ | EId _ -> true | _ -> false
    -> (
      match b with
      | EApp (f, _) when List.mem_assoc f env.preds -> At (st_of_stx env s, tf b)
      | EApp (f, args) when f <> "Perm" -> (
          match expand env f args with
          | Some b' -> tf (EAt (s, b'))
          | None -> cerr env ("unknown macro " ^ f))
      | EId x when List.mem x env.svars -> tf b (* an error *)
      | EId _ -> cerr env "a term is used where a formula is expected"
      | _ -> At (st_of_stx env s, tf b))
  | EApp ("Perm", [ a; b; l; h ]) ->
      if env.in_program then cerr env "Perm may not occur in programs";
      let des = function
        | EId x ->
            no_state env x;
            DCur x
        | EAt (s, EId x) ->
            no_state env x;
            DAt (st_of_stx env s, x)
        | _ ->
            cerr env "arguments 1 and 2 of Perm must be designators x or @s x"
      in
      Perm (des a, des b, tt l, tt h)
  | EApp ("Perm", _) -> cerr env "Perm expects 4 arguments"
  | EApp (f, args) when List.mem_assoc f env.preds ->
      if env.in_program then
        cerr env ("the predicate " ^ f ^ " may not occur in programs");
      if List.length args <> List.assoc f env.preds then
        cerr env
          (Printf.sprintf "predicate %s expects %d arguments" f
             (List.assoc f env.preds));
      Pred (f, List.map tt args)
  | EApp (f, args) -> (
      match expand env f args with
      | Some e' -> tf e'
      | None -> cerr env ("unknown macro " ^ f))
  (* a term as a formula: t != 0, as in C (a formula as a term is Cond,
     1 or 0) *)
  | _ -> Not (Cmp (Eq, to_term env e, Num 0))

(* ------------------------------------------------------------------------- *)
(* Programs                                                                  *)
(* ------------------------------------------------------------------------- *)

type pre_stmt =
  | PCall of string * (bool * string) list
  | PAssign of string * ex * ex
  | PIf of ex
  | PRepeat
  | PEnd

(* a procedure as parsed, with the file where its fn is written
   (canonical) *)
type pre_proc = {
  pname : string;
  pparams : string list;
  pbody : pre_stmt list;
  pfile : string;
}

let p_params p =
  expect p "(";
  let params = ref [] in
  if peek p <> SYM ")" then (
    params := [ expect_id p ];
    while accept p "," do
      params := expect_id p :: !params
    done);
  expect p ")";
  List.rev !params

(** extern F(p1, ..., pm): a procedure whose body is unknown *)
let p_extern p =
  expect_kw p "extern";
  let name = expect_id p in
  (name, p_params p)

let p_proc p =
  expect_kw p "fn";
  let name = expect_id p in
  let params = ref (List.rev (p_params p)) in
  let body = ref [] in
  let idx = ref 0 in
  (* the body ends before the next declaration (Def. 2.2 of Graetz 2027);
     repeat can only be its last line. A body that does not end with repeat
     ends with the end, an implicit line of its own. A label is the number of
     the line, or $ for a repeat. *)
  let at_end () =
    match peek p with ID ("fn" | "extern") | EOF -> true | _ -> false
  in
  while not (at_end ()) do
    let start = p.pos and label = peek p in
    let fail_label msg =
      p.pos <- start;
      fail p msg
    in
    (match label with
    | INT n ->
        if n <> !idx then
          fail p (Printf.sprintf "line label %d, but this is line %d" n !idx);
        advance p
    | SYM "$" -> advance p
    | _ -> ());
    (match peek p with
    | ID x when List.mem x keywords && (peek2 p = SYM "=" || peek2 p = SYM "[")
      ->
        fail_keyword p x
    | ID "repeat" ->
        (* a statement before it (Def. 2.2 and ill-empty of Graetz 2027):
           a body of repeat alone has no state *)
        if !body = [] then
          fail p ("repeat needs a statement before it in " ^ name);
        advance p;
        body := PRepeat :: !body;
        ignore (accept p ";");
        if not (at_end ()) then
          fail p ("repeat must be the last line of " ^ name)
    | ID "call" ->
        advance p;
        let target =
          match peek p with
          | ID _ -> expect_id p
          | _ -> fail p "expected a procedure name as call target"
        in
        expect p "(";
        let args = ref [] in
        let p_arg () =
          if peek p = ID "ref" then (
            advance p;
            (true, expect_id p))
          else (false, expect_id p)
        in
        if peek p <> SYM ")" then (
          args := [ p_arg () ];
          while accept p "," do
            args := p_arg () :: !args
          done);
        expect p ")";
        body := PCall (target, List.rev !args) :: !body
    | ID "if" ->
        advance p;
        let c = p_expr p in
        expect_kw p "return";
        body := PIf c :: !body
    | ID x when peek2 p = SYM "=" || peek2 p = SYM "[" ->
        advance p;
        let i =
          if accept p "[" then (
            let i = p_expr p in
            expect p "]";
            i)
          else EInt 0
        in
        expect p "=";
        body := PAssign (x, i, p_expr p) :: !body
    | _ -> fail p "expected a statement");
    ignore (accept p ";");
    (match (label, !body) with
    | SYM "$", PRepeat :: _ -> ()
    | SYM "$", _ ->
        fail_label
          "the label $ is for repeat: the end after the last statement is \
           implicit"
    | _ -> ());
    incr idx
  done;
  (match !body with PRepeat :: _ -> () | _ -> body := PEnd :: !body);
  {
    pname = name;
    pparams = List.rev !params;
    pbody = List.rev !body;
    pfile = (try Unix.realpath p.file with Unix.Unix_error _ -> p.file);
  }

let check_dup file l what =
  let rec go = function
    | [] -> ()
    | x :: xs ->
        if List.mem x xs then
          raise (Parse_error (file ^ ": duplicate " ^ what ^ " " ^ x))
        else go xs
  in
  go l

let read_file f =
  let ic = open_in_bin f in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

(** The options of an input file,
    [options --proof-steps 220000 --rlimit 1000000;]: a statement of its own, at
    the start of the file or after a [;], read before the other statements (by
    cyclist qda prove) and blanked out for them, as its words need not be
    tokens. The text without it and its words. *)
let split_options s =
  let n = String.length s in
  (* the text with strings blanked out, newlines kept *)
  let b = Bytes.of_string s in
  let blank b i j =
    for k = i to min n j - 1 do
      if Bytes.get b k <> '\n' then Bytes.set b k ' '
    done
  in
  let i = ref 0 in
  while !i < n do
    let to_ j =
      blank b !i j;
      i := j
    in
    if s.[!i] = '"' then
      to_ (try String.index_from s (!i + 1) '"' + 1 with Not_found -> n)
    else incr i
  done;
  let code = Bytes.to_string b in
  let out = Bytes.of_string s in
  let words = ref [] in
  let re = Str.regexp "\\(\\`\\|;\\)[ \t\r\n]*options[ \t\r\n]" in
  let rec scan from =
    match Str.search_forward re code from with
    | exception Not_found -> ()
    | _ ->
        let start = Str.match_end () - 8 in
        let semi = try String.index_from code start ';' with Not_found -> n in
        let w =
          Str.split (Str.regexp "[ \t\r\n]+")
            (String.sub code (start + 7) (min n semi - start - 7))
        in
        words := !words @ w;
        blank out start (semi + 1);
        scan (min n semi)
  in
  scan 0;
  (Bytes.to_string out, !words)

(** An input file is a Markdown text (literate programming): its formulas are
    the code blocks

    ```qda ... ```

    in the order of the file; the rest is explanation, also code blocks of other
    languages and inline code. A code block of qda that would not be read, as
    one indented, one with ~~~ or one with more words after qda, is an error.
    All but the formulas is blanked out, newlines kept, so that the positions in
    messages are those of the file. *)
let formulas f s =
  let fail line msg =
    raise (Parse_error (Printf.sprintf "%s:%d:1: %s" f line msg))
  in
  let ticks l =
    let n = String.length l in
    let rec go i = if i < n && l.[i] = '`' then go (i + 1) else i in
    go 0
  in
  let blank l = String.make (String.length l) ' ' in
  (* the open code block: its line, its number of backticks, whether of qda *)
  let block = ref None and found = ref false in
  let lines =
    List.mapi
      (fun i l ->
        let n = ticks l in
        let info = String.trim (String.sub l n (String.length l - n)) in
        match !block with
        | None ->
            (* a fence of qda in another form: its formulas would be ignored *)
            let ind =
              let k = String.length l in
              let rec go i =
                if i < k && (l.[i] = ' ' || l.[i] = '\t') then go (i + 1) else i
              in
              go 0
            in
            let rest = String.sub l ind (String.length l - ind) in
            let run c =
              let k = String.length rest in
              let rec go i = if i < k && rest.[i] = c then go (i + 1) else i in
              go 0
            in
            let fc, k =
              if run '`' >= 3 then ('`', run '`') else ('~', run '~')
            in
            (if k >= 3 then
               let info' =
                 String.trim (String.sub rest k (String.length rest - k))
               in
               let first =
                 match
                   String.split_on_char ' '
                     (String.map (fun c -> if c = '\t' then ' ' else c) info')
                 with
                 | w :: _ -> w
                 | [] -> ""
               in
               if
                 first = "qda"
                 && (fc = '~' || not (String.contains info' '`'))
                 && not (ind = 0 && fc = '`' && info' = "qda")
               then
                 fail (i + 1)
                   "this code block is not read: a code block of formulas \
                    starts with ```qda alone, at the start of the line");
            if n >= 3 && not (String.contains info '`') then (
              block := Some (i + 1, n, info = "qda");
              if info = "qda" then found := true);
            blank l
        | Some (_, m, _) when n >= m && info = "" ->
            block := None;
            blank l
        | Some (_, _, qda) -> if qda then l else blank l)
      (String.split_on_char '\n' s)
  in
  (match !block with
  | Some (line, _, _) -> fail line "this code block does not end"
  | None -> ());
  if not !found then
    fail 1 "no formulas: they are the code blocks ```qda of the file";
  String.concat "\n" lines

let is_input_file f = Filename.check_suffix f ".qda.md"

(** The formulas of an input file. *)
let read_formulas f =
  if not (is_input_file f) then
    raise (Parse_error (f ^ ": an input file is a .qda.md file"));
  formulas f (read_file f)

(** The file [g] named in the file [f]: relative to the directory of [f]
    (without "./" for the current one). *)
let relative_to (f : string) (g : string) =
  if Filename.is_relative g && Filename.dirname f <> Filename.current_dir_name
  then Filename.concat (Filename.dirname f) g
  else g

(* an error in the file is reported when it is parsed *)
let file_options f =
  match read_formulas f with
  | s -> snd (split_options s)
  | exception Parse_error _ -> []

(* the procedures (fn), the extern procedures and the files included
   (relative to this file) of one program text *)
let p_program_text file s =
  let p = { toks = lex file s; pos = 0; file; params = [] } in
  let pre = ref [] and ext = ref [] and inc = ref [] in
  while peek p <> EOF do
    match peek p with
    | ID "fn" -> pre := p_proc p :: !pre
    | ID "extern" -> ext := p_extern p :: !ext
    | ID "include" -> (
        advance p;
        match peek p with
        | STR g ->
            advance p;
            ignore (accept p ";");
            inc :=
              (if Filename.is_relative g then
                 Filename.concat (Filename.dirname file) g
               else g)
              :: !inc
        | _ -> fail p "expected a file name in double quotes")
    | _ -> fail p "expected 'fn', 'extern' or 'include'"
  done;
  (List.rev !pre, List.rev !ext, List.rev !inc)

let canon_path f = try Unix.realpath f with Unix.Unix_error _ -> f

(* A program is a set of files, each taken once: those named (by program
   statements of an input file, or given to cyclist qda link) and those
   that they include. [program_parts roots]: the files with their texts,
   procedures and extern procedures, each file after the files it
   includes; a cycle of includes is an error. *)
let program_parts (roots : (string * string) list) =
  let taken = ref [] and parts = ref [] in
  let rec visit stack (file, text) =
    let key = canon_path file in
    if List.mem key stack then
      raise
        (Parse_error (List.hd stack ^ ": " ^ file ^ " is included in a cycle"));
    if not (List.mem key !taken) then (
      taken := key :: !taken;
      let pre, ext, inc = p_program_text file text in
      List.iter (fun g -> visit (key :: stack) (g, read_file g)) inc;
      parts := (file, text, pre, ext) :: !parts)
  in
  List.iter (visit []) roots;
  List.rev !parts

(* The program of parts: a procedure has a body (fn) in one file only, a
   procedure declared extern has the body of the file where its fn is
   written, and every declaration of a procedure has the same parameters;
   in one file, a name is declared once. *)
let rec merge_parts name parts : program =
  let err msg = raise (Parse_error msg) in
  List.iter
    (fun (f, _, pre, ext) ->
      check_dup f
        (List.map (fun pp -> pp.pname) pre @ List.map fst ext)
        "procedure")
    parts;
  let fns =
    List.fold_left
      (fun acc (f, _, pre, _) ->
        List.fold_left
          (fun acc pp ->
            match List.find_opt (fun (_, q) -> q.pname = pp.pname) acc with
            | Some (g, _) ->
                err
                  (pp.pname ^ " has a body in two files: " ^ Filename.basename g
                 ^ " and " ^ Filename.basename f)
            | None -> acc @ [ (f, pp) ])
          acc pre)
      [] parts
  in
  let fns = List.map snd fns in
  let ext =
    List.fold_left
      (fun acc (_, _, _, ext) ->
        List.fold_left
          (fun acc (x, ps) ->
            if List.exists (fun pp -> pp.pname = x) fns || List.mem_assoc x acc
            then acc
            else acc @ [ (x, ps) ])
          acc ext)
      [] parts
  in
  (* the parameters of x in each file that declares it *)
  let params x =
    List.concat_map
      (fun (f, _, pre, ext) ->
        List.filter_map
          (fun pp -> if pp.pname = x then Some (f, pp.pparams) else None)
          pre
        @ List.filter_map
            (fun (y, ps) -> if y = x then Some (f, ps) else None)
            ext)
      parts
  in
  List.iter
    (fun x ->
      match params x with
      | (f, ps) :: rest -> (
          match List.find_opt (fun (_, qs) -> qs <> ps) rest with
          | Some (g, _) ->
              err
                (x ^ " has other parameters in two files: "
               ^ Filename.basename f ^ " and " ^ Filename.basename g)
          | None -> ())
      | [] -> ())
    (List.map (fun pp -> pp.pname) fns @ List.map fst ext);
  build_program name fns ext

and build_program file pre ext : program =
  check_dup file
    (List.map (fun pp -> pp.pname) pre @ List.map fst ext)
    "procedure";
  (* Proc: the procedures (fn), then the extern ones, numbered in this order *)
  let ids =
    List.mapi
      (fun i x -> (x, i + 1))
      (List.map (fun pp -> pp.pname) pre @ List.map fst ext)
  in
  let is_proc x = List.mem_assoc x ids in
  let env =
    {
      procs = ids;
      macros = Hashtbl.create 1;
      lvars = [];
      svars = [];
      in_program = true;
      file;
      preds = [];
    }
  in
  let conv pp =
    check_dup file pp.pparams ("parameter in " ^ pp.pname ^ ":");
    List.iter
      (fun x ->
        if is_proc x then
          raise
            (Parse_error
               (file ^ ": procedure " ^ x ^ " used as a parameter of "
              ^ pp.pname)))
      pp.pparams;
    let stmts =
      List.map
        (function
          | PRepeat -> Repeat
          | PEnd -> End
          | PIf c -> IfRet (to_form env c)
          | PAssign (x, i, e) ->
              if is_proc x then
                raise
                  (Parse_error
                     (file ^ ": assignment to procedure " ^ x ^ " in "
                    ^ pp.pname));
              Assign (x, to_term env i, to_term env e)
          | PCall (t, args) ->
              let refs =
                List.filter_map (fun (r, y) -> if r then Some y else None) args
              in
              check_dup file refs ("ref argument in a call in " ^ pp.pname ^ ":");
              List.iter
                (fun (_, y) ->
                  if is_proc y then
                    raise
                      (Parse_error
                         (file ^ ": procedure " ^ y ^ " used as an argument in "
                        ^ pp.pname)))
                args;
              if not (List.mem_assoc t ids) then
                raise
                  (Parse_error
                     (file ^ ": call of " ^ t ^ " in " ^ pp.pname
                    ^ ", which is not declared (fn or extern)"));
              Call
                ( List.assoc t ids,
                  List.map (fun (r, y) -> if r then ByRef y else ByVal y) args
                ))
        pp.pbody
    in
    {
      name = pp.pname;
      id = List.assoc pp.pname ids;
      params = pp.pparams;
      body = Array.of_list stmts;
    }
  in
  let procs = List.map conv pre in
  let externs =
    List.map
      (fun (x, ps) ->
        check_dup file ps ("parameter in " ^ x ^ ":");
        { name = x; id = List.assoc x ids; params = ps; body = [||] })
      ext
  in
  (* a call has exactly one argument per parameter (Def. 2.2 of
     Graetz 2027) *)
  List.iter
    (fun p ->
      Array.iter
        (function
          | Call (g, args) -> (
              match List.find_opt (fun q -> q.id = g) (procs @ externs) with
              | Some q when List.length q.params <> List.length args ->
                  raise
                    (Parse_error
                       (Printf.sprintf
                          "%s: call of %s in %s with %d arguments, but %s has \
                           %d parameters"
                          file q.name p.name (List.length args) q.name
                          (List.length q.params)))
              | _ -> ())
          | _ -> ())
        p.body)
    procs;
  let vars = program_vars (procs @ externs) in
  (match List.find_opt is_proc vars with
  | Some x ->
      raise (Parse_error (file ^ ": procedure " ^ x ^ " used as a variable"))
  | None -> ());
  { procs; externs; vars; names = ids }

(* The program of program texts (file, text) and of the files they
   include: each root with its includes is a program by itself, and all
   together are one (merge_parts). *)
let program_of_texts (roots : (string * string) list) : program =
  let name = String.concat ", " (List.map fst roots) in
  match roots with
  | [] -> merge_parts name []
  | [ _ ] -> merge_parts name (program_parts roots)
  | _ ->
      List.iter
        (fun (f, t) -> ignore (merge_parts f (program_parts [ (f, t) ])))
        roots;
      merge_parts name (program_parts roots)

let parse_program_string ?(file = "<program>") (s : string) : program =
  program_of_texts [ (file, s) ]

(** The program of several files, each taken once (a file given or included
    twice counts once), with the files they include. *)
let parse_program_files (fs : string list) : program =
  program_of_texts (List.map (fun f -> (f, read_file f)) fs)

let parse_program_file f = parse_program_files [ f ]

(** The texts of the files of the program of [fs] (with the files they include,
    each once), for the checksum. *)
let program_texts (fs : string list) : string list =
  List.map
    (fun (_, t, _, _) -> t)
    (program_parts (List.map (fun f -> (f, read_file f)) fs))

(* ------------------------------------------------------------------------- *)
(* Input files (.qda.md): QDA formulas to prove, with abbreviations          *)
(* ------------------------------------------------------------------------- *)

(* An input file contains nothing but QDA formulas and abbreviations:

     program "file.repeat";            the program P that validity refers to
     define \Name := phi;               an abbreviation (formula or term)
     define \Name(x, y) := phi;         ... with parameters (terms, formulas,
                                        variables, states, procedures or
                                        relations)
     assert name: phi;                  a QDA formula phi, to prove |=QDA phi
     assert name by a, b: phi;          ... using the earlier a and b only
     assert_helper name by a: phi;      ... a helper of the main assertions:
                                        the same, but when it is not proved,
                                        the result names the main assertions
                                        that need it
     assume name: phi;                  a QDA formula, trusted; a closed one
                                        about the predicates alone (an axiom)
                                        is given to the solver where named
     assert name by a, b;               the assumption name of a file read,
                                        proved here (its formula from there)
     use_proved "file.qda.md";          the assertions of another file, proved
                                        there (its .verified record)
     predicate \Name(x, y);             an abbreviation without a
                                        definition (a predicate symbol); a
                                        file that reads this one may define it

   An abbreviation is expanded where it is used; a plain name is never an
   abbreviation, so a formula means the same in every file that reads it.
   There are no other items:
   assumptions such as pre-conditions are abbreviations that occur on the
   left of an implication, as the labeled assumptions of Graetz, Haehnle
   and Bubel 2022. *)

type goal = {
  gname : string;
  gform : form;
  gline : int;
  gassume : bool;  (** assume name: phi (not proved, trusted) *)
  gfile : string option;  (** read by use_proved "gfile" (as written there) *)
  gusing : string list;
      (** assert n by n1, ..., nk: phi: the earlier assumptions and assertions
          its proof uses (no others) *)
  ghelper : bool;  (** assert_helper: a helper of the main assertions *)
}

type input = {
  program_files : string list;
      (** the files of its program statements (relative to the input file) *)
  program : program;
  goals : goal list;
  defs : (string * form) list;  (** formula abbreviations without parameters *)
  predicates : (string * int) list;
      (** predicate \N(x, y): the name and the arity *)
  defined_predicates : string list;
      (** the predicates of the files read that an abbreviation here defines *)
  files_read : string list;
      (** the files of use_proved in the input file (as written there) *)
  trusted : string list;
      (** the assumptions not discharged: those of the input file and of the
          files read, directly or not, that are not proved here or in a file
          read (assert NAME;) *)
}

type pre_item =
  | IProgram of string
  | IDefine of string * string list * ex
  | IAssert of string * ex * int * string list * bool
      (** assert n by n1, ..., nk: phi; true: assert_helper *)
  | IObligation of string * int * string list * bool
      (** assert n by n1, ..., nk; (the assumption n of a file read) *)
  | IPredicate of string * int
  | IAssume of string * ex * int
  | IUseProved of string

(* by n1, ..., nk (after the name of an assertion) *)
let p_by p =
  if peek p <> ID "by" then []
  else (
    advance p;
    let l = ref [ expect_id p ] in
    while accept p "," do
      l := expect_id p :: !l
    done;
    List.rev !l)

let p_items p =
  let items = ref [] in
  while peek p <> EOF do
    (match peek p with
    | ID "program" -> (
        advance p;
        match peek p with
        | STR s ->
            advance p;
            expect p ";";
            items := IProgram s :: !items
        | _ -> fail p "expected a file name in double quotes")
    | ID "define" ->
        let line = p.toks.(p.pos).line in
        advance p;
        let name = expect_abbr p in
        Hashtbl.replace decl_lines (p.file, name) line;
        let params = ref [] in
        if accept p "(" then (
          if peek p <> SYM ")" then (
            params := [ expect_id p ];
            while accept p "," do
              params := expect_id p :: !params
            done);
          expect p ")");
        expect p ":=";
        p.params <- !params;
        let body = p_expr p in
        p.params <- [];
        (* a definition uses only its parameters: so a binder around a use
           binds no name of the body, and the body means the same in every
           file and at every use *)
        (match
           List.filter (fun x -> not (List.mem x !params)) (free_ex [] body)
         with
        | [] -> ()
        | x :: _ ->
            raise
              (Parse_error
                 (Printf.sprintf
                    "%s:%d: %s uses %s, which is not a parameter: a definition \
                     uses only its parameters"
                    p.file line name x)));
        expect p ";";
        items := IDefine (name, List.rev !params, body) :: !items
    | ID (("assert" | "assert_helper" | "assume") as kw) ->
        let line = p.toks.(p.pos).line in
        advance p;
        let name = expect_id p in
        if kw = "assume" && peek p = ID "by" then
          fail p "an assumption has no by clause";
        let by = p_by p in
        if kw <> "assume" && accept p ";" then
          items := IObligation (name, line, by, kw = "assert_helper") :: !items
        else (
          expect p ":";
          let e = p_expr p in
          expect p ";";
          items :=
            (if kw = "assume" then IAssume (name, e, line)
             else IAssert (name, e, line, by, kw = "assert_helper"))
            :: !items)
    | ID "use_proved" -> (
        advance p;
        match peek p with
        | STR s ->
            advance p;
            expect p ";";
            items := IUseProved s :: !items
        | _ -> fail p "expected a file name in double quotes")
    | ID "predicate" ->
        (* an abbreviation without a definition: \N or \N(x, y), with the
           names of its arguments *)
        let line = p.toks.(p.pos).line in
        advance p;
        let name = expect_abbr p in
        Hashtbl.replace decl_lines (p.file, name) line;
        let params = ref [] in
        if accept p "(" then (
          if peek p <> SYM ")" then (
            params := [ expect_id p ];
            while accept p "," do
              params := expect_id p :: !params
            done);
          expect p ")");
        expect p ";";
        items := IPredicate (name, List.length !params) :: !items
    | ID "relation" -> fail p "a predicate is declared by predicate \\N(x, y);"
    | ID "axiom" -> fail p "an axiom is an assumption: assume name: phi;"
    | _ ->
        fail p
          "expected 'program', 'define', 'predicate', 'assert', \
           'assert_helper', 'assume' or 'use_proved'");
    ()
  done;
  List.rev !items

(** The items of an input file, read from the file at every call. *)
let items_of (f : string) : pre_item list =
  p_items
    {
      toks = lex ~comments:false f (fst (split_options (read_formulas f)));
      pos = 0;
      file = f;
      params = [];
    }

(* the files of the program statements among the items of the input file
   [f], relative to [f] *)
let program_files_in f items =
  List.filter_map
    (function IProgram s -> Some (relative_to f s) | _ -> None)
    items

(** The files of the program statements of the input file [f]: together, with
    the files they include, they are its program. *)
let program_files_of (f : string) : string list =
  program_files_in f (items_of f)

let rec string_of_rx = function
  | XRel r -> string_of_rel r
  | XParam x -> x
  | XAlt (a, b) -> "(" ^ string_of_rx a ^ " | " ^ string_of_rx b ^ ")"
  | XSeq (a, b) -> string_of_rx a ^ "." ^ string_of_rx b
  | XStar a -> "(" ^ string_of_rx a ^ ")*"

(* the first part of the body e of a definition with the parameters ps that
   depends on the state, as written (also in an abbreviation used) *)
let rec state_part env ps seen e =
  let f = state_part env ps seen in
  let first l = List.find_map Fun.id l in
  match e with
  | EInt _ | ETrue | EFalse | EId _ | ERel _ -> None
  | ETar -> Some "&tar"
  | EState -> Some "&state"
  | EAt (s, _) -> Some ("@" ^ s)
  | EDia (r, _) -> Some ("<" ^ string_of_rx r ^ ">")
  | EBox (r, _) -> Some ("[" ^ string_of_rx r ^ "]")
  | EBind (q, r, s, _) ->
      Some
        (q
        ^ (if q = "exists" then "<" ^ string_of_rx r ^ ">"
           else "[" ^ string_of_rx r ^ "]")
        ^ " " ^ s ^ ".")
  | EIdx (x, _) -> Some (x ^ "[...]")
  | EApp (g, args) -> (
      match first (List.map f args) with
      | Some s -> Some s
      | None -> (
          match Hashtbl.find_opt env.macros g with
          | Some mac when not (List.mem g seen) ->
              Option.map
                (fun s -> s ^ " in " ^ g)
                (state_part env mac.mparams (g :: seen) mac.mbody)
          | _ -> None))
  | EBin (_, a, b) -> first [ f a; f b ]
  | ETern (c, a, b) -> first [ f c; f a; f b ]
  | ENeg a | ENot a | EQuant (_, _, a) -> f a

(* the definition [mac] in the file def of the predicate n declared in the
   file decl: a predicate over its arguments, the same in every state, as decl was
   proved for every such predicate (doc/qda/specification.md, "Predicates &
   Assumptions") *)
let unprefix g =
  if String.length g > 2 && String.sub g 0 2 = "./" then
    String.sub g 2 (String.length g - 2)
  else g

(* where file defines or declares \n: file:line *)
let decl_place file n =
  match Hashtbl.find_opt decl_lines (file, n) with
  | Some l -> unprefix file ^ ":" ^ string_of_int l
  | None -> unprefix file

let check_pred_def env n (mac : macro) ~def ~decl =
  let rigid =
    try
      let f =
        to_form env
          (List.fold_right
             (fun x b -> EQuant ("forall", x, b))
             mac.mparams mac.mbody)
      in
      is_dist_rigid_f f && fv_form f = ([], [])
    with Parse_error _ -> false
  in
  if not rigid then
    let at = decl_place def n in
    let part =
      match state_part env mac.mparams [] mac.mbody with
      | Some s -> " (" ^ s ^ ")"
      | None -> ""
    in
    raise
      (Parse_error
         (Printf.sprintf
            "%s: the definition of %s depends on the state%s, but %s is a \
             predicate of %s: a predicate depends only on its arguments"
            at n part n (unprefix decl)))

(* the assumptions that an assertion rests on: those that its by names
   give, directly or through assertions (of its file or of the files read).
   [deps i] is None for an assumption i and the items that the by names of
   the assertion i give otherwise; [roots] are those of the assertion
   itself. The reading of files read by use_proved and link use it. *)
let rests_on (deps : 'a -> 'a list option) (roots : 'a list) : 'a list =
  let rec go seen acc = function
    | [] -> acc
    | i :: rest -> (
        if List.memq i seen then go seen acc rest
        else
          match deps i with
          | None -> go (i :: seen) (i :: acc) rest
          | Some ds -> go (i :: seen) acc (ds @ rest))
  in
  go [] [] roots

(* the names [names] occur in e, also through the abbreviations of env *)
let rec mentions env names seen e =
  let m = mentions env names seen in
  let through f =
    match Hashtbl.find_opt env.macros f with
    | Some mac when not (List.mem f seen) ->
        mentions env names (f :: seen) mac.mbody
    | _ -> false
  in
  match e with
  | EApp (f, args) -> List.mem f names || List.exists m args || through f
  | EId x -> List.mem x names || through x
  | EIdx (_, a)
  | EAt (_, a)
  | ENeg a
  | ENot a
  | EQuant (_, _, a)
  | EBind (_, _, _, a)
  | EDia (_, a)
  | EBox (_, a) ->
      m a
  | EBin (_, a, b) -> m a || m b
  | ETern (c, a, b) -> m c || m a || m b
  | EInt _ | ETar | EState | ETrue | EFalse | ERel _ -> false

(* The items of the file gf as a file that reads it by use_proved sees
   them, each with the file it comes from: its assertions as assumptions
   (without the helpers), its assumptions, abbreviations, predicates and
   axioms, and those of the files it reads itself (recursively). A
   predicate of such a file that gf defines is replaced (its axioms are
   assertions of gf: assumptions here). Every file is read once: [seen]
   holds the files read for the input file (and the input file), so a
   file read twice, by a cycle or by two ways (a diamond), is an error.
   The program of each file must be compatible with [prog]. *)
(* an input file that names no program *)
let no_program : program = { procs = []; externs = []; vars = []; names = [] }

(* the extern procedures of the program of each file read by use_proved *)
let file_externs : (string, string list) Hashtbl.t = Hashtbl.create 8

(* The names of assertions and assumptions are unique among all items that
   a file reads, from whatever file, and its own: by and the hypotheses of
   use_proved go by names. [add_labels from tbl items] adds the names of
   items (with their files) to tbl, the error is one of from. *)
let add_labels from (tbl : (string, string * int) Hashtbl.t) items =
  List.iter
    (function
      | (IAssert (n, _, l, _, _) | IAssume (n, _, l)), o -> (
          match Hashtbl.find_opt tbl n with
          | Some (o', l') ->
              raise
                (Parse_error
                   (Printf.sprintf
                      "%s: %s is declared twice: at %s:%d and at %s:%d" from n
                      (unprefix o') l' (unprefix o) l))
          | None -> Hashtbl.replace tbl n (o, l))
      | _ -> ())
    items

(* [pfiles]: the program files of the input file and of the files read so
   far; an assertion of a file read holds for its program, and for the
   program of all of them if they load together as one program: then a
   procedure has one body and the same parameters in all of them *)
let rec read_assumed ?(insts = ref []) ~(pfiles : string list ref) ~seen ~from
    gf : (pre_item * string) list =
  let canon = try Unix.realpath gf with Unix.Unix_error _ -> gf in
  if List.mem canon !seen then
    raise
      (Parse_error
         (from ^ ": " ^ gf
        ^ " is read twice by use_proved (a cycle or two ways to it)"));
  seen := canon :: !seen;
  let items = items_of gf in
  let rel_to g =
    if Filename.is_relative g then Filename.concat (Filename.dirname gf) g
    else g
  in
  let gpf = program_files_in gf items in
  let gp =
    try parse_program_files gpf
    with Parse_error m -> raise (Parse_error (gf ^ ": " ^ m))
  in
  Hashtbl.replace file_externs gf
    (List.map (fun (q : proc) -> q.name) gp.externs);
  if gpf <> [] then (
    let all = !pfiles @ gpf in
    (try ignore (parse_program_files all)
     with Parse_error m ->
       raise
         (Parse_error
            (Printf.sprintf
               "%s: the program of %s does not fit the program of this file \
                and of the files read before: %s"
               from gf m)));
    pfiles := all);
  let defined n =
    List.find_map
      (function
        | IDefine (n', ps, _) when n' = n -> Some (List.length ps) | _ -> None)
      items
  in
  let all =
    List.concat_map
      (fun it ->
        match it with
        | IProgram _ -> []
        | IAssert (n, ex, l, by, h) -> [ (IAssert (n, ex, l, by, h), gf) ]
        | IUseProved h ->
            let sub = read_assumed ~insts ~pfiles ~seen ~from:gf (rel_to h) in
            let inst =
              List.filter_map
                (function
                  | IPredicate (n, k), o -> (
                      match defined n with
                      | Some k' when k' <> k ->
                          raise
                            (Parse_error
                               (gf ^ ": " ^ n
                              ^ " is defined with another arity than the \
                                 predicate of " ^ o))
                      | Some _ ->
                          insts := (n, o, gf) :: !insts;
                          Some n
                      | None -> None)
                  | _ -> None)
                sub
            in
            List.filter_map
              (fun (it', o) ->
                match it' with
                | IPredicate (n, _) when List.mem n inst -> None
                | _ -> Some (it', o))
              sub
        | it -> [ (it, gf) ])
      items
  in
  (* an assumption of a file read that gf proves (assert n;) is an
     assertion of gf, with the formula of the assumption *)
  let proved =
    List.filter_map
      (function IObligation (n, _, _, _), _ -> Some n | _ -> None)
      all
  in
  let result =
    List.filter_map
      (fun (it, o) ->
        match it with
        | IAssume (n, _, _) when List.mem n proved -> None
        | IObligation (n, l, by, h) -> (
            match
              List.find_map
                (function
                  | IAssume (n', ex, _), _ when n' = n -> Some ex | _ -> None)
                all
            with
            | Some ex -> Some (IAssert (n, ex, l, by, h), o)
            | None ->
                raise
                  (Parse_error
                     (gf ^ ": assert " ^ n ^ ": no assumption " ^ n
                    ^ " of a file read")))
        | _ -> Some (it, o))
      all
  in
  add_labels gf (Hashtbl.create 16) result;
  result

(* the procedure F of an assertion A -> psi with a conjunct &tar == F of A *)
let tar_proc (f : form) =
  let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
  match f with
  | Imp (a, _) ->
      List.find_map
        (function
          | Cmp (Eq, Tar, Num n) | Cmp (Eq, Num n, Tar) -> Some n | _ -> None)
        (conjs a)
  | _ -> None

let proc_name (prog : program) id =
  match List.find_opt (fun (_, i) -> i = id) prog.names with
  | Some (n, _) -> n
  | None -> ""

(** Parse an input file. Its program is that of the files of its program
    statements (relative to the input file), all together; without one, the
    formulas are about any states ([no_program]). *)
let parse_input_file (f : string) : input =
  let pre = items_of f in
  let pfiles = program_files_in f pre in
  let prog = parse_program_files pfiles in
  let read_pfiles = ref pfiles in
  let env =
    ref
      {
        procs = prog.names;
        macros = Hashtbl.create 16;
        lvars = [];
        svars = [];
        in_program = false;
        file = f;
        preds = [];
      }
  in
  let goals = ref [] and defs = ref [] in
  (* abbreviations that define predicates of a file read by use_proved:
     registered there, wherever they stand *)
  let early = ref [] in
  (* the file of each abbreviation known here *)
  let origin : (string, string) Hashtbl.t = Hashtbl.create 16 in
  (* the file of each predicate declared here or in a file read *)
  let pred_origin : (string, string) Hashtbl.t = Hashtbl.create 8 in
  let declared_twice e n g =
    match Hashtbl.find_opt pred_origin n with
    | Some o ->
        cerr e
          (Printf.sprintf "%s is declared twice: at %s and at %s" n
             (decl_place o n) (decl_place g n))
    | None -> Hashtbl.replace pred_origin n g
  in
  let twice e n g =
    cerr e
      (Printf.sprintf "%s is defined twice: at %s and at %s" n
         (decl_place (Hashtbl.find origin n) n)
         (decl_place g n))
  in
  (* the definitions of predicates of files read, checked at the end, when
     every abbreviation that they use is known *)
  let pred_defs = ref [] in
  let files_read = ref [] and trusted = ref [] and defined_preds = ref [] in
  (* the assumptions of the files read that this file proves (assert n;),
     with their formulas *)
  let proved_here =
    List.filter_map
      (function IObligation (n, _, _, _) -> Some n | _ -> None)
      pre
  in
  let read_formula : (string, form) Hashtbl.t = Hashtbl.create 8 in
  (* the files read by use_proved, each once *)
  let seen = ref [ (try Unix.realpath f with Unix.Unix_error _ -> f) ] in
  (* the assumptions and assertions named by a by and not declared here:
     those read by use_proved (others would not be used) *)
  let here =
    List.filter_map
      (function
        | IAssert (n, _, _, _, _) | IAssume (n, _, _) -> Some n | _ -> None)
      pre
  in
  (* the names of the assertions and assumptions of this file and of all
     files read *)
  let labels = Hashtbl.create 16 in
  add_labels f labels (List.map (fun it -> (it, f)) pre);
  let named =
    List.filter
      (fun n -> not (List.mem n here || List.mem n proved_here))
      (List.concat_map
         (function
           | IAssert (_, _, _, u, _) | IObligation (_, _, u, _) -> u | _ -> [])
         pre)
  in
  List.iter
    (fun it ->
      let e = !env in
      match it with
      | IProgram _ -> ()
      | IDefine (n, ps, body) -> (
          if List.mem_assoc n e.preds then cerr e (n ^ " is a predicate");
          if List.mem n !early then early := List.filter (( <> ) n) !early
          else if Hashtbl.mem e.macros n then twice e n f;
          Hashtbl.replace origin n f;
          Hashtbl.replace e.macros n { mparams = ps; mbody = body };
          if ps = [] && is_formula_ex body then
            try defs := (n, to_form e body) :: !defs with Parse_error _ -> ())
      | IAssert (n, ex, line, _, _) | IAssume (n, ex, line) ->
          if List.exists (fun g -> g.gname = n) !goals then
            cerr e (n ^ " is declared twice");
          let gassume = match it with IAssume _ -> true | _ -> false in
          if gassume then trusted := n :: !trusted;
          let gusing = match it with IAssert (_, _, _, u, _) -> u | _ -> [] in
          let ghelper =
            match it with IAssert (_, _, _, _, h) -> h | _ -> false
          in
          List.iter
            (fun m ->
              if not (List.exists (fun g -> g.gname = m) !goals) then
                cerr e ("by " ^ m ^ ": no assumption or assertion before"))
            gusing;
          goals :=
            {
              gname = n;
              gform = to_form e ex;
              gline = line;
              gassume;
              gfile = None;
              gusing;
              ghelper;
            }
            :: !goals
      | IObligation (n, line, gusing, ghelper) ->
          if List.exists (fun g -> g.gname = n) !goals then
            cerr e (n ^ " is declared twice");
          let a =
            match Hashtbl.find_opt read_formula n with
            | Some a -> a
            | None ->
                cerr e
                  ("assert " ^ n ^ ": without a formula, " ^ n
                 ^ " must be an assumption of a file read before")
          in
          List.iter
            (fun m ->
              if not (List.exists (fun g -> g.gname = m) !goals) then
                cerr e ("by " ^ m ^ ": no assumption or assertion before"))
            gusing;
          goals :=
            {
              gname = n;
              gform = a;
              gline = line;
              gassume = false;
              gfile = None;
              gusing;
              ghelper;
            }
            :: !goals
      | IUseProved g ->
          let g0 =
            g
            (* the file as written here; g below is where an item comes from *)
          in
          files_read := g0 :: !files_read;
          (* the assertions of g (not the helpers) and its assumptions, as
             assumptions; its abbreviations; its predicates, unless defined
             here (then its axioms about them are assertions here) *)
          let gf =
            if Filename.is_relative g then
              Filename.concat (Filename.dirname f) g
            else g
          in
          (* the predicates that a file read defines for a file it reads *)
          let insts = ref [] in
          let gitems =
            read_assumed ~insts ~pfiles:read_pfiles ~seen ~from:f gf
          in
          (* a name declared twice is an error, also if no by names it:
             one of them would be hidden *)
          add_labels f labels gitems;
          let ge =
            ref
              {
                procs = prog.names;
                macros = Hashtbl.create 16;
                lvars = [];
                svars = [];
                in_program = false;
                file = gf;
                preds = [];
              }
          in
          let inst = ref [] in
          let obligations = ref [] and deferred = ref [] in
          let declared n =
            List.exists (fun g -> g.gname = n) !goals
            || Hashtbl.mem read_formula n
            || List.exists (fun (n', _, _, _) -> n' = n) !deferred
          in
          (* the abbreviations first: one of a file may define a predicate
             of a file it reads, whose items come before it *)
          List.iter
            (function
              | IDefine (n, ps, body), g ->
                  if Hashtbl.mem e.macros n then twice e n g;
                  Hashtbl.replace origin n g;
                  let mac = { mparams = ps; mbody = body } in
                  Hashtbl.replace !ge.macros n mac;
                  Hashtbl.replace e.macros n mac
              | _ -> ())
            gitems;
          List.iter
            (function
              | IDefine (n, ps, body), _ when ps = [] && is_formula_ex body -> (
                  try defs := (n, to_form e body) :: !defs
                  with Parse_error _ -> ())
              | _ -> ())
            gitems;
          List.iter
            (fun (n, o, d) ->
              Option.iter
                (fun mac -> pred_defs := (n, mac, d, o) :: !pred_defs)
                (Hashtbl.find_opt e.macros n))
            !insts;
          List.iter
            (fun (it, g) ->
              let g_e = { !ge with file = g } in
              match it with
              | IProgram _ | IUseProved _ | IDefine _ | IObligation _ ->
                  () (* not in what read_assumed gives; abbreviations above *)
              | IPredicate (n, k) -> (
                  declared_twice e n g;
                  (* an abbreviation of this file defined further down *)
                  (if not (Hashtbl.mem e.macros n) then
                     match
                       List.find_map
                         (function
                           | IDefine (n', ps, body) when n' = n ->
                               Some (ps, body)
                           | _ -> None)
                         pre
                     with
                     | Some (ps, body) ->
                         Hashtbl.replace e.macros n
                           { mparams = ps; mbody = body };
                         Hashtbl.replace origin n f;
                         early := n :: !early
                     | None -> ());
                  match Hashtbl.find_opt e.macros n with
                  | Some mac ->
                      if List.length mac.mparams <> k then
                        cerr e
                          (n
                         ^ " is defined here with another arity than the \
                            predicate of " ^ g);
                      pred_defs := (n, mac, f, g) :: !pred_defs;
                      Hashtbl.replace g_e.macros n mac;
                      (* the abbreviations of this file that the definition
                         uses, directly or not, also those defined further
                         down: the formulas of g are expanded with them *)
                      let rec carry seen (m : macro) =
                        List.iter
                          (fun a ->
                            if not (List.mem a seen || Hashtbl.mem g_e.macros a)
                            then
                              match
                                match Hashtbl.find_opt e.macros a with
                                | Some m' -> Some m'
                                | None ->
                                    List.find_map
                                      (function
                                        | IDefine (n', ps, body) when n' = a ->
                                            Some { mparams = ps; mbody = body }
                                        | _ -> None)
                                      pre
                              with
                              | Some m' ->
                                  Hashtbl.replace g_e.macros a m';
                                  carry (a :: seen) m'
                              | None -> ())
                          (apps m.mbody)
                      in
                      carry [ n ] mac;
                      (* a formula about numbers: an error of the definition
                         is reported where it stands, not where g uses it *)
                      (let place =
                         match Hashtbl.find_opt origin n with
                         | Some o -> decl_place o n
                         | None -> unprefix f
                       in
                       let use =
                         if mac.mparams = [] then EId n
                         else EApp (n, List.map (fun x -> EId x) mac.mparams)
                       in
                       try
                         ignore
                           (to_form { g_e with file = place }
                              (List.fold_right
                                 (fun x b -> EQuant ("forall", x, b))
                                 mac.mparams use))
                       with Parse_error m ->
                         raise
                           (Parse_error
                              (Printf.sprintf
                                 "%s (in the definition of %s, a predicate of \
                                  %s)"
                                 m n (unprefix g))));
                      inst := n :: !inst;
                      if not (List.mem n !defined_preds) then
                        defined_preds := !defined_preds @ [ n ]
                  | None ->
                      env := { !env with preds = !env.preds @ [ (n, k) ] };
                      ge := { g_e with preds = g_e.preds @ [ (n, k) ] })
              | IAssume (n, ex, line) ->
                  if declared n then
                    cerr e (n ^ " is declared twice (here and in " ^ g ^ ")");
                  let a = to_form g_e ex in
                  (* an assumption of g that this file proves (assert n;) is
                     an assertion here, stated where it stands, and a
                     hypothesis of the assertions of g at the frames below
                     theirs (doc/qda/calculus.md, "use_proved") *)
                  if List.mem n proved_here then (
                    Hashtbl.replace read_formula n a;
                    obligations := (g, n, a) :: !obligations)
                  else (
                    (* trusted here also if no by names it: an assertion
                       read may rest on it *)
                    trusted := n :: !trusted;
                    if List.mem n named then
                      goals :=
                        {
                          gname = n;
                          gform = a;
                          gline = line;
                          gassume = true;
                          gfile = Some g0;
                          gusing = [];
                          ghelper = false;
                        }
                        :: !goals)
              | IAssert (n, _, _, _, _) when not (List.mem n named) -> ()
              | IAssert (n, ex, line, _, _) ->
                  if declared n then
                    cerr e (n ^ " is declared twice (here and in " ^ g ^ ")");
                  deferred := (n, to_form g_e ex, line, g) :: !deferred)
            gitems;
          (* the assertions read, each with the assumptions that it rests on
             and that are obligations here as hypotheses at the frames below,
             whatever file they come from *)
          let by_name n =
            List.find_opt
              (function
                | (IAssert (n', _, _, _, _) | IAssume (n', _, _)), _ -> n' = n
                | _ -> false)
              gitems
          in
          let named = function
            | IAssert (n, _, _, by, _), _ ->
                List.filter_map by_name (List.filter (( <> ) n) by)
            | _ -> []
          in
          let deps = function IAssume _, _ -> None | it -> Some (named it) in
          List.iter
            (fun (n, a, line, _) ->
              let rests =
                List.filter_map
                  (function IAssume (m, _, _), _ -> Some m | _ -> None)
                  (rests_on deps
                     (match by_name n with Some it -> named it | None -> []))
              in
              (* a closed one (about the predicates alone) holds at every
                 state: at the first state of the frame, as a precondition *)
              let below b =
                if is_dist_rigid_f b && fv_form b = ([], []) then
                  Dia (RLet (L 0), b)
                else ExB (RLet (L 0), "_e", Box (RStar RAny, b))
              in
              let rs =
                List.filter_map
                  (fun (_, m, b) ->
                    if List.mem m rests then Some (below b) else None)
                  (List.rev !obligations)
              in
              let a =
                if rs = [] then a
                else
                  match a with
                  | Imp (x, y) -> Imp (conj (x :: rs), y)
                  | _ -> Imp (conj rs, a)
              in
              goals :=
                {
                  gname = n;
                  gform = a;
                  gline = line;
                  gassume = true;
                  gfile = Some g0;
                  gusing = [];
                  ghelper = false;
                }
                :: !goals)
            (List.rev !deferred)
      | IPredicate (n, k) ->
          if Hashtbl.mem e.macros n then
            cerr e
              (Printf.sprintf "%s is defined at %s and declared at %s" n
                 (decl_place (Hashtbl.find origin n) n)
                 (decl_place f n));
          declared_twice e n f;
          env := { e with preds = e.preds @ [ (n, k) ] })
    pre;
  List.iter
    (fun (n, mac, d, o) -> check_pred_def !env n mac ~def:d ~decl:o)
    (List.rev !pred_defs);
  {
    program_files = pfiles;
    program = prog;
    goals = List.rev !goals;
    defs = List.rev !defs;
    predicates = !env.preds;
    defined_predicates = !defined_preds;
    files_read = List.rev !files_read;
    trusted = List.rev !trusted;
  }

(** A closed formula about the predicates and numbers alone (an axiom): no
    state, no program variable. Named after by, it is given to the solver. *)
let closed_formula (f : form) = is_dist_rigid_f f && fv_form f = ([], [])

(** The files that an input file reads by use_proved (relative to it). *)
let reads_of_input (f : string) : string list =
  List.filter_map
    (function IUseProved g -> Some (relative_to f g) | _ -> None)
    (items_of f)

(** The programs other than [own] of the input file [f] and of the files it
    reads, directly or not (each once): a file that reads [f] by use_proved is
    fully verified only after linking with them. *)
let other_programs ~(own : string list) (f : string) : string list =
  let canon = canon_path in
  let own = List.map canon own in
  let seen = ref [] and found = ref [] in
  let rec visit g =
    if not (List.mem (canon g) !seen) then (
      seen := canon g :: !seen;
      List.iter
        (fun p ->
          if
            not
              (List.mem (canon p) own
              || List.exists (fun q -> canon q = canon p) !found)
          then found := !found @ [ p ])
        (program_files_of g);
      List.iter visit (reads_of_input g))
  in
  visit f;
  !found

(** The checksum of a proved input file (MD5, hex): of its formulas (not the
    text around them), the program it names (with the programs it includes) and
    the checksums of the files it reads by use_proved (computed from their
    contents), so that a change to any of them changes it. *)
let rec file_sum (f : string) : string =
  (* the code blocks, the options in them included *)
  let text = read_formulas f in
  let items = items_of f in
  let rel g =
    if Filename.is_relative g then Filename.concat (Filename.dirname f) g else g
  in
  let code =
    String.concat "\n"
      (List.filter
         (fun l -> String.trim l <> "")
         (String.split_on_char '\n' text))
  in
  let prog = program_texts (program_files_in f items) in
  let reads =
    List.filter_map
      (function IUseProved g -> Some (file_sum (rel g)) | _ -> None)
      items
  in
  Digest.to_hex (Digest.string (String.concat "\000" ((code :: prog) @ reads)))

(** The trust version of the prover: raised after a soundness bug is fixed, so
    that every proof recorded before counts as outdated (a record counts only
    with the same trust version). Not raised for a change that only makes the
    prover stronger.
    - 0: the records without a version (one line, the checksum).
    - 1: an abbreviation \N never captures a plain name and its body uses only
      its parameters; an assertion read by use_proved gets the hypothesis of
      every assumption proved here that it rests on, also from a file in
      between; the definition of a predicate of a file read depends only on its
      arguments; the names of the assertions and assumptions are unique among a
      file and all files that it reads; an abbreviation is defined once among
      them; no name of a formula starts with _ (reserved for the bound names
      renamed in an abbreviation); a proof is recorded only if its file is the
      same at the end of the run as when it was read, and link checks the same;
      a body of repeat alone is an error (the kernel took its frames for
      impossible); a schema applies Q-var only to an eigenvariable; the files of
      all program statements of a file and of the files that it reads are one
      program, with a body of a procedure in one file only (two program
      statements gave parts of the parser different programs). *)
let trust_version = 1

(** The file that records that an input file is proved. *)
let verified_file (f : string) = f ^ ".verified"

(** The record of a proof of an input file with the checksum [sum]: "cyclist
    QDA", "trust version N" and "checksum HEX", one per line. *)
let record_text (sum : string) =
  Printf.sprintf "cyclist QDA\ntrust version %d\nchecksum %s\n" trust_version
    sum

(** Why [f] does not count as proved, and a note: there is no record of a proof,
    it is of an older trust version (one before a soundness bug was fixed), of a
    newer one (this prover is obsolete), or it has another checksum, as [f], its
    program or a file that it reads changed after the proof. [None]: it is
    proved, with its present contents. *)
let not_verified (f : string) : (string * string) option =
  match
    let ic = open_in (verified_file f) in
    Fun.protect
      ~finally:(fun () -> close_in ic)
      (fun () ->
        let rec lines acc =
          match input_line ic with
          | l -> lines (String.trim l :: acc)
          | exception End_of_file -> List.rev acc
        in
        lines [])
  with
  | exception Sys_error _ -> Some ("no proof", "checksum missing")
  | lines -> (
      let version, sum =
        match lines with
        | [ "cyclist QDA"; v; c ]
          when String.starts_with ~prefix:"trust version " v
               && String.starts_with ~prefix:"checksum " c ->
            ( int_of_string_opt (String.sub v 14 (String.length v - 14)),
              Some (String.sub c 9 (String.length c - 9)) )
        (* a record without a version *)
        | [ c ] -> (Some 0, Some c)
        | _ -> (None, None)
      in
      match (version, sum) with
      | Some v, _ when v < trust_version ->
          Some
            ( "outdated proof",
              Printf.sprintf "trust version %d, now %d" v trust_version )
      | Some v, _ when v > trust_version ->
          Some
            ( "obsolete prover",
              Printf.sprintf "trust version %d, file claims %d" trust_version v
            )
      | Some _, Some c ->
          let same =
            try c = file_sum f with Sys_error _ | Parse_error _ -> false
          in
          if same then None else Some ("outdated proof", "checksum wrong")
      | _ -> Some ("no proof", "record unreadable"))
