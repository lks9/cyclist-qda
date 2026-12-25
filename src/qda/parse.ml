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
  [ "<->"; "&tar"; "&state"; "->"; "<="; ">="; "=="; "!="; "&&"; "||"; ":=";
    "("; ")"; "["; "]"; "{"; "}"; ","; ";"; ":"; "."; "@"; "="; "<"; ">";
    "+"; "-"; "*"; "/"; "%"; "!"; "$"; "#"; "|"; "?" ]

let lex ?(comments = true) (file : string) (s : string) : token array =
  let n = String.length s in
  let toks = ref [] in
  let line = ref 1 and bol = ref 0 in
  let err i msg =
    raise (Parse_error (Printf.sprintf "%s:%d:%d: %s" file !line (i - !bol + 1) msg))
  in
  let i = ref 0 in
  let push tok start = toks := { tok; line = !line; col = start - !bol + 1 } :: !toks in
  let is_id_start c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' in
  let is_id c = is_id_start c || (c >= '0' && c <= '9') || c = '\'' in
  while !i < n do
    let c = s.[!i] in
    if Char.code c > 127 then err !i "non-ASCII character (only ASCII input is accepted)"
    else if c = '\n' then (incr i; incr line; bol := !i)
    else if c = ' ' || c = '\t' || c = '\r' then incr i
    else if comments && c = '/' && !i + 1 < n && s.[!i + 1] = '/' then (
      while !i < n && s.[!i] <> '\n' do
        if Char.code s.[!i] > 127 then err !i "non-ASCII character (only ASCII input is accepted)";
        incr i
      done)
    else if comments && c = '/' && !i + 1 < n && s.[!i + 1] = '*' then (
      i := !i + 2;
      while !i + 1 < n && not (s.[!i] = '*' && s.[!i + 1] = '/') do
        if Char.code s.[!i] > 127 then err !i "non-ASCII character (only ASCII input is accepted)";
        if s.[!i] = '\n' then (incr line; bol := !i + 1);
        incr i
      done;
      i := !i + 2)
    else if c >= '0' && c <= '9' then (
      let st = !i in
      while !i < n && s.[!i] >= '0' && s.[!i] <= '9' do incr i done;
      push (INT (int_of_string (String.sub s st (!i - st)))) st)
    else if is_id_start c then (
      let st = !i in
      while !i < n && is_id s.[!i] do incr i done;
      push (ID (String.sub s st (!i - st))) st)
    else if c = '"' then (
      let st = !i in
      incr i;
      while !i < n && s.[!i] <> '"' do incr i done;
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
  mutable params : string list;  (** the parameters of the define being read: names allowed in paths *)
}

let peek p = p.toks.(p.pos).tok
let peek2 p = if p.pos + 1 < Array.length p.toks then p.toks.(p.pos + 1).tok else EOF
let advance p = if p.pos < Array.length p.toks - 1 then p.pos <- p.pos + 1

let fail p msg =
  let t = p.toks.(p.pos) in
  raise
    (Parse_error
       (Printf.sprintf "%s:%d:%d: %s (found '%s')" p.file t.line t.col msg
          (string_of_tok t.tok)))

let expect p sym =
  if peek p = SYM sym then advance p else fail p (Printf.sprintf "expected '%s'" sym)

(* the words that mean something in a formula or a program: no names, neither
   of variables, procedures, states and numbers nor of abbreviations,
   relations and assertions *)
let keywords =
  [ "here"; "exists"; "forall"; "TRUE"; "FALSE"; "abs"; "Perm"; "any"; "inner"; "eps"; "empty";
    "fn"; "extern"; "include"; "if"; "call"; "return"; "repeat"; "ref" ]

let fail_keyword p x =
  let t = p.toks.(p.pos) in
  raise (Parse_error (Printf.sprintf "%s:%d:%d: %s is a keyword, not a name" p.file t.line t.col x))

(* a name *)
let expect_id p =
  match peek p with
  | ID x when List.mem x keywords -> fail_keyword p x
  | ID x -> advance p; x
  | _ -> fail p "expected a name"

let expect_kw p kw =
  if peek p = ID kw then advance p else fail p (Printf.sprintf "expected '%s'" kw)

let accept p sym = if peek p = SYM sym then (advance p; true) else false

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
  if peek p = SYM "." then (advance p; XSeq (a, p_seq p)) else a

and p_star p =
  let a = p_ratom p in
  let r = ref a in
  while peek p = SYM "*" do advance p; r := XStar !r done;
  !r

and p_ratom p =
  match peek p with
  | INT n -> advance p; XRel (RLet (L n))
  | SYM "$" -> advance p; XRel (RLet Dollar)
  | SYM "#" -> advance p; XRel (RLet Hash)
  | ID "any" -> advance p; XRel RAny
  | ID "inner" -> advance p; XRel RInner
  | ID "eps" -> advance p; XRel REps
  | ID "empty" -> advance p; XRel REmpty
  | ID x when List.mem x p.params -> advance p; XParam x
  | SYM "(" -> advance p; let r = p_rel p in expect p ")"; r
  | _ -> fail p "expected a relation (letter, $, #, any, inner, eps, empty or '(')"

(* after '@': a state variable (Def. 3.1 of Graetz 2027); state terms with a
   base eps or a path occur only in sequents *)
let p_stx p =
  let b = expect_id p in
  if peek p = SYM "." && (match peek2 p with INT _ | SYM "$" | SYM "#" -> true | _ -> false) then
    fail p "expected a state variable after @";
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
  while accept p "||" do a := EBin ("||", !a, p_and p) done;
  !a

and p_and p =
  let a = ref (p_not p) in
  while accept p "&&" do a := EBin ("&&", !a, p_not p) done;
  !a

and p_not p =
  match peek p with
  | SYM "!" -> advance p; ENot (p_not p)
  | ID ("exists" | "forall" as q) ->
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
    | SYM (("+" | "-") as op) -> advance p; a := EBin (op, !a, p_prod p)
    | _ -> continue := false
  done;
  !a

and p_prod p =
  let a = ref (p_unary p) in
  let continue = ref true in
  while !continue do
    match peek p with
    | SYM (("*" | "/" | "%") as op) -> advance p; a := EBin (op, !a, p_unary p)
    | _ -> continue := false
  done;
  !a

and p_unary p =
  match peek p with
  | SYM "-" -> advance p; ENeg (p_unary p)
  | SYM "!" -> advance p; ENot (p_unary p)
  | _ -> p_atom p

and p_atom p =
  match peek p with
  | INT n -> advance p; EInt n
  | SYM "&tar" -> advance p; ETar
  | SYM "&state" -> advance p; EState
  | SYM "@" ->
      advance p;
      let s = p_stx p in
      EAt (s, p_atom p)
  | SYM "(" ->
      advance p;
      let e = p_expr p in
      expect p ")";
      e
  | ID "TRUE" -> advance p; ETrue
  | ID "FALSE" -> advance p; EFalse
  | ID x when List.mem x keywords && not (List.mem x [ "abs"; "Perm" ] && peek2 p = SYM "(") -> fail_keyword p x
  | ID x -> (
      advance p;
      match peek p with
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
            while accept p "," do args := p_arg p :: !args done);
          expect p ")";
          EApp (x, List.rev !args)
      | _ -> EId x)
  | _ -> fail p "expected an expression"

(* the argument of an abbreviation: an expression, or else a relation (a
   letter or a name is read as an expression, see rx_of_ex) *)
and p_arg p =
  let start = p.pos in
  let ends () = match peek p with SYM ("," | ")") -> true | _ -> false in
  match p_expr p with
  | e when ends () -> e
  | e ->
      let stop = p.pos in
      p.pos <- start;
      (match p_rel p with
      | r when ends () -> ERel r
      | _ | (exception Parse_error _) -> p.pos <- stop; e)
  | exception (Parse_error _ as err) -> (
      p.pos <- start;
      match p_rel p with r when ends () -> ERel r | _ | (exception Parse_error _) -> raise err)

(* ------------------------------------------------------------------------- *)
(* Conversion of pre-expressions                                             *)
(* ------------------------------------------------------------------------- *)

type macro = { mparams : string list; mbody : ex }

type env = {
  procs : (string * int) list;  (** the procedures (Proc): names and their internal numbers *)
  macros : (string, macro) Hashtbl.t;
  lvars : string list;
  in_program : bool;
  file : string;
  rels : (string * int) list;  (** relation symbols and their arities *)
  svars : string list;  (** the bound state variables *)
}

(* a name as in the file, without the number that subst_ex adds *)
let user_name x = match Str.search_forward (Str.regexp "__[0-9]+$") x 0 with i -> String.sub x 0 i | exception Not_found -> x
let cerr env msg = raise (Parse_error (env.file ^ ": " ^ msg))
(* the state s of @s and &state == s: a bound state variable *)
let st_of_stx env s = if List.mem s env.svars then sv s else cerr env (user_name s ^ " is not a state here (no binder names a state so)")
(* a state variable is no value (a binder hides a variable of the same name) *)
let no_state env x =
  if List.mem x env.svars then
    cerr env (user_name x ^ " is a state here: write @" ^ user_name x ^ " x for a value there, &state == " ^ user_name x ^ " for the current state")
let fresh_ctr = ref 0

(* the argument for a parameter that stands for a relation *)
let rx_of_ex x = function
  | ERel r -> r
  | EInt n when n >= 0 -> XRel (RLet (L n))
  | EId y -> XParam y  (* a parameter of the abbreviation around it, or an error in to_rel *)
  | _ -> raise (Parse_error ("the argument for the parameter " ^ x ^ " must be a relation"))

let rec subst_rx m = function
  | XRel _ as r -> r
  | XParam x as r -> ( match List.assoc_opt x m with Some a -> rx_of_ex x a | None -> r)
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
      | Some _ -> raise (Parse_error ("macro argument for array parameter " ^ x
                                       ^ " must be a designator x or @s x")))
  | EApp (f, args) -> EApp (f, List.map s args)
  | EAt (b, e) ->
      let b' =
        match List.assoc_opt b m with
        | Some (EId y) -> y
        | Some _ -> raise (Parse_error "state parameter must be a state variable")
        | None -> b
      in
      EAt (b', s e)
  | EBin (op, a, b) -> EBin (op, s a, s b)
  | ENeg a -> ENeg (s a)
  | ENot a -> ENot (s a)
  | EQuant (q, k, b) ->
      incr fresh_ctr;
      let k' = k ^ "__" ^ string_of_int !fresh_ctr in
      EQuant (q, k', subst_ex ((k, EId k') :: m) b)
  | EBind (q, r, sv, b) ->
      incr fresh_ctr;
      let sv' = sv ^ "__" ^ string_of_int !fresh_ctr in
      EBind (q, subst_rx m r, sv', subst_ex ((sv, EId sv') :: m) b)
  | EDia (r, b) -> EDia (subst_rx m r, s b)
  | EBox (r, b) -> EBox (subst_rx m r, s b)
  | ERel r -> ERel (subst_rx m r)
  | ETern (c, a, b) -> ETern (s c, s a, s b)

let expand env name args =
  match Hashtbl.find_opt env.macros name with
  | None -> None
  | Some mac ->
      if List.length args <> List.length mac.mparams then
        cerr env (Printf.sprintf "macro %s expects %d arguments" name (List.length mac.mparams));
      Some (subst_ex (List.combine mac.mparams args) mac.mbody)

let is_formula_ex = function
  | EBin (("<=" | "<" | ">=" | ">" | "==" | "!=" | "&&" | "||" | "->" | "<->"), _, _)
  | ENot _ | ETrue | EFalse | EQuant _ | EBind _ | EDia _ | EBox _ ->
      true
  | EApp ("Perm", _) -> true
  | _ -> false

let rec to_term env e : term =
  match e with
  | EInt n -> Num n
  | EId x -> (
      no_state env x;
      if List.mem x env.lvars then LV x
      else
        if List.mem_assoc x env.procs then cerr env ("the procedure " ^ x ^ " occurs only in &tar == " ^ x ^ " and as a call target")
        else
          match expand env x [] with
          | Some e' -> to_term env e'
          | None -> Var (x, Num 0))
  | EIdx (x, i) -> no_state env x; Var (x, to_term env i)
  | ETar ->
      cerr env "&tar occurs only in &tar == F, F a procedure"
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
          else if f = "abs" then match args with [ a ] -> Abs (to_term env a) | _ -> cerr env "abs takes one argument"
          else cerr env ("unknown macro " ^ f))
  | ETrue -> Cond tru_c
  | EFalse -> Cond (Cmp (Le, Num 1, Num 0))
  | ERel _ -> cerr env "a relation is used where a term or a formula is expected"
  | _ -> Cond (to_form env e)

(* the description tar = F: &tar == F with F a procedure; internally the
   number of F (Program.proc_names) *)
and tar_eq env c =
  if env.in_program then cerr env "&tar may not occur in programs";
  match c with
  | EId f when List.mem_assoc f env.procs -> Cmp (Eq, Tar, Num (List.assoc f env.procs))
  | EId f -> cerr env ("&tar == " ^ f ^ ": " ^ f ^ " is not a procedure of the program")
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
  | EBin ("==", EAt (s, ETar), c) | EBin ("==", c, EAt (s, ETar)) -> At (st_of_stx env s, tar_eq env c)
  | EBin ("!=", EAt (s, ETar), c) | EBin ("!=", c, EAt (s, ETar)) -> At (st_of_stx env s, Not (tar_eq env c))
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
      let b' = to_form { env with lvars = k :: env.lvars; svars = List.filter (( <> ) k) env.svars } b in
      if q = "exists" then ExI (k, b') else AllI (k, b')
  | EBind (q, r, s, b) ->
      if env.in_program then cerr env "binders may not occur in programs";
      let b' = to_form { env with svars = s :: env.svars; lvars = List.filter (( <> ) s) env.lvars } b in
      if q = "exists" then ExB (to_rel env r, s, b') else AllB (to_rel env r, s, b')
  | EDia (r, b) -> Dia (to_rel env r, tf b)
  | EBox (r, b) -> Box (to_rel env r, tf b)
  | EAt (s, b) when is_formula_ex b || (match b with EApp _ | EId _ -> true | _ -> false) -> (
      match b with
      | EApp (f, _) when List.mem_assoc f env.rels -> At (st_of_stx env s, tf b)
      | EApp (f, args) when f <> "Perm" -> (
          match expand env f args with
          | Some b' -> tf (EAt (s, b'))
          | None -> cerr env ("unknown macro " ^ f))
      | EId x when List.mem x env.svars -> tf b (* an error *)
      | EId x when Hashtbl.mem env.macros x -> (
          match expand env x [] with Some b' -> tf (EAt (s, b')) | None -> assert false)
      | EId _ -> cerr env "a term is used where a formula is expected"
      | _ -> At (st_of_stx env s, tf b))
  | EApp ("Perm", [ a; b; l; h ]) ->
      if env.in_program then cerr env "Perm may not occur in programs";
      let des = function
        | EId x -> no_state env x; DCur x
        | EAt (s, EId x) -> no_state env x; DAt (st_of_stx env s, x)
        | _ -> cerr env "arguments 1 and 2 of Perm must be designators x or @s x"
      in
      Perm (des a, des b, tt l, tt h)
  | EApp ("Perm", _) -> cerr env "Perm expects 4 arguments"
  | EApp (f, args) when List.mem_assoc f env.rels ->
      if env.in_program then cerr env ("the relation " ^ f ^ " may not occur in programs");
      if List.length args <> List.assoc f env.rels then
        cerr env (Printf.sprintf "relation %s expects %d arguments" f (List.assoc f env.rels));
      Pred (f, List.map tt args)
  | EApp (f, args) -> (
      match expand env f args with
      | Some e' -> tf e'
      | None -> cerr env ("unknown macro " ^ f))
  | EId x when Hashtbl.mem env.macros x && not (List.mem x env.svars) -> (
      match expand env x [] with Some e' -> tf e' | None -> assert false)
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
type pre_proc = { pname : string; pparams : string list; pbody : pre_stmt list; pfile : string }

let p_params p =
  expect p "(";
  let params = ref [] in
  if peek p <> SYM ")" then (
    params := [ expect_id p ];
    while accept p "," do params := expect_id p :: !params done);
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
  let at_end () = match peek p with ID ("fn" | "extern") | EOF -> true | _ -> false in
  while not (at_end ()) do
    let start = p.pos and label = peek p in
    let fail_label msg = p.pos <- start; fail p msg in
    (match label with
    | INT n ->
        if n <> !idx then fail p (Printf.sprintf "line label %d, but this is line %d" n !idx);
        advance p
    | SYM "$" -> advance p
    | _ -> ());
    (match peek p with
    | ID x when List.mem x keywords && (peek2 p = SYM "=" || peek2 p = SYM "[") -> fail_keyword p x
    | ID "repeat" ->
        advance p;
        body := PRepeat :: !body;
        ignore (accept p ";");
        if not (at_end ()) then fail p ("repeat must be the last line of " ^ name)
    | ID "call" ->
        advance p;
        let target = match peek p with ID _ -> expect_id p | _ -> fail p "expected a procedure name as call target" in
        expect p "(";
        let args = ref [] in
        let p_arg () =
          if peek p = ID "ref" then (advance p; (true, expect_id p)) else (false, expect_id p)
        in
        if peek p <> SYM ")" then (
          args := [ p_arg () ];
          while accept p "," do args := p_arg () :: !args done);
        expect p ")";
        body := PCall (target, List.rev !args) :: !body
    | ID "if" ->
        advance p;
        let c = p_expr p in
        expect_kw p "return";
        body := PIf c :: !body
    | ID x when peek2 p = SYM "=" || peek2 p = SYM "[" ->
        advance p;
        let i = if accept p "[" then (let i = p_expr p in expect p "]"; i) else EInt 0 in
        expect p "=";
        body := PAssign (x, i, p_expr p) :: !body
    | _ -> fail p "expected a statement");
    ignore (accept p ";");
    (match (label, !body) with
    | SYM "$", PRepeat :: _ -> ()
    | SYM "$", _ -> fail_label "the label $ is for repeat: the end after the last statement is implicit"
    | _ -> ());
    incr idx
  done;
  (match !body with PRepeat :: _ -> () | _ -> body := PEnd :: !body);
  { pname = name; pparams = List.rev !params; pbody = List.rev !body; pfile = (try Unix.realpath p.file with Unix.Unix_error _ -> p.file) }

let check_dup file l what =
  let rec go = function
    | [] -> ()
    | x :: xs -> if List.mem x xs then raise (Parse_error (file ^ ": duplicate " ^ what ^ " " ^ x)) else go xs
  in
  go l

let read_file f =
  let ic = open_in_bin f in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

(** The options of an input file, [options --proof-steps 220000 --rlimit 1000000;]:
    a statement of its own, at the start of the file or after a [;], read
    before the other statements (by cyclist qda prove) and blanked out for
    them, as its words need not be tokens. The text without it and its
    words. *)
let split_options s =
  let n = String.length s in
  (* the text with strings blanked out, newlines kept *)
  let b = Bytes.of_string s in
  let blank b i j = for k = i to min n j - 1 do if Bytes.get b k <> '\n' then Bytes.set b k ' ' done in
  let i = ref 0 in
  while !i < n do
    let to_ j = blank b !i j; i := j in
    if s.[!i] = '"' then to_ (try String.index_from s (!i + 1) '"' + 1 with Not_found -> n)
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
        let w = Str.split (Str.regexp "[ \t\r\n]+") (String.sub code (start + 7) (min n semi - start - 7)) in
        words := !words @ w;
        blank out start (semi + 1);
        scan (min n semi)
  in
  scan 0;
  (Bytes.to_string out, !words)

(** An input file is a Markdown text (literate programming): its formulas are
    the code blocks

      ```qda
      ...
      ```

    in the order of the file; the rest is explanation, also code blocks of
    other languages. All but the formulas is blanked out, newlines kept, so
    that the positions in messages are those of the file. *)
let formulas f s =
  let fail line msg = raise (Parse_error (Printf.sprintf "%s:%d:1: %s" f line msg)) in
  let ticks l = let n = String.length l in let rec go i = if i < n && l.[i] = '`' then go (i + 1) else i in go 0 in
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
            if n >= 3 && not (String.contains info '`') then (
              block := Some (i + 1, n, info = "qda");
              if info = "qda" then found := true);
            blank l
        | Some (_, m, _) when n >= m && info = "" -> block := None; blank l
        | Some (_, _, qda) -> if qda then l else blank l)
      (String.split_on_char '\n' s)
  in
  (match !block with Some (line, _, _) -> fail line "this code block does not end" | None -> ());
  if not !found then fail 1 "no formulas: they are the code blocks ```qda of the file";
  String.concat "\n" lines

let is_input_file f = Filename.check_suffix f ".qda.md"

(** The formulas of an input file. *)
let read_formulas f =
  if not (is_input_file f) then raise (Parse_error (f ^ ": an input file is a .qda.md file"));
  formulas f (read_file f)

(** The file [g] named in the file [f]: relative to the directory of [f]
    (without "./" for the current one). *)
let relative_to (f : string) (g : string) =
  if Filename.is_relative g && Filename.dirname f <> Filename.current_dir_name then Filename.concat (Filename.dirname f) g else g

(* an error in the file is reported when it is parsed *)
let file_options f = match read_formulas f with s -> snd (split_options s) | exception Parse_error _ -> []

(* the procedures (fn) and the extern procedures of a program text; an
   [include "file"] (relative to this file) takes those of another program
   (a variant of a program adds procedures of other names, as the negative
   tests of examples/qda do); a file included twice (a diamond) is taken
   once ([included]: the files taken, canonical) *)
let rec p_program ?(seen = []) ?(included = ref []) file s =
  let p = { toks = lex file s; pos = 0; file; params = [] } in
  let pre = ref [] and ext = ref [] and inc_pre = ref [] and inc_ext = ref [] in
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
            let g = if Filename.is_relative g then Filename.concat (Filename.dirname file) g else g in
            if List.mem g (file :: seen) then raise (Parse_error (file ^ ": " ^ g ^ " is included in a cycle"));
            let key = try Unix.realpath g with Unix.Unix_error _ -> g in
            if not (List.mem key !included) then (
              included := key :: !included;
              let ip, ie = p_program ~seen:(file :: seen) ~included g (read_file g) in
              inc_pre := !inc_pre @ ip;
              inc_ext := !inc_ext @ ie)
        | _ -> fail p "expected a file name in double quotes")
    | _ -> fail p "expected 'fn', 'extern' or 'include'"
  done;
  (* a procedure is declared once: build_program rejects a name twice *)
  (!inc_pre @ List.rev !pre, !inc_ext @ List.rev !ext)

let rec parse_program_string ?(file = "<program>") (s : string) : program =
  let pre, ext = p_program file s in
  build_program file pre ext

and build_program file pre ext : program =
  check_dup file (List.map (fun pp -> pp.pname) pre @ List.map fst ext) "procedure";
  (* Proc: the procedures (fn), then the extern ones, numbered in this order *)
  let ids = List.mapi (fun i x -> (x, i + 1)) (List.map (fun pp -> pp.pname) pre @ List.map fst ext) in
  let is_proc x = List.mem_assoc x ids in
  let env = { procs = ids; macros = Hashtbl.create 1; lvars = []; svars = []; in_program = true; file; rels = [] } in
  let conv pp =
    check_dup file pp.pparams ("parameter in " ^ pp.pname ^ ":");
    List.iter
      (fun x -> if is_proc x then raise (Parse_error (file ^ ": procedure " ^ x ^ " used as a parameter of " ^ pp.pname)))
      pp.pparams;
    let stmts =
      List.map
        (function
          | PRepeat -> Repeat
          | PEnd -> End
          | PIf c -> IfRet (to_form env c)
          | PAssign (x, i, e) ->
              if is_proc x then raise (Parse_error (file ^ ": assignment to procedure " ^ x ^ " in " ^ pp.pname));
              Assign (x, to_term env i, to_term env e)
          | PCall (t, args) ->
              let refs = List.filter_map (fun (r, y) -> if r then Some y else None) args in
              check_dup file refs ("ref argument in a call in " ^ pp.pname ^ ":");
              List.iter
                (fun (_, y) -> if is_proc y then raise (Parse_error (file ^ ": procedure " ^ y ^ " used as an argument in " ^ pp.pname)))
                args;
              if not (List.mem_assoc t ids) then
                raise (Parse_error (file ^ ": call of " ^ t ^ " in " ^ pp.pname ^ ", which is not declared (fn or extern)"));
              Call (List.assoc t ids, List.map (fun (r, y) -> if r then ByRef y else ByVal y) args))
        pp.pbody
    in
    { name = pp.pname; id = List.assoc pp.pname ids; params = pp.pparams; body = Array.of_list stmts }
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
                       (Printf.sprintf "%s: call of %s in %s with %d arguments, but %s has %d parameters" file q.name p.name
                          (List.length args) q.name (List.length q.params)))
              | _ -> ())
          | _ -> ())
        p.body)
    procs;
  let vars = program_vars (procs @ externs) in
  (match List.find_opt is_proc vars with
  | Some x -> raise (Parse_error (file ^ ": procedure " ^ x ^ " used as a variable"))
  | None -> ());
  { procs; externs; vars; names = ids }

let parse_program_file f = parse_program_string ~file:f (read_file f)

(** The program of several files, linked: a procedure declared extern in
    one file and with a body (fn) in another has that body. A procedure has
    a body in one file only, the file where its fn is written (a file
    included or given twice counts once), and every declaration of a
    procedure has the same parameters. *)
let parse_program_files (fs : string list) : program =
  let canon f = try Unix.realpath f with Unix.Unix_error _ -> f in
  let fs = List.fold_left (fun acc f -> if List.exists (fun g -> canon g = canon f) acc then acc else acc @ [ f ]) [] fs in
  match fs with
  | [ f ] -> parse_program_file f
  | _ ->
      let file = String.concat ", " fs in
      let err msg = raise (Parse_error msg) in
      let parts = List.map (fun f -> (f, p_program f (read_file f))) fs in
      (* each file is a program by itself (a name declared once in it, its
         includes counted) *)
      List.iter (fun (f, (pre, ext)) -> ignore (build_program f pre ext)) parts;
      let fns =
        List.fold_left
          (fun acc (f, (pre, _)) ->
            List.fold_left
              (fun acc pp ->
                match List.find_opt (fun (_, q) -> q.pname = pp.pname) acc with
                | Some (_, q) when q.pfile = pp.pfile -> acc
                | Some (g, _) -> err (pp.pname ^ " has a body in two files: " ^ Filename.basename g ^ " and " ^ Filename.basename f)
                | None -> acc @ [ (f, pp) ])
              acc pre)
          [] parts
      in
      let fns = List.map snd fns in
      (* the parameters of x in each file that declares it *)
      let params x =
        List.concat_map
          (fun (f, (pre, ext)) ->
            List.filter_map (fun pp -> if pp.pname = x then Some (f, pp.pparams) else None) pre
            @ List.filter_map (fun (y, ps) -> if y = x then Some (f, ps) else None) ext)
          parts
      in
      let ext =
        List.fold_left
          (fun acc (_, (_, ext)) ->
            List.fold_left (fun acc (x, ps) -> if List.exists (fun pp -> pp.pname = x) fns || List.mem_assoc x acc then acc else acc @ [ (x, ps) ]) acc ext)
          [] parts
      in
      List.iter
        (fun x ->
          match params x with
          | (f, ps) :: rest -> (
              match List.find_opt (fun (_, qs) -> qs <> ps) rest with
              | Some (g, _) -> err (x ^ " has other parameters in two files: " ^ f ^ " and " ^ g)
              | None -> ())
          | [] -> ())
        (List.map (fun pp -> pp.pname) fns @ List.map fst ext);
      build_program file fns ext


(* ------------------------------------------------------------------------- *)
(* Input files (.qda.md): QDA formulas to prove, with abbreviations          *)
(* ------------------------------------------------------------------------- *)

(* An input file contains nothing but QDA formulas and abbreviations:

     program "file.repeat";            the program P that validity refers to
     define Name := phi;                an abbreviation (formula or term)
     define Name(x, y) := phi;          ... with parameters (terms, formulas,
                                        variables, states, procedures or
                                        relations)
     assert name: phi;                  a QDA formula phi, to prove |=QDA phi
     assert name by a, b: phi;          ... using the earlier a and b only
     assert_helper name by a: phi;      ... a helper of the main assertions:
                                        the same, but when it is not proved,
                                        the result names the main assertions
                                        that need it
     assume name: phi;                  a QDA formula, trusted; a closed one
                                        about the relations alone (an axiom)
                                        is given to the solver where named
     assert name by a, b;               the assumption name of a file read,
                                        proved here (its formula from there)
     use_proved "file.qda.md";          the assertions of another file, proved
                                        there (its .verified record)
     relation R/n;                      a relation symbol

   An abbreviation is expanded where it is used. There are no other items:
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
      (** assert n by n1, ..., nk: phi: the earlier assumptions and
          assertions its proof uses (no others) *)
  ghelper : bool;  (** assert_helper: a helper of the main assertions *)
}

type input = {
  program_file : string option;
  program : program;
  goals : goal list;
  defs : (string * form) list;  (** formula abbreviations without parameters *)
  relations : (string * int) list;  (** relation R/n *)
  defined_relations : string list;
      (** the relations of the files read that an abbreviation here defines *)
  files_read : string list;  (** the files of use_proved in the input file (as written there) *)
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
  | IRelation of string * int
  | IAssume of string * ex * int
  | IUseProved of string

(* by n1, ..., nk (after the name of an assertion) *)
let p_by p =
  if peek p <> ID "by" then []
  else (
    advance p;
    let l = ref [ expect_id p ] in
    while accept p "," do l := expect_id p :: !l done;
    List.rev !l)

let p_items p =
  let items = ref [] in
  while peek p <> EOF do
    (match peek p with
    | ID "program" -> (
        advance p;
        match peek p with
        | STR s -> advance p; expect p ";"; items := IProgram s :: !items
        | _ -> fail p "expected a file name in double quotes")
    | ID "define" ->
        advance p;
        let name = expect_id p in
        let params = ref [] in
        if accept p "(" then (
          if peek p <> SYM ")" then (
            params := [ expect_id p ];
            while accept p "," do params := expect_id p :: !params done);
          expect p ")");
        expect p ":=";
        p.params <- !params;
        let body = p_expr p in
        p.params <- [];
        expect p ";";
        items := IDefine (name, List.rev !params, body) :: !items
    | ID ("assert" | "assert_helper" | "assume" as kw) ->
        let line = p.toks.(p.pos).line in
        advance p;
        let name = expect_id p in
        if kw = "assume" && peek p = ID "by" then fail p "an assumption has no by clause";
        let by = p_by p in
        if kw <> "assume" && accept p ";" then items := IObligation (name, line, by, kw = "assert_helper") :: !items
        else (
          expect p ":";
          let e = p_expr p in
          expect p ";";
          items := (if kw = "assume" then IAssume (name, e, line) else IAssert (name, e, line, by, kw = "assert_helper")) :: !items)
    | ID "use_proved" -> (
        advance p;
        match peek p with
        | STR s -> advance p; expect p ";"; items := IUseProved s :: !items
        | _ -> fail p "expected a file name in double quotes")
    | ID "relation" ->
        advance p;
        let name = expect_id p in
        expect p "/";
        let n = match peek p with INT n when n >= 1 -> advance p; n | _ -> fail p "expected the arity (at least 1)" in
        expect p ";";
        items := IRelation (name, n) :: !items
    | ID "axiom" -> fail p "an axiom is an assumption: assume name: phi;"
    | _ -> fail p "expected 'program', 'define', 'relation', 'assert', 'assert_helper', 'assume' or 'use_proved'");
    ()
  done;
  List.rev !items

(* An assertion of another input file holds for the program of that file.
   It holds for the program [prog] too if a procedure with code in both has
   the same code, and every procedure in both has the same parameters: the
   extern procedures of the other file may be anything (unknown code), its
   procedures with code are the code that [prog] does not know (linked). *)
let check_compatible ~file (lib : program) (prog : program) =
  let name_of (pr : program) id = List.find_map (fun (n, i) -> if i = id then Some n else None) pr.names in
  let norm pr = function Call (g, args) -> `Call (name_of pr g, args) | st -> `Other st in
  let all (pr : program) = pr.procs @ pr.externs in
  List.iter
    (fun (lp : proc) ->
      match List.find_opt (fun (q : proc) -> q.name = lp.name) (all prog) with
      | None -> ()
      | Some q ->
          if lp.params <> q.params then raise (Parse_error (Printf.sprintf "%s: %s has other parameters in the two programs" file lp.name));
          let code (pr : program) = List.exists (fun (r : proc) -> r.name = lp.name) pr.procs in
          if code lib && code prog
             && (Array.length lp.body <> Array.length q.body
                || not (Array.for_all2 (fun a b -> norm lib a = norm prog b) lp.body q.body))
          then raise (Parse_error (Printf.sprintf "%s: %s has other code in the two programs" file lp.name)))
    (all lib)

(* the names [names] occur in e, also through the abbreviations of env *)
let rec mentions env names seen e =
  let m = mentions env names seen in
  let through f = match Hashtbl.find_opt env.macros f with Some mac when not (List.mem f seen) -> mentions env names (f :: seen) mac.mbody | _ -> false in
  match e with
  | EApp (f, args) -> List.mem f names || List.exists m args || through f
  | EId x -> List.mem x names || through x
  | EIdx (_, a) | EAt (_, a) | ENeg a | ENot a | EQuant (_, _, a) | EBind (_, _, _, a) | EDia (_, a) | EBox (_, a) -> m a
  | EBin (_, a, b) -> m a || m b
  | ETern (c, a, b) -> m c || m a || m b
  | EInt _ | ETar | EState | ETrue | EFalse | ERel _ -> false

(* The items of the file gf as a file that reads it by use_proved sees
   them, each with the file it comes from: its assertions as assumptions
   (without the helpers), its assumptions, abbreviations, relations and
   axioms, and those of the files it reads itself (recursively). A
   relation of such a file that gf defines is replaced (its axioms are
   assertions of gf: assumptions here). Every file is read once: [seen]
   holds the files read for the input file (and the input file), so a
   file read twice, by a cycle or by two ways (a diamond), is an error.
   The program of each file must be compatible with [prog]. *)
(* an input file that names no program *)
let no_program : program = { procs = []; externs = []; vars = []; names = [] }

(* the extern procedures of the program of each file read by use_proved *)
let file_externs : (string, string list) Hashtbl.t = Hashtbl.create 8

let rec read_assumed ~(prog : program) ~seen ~from gf : (pre_item * string) list =
  let canon = try Unix.realpath gf with Unix.Unix_error _ -> gf in
  if List.mem canon !seen then raise (Parse_error (from ^ ": " ^ gf ^ " is read twice by use_proved (a cycle or two ways to it)"));
  seen := canon :: !seen;
  let items = p_items { toks = lex ~comments:false gf (fst (split_options (read_formulas gf))); pos = 0; file = gf; params = [] } in
  let rel_to g = if Filename.is_relative g then Filename.concat (Filename.dirname gf) g else g in
  let gp = match List.find_map (function IProgram s -> Some s | _ -> None) items with Some pf -> parse_program_file (rel_to pf) | None -> no_program in
  Hashtbl.replace file_externs gf (List.map (fun (q : proc) -> q.name) gp.externs);
  check_compatible ~file:from gp prog;
  let defined n = List.find_map (function IDefine (n', ps, _) when n' = n -> Some (List.length ps) | _ -> None) items in
  let all =
  List.concat_map
    (fun it ->
      match it with
      | IProgram _ -> []
      | IAssert (n, ex, l, by, h) -> [ (IAssert (n, ex, l, by, h), gf) ]
      | IUseProved h ->
          let sub = read_assumed ~prog ~seen ~from:gf (rel_to h) in
          let inst =
            List.filter_map
              (function
                | IRelation (n, k), o -> (
                    match defined n with
                    | Some k' when k' <> k -> raise (Parse_error (gf ^ ": " ^ n ^ " is defined with another arity than the relation of " ^ o))
                    | Some _ -> Some n
                    | None -> None)
                | _ -> None)
              sub
          in
          let menv = { procs = prog.names; macros = Hashtbl.create 16; lvars = []; svars = []; in_program = false; file = gf; rels = [] } in
          List.iter (function IDefine (n, ps, b), _ -> Hashtbl.replace menv.macros n { mparams = ps; mbody = b } | _ -> ()) (sub @ List.map (fun i -> (i, gf)) items);
          List.filter_map
            (fun (it', o) ->
              match it' with
              | IRelation (n, _) when List.mem n inst -> None
              | _ -> Some (it', o))
            sub
      | it -> [ (it, gf) ])
    items
  in
  (* an assumption of a file read that gf proves (assert n;) is an
     assertion of gf, with the formula of the assumption *)
  let proved = List.filter_map (function IObligation (n, _, _, _), _ -> Some n | _ -> None) all in
  List.filter_map
    (fun (it, o) ->
      match it with
      | IAssume (n, _, _) when List.mem n proved -> None
      | IObligation (n, l, by, h) -> (
          match List.find_map (function IAssume (n', ex, _), _ when n' = n -> Some ex | _ -> None) all with
          | Some ex -> Some (IAssert (n, ex, l, by, h), o)
          | None -> raise (Parse_error (gf ^ ": assert " ^ n ^ ": no assumption " ^ n ^ " of a file read")))
      | _ -> Some (it, o))
    all

(* the procedure F of an assertion A -> psi with a conjunct &tar == F of A *)
let tar_proc (f : form) =
  let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
  match f with
  | Imp (a, _) -> List.find_map (function Cmp (Eq, Tar, Num n) | Cmp (Eq, Num n, Tar) -> Some n | _ -> None) (conjs a)
  | _ -> None

let proc_name (prog : program) id = match List.find_opt (fun (_, i) -> i = id) prog.names with Some (n, _) -> n | None -> ""

(** Parse an input file. If it names a program file (relative to the input
    file) and no program is given, that program is loaded; without either, the
    formulas are about any states ([no_program]). *)
let parse_input_file ?program (f : string) : input =
  let s = fst (split_options (read_formulas f)) in
  let p = { toks = lex ~comments:false f s; pos = 0; file = f; params = [] } in
  let pre = p_items p in
  let pfile =
    List.fold_left (fun acc it -> match it with IProgram s -> Some s | _ -> acc) None pre
    |> Option.map (relative_to f)
  in
  let prog =
    match (program, pfile) with
    | Some pr, _ -> pr
    | None, Some pf -> parse_program_file pf
    | None, None -> no_program
  in
  let env = ref { procs = prog.names; macros = Hashtbl.create 16; lvars = []; svars = []; in_program = false; file = f; rels = [] } in
  let goals = ref [] and defs = ref [] in
  (* abbreviations that replace relations of a file read by use_proved:
     registered there, wherever they stand *)
  let early = ref [] in
  let files_read = ref [] and trusted = ref [] and defined_rels = ref [] in
  (* the assumptions of the files read that this file proves (assert n;),
     with their formulas *)
  let proved_here = List.filter_map (function IObligation (n, _, _, _) -> Some n | _ -> None) pre in
  let read_formula : (string, form) Hashtbl.t = Hashtbl.create 8 in
  (* the files read by use_proved, each once *)
  let seen = ref [ (try Unix.realpath f with Unix.Unix_error _ -> f) ] in
  (* the assumptions and assertions named by a by and not declared here:
     those read by use_proved (others would not be used) *)
  let here = List.filter_map (function IAssert (n, _, _, _, _) | IAssume (n, _, _) -> Some n | _ -> None) pre in
  let named =
    List.filter (fun n -> not (List.mem n here || List.mem n proved_here))
      (List.concat_map (function IAssert (_, _, _, u, _) | IObligation (_, _, u, _) -> u | _ -> []) pre)
  in
  List.iter
    (fun it ->
      let e = !env in
      match it with
      | IProgram _ -> ()
      | IDefine (n, ps, body) ->
          if List.mem_assoc n e.rels then cerr e (n ^ " is a relation");
          if List.mem n !early then early := List.filter (( <> ) n) !early
          else if Hashtbl.mem e.macros n then cerr e (n ^ " is defined twice");
          Hashtbl.replace e.macros n { mparams = ps; mbody = body }; (if ps =
          [] && is_formula_ex body then
             try defs := (n, to_form e body) :: !defs with Parse_error _ -> ())
      | IAssert (n, ex, line, _, _) | IAssume (n, ex, line) ->
          if List.exists (fun g -> g.gname = n) !goals then cerr e (n ^ " is declared twice");
          let gassume = match it with IAssume _ -> true | _ -> false in
          if gassume then trusted := n :: !trusted;
          let gusing = match it with IAssert (_, _, _, u, _) -> u | _ -> [] in
          let ghelper = match it with IAssert (_, _, _, _, h) -> h | _ -> false in
          List.iter (fun m -> if not (List.exists (fun g -> g.gname = m) !goals) then cerr e ("by " ^ m ^ ": no assumption or assertion before")) gusing;
          goals := { gname = n; gform = to_form e ex; gline = line; gassume; gfile = None; gusing; ghelper } :: !goals
      | IObligation (n, line, gusing, ghelper) ->
          if List.exists (fun g -> g.gname = n) !goals then cerr e (n ^ " is declared twice");
          let a =
            match Hashtbl.find_opt read_formula n with
            | Some a -> a
            | None -> cerr e ("assert " ^ n ^ ": without a formula, " ^ n ^ " must be an assumption of a file read before")
          in
          List.iter (fun m -> if not (List.exists (fun g -> g.gname = m) !goals) then cerr e ("by " ^ m ^ ": no assumption or assertion before")) gusing;
          goals := { gname = n; gform = a; gline = line; gassume = false; gfile = None; gusing; ghelper } :: !goals
      | IUseProved g ->
          let g0 = g (* the file as written here; g below is where an item comes from *) in
          files_read := g0 :: !files_read;
          (* the assertions of g (not the helpers) and its assumptions, as
             assumptions; its abbreviations; its relations, unless defined
             here (then its axioms about them are assertions here) *)
          let gf = if Filename.is_relative g then Filename.concat (Filename.dirname f) g else g in
          let gitems = read_assumed ~prog ~seen ~from:f gf in
          (* a name declared here and in a file read is an error, also if
             no by names it: the one of the file read would be hidden *)
          List.iter
            (function
              | (IAssert (n, _, _, _, _) | IAssume (n, _, _)), g when List.mem n here ->
                  cerr e (n ^ " is declared twice (here and in " ^ g ^ ")")
              | _ -> ())
            gitems;
          let ge = ref { procs = prog.names; macros = Hashtbl.create 16; lvars = []; svars = []; in_program = false; file = gf; rels = [] } in
          let inst = ref [] in
          let obligations = ref [] and deferred = ref [] in
          let declared n = List.exists (fun g -> g.gname = n) !goals || Hashtbl.mem read_formula n || List.exists (fun (n', _, _, _) -> n' = n) !deferred in
          (* the abbreviations first: one of a file may replace a relation
             of a file it reads, whose items come before it *)
          List.iter
            (function
              | IDefine (n, ps, body), g ->
                  if Hashtbl.mem e.macros n && not (List.mem n !early) then cerr e (n ^ " is defined here and in " ^ g);
                  let mac = { mparams = ps; mbody = body } in
                  Hashtbl.replace !ge.macros n mac;
                  Hashtbl.replace e.macros n mac
              | _ -> ())
            gitems;
          List.iter
            (function
              | IDefine (n, ps, body), _ when ps = [] && is_formula_ex body -> (try defs := (n, to_form e body) :: !defs with Parse_error _ -> ())
              | _ -> ())
            gitems;
          List.iter
            (fun (it, g) ->
              let g_e = { !ge with file = g } in
              match it with
              | IProgram _ | IUseProved _ | IDefine _ | IObligation _ -> () (* not in what read_assumed gives; abbreviations above *)
              | IRelation (n, k) -> (
                  (* an abbreviation of this file defined further down *)
                  (if not (Hashtbl.mem e.macros n) then
                     match List.find_map (function IDefine (n', ps, body) when n' = n -> Some (ps, body) | _ -> None) pre with
                     | Some (ps, body) ->
                         Hashtbl.replace e.macros n { mparams = ps; mbody = body };
                         early := n :: !early
                     | None -> ());
                  match Hashtbl.find_opt e.macros n with
                  | Some mac ->
                      if List.length mac.mparams <> k then cerr e (n ^ " is defined here with another arity than the relation of " ^ g);
                      Hashtbl.replace g_e.macros n mac;
                      inst := n :: !inst;
                      if not (List.mem n !defined_rels) then defined_rels := !defined_rels @ [ n ]
                  | None ->
                      (match List.assoc_opt n e.rels with
                      | Some k' when k' <> k -> cerr e (n ^ " has another arity in " ^ g)
                      | Some _ -> ()
                      | None -> env := { !env with rels = !env.rels @ [ (n, k) ] });
                      ge := { g_e with rels = g_e.rels @ [ (n, k) ] })
              | IAssume (n, ex, line) ->
                  if declared n then cerr e (n ^ " is declared twice (here and in " ^ g ^ ")");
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
                      goals := { gname = n; gform = a; gline = line; gassume = true; gfile = Some g0; gusing = []; ghelper = false } :: !goals)
              | IAssert (n, _, _, _, _) when not (List.mem n named) -> ()
              | IAssert (n, ex, line, _, _) ->
                  if declared n then cerr e (n ^ " is declared twice (here and in " ^ g ^ ")");
                  deferred := (n, to_form g_e ex, line, g) :: !deferred
              )
            gitems;
          (* the assertions of a file, with the assumptions of that file
             that are obligations here as hypotheses at the frames below *)
          List.iter
            (fun (n, a, line, g) ->
              (* a closed one (about the relations alone) holds at every
                 state: at the first state of the frame, as a precondition *)
              let below b = if is_dist_rigid_f b && fv_form b = ([], []) then Dia (RLet (L 0), b) else ExB (RLet (L 0), "_e", Box (RStar RAny, b)) in
              let rs = List.filter_map (fun (g', _, b) -> if g' = g then Some (below b) else None) (List.rev !obligations) in
              let a = if rs = [] then a else match a with Imp (x, y) -> Imp (conj (x :: rs), y) | _ -> Imp (conj rs, a) in
              goals := { gname = n; gform = a; gline = line; gassume = true; gfile = Some g0; gusing = []; ghelper = false } :: !goals)
            (List.rev !deferred)
      | IRelation (n, k) ->
          if Hashtbl.mem e.macros n || List.mem_assoc n e.rels then cerr e (n ^ " is declared twice");
          env := { e with rels = e.rels @ [ (n, k) ] })
    pre;
  {
    program_file = pfile;
    program = prog;
    goals = List.rev !goals;
    defs = List.rev !defs;
    relations = !env.rels;
    defined_relations = !defined_rels;
    files_read = List.rev !files_read;
    trusted = List.rev !trusted;
  }

(** A closed formula about the relations and numbers alone (an axiom): no
    state, no program variable. Named after by, it is given to the
    solver. *)
let closed_formula (f : form) = is_dist_rigid_f f && fv_form f = ([], [])

(* the text of a program file and of the files it includes, recursively *)
let rec program_text (f : string) : string =
  let text = read_file f in
  let toks = lex f text in
  let incs =
    List.filter_map
      (fun i ->
        match (toks.(i).tok, if i + 1 < Array.length toks then Some toks.(i + 1).tok else None) with
        | ID "include", Some (STR g) -> Some (program_text (if Filename.is_relative g then Filename.concat (Filename.dirname f) g else g))
        | _ -> None)
      (List.init (Array.length toks) Fun.id)
  in
  String.concat "\000" (text :: incs)

(** The program file that an input file names (relative to the input
    file), if it names one. *)
let program_of_input (f : string) : string option =
  let items = p_items { toks = lex ~comments:false f (fst (split_options (read_formulas f))); pos = 0; file = f; params = [] } in
  List.find_map (function IProgram s -> Some (relative_to f s) | _ -> None) items

(** The files that an input file reads by use_proved (relative to it). *)
let reads_of_input (f : string) : string list =
  let items = p_items { toks = lex ~comments:false f (fst (split_options (read_formulas f))); pos = 0; file = f; params = [] } in
  List.filter_map (function IUseProved g -> Some (relative_to f g) | _ -> None) items

(** The programs other than [own] of the input file [f] and of the files it
    reads, directly or not (each once): a file that reads [f] by use_proved
    is fully verified only after linking with them. *)
let other_programs ~(own : string option) (f : string) : string list =
  let canon g = try Unix.realpath g with Unix.Unix_error _ -> g in
  let own = Option.map canon own in
  let seen = ref [] and found = ref [] in
  let rec visit g =
    if not (List.mem (canon g) !seen) then (
      seen := canon g :: !seen;
      (match program_of_input g with
      | Some p when Some (canon p) <> own && not (List.exists (fun q -> canon q = canon p) !found) -> found := !found @ [ p ]
      | _ -> ());
      List.iter visit (reads_of_input g))
  in
  visit f;
  !found

(** The checksum of a proved input file (MD5, hex): of its formulas (not the
    text around them), the program it names (with the programs it includes) and the checksums of
    the files it reads by
    use_proved (computed from their contents), so that a change to any of
    them changes it. *)
let rec file_sum (f : string) : string =
  (* the code blocks, the options in them included *)
  let text = read_formulas f in
  let items = p_items { toks = lex ~comments:false f (fst (split_options text)); pos = 0; file = f; params = [] } in
  let rel g = if Filename.is_relative g then Filename.concat (Filename.dirname f) g else g in
  let code = String.concat "\n" (List.filter (fun l -> String.trim l <> "") (String.split_on_char '\n' text)) in
  let prog = List.filter_map (function IProgram s -> Some (program_text (rel s)) | _ -> None) items in
  let reads = List.filter_map (function IUseProved g -> Some (file_sum (rel g)) | _ -> None) items in
  Digest.to_hex (Digest.string (String.concat "\000" ((code :: prog) @ reads)))

(** The file that records that an input file is proved: its checksum. *)
let verified_file (f : string) = f ^ ".verified"

(** Why [f] does not count as proved: there is no record of a proof, or it has
    another checksum, as [f], its program or a file that it reads changed
    after the proof. [None]: it is proved, with its present contents. *)
let not_verified (f : string) : string option =
  match
    let ic = open_in (verified_file f) in
    Fun.protect ~finally:(fun () -> close_in ic) (fun () -> input_line ic)
  with
  | exception (Sys_error _ | End_of_file) -> Some "no proof"
  | line ->
      let same = try String.trim line = file_sum f with Sys_error _ | Parse_error _ -> false in
      if same then None else Some "outdated proof"
