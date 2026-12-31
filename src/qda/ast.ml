(* Abstract syntax of Quantified Dependent Assertion logic (QDA) and of the
   labeled sequents of the QDA calculus.

   Reference: Sect. 2, 3 and 4 of Graetz 2027.

   Everything is printed in ASCII; the printer produces input that the parser
   (Parse) reads back.

   References are those of doc/qda/README.md. *)

(* ------------------------------------------------------------------------- *)
(* Dynamic indices, state terms and relations                                *)
(* ------------------------------------------------------------------------- *)

(** The letters of dynamic indices: Sigma = N u \{$, #\} (Def. 2.3 of Graetz
    2027); tau.$ is the state of the repeat of the frame tau, tau.# its return
    state. *)
type letter = L of int | Dollar | Hash

(** State terms tau ::= sigma | eps | tau.a (Def. 4.3 of Graetz 2027). A state
    term is a base (a state variable or eps) followed by a word. *)
type sbase = SV of string | Eps

type st = { base : sbase; path : letter list }

(** Relations alpha ::= a | any | empty | eps | alpha.alpha | alpha u alpha |
    alpha* (Def. 3.1 of Graetz 2027). *)
type rel =
  | RLet of letter
  | RAny
  | RInner
      (** inner : any number, the numbered lines of one iteration (the circle in
          the paper) *)
  | REmpty
  | REps
  | RSeq of rel * rel
  | RAlt of rel * rel
  | RStar of rel
  | RMeta of string  (** a relation metavariable (derived rules, [Kernel]) *)

(* ------------------------------------------------------------------------- *)
(* Terms and formulas                                                        *)
(* ------------------------------------------------------------------------- *)

type cmp = Le | Lt | Eq

(** Terms (Def. 3.1 of Graetz 2027), extended by the distributed basic terms of
    Def. 4.4: [Loc (tau, x, t)] is \@tau x[t] with a rigid index t and
    [LocTar tau] is \@tau &tar. The description tar = F is written &tar == F;
    &tar occurs only there (an integer constant for the SMT solver, with a junk
    value outside frames, so tar = F is false there). *)
type term =
  | Num of int
  | Var of string * term  (** program variable x[t] in the current state *)
  | LV of string  (** logic variable *)
  | Tar  (** &tar in the current state *)
  | AtT of st * term  (** \@tau t *)
  | Loc of st * string * term  (** \@tau x[t], t rigid *)
  | LocTar of st  (** \@tau &tar *)
  | Add of term * term
  | Sub of term * term
  | Mul of term * term
  | Div of term * term
      (** t div t' (SMT-LIB): Euclidean, a = b * (a div b) + a mod b, 0 <= a mod
          b < |b| *)
  | Mod of term * term
      (** t mod t' (SMT-LIB); for t' = 0, div and mod are some function of t *)
  | Abs of term
  | Neg of term
  | Cond of form  (** a condition used as a term: 1 if it holds, else 0 *)
  | Ite of form * term * term  (** c ? t : t' (ite of SMT-LIB) *)
  | Sel of des * term
      (** f[t] for an update term f (Sect. 4.1 of Graetz 2027);
          [Sel (DAt (tau, x), t)] is not used, that is [Loc (tau, x, t)] *)

(** Formulas (Def. 3.1 of Graetz 2027). [Tru], [Fls], [Not], [And], [Or], [Iff],
    [AllI], [AllB], [Dia], [Box] are the abbreviations of Sect. 3; they are kept
    as constructors and handled by the derived rules (App. E, Fig. 6). [Perm] is
    the binder-free permutation formula of Def. D.1. *)
and form =
  | Cmp of cmp * term * term
  | Tru
  | Fls
  | Not of form
  | And of form * form
  | Or of form * form
  | Imp of form * form
  | Iff of form * form
  | At of st * form
  | ExB of rel * string * form  (** exists_alpha sigma. phi *)
  | AllB of rel * string * form
  | ExI of string * form  (** exists k. phi *)
  | AllI of string * form
  | Dia of rel * form
  | Box of rel * form
  | Perm of des * des * term * term
  | Nom of st
      (** the nominal sigma, written &state == sigma: it holds exactly at the
          state sigma *)
  | Pred of string * term list
      (** R(t1, ..., tn) for a relation symbol R declared in the input (relation
          R/n): uninterpreted, constrained only by the axioms *)
  | Meta of string * st list * term list
      (** a formula metavariable applied to state terms and terms; only in the
          schemas of derived rules ([Kernel]) *)

(** Array designators A in \{x, \@sigma x\} (Sect. 5.1 of Graetz 2027). *)
and des =
  | DCur of string
  | DAt of st * string
  | DUpd of des * term * term
      (** update term f[t := t'] (Sect. 4.1 of Graetz 2027): the array f changed
          at t to t' (store); f is \@tau x or an update term, t and t' are rigid
      *)

(** Formulas of sequents (Def. 4.3 of Graetz 2027): labeled formulas \@tau phi
    and membership atoms tau' in tau.alpha. A rigid formula phi is stored as
    [Lab (eps, phi)] in distributed normal form (see [norm_sf]). *)
type sf = Lab of st * form | Mem of st * st * rel

(* ------------------------------------------------------------------------- *)
(* Basic constructors                                                        *)
(* ------------------------------------------------------------------------- *)

let eps = { base = Eps; path = [] }
let sv s = { base = SV s; path = [] }
let ( +/ ) tau a = { tau with path = tau.path @ [ a ] }
let st_append tau w = { tau with path = tau.path @ w }
let tru_c = Cmp (Le, Num 0, Num 0)
let le a b = Cmp (Le, a, b)
let lt a b = Cmp (Lt, a, b)
let eq a b = Cmp (Eq, a, b)
let rec conj = function [] -> Tru | [ f ] -> f | f :: fs -> And (f, conj fs)

(** Q(tau) := \@tau down_sigma T = \@tau exists_eps sigma. T (Sect. 4.1 of
    Graetz 2027). The bound name is the canonical one produced by [canon]. *)
let q_body = ExB (REps, "_b0", Tru)

let mkQ tau = Lab (tau, q_body)
let isQ = function Lab (_, ExB (REps, _, Tru)) -> true | _ -> false
let destQ = function Lab (tau, ExB (REps, _, Tru)) -> Some tau | _ -> None

(** \@tau &tar. *)
let tar tau = LocTar tau

(* ------------------------------------------------------------------------- *)
(* Printing: ASCII (re-parseable, the default) or Unicode (paper notation)   *)
(* ------------------------------------------------------------------------- *)

(** If set, the printers use the notation of Graetz 2027 in Unicode (for the DOT
    export). Subscripts are Unicode subscript characters where they exist
    (digits, + - ( ) =); other subscripts are written in brackets. *)
let unicode = ref false

let u ascii uni = if !unicode then uni else ascii

let utf8 code =
  let b = Buffer.create 4 in
  Buffer.add_utf_8_uchar b (Uchar.of_int code);
  Buffer.contents b

let subscript_char c =
  let code =
    match c with
    | '0' .. '9' -> Some (0x2080 + Char.code c - Char.code '0')
    | '+' -> Some 0x208A
    | '-' -> Some 0x208B
    | '=' -> Some 0x208C
    | '(' -> Some 0x208D
    | ')' -> Some 0x208E
    | 'a' -> Some 0x2090
    | 'e' -> Some 0x2091
    | 'o' -> Some 0x2092
    | 'x' -> Some 0x2093
    | 'h' -> Some 0x2095
    | 'k' -> Some 0x2096
    | 'l' -> Some 0x2097
    | 'm' -> Some 0x2098
    | 'n' -> Some 0x2099
    | 'p' -> Some 0x209A
    | 's' -> Some 0x209B
    | 't' -> Some 0x209C
    | 'i' -> Some 0x1D62
    | 'r' -> Some 0x1D63
    | 'u' -> Some 0x1D64
    | 'v' -> Some 0x1D65
    | 'j' -> Some 0x2C7C
    | _ -> None
  in
  Option.map utf8 code

let sub s =
  if not !unicode then s
  else
    let cs = List.init (String.length s) (String.get s) in
    if List.for_all (fun c -> subscript_char c <> None) cs then
      String.concat "" (List.map (fun c -> Option.get (subscript_char c)) cs)
    else "[" ^ s ^ "]"

(* canonical bound names _b<d>: k_d for logic, sigma_d for state variables *)
let bound_index v =
  if String.length v > 2 && String.sub v 0 2 = "_b" then
    Some (String.sub v 2 (String.length v - 2))
  else None

let lv_name k =
  match (bound_index k, !unicode) with Some d, true -> "k" ^ sub d | _ -> k

(* names given to bound state variables while printing (Unicode mode) *)
let sv_rename : (string * string) list ref = ref []

(* free state variables of a formula; set below, after the traversals *)
let fv_sv_ref : (form -> string list) ref = ref (fun _ -> [])

let sv_name v =
  if not !unicode then v
  else
    match List.assoc_opt v !sv_rename with
    | Some n -> n
    | None -> (
        match bound_index v with Some d -> "\xcf\x83" ^ sub d | None -> v)

let string_of_letter = function
  | L n -> string_of_int n
  | Dollar -> "$"
  | Hash -> "#"

let string_of_st tau =
  let b = match tau.base with SV s -> sv_name s | Eps -> u "eps" "\xce\xb5" in
  String.concat "." (b :: List.map string_of_letter tau.path)

let rec string_of_rel r =
  let rec p prec r =
    match r with
    | RLet a -> string_of_letter a
    | RAny -> u "any" "\xe2\x80\xa2"
    | RInner -> u "inner" "\xe2\x88\x98"
    | REmpty -> u "empty" "\xe2\x88\x85"
    | REps -> u "eps" "\xce\xb5"
    | RStar r -> p 3 r ^ "*"
    | RSeq (a, b) ->
        let s = p 2 a ^ "." ^ p 2 b in
        if prec > 2 then "(" ^ s ^ ")" else s
    | RAlt (a, b) ->
        let s = p 1 a ^ u " | " " \xe2\x88\xaa " ^ p 1 b in
        if prec > 1 then "(" ^ s ^ ")" else s
    | RMeta n -> n
  in
  p 0 r

and string_of_cmp = function
  | Le -> u "<=" "\xe2\x89\xa4"
  | Lt -> "<"
  | Eq -> u "==" "="

(* precedence levels: 1 <->, 2 ->, 3 ||, 4 &&, 5 !, 6 cmp, 7 + -, 8 *, 9 unary;
   c ? t : t' (between -> and ||) is printed in parentheses, its condition
   at level 3 *)
let rec pt prec t =
  let paren p s = if prec > p then "(" ^ s ^ ")" else s in
  match t with
  | Num n -> if n < 0 then paren 8 (string_of_int n) else string_of_int n
  | Var (x, Num 0) -> x
  | Var (x, i) -> x ^ "[" ^ pt 0 i ^ "]"
  | LV k -> lv_name k
  | Tar -> "&tar"
  | AtT (s, t) -> "@" ^ string_of_st s ^ " " ^ pt 10 t
  | Loc (s, x, Num 0) -> "@" ^ string_of_st s ^ " " ^ x
  | Loc (s, x, i) -> "@" ^ string_of_st s ^ " " ^ x ^ "[" ^ pt 0 i ^ "]"
  | LocTar s -> "@" ^ string_of_st s ^ " &tar"
  | Add (a, b) -> paren 7 (pt 7 a ^ " + " ^ pt 8 b)
  | Sub (a, b) -> paren 7 (pt 7 a ^ " - " ^ pt 8 b)
  | Mul (a, b) -> paren 8 (pt 8 a ^ u " * " " \xc2\xb7 " ^ pt 9 b)
  | Div (a, b) -> paren 8 (pt 8 a ^ " / " ^ pt 9 b)
  | Mod (a, b) -> paren 8 (pt 8 a ^ " % " ^ pt 9 b)
  | Abs a -> "abs(" ^ pt 0 a ^ ")"
  | Neg a -> paren 9 ("-" ^ pt 9 a)
  | Cond f -> "(" ^ pf 0 f ^ ")"
  | Ite (f, a, b) -> "(" ^ pf 3 f ^ " ? " ^ pt 0 a ^ " : " ^ pt 0 b ^ ")"
  | Sel (d, i) -> string_of_des d ^ "[" ^ pt 0 i ^ "]"

and pf prec f =
  let paren p s = if prec > p then "(" ^ s ^ ")" else s in
  match f with
  | Cmp (op, a, b) -> paren 6 (pt 7 a ^ " " ^ string_of_cmp op ^ " " ^ pt 7 b)
  | Tru -> u "TRUE" "\xe2\x8a\xa4"
  | Fls -> u "FALSE" "\xe2\x8a\xa5"
  | Not (Cmp (Eq, a, b)) -> paren 6 (pt 7 a ^ u " != " " \xe2\x89\xa0 " ^ pt 7 b)
  | Not (Nom s) when not !unicode -> paren 6 ("&state != " ^ string_of_st s)
  | Not g -> paren 5 (u "!" "\xc2\xac" ^ pf 5 g)
  | And (a, b) -> paren 4 (pf 5 a ^ u " && " " \xe2\x88\xa7 " ^ pf 4 b)
  | Or (a, b) -> paren 3 (pf 4 a ^ u " || " " \xe2\x88\xa8 " ^ pf 3 b)
  | Imp (a, b) -> paren 2 (pf 3 a ^ u " -> " " \xe2\x86\x92 " ^ pf 2 b)
  | Iff (a, b) -> paren 1 (pf 2 a ^ u " <-> " " \xe2\x86\x94 " ^ pf 2 b)
  | At (s, ExB (REps, _, Tru)) when !unicode -> "Q(" ^ string_of_st s ^ ")"
  | At (s, g) -> "@" ^ string_of_st s ^ " " ^ pf 10 g
  | ExB (REps, s, g) when !unicode ->
      paren 0 ("\xe2\x86\x93" ^ sv_name s ^ ". " ^ pf 0 g)
  | ExB ((RLet (L 0) as r), s, g)
    when !unicode
         && bound_index s <> None
         && not (List.mem "old" (!fv_sv_ref g)) ->
      (* the entry state of a contract: print it as old *)
      let saved = !sv_rename in
      sv_rename := (s, "old") :: saved;
      let body = pf 0 g in
      sv_rename := saved;
      paren 0
        ("\xe2\x88\x83\xe2\x9f\xa8" ^ string_of_rel r ^ "\xe2\x9f\xa9old. "
       ^ body)
  | ExB (r, s, g) ->
      paren 0
        (if !unicode then
           "\xe2\x88\x83\xe2\x9f\xa8" ^ string_of_rel r ^ "\xe2\x9f\xa9"
           ^ sv_name s ^ ". " ^ pf 0 g
         else "exists<" ^ string_of_rel r ^ "> " ^ s ^ ". " ^ pf 0 g)
  | AllB (r, s, g) ->
      paren 0
        (if !unicode then
           "\xe2\x88\x80[" ^ string_of_rel r ^ "]" ^ sv_name s ^ ". " ^ pf 0 g
         else "forall[" ^ string_of_rel r ^ "] " ^ s ^ ". " ^ pf 0 g)
  | ExI (k, g) ->
      paren 0 (u "exists " "\xe2\x88\x83" ^ lv_name k ^ ". " ^ pf 0 g)
  (* copy formulas (equality of whole arrays): @tau' y = @tau y, and
     @tau' p = @tau y for parameters *)
  | AllI (k, Cmp (Eq, Loc (t1, x, LV k1), Loc (t2, y, LV k2)))
    when !unicode && k1 = k && k2 = k ->
      (* the later state (in the order of the trace) on the left *)
      let rank = function
        | L i -> i
        | Dollar -> max_int - 1
        | Hash -> max_int
      in
      let rec later p q =
        match (p, q) with
        | _, [] -> p <> []
        | [], _ -> false
        | a :: p', b :: q' -> if a = b then later p' q' else rank a > rank b
      in
      let (t1, x), (t2, y) =
        if t1.base = t2.base && later t2.path t1.path then ((t2, y), (t1, x))
        else ((t1, x), (t2, y))
      in
      paren 6
        ("@" ^ string_of_st t1 ^ " " ^ x ^ " = @" ^ string_of_st t2 ^ " " ^ y)
  | AllI (k, g) ->
      paren 0 (u "forall " "\xe2\x88\x80" ^ lv_name k ^ ". " ^ pf 0 g)
  | Dia (r, g) ->
      paren 5
        (u "<" "\xe2\x9f\xa8" ^ string_of_rel r ^ u ">" "\xe2\x9f\xa9" ^ pf 5 g)
  | Box (r, g) -> paren 5 ("[" ^ string_of_rel r ^ "]" ^ pf 5 g)
  | Perm (a, b, l, h) ->
      "Perm(" ^ string_of_des a ^ ", " ^ string_of_des b ^ ", " ^ pt 0 l ^ ", "
      ^ pt 0 h ^ ")"
  | Pred (r, ts) -> r ^ "(" ^ String.concat ", " (List.map (pt 0) ts) ^ ")"
  | Nom s ->
      if !unicode then string_of_st s
      else paren 6 ("&state == " ^ string_of_st s)
  | Meta (n, [], []) -> n
  | Meta (n, ss, ts) ->
      n ^ "("
      ^ String.concat ", " (List.map string_of_st ss @ List.map (pt 0) ts)
      ^ ")"

and string_of_des = function
  | DCur x -> x
  | DAt (s, x) -> "@" ^ string_of_st s ^ " " ^ x
  | DUpd (d, i, v) ->
      (match d with
        | DAt _ -> "(" ^ string_of_des d ^ ")"
        | _ -> string_of_des d)
      ^ "[" ^ pt 0 i ^ " := " ^ pt 0 v ^ "]"

let string_of_term t = pt 0 t
let string_of_form f = pf 0 f

let string_of_sf = function
  | Lab (tau, ExB (REps, _, Tru)) -> "Q(" ^ string_of_st tau ^ ")"
  | Lab (tau, And (ExB (REps, _, Tru), g)) when !unicode ->
      (* Q(tau) /\ @tau phi *)
      "Q(" ^ string_of_st tau ^ ") \xe2\x88\xa7 @" ^ string_of_st tau ^ " "
      ^ pf 10 g
  | Lab ({ base = Eps; path = [] }, f) -> pf 0 f
  | Lab (tau, f) -> "@" ^ string_of_st tau ^ " " ^ pf 10 f
  | Mem (t', t, r) ->
      string_of_st t' ^ u " in " " \xe2\x88\x88 " ^ string_of_st t
      ^ u ".(" "\xc2\xb7(" ^ string_of_rel r ^ ")"

(* ------------------------------------------------------------------------- *)
(* Generic traversals                                                        *)
(* ------------------------------------------------------------------------- *)

(** Map over all state terms (outside of the binder handling, which callers do
    themselves via [bound_sv]). [fst_] gets the set of state variables bound at
    the current position. *)
let rec map_t ~(fs : string list -> st -> st)
    ~(fl : string list -> string -> term) (bs, bl) t =
  let mt = map_t ~fs ~fl (bs, bl) in
  match t with
  | Num _ | Tar -> t
  | Var (x, i) -> Var (x, mt i)
  | LV k -> if List.mem k bl then t else fl bs k
  | AtT (s, u) -> AtT (fs bs s, mt u)
  | Loc (s, x, i) -> Loc (fs bs s, x, mt i)
  | LocTar s -> LocTar (fs bs s)
  | Add (a, b) -> Add (mt a, mt b)
  | Sub (a, b) -> Sub (mt a, mt b)
  | Mul (a, b) -> Mul (mt a, mt b)
  | Div (a, b) -> Div (mt a, mt b)
  | Mod (a, b) -> Mod (mt a, mt b)
  | Neg a -> Neg (mt a)
  | Abs a -> Abs (mt a)
  | Cond f -> Cond (map_f ~fs ~fl (bs, bl) f)
  | Ite (f, a, b) -> Ite (map_f ~fs ~fl (bs, bl) f, mt a, mt b)
  | Sel (d, i) -> Sel (map_d ~fs ~fl (bs, bl) d, mt i)

and map_d ~fs ~fl (bs, bl) = function
  | DCur x -> DCur x
  | DAt (s, x) -> DAt (fs bs s, x)
  | DUpd (d, i, v) ->
      DUpd
        ( map_d ~fs ~fl (bs, bl) d,
          map_t ~fs ~fl (bs, bl) i,
          map_t ~fs ~fl (bs, bl) v )

and map_f ~fs ~fl (bs, bl) f =
  let mf = map_f ~fs ~fl (bs, bl) in
  let mt = map_t ~fs ~fl (bs, bl) in
  match f with
  | Cmp (op, a, b) -> Cmp (op, mt a, mt b)
  | Tru | Fls -> f
  | Not g -> Not (mf g)
  | And (a, b) -> And (mf a, mf b)
  | Or (a, b) -> Or (mf a, mf b)
  | Imp (a, b) -> Imp (mf a, mf b)
  | Iff (a, b) -> Iff (mf a, mf b)
  | At (s, g) -> At (fs bs s, mf g)
  | ExB (r, s, g) -> ExB (r, s, map_f ~fs ~fl (s :: bs, bl) g)
  | AllB (r, s, g) -> AllB (r, s, map_f ~fs ~fl (s :: bs, bl) g)
  | ExI (k, g) -> ExI (k, map_f ~fs ~fl (bs, k :: bl) g)
  | AllI (k, g) -> AllI (k, map_f ~fs ~fl (bs, k :: bl) g)
  | Dia (r, g) -> Dia (r, mf g)
  | Box (r, g) -> Box (r, mf g)
  | Perm (a, b, l, h) ->
      let md = map_d ~fs ~fl (bs, bl) in
      Perm (md a, md b, mt l, mt h)
  | Pred (r, ts) -> Pred (r, List.map mt ts)
  | Nom s -> Nom (fs bs s)
  | Meta (n, ss, ts) -> Meta (n, List.map (fs bs) ss, List.map mt ts)

(** Substitution [rho/sigma] for free occurrences of state variables. *)
let subst_st_st (m : (string * st) list) bs tau =
  match tau.base with
  | SV v when not (List.mem v bs) -> (
      match List.assoc_opt v m with
      | Some rho -> st_append rho tau.path
      | None -> tau)
  | _ -> tau

let subst_form ?(st = []) ?(lv = []) f =
  map_f ~fs:(subst_st_st st)
    ~fl:(fun _ k -> match List.assoc_opt k lv with Some t -> t | None -> LV k)
    ([], []) f

let subst_term ?(st = []) ?(lv = []) t =
  map_t ~fs:(subst_st_st st)
    ~fl:(fun _ k -> match List.assoc_opt k lv with Some t -> t | None -> LV k)
    ([], []) t

let subst_sf ?(st = []) ?(lv = []) = function
  | Lab (tau, f) -> Lab (subst_st_st st [] tau, subst_form ~st ~lv f)
  | Mem (a, b, r) -> Mem (subst_st_st st [] a, subst_st_st st [] b, r)

(** Free state variables and free logic variables. *)
let fv_form f =
  let svs = ref [] and lvs = ref [] in
  let add r x = if not (List.mem x !r) then r := x :: !r in
  let fs bs tau =
    (match tau.base with SV v when not (List.mem v bs) -> add svs v | _ -> ());
    tau
  in
  let fl _ k =
    add lvs k;
    LV k
  in
  ignore (map_f ~fs ~fl ([], []) f);
  (List.rev !svs, List.rev !lvs)

let () = fv_sv_ref := fun f -> fst (fv_form f)

let fv_sf = function
  | Lab (tau, f) ->
      let s, l = fv_form f in
      let s =
        match tau.base with SV v when not (List.mem v s) -> v :: s | _ -> s
      in
      (s, l)
  | Mem (a, b, _) ->
      ( List.sort_uniq compare
          (List.filter_map
             (fun t -> match t.base with SV v -> Some v | Eps -> None)
             [ a; b ]),
        [] )

(** All state terms occurring free (with their full paths). *)
let st_occ_form f =
  let acc = ref [] in
  let fs bs tau =
    (match tau.base with
    | SV v when List.mem v bs -> ()
    | _ -> if not (List.mem tau !acc) then acc := tau :: !acc);
    tau
  in
  ignore (map_f ~fs ~fl:(fun _ k -> LV k) ([], []) f);
  !acc

let st_occ_sf = function
  | Lab (tau, f) -> tau :: st_occ_form f
  | Mem (a, b, _) -> [ a; b ]

(* ------------------------------------------------------------------------- *)
(* Binder-freeness, rigidity, distribution                                   *)
(* ------------------------------------------------------------------------- *)

let rec binder_free = function
  | Cmp (_, a, b) -> bf_t a && bf_t b
  | Tru | Fls -> true
  | Not g -> binder_free g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) ->
      binder_free a && binder_free b
  | At (_, g) -> binder_free g
  | ExI (_, g) | AllI (_, g) -> binder_free g
  | ExB _ | AllB _ | Dia _ | Box _ | Meta _ -> false
  | Perm (_, _, l, h) -> bf_t l && bf_t h
  | Pred (_, ts) -> List.for_all bf_t ts
  (* a nominal depends on the state: it is not distributed (norm_sf) *)
  | Nom _ -> false

and bf_t = function
  | Num _ | LV _ | Tar | LocTar _ -> true
  | Var (_, t) | AtT (_, t) | Loc (_, _, t) | Neg t | Abs t -> bf_t t
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) ->
      bf_t a && bf_t b
  | Cond f -> binder_free f
  | Ite (f, a, b) -> binder_free f && bf_t a && bf_t b
  | Sel (d, i) -> bf_d d && bf_t i

and bf_d = function
  | DCur _ | DAt _ -> true
  | DUpd (d, i, v) -> bf_d d && bf_t i && bf_t v

exception Not_rigid

(** Distribute \@tau over a binder-free formula (Def. 4.4 of Graetz 2027): the
    result contains no Var, Tar, AtT, At or DCur. *)
let rec dist_t tau = function
  | Num n -> Num n
  | LV k -> LV k
  | Var (x, i) -> Loc (tau, x, dist_t tau i)
  | Tar -> LocTar tau
  | AtT (s, t) -> dist_t s t
  | Loc (s, x, i) -> Loc (s, x, dist_t s i)
  | LocTar s -> LocTar s
  | Add (a, b) -> Add (dist_t tau a, dist_t tau b)
  | Sub (a, b) -> Sub (dist_t tau a, dist_t tau b)
  | Mul (a, b) -> Mul (dist_t tau a, dist_t tau b)
  | Div (a, b) -> Div (dist_t tau a, dist_t tau b)
  | Mod (a, b) -> Mod (dist_t tau a, dist_t tau b)
  | Neg a -> Neg (dist_t tau a)
  | Abs a -> Abs (dist_t tau a)
  | Cond f -> Cond (dist_f tau f)
  | Ite (f, a, b) -> Ite (dist_f tau f, dist_t tau a, dist_t tau b)
  | Sel (d, i) -> Sel (dist_d tau d, dist_t tau i)

and dist_d tau = function
  | DCur x -> DAt (tau, x)
  | DAt (s, x) -> DAt (s, x)
  | DUpd (d, i, v) -> DUpd (dist_d tau d, dist_t tau i, dist_t tau v)

and dist_f tau = function
  | Cmp (op, a, b) -> Cmp (op, dist_t tau a, dist_t tau b)
  | (Tru | Fls) as f -> f
  | Not g -> Not (dist_f tau g)
  | And (a, b) -> And (dist_f tau a, dist_f tau b)
  | Or (a, b) -> Or (dist_f tau a, dist_f tau b)
  | Imp (a, b) -> Imp (dist_f tau a, dist_f tau b)
  | Iff (a, b) -> Iff (dist_f tau a, dist_f tau b)
  | At (s, g) -> dist_f s g
  | ExI (k, g) -> ExI (k, dist_f tau g)
  | AllI (k, g) -> AllI (k, dist_f tau g)
  | Perm (a, b, l, h) ->
      Perm (dist_d tau a, dist_d tau b, dist_t tau l, dist_t tau h)
  | Pred (r, ts) -> Pred (r, List.map (dist_t tau) ts)
  | ExB _ | AllB _ | Dia _ | Box _ | Nom _ | Meta _ -> raise Not_rigid

(** Distribute below binders: each \@tau t and \@tau phi with t, phi binder-free
    becomes its distributed form, which does not depend on the state either. The
    normal form of a formula is then unique, also below a binder. *)
let rec dist_at_f f =
  match f with
  | At (s, g) when binder_free g -> dist_f s g
  | At (s, g) -> At (s, dist_at_f g)
  | Cmp (op, a, b) -> Cmp (op, dist_at_t a, dist_at_t b)
  | Tru | Fls | Nom _ -> f
  | Not g -> Not (dist_at_f g)
  | And (a, b) -> And (dist_at_f a, dist_at_f b)
  | Or (a, b) -> Or (dist_at_f a, dist_at_f b)
  | Imp (a, b) -> Imp (dist_at_f a, dist_at_f b)
  | Iff (a, b) -> Iff (dist_at_f a, dist_at_f b)
  | ExB (r, x, g) -> ExB (r, x, dist_at_f g)
  | AllB (r, x, g) -> AllB (r, x, dist_at_f g)
  | ExI (k, g) -> ExI (k, dist_at_f g)
  | AllI (k, g) -> AllI (k, dist_at_f g)
  | Dia (r, g) -> Dia (r, dist_at_f g)
  | Box (r, g) -> Box (r, dist_at_f g)
  | Perm (a, b, l, h) ->
      Perm (dist_at_d a, dist_at_d b, dist_at_t l, dist_at_t h)
  | Pred (r, ts) -> Pred (r, List.map dist_at_t ts)
  | Meta (n, ss, ts) -> Meta (n, ss, List.map dist_at_t ts)

and dist_at_t t =
  match t with
  | AtT (s, u) when bf_t u -> dist_t s u
  | AtT (s, u) -> AtT (s, dist_at_t u)
  | Num _ | LV _ | Tar | LocTar _ -> t
  | Var (x, i) -> Var (x, dist_at_t i)
  | Loc (s, x, i) -> Loc (s, x, dist_at_t i)
  | Add (a, b) -> Add (dist_at_t a, dist_at_t b)
  | Sub (a, b) -> Sub (dist_at_t a, dist_at_t b)
  | Mul (a, b) -> Mul (dist_at_t a, dist_at_t b)
  | Div (a, b) -> Div (dist_at_t a, dist_at_t b)
  | Mod (a, b) -> Mod (dist_at_t a, dist_at_t b)
  | Neg a -> Neg (dist_at_t a)
  | Abs a -> Abs (dist_at_t a)
  | Cond g -> Cond (dist_at_f g)
  | Ite (g, a, b) -> Ite (dist_at_f g, dist_at_t a, dist_at_t b)
  | Sel (d, i) -> Sel (dist_at_d d, dist_at_t i)

and dist_at_d = function
  | (DCur _ | DAt _) as d -> d
  | DUpd (d, i, v) -> DUpd (dist_at_d d, dist_at_t i, dist_at_t v)

(** A distributed formula is rigid: it contains no Var/Tar/AtT/At/DCur and no
    binders. *)

(** Euclidean division and remainder (SMT-LIB div, mod), for b <> 0 and a, b <>
    min_int: a = b * ediv a b + emod a b with 0 <= emod a b < |b|, without an
    intermediate result out of range. *)
let emod a b =
  let r = a mod b in
  if r < 0 then r + abs b else r

let ediv a b =
  let q = a / b in
  if a mod b < 0 then if b > 0 then q - 1 else q + 1 else q

let rec is_dist_rigid_f = function
  | Cmp (_, a, b) -> rt a && rt b
  | Tru | Fls -> true
  | Not g -> is_dist_rigid_f g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) ->
      is_dist_rigid_f a && is_dist_rigid_f b
  | ExI (_, g) | AllI (_, g) -> is_dist_rigid_f g
  | Perm (a, b, l, h) -> rd a && rd b && rt l && rt h
  | Pred (_, ts) -> List.for_all rt ts
  | _ -> false

and rd = function
  | DCur _ -> false
  | DAt _ -> true
  | DUpd (d, i, v) -> rd d && rt i && rt v

and rt = function
  | Num _ | LV _ | LocTar _ -> true
  | Loc (_, _, i) | Neg i | Abs i -> rt i
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) ->
      rt a && rt b
  | Cond f -> is_dist_rigid_f f
  | Ite (f, a, b) -> is_dist_rigid_f f && rt a && rt b
  | Sel (d, i) -> rd d && rt i
  | Var _ | Tar | AtT _ -> false

(* ------------------------------------------------------------------------- *)
(* Simplification and canonical forms                                        *)
(* ------------------------------------------------------------------------- *)

(* exact operations on the integers of OCaml: None if the result is not
   representable (the term is then left to the solver, which computes with
   unbounded integers) *)
let add_ok x y =
  let r = x + y in
  if x >= 0 = (y >= 0) && r >= 0 <> (x >= 0) then None else Some r

let neg_ok x = if x = min_int then None else Some (-x)

let mul_ok x y =
  if x = 0 || y = 0 then Some 0
  else
    let r = x * y in
    if
      r / y = x
      && r / x = y
      && (not (x = -1 && y = min_int))
      && not (y = -1 && x = min_int)
    then Some r
    else None

let small x = x <> min_int

let rec simp_t t =
  match t with
  | Num _ | LV _ | Tar | LocTar _ -> t
  | Var (x, i) -> Var (x, simp_t i)
  | AtT (s, u) -> AtT (s, simp_t u)
  | Loc (s, x, i) -> Loc (s, x, simp_t i)
  | Add (a, b) -> (
      match (simp_t a, simp_t b) with
      | Num x, Num y when add_ok x y <> None -> Num (Option.get (add_ok x y))
      | a, Num 0 -> a
      | Num 0, b -> b
      | a, b -> Add (a, b))
  | Sub (a, b) -> (
      match (simp_t a, simp_t b) with
      | Num x, Num y when Option.bind (neg_ok y) (add_ok x) <> None ->
          Num (Option.get (Option.bind (neg_ok y) (add_ok x)))
      | a, Num 0 -> a
      | a, b -> Sub (a, b))
  | Mul (a, b) -> (
      match (simp_t a, simp_t b) with
      | Num x, Num y when mul_ok x y <> None -> Num (Option.get (mul_ok x y))
      | a, b -> Mul (a, b))
  | Div (a, b) -> (
      match (simp_t a, simp_t b) with
      | Num x, Num y when y <> 0 && small x && small y -> Num (ediv x y)
      | a, b -> Div (a, b))
  | Mod (a, b) -> (
      match (simp_t a, simp_t b) with
      | Num x, Num y when y <> 0 && small x && small y -> Num (emod x y)
      | a, b -> Mod (a, b))
  | Abs a -> (
      match simp_t a with Num x when small x -> Num (abs x) | a -> Abs a)
  | Neg a -> (
      match simp_t a with Num x when small x -> Num (-x) | a -> Neg a)
  | Cond f -> ( match simp_f f with Tru -> Num 1 | Fls -> Num 0 | f -> Cond f)
  | Ite (f, a, b) -> (
      match simp_f f with
      | Tru -> simp_t a
      | Fls -> simp_t b
      | f -> Ite (f, simp_t a, simp_t b))
  | Sel (d, i) -> mk_sel (simp_d d) (simp_t i)

and simp_d = function
  | (DCur _ | DAt _) as d -> d
  | DUpd (d, i, v) -> DUpd (simp_d d, simp_t i, simp_t v)

(** f[i]: \@tau x[i] for a basic term; read-over-write when the positions are
    syntactically equal (the remaining cases are left to the solver). *)
and mk_sel d i =
  match d with
  | DAt (s, x) -> Loc (s, x, i)
  | DUpd (_, j, v) when j = i -> v
  | DUpd (d', Num j, _) when match i with Num k -> k <> j | _ -> false ->
      mk_sel d' i
  | _ -> Sel (d, i)

and simp_f f =
  match f with
  | Cmp (op, a, b) -> (
      let a = simp_t a and b = simp_t b in
      match (op, a, b) with
      | Le, Num x, Num y -> if x <= y then Tru else Fls
      | Lt, Num x, Num y -> if x < y then Tru else Fls
      | Eq, Num x, Num y -> if x = y then Tru else Fls
      | (Le | Eq), a, b when a = b -> Tru
      | Lt, a, b when a = b -> Fls
      | Eq, a, b -> if compare a b > 0 then Cmp (Eq, b, a) else Cmp (Eq, a, b)
      | _ -> Cmp (op, a, b))
  | Tru | Fls -> f
  | Not g -> (
      match simp_f g with Tru -> Fls | Fls -> Tru | Not h -> h | g -> Not g)
  | And (a, b) -> (
      match (simp_f a, simp_f b) with
      | Fls, _ | _, Fls -> Fls
      | Tru, g | g, Tru -> g
      | a, b -> And (a, b))
  | Or (a, b) -> (
      match (simp_f a, simp_f b) with
      | Tru, _ | _, Tru -> Tru
      | Fls, g | g, Fls -> g
      | a, b -> Or (a, b))
  | Imp (a, b) -> (
      match (simp_f a, simp_f b) with
      | Fls, _ | _, Tru -> Tru
      | Tru, g -> g
      | a, b -> Imp (a, b))
  | Iff (a, b) -> Iff (simp_f a, simp_f b)
  | At (s, g) -> At (s, simp_f g)
  | ExB (r, s, g) -> ExB (r, s, simp_f g)
  | AllB (r, s, g) -> AllB (r, s, simp_f g)
  | ExI (k, g) -> ExI (k, simp_f g)
  | AllI (k, g) -> AllI (k, simp_f g)
  | Dia (r, g) -> Dia (r, simp_f g)
  | Box (r, g) -> Box (r, simp_f g)
  | Perm (a, b, l, h) -> Perm (simp_d a, simp_d b, simp_t l, simp_t h)
  | Pred (r, ts) -> Pred (r, List.map simp_t ts)
  | Nom _ -> f
  | Meta (n, ss, ts) -> Meta (n, ss, List.map simp_t ts)

(** Canonical names for bound variables: the variable bound at nesting depth d
    is called _b<d>. The names of formulas of the input start with a letter
    (Parse.lex), and a name that a rule of the kernel brings in is none of them
    (Kernel.bound_name), so substitutions never capture. *)
let canon_f ?(prefix = "_b") f =
  let rec cf d env_s env_l f =
    let ct = ct d env_s env_l and cs = cs env_s in
    match f with
    | Cmp (op, a, b) -> Cmp (op, ct a, ct b)
    | Tru | Fls -> f
    | Not g -> Not (cf d env_s env_l g)
    | And (a, b) -> And (cf d env_s env_l a, cf d env_s env_l b)
    | Or (a, b) -> Or (cf d env_s env_l a, cf d env_s env_l b)
    | Imp (a, b) -> Imp (cf d env_s env_l a, cf d env_s env_l b)
    | Iff (a, b) -> Iff (cf d env_s env_l a, cf d env_s env_l b)
    | At (s, g) -> At (cs s, cf d env_s env_l g)
    | ExB (r, s, g) ->
        let n = prefix ^ string_of_int d in
        ExB (r, n, cf (d + 1) ((s, n) :: env_s) env_l g)
    | AllB (r, s, g) ->
        let n = prefix ^ string_of_int d in
        AllB (r, n, cf (d + 1) ((s, n) :: env_s) env_l g)
    | ExI (k, g) ->
        let n = prefix ^ string_of_int d in
        ExI (n, cf (d + 1) env_s ((k, n) :: env_l) g)
    | AllI (k, g) ->
        let n = prefix ^ string_of_int d in
        AllI (n, cf (d + 1) env_s ((k, n) :: env_l) g)
    | Dia (r, g) -> Dia (r, cf d env_s env_l g)
    | Box (r, g) -> Box (r, cf d env_s env_l g)
    | Perm (a, b, l, h) ->
        Perm (cdd d env_s env_l a, cdd d env_s env_l b, ct l, ct h)
    | Pred (r, ts) -> Pred (r, List.map ct ts)
    | Nom s -> Nom (cs s)
    | Meta (n, ss, ts) -> Meta (n, List.map cs ss, List.map ct ts)
  and cdd d env_s env_l = function
    | DCur x -> DCur x
    | DAt (s, x) -> DAt (cs env_s s, x)
    | DUpd (a, i, v) ->
        DUpd (cdd d env_s env_l a, ct d env_s env_l i, ct d env_s env_l v)
  and cs env_s tau =
    match tau.base with
    | SV v -> (
        match List.assoc_opt v env_s with
        | Some n -> { tau with base = SV n }
        | None -> tau)
    | Eps -> tau
  and ct d env_s env_l t =
    let ct' = ct d env_s env_l and cs' = cs env_s in
    match t with
    | Num _ | Tar -> t
    | LV k -> ( match List.assoc_opt k env_l with Some n -> LV n | None -> t)
    | Var (x, i) -> Var (x, ct' i)
    | AtT (s, u) -> AtT (cs' s, ct' u)
    | Loc (s, x, i) -> Loc (cs' s, x, ct' i)
    | LocTar s -> LocTar (cs' s)
    | Add (a, b) -> Add (ct' a, ct' b)
    | Sub (a, b) -> Sub (ct' a, ct' b)
    | Mul (a, b) -> Mul (ct' a, ct' b)
    | Div (a, b) -> Div (ct' a, ct' b)
    | Mod (a, b) -> Mod (ct' a, ct' b)
    | Neg a -> Neg (ct' a)
    | Abs a -> Abs (ct' a)
    | Cond g -> Cond (cf d env_s env_l g)
    | Ite (g, a, b) -> Ite (cf d env_s env_l g, ct' a, ct' b)
    | Sel (a, i) -> Sel (cdd d env_s env_l a, ct' i)
  in
  cf 0 [] [] f

(** Normal form of sequent formulas. Rigid labeled formulas \@tau phi (phi
    binder-free) are identified with their distributed form, written without a
    label (Def. 4.4 of Graetz 2027 and the label rules \@L/@R, which are
    invertible); so are \@tau t and \@tau phi below a binder ([dist_at_f]). The
    label of \@tau \@tau' phi is tau' (label rule). Bound variables get
    canonical names, and then constants are folded and the sides of equations
    ordered: the order does not depend on the names that the bound variables had
    (simplification removes no binder, so the names stay canonical). *)
let rec norm_sf = function
  | Lab (_, At (tau', f)) -> norm_sf (Lab (tau', f))
  | Lab (tau, f) ->
      if binder_free f then Lab (eps, simp_f (canon_f (dist_f tau f)))
      else Lab (tau, simp_f (canon_f (dist_at_f f)))
  | Mem _ as m -> m

(** Rigid sequent formulas (in normal form). *)
let is_rigid_sf = function
  | Lab ({ base = Eps; path = [] }, f) -> is_dist_rigid_f f
  | _ -> false

let rigid f = norm_sf (Lab (eps, f))

(** Split a normalized formula into conjuncts (used by the derived rule /\L,
    which is applied to all conjunctions at once). *)
let rec split_conj sf =
  match sf with
  | Lab (tau, And (a, b)) ->
      split_conj (norm_sf (Lab (tau, a))) @ split_conj (norm_sf (Lab (tau, b)))
  | Lab (_, Tru) -> []
  | _ -> [ sf ]

(* ------------------------------------------------------------------------- *)
(* Relations                                                                 *)
(* ------------------------------------------------------------------------- *)

(** Does the word [w] lie in [u].alpha (Def. 3.2 of Graetz 2027), for words [u]
    and [w]? *)
let in_rel (u : letter list) (w : letter list) r =
  let lu = List.length u in
  if List.length w < lu || List.filteri (fun i _ -> i < lu) w <> u then false
  else
    let wa = Array.of_list w in
    let n = Array.length wa in
    (* the positions k' reached from k by r (prefixes of w) *)
    let rec reach r k : int list =
      match r with
      | REps -> [ k ]
      | REmpty | RMeta _ -> []
      | RLet a -> if k < n && wa.(k) = a then [ k + 1 ] else []
      | RAny -> if k < n then [ k + 1 ] else []
      | RInner -> (
          match if k < n then Some wa.(k) else None with
          | Some (L _) -> [ k + 1 ]
          | _ -> [])
      | RSeq (a, b) ->
          List.sort_uniq compare (List.concat_map (reach b) (reach a k))
      | RAlt (a, b) -> List.sort_uniq compare (reach a k @ reach b k)
      | RStar a ->
          let rec fix seen = function
            | [] -> seen
            | x :: todo ->
                let nx =
                  List.filter (fun y -> not (List.mem y seen)) (reach a x)
                in
                fix (seen @ nx) (todo @ nx)
          in
          fix [ k ] [ k ]
    in
    List.mem n (reach r lu)

(** A fresh state variable, from one counter for the whole run and written so
    that the order of these names as strings is the order in which they were
    made: a letter for the number of digits, the digits, then [role] (as "m" or
    "r", for reading). They sort after the other free state variables of
    sequents, which begin with "_" (as _w, the frame under proof); names of the
    input occur in sequents only bound, renamed by [norm_sf]. The sets of a
    sequent ([Seq]) so take formulas about older states first. *)
let fresh_count = ref 0

let fresh_state role =
  incr fresh_count;
  let d = string_of_int !fresh_count in
  String.make 1 (Char.chr (96 + String.length d)) ^ d ^ role

(** If tau' = tau.v syntactically, return v. *)
let st_suffix ~prefix tau' =
  if prefix.base <> tau'.base then None
  else
    let rec go p q =
      match (p, q) with
      | [], q -> Some q
      | a :: p, b :: q when a = b -> go p q
      | _ -> None
    in
    go prefix.path tau'.path

(** [g] applied to every free state term of a sequent formula (and of a term),
    the result in normal form. *)
let map_st_term (g : st -> st) t =
  map_t
    ~fs:(fun bs (u : st) ->
      match u.base with SV v when List.mem v bs -> u | _ -> g u)
    ~fl:(fun _ k -> LV k)
    ([], []) t

let map_st_sf (g : st -> st) = function
  | Lab (tau, f) ->
      norm_sf
        (Lab
           ( g tau,
             map_f
               ~fs:(fun bs (u : st) ->
                 match u.base with SV v when List.mem v bs -> u | _ -> g u)
               ~fl:(fun _ k -> LV k)
               ([], []) f ))
  | Mem (a, b, r) -> Mem (g a, g b, r)
