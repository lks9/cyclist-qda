(* Planning: the structure of the program (calls, ways, the call graph with
   the edges through unknown code), and what the assertions say about it: the
   procedure of a precondition, the terms of variant assertions and of exit
   conditions, body specifications.

   Nothing here is trusted: a wrong plan only makes a proof fail.

   References are those of doc/qda/README.md. *)

open Ast
open Program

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
  match callee_id p i with
  | Some h when declared prog h -> Some (find_proc prog h)
  | _ -> None

(** The call lines of p with their callees (a repeat calls p itself), in the
    order of the lines. *)
let call_lines (p : proc) : (int * int) list =
  List.filter_map
    (fun i -> Option.map (fun h -> (i, h)) (callee_id p i))
    (List.init (n_of p) Fun.id)

(** p has no lines: an extern procedure (unknown code). *)
let empty (p : proc) = n_of p = 0

(** A procedure loops if its last line is a repeat: the iterations of a frame s
    are s.$* (Sect. 3 of Graetz 2027). *)
let loops (p : proc) = n_of p >= 1 && p.body.(n_of p - 1) = Repeat

(** The lines at which an iteration may end: the ifs. *)
let exit_lines (p : proc) =
  List.filter_map
    (fun i -> match p.body.(i) with IfRet c -> Some (i, c) | _ -> None)
    (List.init (n_of p) Fun.id)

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
  | Ite (c, a, b) ->
      Ite (subst_var_f x e c, subst_var_t x e a, subst_var_t x e b)
  | t -> t

and subst_var_f x e = function
  | Cmp (op, a, b) -> Cmp (op, subst_var_t x e a, subst_var_t x e b)
  | Not c -> Not (subst_var_f x e c)
  | And (a, b) -> And (subst_var_f x e a, subst_var_f x e b)
  | Or (a, b) -> Or (subst_var_f x e a, subst_var_f x e b)
  | Imp (a, b) -> Imp (subst_var_f x e a, subst_var_f x e b)
  | Iff (a, b) -> Iff (subst_var_f x e a, subst_var_f x e b)
  | c -> c

(** The condition c of "if c return" in line i in terms of the values at the
    entry: the assignments x = e (to a scalar, before line i, with no other
    assignment to x in between) are substituted backwards. *)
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

(** Candidate variants from the exit conditions. A loop (or call) that does not
    exit at "if a <= b return" or "if a < b return" has a > b or a >= b, so 0 <=
    a - b holds where the variant is needed, and b - a is negative there: only a
    \- b is a candidate (the variant needs to be non-negative only at the
    entries of iterations that continue). At "if a == b return" the bound may be
    approached from either side: a - b and b - a. *)
let variants (p : proc) =
  let cands =
    let rec of_exit = function
      | Cmp ((Le | Lt), a, b) -> [ Sub (a, b) ]
      | Cmp (Eq, a, b) -> [ Sub (a, b); Sub (b, a) ]
      | Or (a, b) -> of_exit a @ of_exit b
      | _ -> []
    in
    List.concat_map
      (fun (_, c) -> of_exit c)
      (List.map (fun (i, c) -> (i, at_entry p i c)) (exit_lines p))
  in
  List.fold_left
    (fun acc t -> if List.mem t acc then acc else acc @ [ t ])
    [] (List.map simp_t cands)

(* ------------------------------------------------------------------------- *)
(* Reading the assertions                                                    *)
(* ------------------------------------------------------------------------- *)

(** The procedure F of a precondition: a conjunct &tar == F of A. *)
let rec pre_proc (a : form) =
  match a with
  | Cmp (Eq, Tar, Num n) | Cmp (Eq, Num n, Tar) -> Some n
  | And (x, y) -> (
      match pre_proc x with Some n -> Some n | None -> pre_proc y)
  | _ -> None

(** The comparisons t < \@e t, t <= \@e t of a formula exists<0> e. [r](...),
    joined by /\ ([r] any way to a later call), of A -> ...: the strict ones. *)
let comparisons =
  let rec to_entry = function
    | RLet (L 0) -> true
    | RSeq (_, b) -> to_entry b
    | _ -> false
  in
  function
  | Imp (_, b) ->
      let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
      let same x t t' =
        t <> t'
        && simp_t (dist_t { base = SV x; path = [] } t)
           = simp_t (dist_t { base = SV x; path = [] } t')
      in
      let one = function
        | ExB (RLet (L 0), x, Box (r, c)) when to_entry r ->
            let cs =
              List.map
                (function
                  | Cmp (((Lt | Le) as op), t, t') when same x t t' ->
                      Some (op, simp_t t)
                  | _ -> None)
                (conjs c)
            in
            if List.for_all Option.is_some cs then Some (List.map Option.get cs)
            else None
        | _ -> None
      in
      let all = List.map one (conjs b) in
      if List.for_all Option.is_some all then List.concat_map Option.get all
      else []
  | _ -> []

(** The terms t with t < \@e t in c. *)
let smaller e c =
  let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
  let value t = simp_t (dist_t { base = SV e; path = [] } t) in
  List.filter_map
    (function
      | Cmp (Lt, t, t') when t <> t' && value t = value t' -> Some (simp_t t)
      | _ -> None)
    (conjs c)

let is_variant f = comparisons f <> []

let variant_terms f =
  List.filter_map (function Lt, t -> Some t | _ -> None) (comparisons f)

(* ------------------------------------------------------------------------- *)
(* The order of the proofs                                                   *)
(* ------------------------------------------------------------------------- *)

type rely = {
  rg : int;
  re : string;
  rr : rel;
  rga : form;
  rc : form;
  rpsi : form;
}
(** Body specifications: an assertion or assumption &tar == F /\ <0>pre /\ R_1
    /\ ... /\ R_k -> psi, R_j = exists<0> e. [any*](&tar == G_j /\ <0>c_j ->
    psi_j) takes the place of the body in the proof of the contract of F, with
    hypotheses at the frames inside: a frame of F keeps the contract &tar == F
    /\ <0>pre -> psi if every frame of G_j inside it that c_j admits (c_j is
    about the entry e of the frame of F) keeps its own. For unknown code (extern
    F) it is all that is known of the body; F may then call G_j back. *)

type body_spec = {
  bproc : int;
  bform : form;
  bpre : form;
  bpsi : form;
  brelies : rely list;
}

let body_spec_of (prog : program) (f : form) : body_spec option =
  match f with
  | Imp (a, psi) -> (
      let rec conjs = function And (x, y) -> conjs x @ conjs y | g -> [ g ] in
      let plain = function
        | Dia (RLet (L 0), _) | Cmp (Eq, (Tar | Num _), (Tar | Num _)) -> true
        | _ -> false
      in
      (* R_j over all frames below (any* ), or, for a procedure without a
         body (unknown code), over its calls of G_j by a path (as
         [1.$*.1], examples/qda/modularity/count_compositions/fold_range.qda.md) *)
      let unknown =
        match pre_proc a with
        | Some fid -> not (Program.declared prog fid)
        | None -> false
      in
      let rely = function
        | ExB (RLet (L 0), e, Box (r, Imp (ga, rpsi)))
          when r = RStar RAny || unknown -> (
            match pre_proc ga with
            | Some g when List.for_all plain (conjs ga) ->
                let cs =
                  List.filter_map
                    (function Dia (RLet (L 0), c) -> Some c | _ -> None)
                    (conjs ga)
                in
                Some { rg = g; re = e; rr = r; rga = ga; rc = conj cs; rpsi }
            | _ -> None)
        | Box (r, Imp (ga, rpsi)) when r <> RStar RAny && unknown -> (
            match pre_proc ga with
            | Some g when List.for_all plain (conjs ga) ->
                let cs =
                  List.filter_map
                    (function Dia (RLet (L 0), c) -> Some c | _ -> None)
                    (conjs ga)
                in
                Some
                  {
                    rg = g;
                    re = "_no_entry";
                    rr = r;
                    rga = ga;
                    rc = conj cs;
                    rpsi;
                  }
            | _ -> None)
        | _ -> None
      in
      let cs = conjs a in
      let relies = List.filter_map rely cs in
      let pres =
        List.filter_map
          (function Dia (RLet (L 0), b) -> Some b | _ -> None)
          cs
      in
      match pre_proc a with
      | Some fid
        when relies <> []
             && List.for_all (fun c -> plain c || rely c <> None) cs ->
          Some
            {
              bproc = fid;
              bform = f;
              bpre = conj pres;
              bpsi = psi;
              brelies = relies;
            }
      | _ -> None)
  | _ -> None

(** The edges of the call graph through unknown code: the procedures that the
    body specifications of the input let their procedure call. *)
let rely_edges (prog : program) (goals : Parse.goal list) : (int * int) list =
  List.concat_map
    (fun (g : Parse.goal) ->
      match body_spec_of prog g.gform with
      | Some b -> List.map (fun r -> (b.bproc, r.rg)) b.brelies
      | None -> [])
    goals

(** The procedures called by [p] (declared ones; a repeat is a call of p
    itself). *)
let callees (prog : program) (edges : (int * int) list) (p : Program.proc) =
  List.concat_map
    (fun i ->
      match Program.stmt_at p i with
      | Some (Program.Call (h, _))
        when Program.declared prog h || List.mem_assoc h edges ->
          [ h ]
      | Some Program.Repeat -> [ p.id ]
      | _ -> [])
    (List.init (Program.n_of p) Fun.id)
  @ List.filter_map (fun (f, g) -> if f = p.id then Some g else None) edges

(** The procedures reachable from [fid] by calls. *)
let reachable (prog : program) (edges : (int * int) list) fid =
  let rec go seen = function
    | [] -> seen
    | h :: rest ->
        if List.mem h seen then go seen rest
        else
          go (h :: seen) (callees prog edges (Program.find_proc prog h) @ rest)
  in
  go [] (callees prog edges (Program.find_proc prog fid))

(** Does [f] speak about all iterations or repeated calls (a box over a relation
    with a star, as in [$*.0] chi)? A diamond over such a relation (some
    iteration reaches a state) is a contract. *)
let rec about_iterations (f : form) =
  (* any* is about all frames below, a contract (doc/qda/strategy.md, "Frames
     below a frame"), not about the iterations *)
  let rec star = function
    | RStar RAny -> false
    | RStar _ -> true
    | RSeq (a, b) | RAlt (a, b) -> star a || star b
    | _ -> false
  in
  match f with
  | Box (r, g) | AllB (r, _, g) -> star r || about_iterations g
  | Dia (_, g) | ExB (_, _, g) -> about_iterations g
  | Not g | At (_, g) | ExI (_, g) | AllI (_, g) -> about_iterations g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) ->
      about_iterations a || about_iterations b
  | _ -> false

(** q reaches itself by calls (a loop or a recursion). *)
let recursive prog (q : proc) =
  let rec go seen = function
    | [] -> false
    | (h : proc) :: rest ->
        let cs =
          List.filter_map (fun (i, _) -> callee prog h i) (call_lines h)
        in
        if List.exists (fun (c : proc) -> c.id = q.id) cs then true
        else
          let cs =
            List.filter (fun (c : proc) -> not (List.mem c.id seen)) cs
          in
          go (List.map (fun (c : proc) -> c.id) cs @ seen) (cs @ rest)
  in
  loops q || go [ q.id ] [ q ]

(** The procedures called inside p, transitively (not into unknown code). *)
let called_inside prog (p : proc) =
  let callees (p : proc) = List.map snd (call_lines p) in
  let rec go seen = function
    | [] -> seen
    | h :: rest when List.mem h seen -> go seen rest
    | h :: rest ->
        go (h :: seen)
          ((if declared prog h then callees (find_proc prog h) else []) @ rest)
  in
  go [] (callees p)
