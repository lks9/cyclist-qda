(* The rules of the calculus: the primitive rules (Figs. 2-4 of [1], and
   the definitions of the abbreviations of Sect. 3 of [1]), two derived
   rules with a proof by hand (in-eps-L on every occurrence, and re*, fn,
   arith; doc/calculus.md), and the schemas of the other derived
   rules: their derivations are checked here, and their applications are
   instances ([make_schema], [apply]). The schemas themselves are made in
   [Derived], which is not trusted.

   Every rule is a function from its conclusion (and the choices the rule
   leaves open: a principal formula, a witness, a fresh name, ...) to its
   premises. A rule checks its side conditions and raises [Inapplicable]
   otherwise; it cannot be asked for premises that do not follow. A rule
   application ([app]) is a private type (kernel.mli), so proofs ([Deriv])
   consist only of applications made here; their soundness rests on this
   module, on [Deriv], on the normal form of formulas ([Ast.norm_sf]) and on
   the soundness checker of Cyclist (the global thread condition).

   Every application has a kind:
   - [Logical]: the structural, logical and arithmetic rules (Fig. 2 of
     [1]), the membership, label and binder rules (Fig. 3 of [1]), the
     definitions, and the rules derived from them;
   - [Program]: the program rules (Fig. 4 of [1]): symbolic execution
     rules (forward and backward, branching, among them in-any-L, and
     closing) and rewrite rules (re-r); and re*, fn, arith;
   - [Lemma n]: the proved sequent n under a substitution, with weakening.
   The cyclic prover (Logic) may only use [Logical] and [Lemma], the
   symbolic execution prover (Symex) only [Logical] and [Program].

   The label rules are built into the normal form of formulas; the rewrite
   rules and fn are only used inside re*, fn, arith ([keep_repl] and
   [fn_instances] give their instances).

   References [n] are those of src/qda/README.md. *)

open Generic
open Ast
open Program

exception Inapplicable of string

let fail fmt = Printf.ksprintf (fun s -> raise (Inapplicable s)) fmt

type kind = Logical | Program | Lemma of string

type prem = Seq.t * Tagpairs.t * Tagpairs.t

(** A rule application: the premises with their thread pairs (all pairs,
    and the progressing ones). *)
type app = {
  conc : Seq.t;  (** the conclusion *)
  name : string;
  kind : kind;
  prems : prem list;
  nest : bool;  (** may be used in the derivation of a schema *)
  eig : string list;  (** the eigenvariables of the rule (fresh variables of the premises) *)
}

module FS = Seq.FS

(* ------------------------------------------------------------------------- *)
(* Context                                                                   *)
(* ------------------------------------------------------------------------- *)

let prog : program ref = ref { procs = []; vars = []; consts = [] }

(** Proved sequents that may be used by [lemma]. A sequent is registered
    only after its proof has been checked. *)
type lemma = { lname : string; lseq : Seq.t }

let lemmas : (string, lemma) Hashtbl.t = Hashtbl.create 64
let register_lemma name seq = Hashtbl.replace lemmas name { lname = name; lseq = seq }
let find_lemma name = Hashtbl.find_opt lemmas name
let assumptions : string list ref = ref []

let assume_lemma name seq =
  assumptions := !assumptions @ [ name ];
  register_lemma name seq

(* ------------------------------------------------------------------------- *)
(* Thread pairs (Def. 6.8 of [1])                                           *)
(* ------------------------------------------------------------------------- *)

let tag = Seq.tag_of

(** Item 1 and 2 of Def. 6.8 of [1] for a rule edge: identical values, and pairs
    (v, v') of rigid terms with v' < v (progress) or v' <= v in the
    antecedent of the premise. *)
let tp_rule (conc : Seq.t) (prem : Seq.t) =
  let tvc = Seq.thread_values conc and tvp = Seq.thread_values prem in
  let all = ref [] and progr = ref [] in
  List.iter (fun v -> if List.mem v tvp then all := (tag v, tag v) :: !all) tvc;
  List.iter
    (function
      | Seq.TTerm t ->
          List.iter
            (function
              | Seq.TTerm t' when t' <> t ->
                  if FS.mem (Lab (eps, Cmp (Lt, t', t))) prem.ante then (
                    all := (tag (Seq.TTerm t), tag (Seq.TTerm t')) :: !all;
                    progr := (tag (Seq.TTerm t), tag (Seq.TTerm t')) :: !progr)
                  else if FS.mem (Lab (eps, Cmp (Le, t', t))) prem.ante then
                    all := (tag (Seq.TTerm t), tag (Seq.TTerm t')) :: !all
              | _ -> ())
            tvp
      | Seq.TMem _ -> ())
    tvc;
  (Tagpairs.of_list !all, Tagpairs.of_list !progr)

let mk_app ?(kind = Logical) conc name prems =
  { conc; name; kind; prems = List.map (fun p -> let a, pr = tp_rule conc p in (p, a, pr)) prems; nest = true; eig = [] }

(** Thread pairs for an edge whose premise is the conclusion with every
    thread value v renamed to [f v] (subst, in-eps-L). *)
let tp_map ~(f : Seq.tv -> Seq.tv option) conc prem =
  let tvp = Seq.thread_values prem in
  Seq.thread_values conc
  |> List.filter_map (fun v -> match f v with Some v' when List.mem v' tvp -> Some (tag v, tag v') | _ -> None)
  |> Tagpairs.of_list

(* ------------------------------------------------------------------------- *)
(* Helpers                                                                   *)
(* ------------------------------------------------------------------------- *)

let require_ante (s : Seq.t) f what = if not (FS.mem f s.ante) then fail "%s: %s not in the antecedent" what (string_of_sf f)
let require_succ (s : Seq.t) f what = if not (FS.mem f s.succ) then fail "%s: %s not in the succedent" what (string_of_sf f)
let nonrigid f = match f with Lab _ -> not (is_rigid_sf f) | Mem _ -> false
let fresh_in (s : Seq.t) v = not (List.mem v (Seq.state_vars s))
let fresh_lv_in (s : Seq.t) k = not (List.mem k (Seq.logic_vars s))

(* ------------------------------------------------------------------------- *)
(* Axioms (rules without premises)                                           *)
(* ------------------------------------------------------------------------- *)

let axiom ?(kind = Logical) conc name = { conc; name; kind; prems = []; nest = true; eig = [] }

(** id, and the trivial instances of arith (FALSE left, TRUE right). *)
let id (s : Seq.t) =
  if not (FS.is_empty (FS.inter s.ante s.succ)) then axiom s "id"
  else if FS.mem Seq.false_sf s.ante || FS.mem Seq.true_sf s.succ then axiom s "arith"
  else fail "id"

(** in-empty-L. *)
let mem_empty_l (s : Seq.t) =
  if FS.exists (function Mem (_, _, REmpty) -> true | _ -> false) s.ante then axiom s "in-empty-L" else fail "in-empty-L"

(** arith: the rigid formulas of the sequent are arithmetically valid. [hyps]
    and [goals] may restrict the formulas sent (weakening). *)
let arith ?hyps ?goals (s : Seq.t) =
  let hyps = match hyps with Some h -> h | None -> Seq.rigid s.ante in
  let goals = match goals with Some g -> g | None -> Seq.rigid s.succ in
  List.iter (fun h -> if not (FS.mem (Lab (eps, h)) s.ante) then fail "arith: hypothesis not in the sequent") hyps;
  List.iter (fun g -> if not (FS.mem (Lab (eps, g)) s.succ) then fail "arith: goal not in the sequent") goals;
  if goals = [] && hyps = [] then fail "arith: nothing to prove";
  if Smt.valid hyps goals then axiom s "arith" else fail "arith: not proved"

(* ------------------------------------------------------------------------- *)
(* Structural rules (Fig. 2 of [1])                                         *)
(* ------------------------------------------------------------------------- *)

let wk (s : Seq.t) (p : Seq.t) =
  if not (Seq.subset p s) then fail "wk: premise is not a subset";
  if Seq.equal p s then fail "wk: nothing weakened";
  mk_app s "wk" [ p ]

(** A rigid term (after distribution). *)
let rigid_witness t = rt (match norm_sf (Lab (eps, Cmp (Le, t, t))) with Lab (_, Cmp (_, a, _)) -> a | _ -> t) || rt t

(** subst: the conclusion is the premise [p] under the substitution. *)
let subst (s : Seq.t) (p : Seq.t) ~st ~lv =
  List.iter (fun (k, t) -> if not (rigid_witness t) then fail "subst: %s := %s not rigid" k (string_of_term t)) lv;
  let pe = Seq.subst ~st ~lv p in
  if not (Seq.equal pe s) then fail "subst: conclusion is not the instance of the premise";
  (* (v, v') with v = v' eta *)
  let tvp = Seq.thread_values p and tvc = Seq.thread_values s in
  let pairs =
    List.filter_map
      (fun v' ->
        match Seq.subst_tv ~st v' with
        | Some v when List.mem v tvc -> Some (tag v, tag v')
        | _ -> None)
      tvp
  in
  { name = "subst " ^ String.concat ", " (List.map (fun (x, t) -> string_of_st t ^ "/" ^ x) st @ List.map (fun (k, t) -> string_of_term t ^ "/" ^ k) lv);
    conc = s; kind = Logical; prems = [ (p, Tagpairs.of_list pairs, Tagpairs.empty) ]; nest = false; eig = [] }

let cut (s : Seq.t) f = mk_app s "cut" [ Seq.add_succ [ f ] s; Seq.add_ante [ f ] s ]

(* ------------------------------------------------------------------------- *)
(* Logical rules (Fig. 2 of [1])                                            *)
(* ------------------------------------------------------------------------- *)

let lab tau f = norm_sf (Lab (tau, f))

(** ->L: Gamma, A -> B => Delta from Gamma => A, Delta and Gamma, B => Delta.
    The implication stays in Gamma (sets: Gamma may contain it). *)
let imp_l (s : Seq.t) f =
  require_ante s f "->L";
  match f with
  | Lab (tau, Imp (a, b)) -> mk_app s "->L" [ Seq.add_succ [ lab tau a ] s; Seq.add_ante [ lab tau b ] s ]
  | _ -> fail "->L: not an implication"

let imp_r (s : Seq.t) f =
  require_succ s f "->R";
  match f with
  | Lab (tau, Imp (a, b)) -> mk_app s "->R" [ Seq.rem_succ f s |> Seq.add_ante [ lab tau a ] |> Seq.add_succ [ lab tau b ] ]
  | _ -> fail "->R: not an implication"

(** The abbreviations of Sect. 3 of [1], unfolded once at the top:
    !A := A -> FALSE, A /\ B := !(A -> !B), A \/ B := !A -> B,
    A <-> B := (A -> B) /\ (B -> A), <alpha>A := exists<alpha> s. @s A,
    [alpha]A := !<alpha>!A, forall[alpha] s. A := !exists<alpha> s. !A,
    forall k. A := !exists k. !A. *)
let definition f =
  let fresh_bound g =
    let used = fst (fv_form g) in
    let rec go i = let n = "_d" ^ string_of_int i in if List.mem n used then go (i + 1) else n in
    go 0
  in
  match f with
  | Not a -> Some (Imp (a, Fls))
  | And (a, b) -> Some (Not (Imp (a, Not b)))
  | Or (a, b) -> Some (Imp (Not a, b))
  | Iff (a, b) -> Some (And (Imp (a, b), Imp (b, a)))
  | Dia (r, g) ->
      let x = fresh_bound g in
      Some (ExB (r, x, At (sv x, g)))
  | Box (r, g) -> Some (Not (Dia (r, Not g)))
  | AllB (r, x, g) -> Some (Not (ExB (r, x, Not g)))
  | AllI (k, g) -> Some (Not (ExI (k, Not g)))
  | _ -> None

(** def: a formula @tau A of the antecedent or succedent is joined by its
    definition on the same side (A and its definition are equivalent). *)
let unfold (s : Seq.t) f =
  match f with
  | Lab (tau, g) -> (
      match definition g with
      | None -> fail "def: not an abbreviation"
      | Some d ->
          let d = lab tau d in
          if FS.mem f s.ante then mk_app s "def" [ Seq.add_ante [ d ] s ]
          else if FS.mem f s.succ then mk_app s "def" [ Seq.add_succ [ d ] s ]
          else fail "def: formula not in the sequent")
  | Mem _ -> fail "def: membership atom"

(* ------------------------------------------------------------------------- *)
(* Binder rules (Fig. 3 of [1])                                             *)
(* ------------------------------------------------------------------------- *)

(** exists-alpha-L and exists-k-L. [fresh] names the new state or logic
    variable. *)
let binder_l ?fresh (s : Seq.t) f =
  require_ante s f "binder L";
  let s' = Seq.rem_ante f s in
  match f with
  | Lab (_, ExB (REps, _, Tru)) -> fail "binder L: Q(tau) is not decomposed"
  | Lab (tau, ExB (r, sg, phi)) ->
      let rho = match fresh with Some v when fresh_in s v && v <> "" -> sv v | _ -> fail "binder L: a fresh state variable is needed" in
      { (mk_app s "exists-alpha-L" [ Seq.add_ante [ mkQ rho; Mem (rho, tau, r); lab tau (subst_form ~st:[ (sg, rho) ] phi) ] s' ]) with
        eig = [ (match rho.base with SV v -> v | Eps -> "") ] }
  | Lab (tau, ExI (k, phi)) when nonrigid f ->
      let k' = match fresh with Some k' when fresh_lv_in s k' -> k' | _ -> fail "exists-k-L: fresh variable" in
      { (mk_app s "exists-k-L" [ Seq.add_ante [ lab tau (subst_form ~lv:[ (k, LV k') ] phi) ] s' ]) with eig = [ k' ] }
  | _ -> fail "binder L"

(** exists-alpha-R: Q(tau') and tau' in tau.alpha are in the antecedent. *)
let witness_r (s : Seq.t) f t' =
  require_succ s f "exists-alpha-R";
  match f with
  | Lab (tau, ExB (r, sg, phi)) when not (isQ f) ->
      if not (Seq.hasQ s t') then fail "exists-alpha-R: Q(%s) not in the antecedent" (string_of_st t');
      if not (FS.mem (Mem (t', tau, r)) s.ante) then fail "exists-alpha-R: membership not in the antecedent";
      mk_app s "exists-alpha-R" [ Seq.add_succ [ lab tau (subst_form ~st:[ (sg, t') ] phi) ] (Seq.rem_succ f s) ]
  | _ -> fail "exists-alpha-R"

(** exists-k-R with a rigid witness term. *)
let term_witness (s : Seq.t) f t =
  if not (rigid_witness t) then fail "k-witness: term not rigid";
  match f with
  | Lab (tau, ExI (k, phi)) when FS.mem f s.succ ->
      mk_app s "exists-k-R" [ Seq.add_succ [ lab tau (subst_form ~lv:[ (k, t) ] phi) ] s ]
  | _ -> fail "exists-k-R"

(* ------------------------------------------------------------------------- *)
(* Membership rules (Fig. 3 of [1])                                         *)
(* ------------------------------------------------------------------------- *)

(** in-.-L, in-a-L, in-u-L on an atom of the antecedent; [fresh] names the
    state of in-.-L. *)
let mem_l ?fresh (s : Seq.t) f =
  require_ante s f "membership L";
  let s' = Seq.rem_ante f s in
  match f with
  | Mem (t', t, RSeq (a, b)) ->
      let mu = match fresh with Some v when fresh_in s v -> sv v | _ -> fail "in-.-L: fresh variable" in
      { (mk_app s "in-.-L" [ Seq.add_ante [ Mem (mu, t, a); Mem (t', mu, b) ] s' ]) with eig = [ (match mu.base with SV v -> v | Eps -> "") ] }
  | Mem (t', t, RLet a) -> mk_app s "in-a-L" [ Seq.add_ante [ Mem (t', t +/ a, REps) ] s' ]
  | Mem (t', t, RAlt (a, b)) -> mk_app s "in-u-L" [ Seq.add_ante [ Mem (t', t, a) ] s'; Seq.add_ante [ Mem (t', t, b) ] s' ]
  | _ -> fail "membership L"

(** The procedure of the frame tau, if it is declared (tar(tau) = F in the
    antecedent); defined with the program rules below. *)
let cur_proc_ref : (Seq.t -> st -> proc option) ref = ref (fun _ _ -> None)

(** The branching rule in-any-L (Fig. 4 of [1]): with Q(t') and
    tar(t) = F in the antecedent, t' in t.any splits into t' in t.a for
    the letters a in Sigma_F = {0, ..., n_F, $, #} of a frame of F. *)
let mem_any_l (s : Seq.t) f =
  require_ante s f "in-any-L";
  match f with
  | Mem (t', t, RAny) -> (
      if not (Seq.hasQ s t') then fail "in-any-L: Q(%s) missing" (string_of_st t');
      match !cur_proc_ref s t with
      | Some p ->
          let s' = Seq.rem_ante f s in
          let letters = List.init (n_of p + 1) (fun i -> L i) @ [ Dollar; Hash ] in
          mk_app ~kind:Program s "in-any-L" (List.map (fun a -> Seq.add_ante [ Mem (t', t, RLet a) ] s') letters)
      | None -> fail "in-any-L: procedure of %s unknown" (string_of_st t))
  | _ -> fail "in-any-L"

(** in-*-L: the source of descent. The thread value t' in t.a* progresses
    to t' in mu.a* in the second premise (item 3 of Def. 6.8 of [1]). *)
let star_l ?fresh (s : Seq.t) f =
  require_ante s f "in-*-L";
  match f with
  | Mem (t', t, (RStar a as r)) ->
      let mu = match fresh with Some v when fresh_in s v -> sv v | _ -> fail "in-*-L: fresh variable" in
      let s' = Seq.rem_ante f s in
      let p1 = Seq.add_ante [ Mem (t', t, REps) ] s' in
      let p2 = Seq.add_ante [ Mem (mu, t, a); Mem (t', mu, r) ] s' |> Seq.add_succ [ Mem (mu, t, REps) ] in
      let a1, pr1 = tp_rule s p1 and a2, _ = tp_rule s p2 in
      let pp = (tag (Seq.TMem (t', t, r)), tag (Seq.TMem (t', mu, r))) in
      { conc = s; name = "in-*-L"; kind = Logical; prems = [ (p1, a1, pr1); (p2, Tagpairs.add pp a2, Tagpairs.singleton pp) ]; nest = true; eig = [ (match mu.base with SV v -> v | Eps -> "") ] }
  | _ -> fail "in-*-L"

(** prefix: Q(tau'), tau' in tau.alpha give Q(tau). *)
let prefix (s : Seq.t) t' t =
  if not (Seq.hasQ s t') then fail "prefix: Q(%s) missing" (string_of_st t');
  if not (FS.exists (function Mem (a, b, _) -> a = t' && b = t | _ -> false) s.ante) then fail "prefix: no membership";
  if Seq.hasQ s t then fail "prefix: Q(%s) present" (string_of_st t);
  mk_app s "prefix" [ Seq.add_ante [ mkQ t ] s ]

(** The right membership rules (Fig. 3 of [1]) for tau' in tau.alpha in the
    succedent: in-eps (axiom), in-a-R, in-.-R (with the
    intermediate state [mu]), in-u-R, in-*-R and in-any-R (with the letter
    [letter]). *)
let mem_r ?mu ?letter (s : Seq.t) f =
  require_succ s f "membership R";
  let s' = Seq.rem_succ f s in
  match f with
  | Mem (t', t, REps) when t' = t -> axiom s "in-eps"
  | Mem (t', t, RLet a) -> mk_app s "in-a-R" [ Seq.add_succ [ Mem (t', t +/ a, REps) ] s' ]
  | Mem (t', t, RSeq (a, b)) -> (
      match mu with
      | Some m -> mk_app s "in-.-R" [ Seq.add_succ [ Mem (m, t, a) ] s'; Seq.add_succ [ Mem (t', m, b) ] s' ]
      | None -> fail "in-.-R: no intermediate state")
  | Mem (t', t, RAlt (a, b)) -> mk_app s "in-u-R" [ Seq.add_succ [ Mem (t', t, a); Mem (t', t, b) ] s' ]
  | Mem (t', t, RStar a) -> mk_app s "in-*-R" [ Seq.add_succ [ Mem (t', t, REps); Mem (t', t, RSeq (a, RStar a)) ] s' ]
  | Mem (t', t, RAny) -> (
      match letter with
      | Some a -> mk_app s "in-any-R" [ Seq.add_succ [ Mem (t', t, RLet a) ] s' ]
      | None -> fail "in-any-R: no letter")
  | _ -> fail "membership R"

(* ------------------------------------------------------------------------- *)
(* Lemmas                                                                    *)
(* ------------------------------------------------------------------------- *)

(** A proved sequent G => D under a substitution (subst and wk): closes
    Gamma => Delta if G eta is contained in Gamma and D eta in Delta. The
    substitution replaces state variables by state terms and logic
    variables by rigid terms. *)
let lemma_ax (s : Seq.t) name ~st ~lv =
  match find_lemma name with
  | None -> fail "lemma %s is not proved" name
  | Some l ->
      List.iter (fun (_, t) -> if not (rigid_witness t) then fail "lemma %s: substituted term not rigid" name) lv;
      let inst = Seq.subst ~st ~lv l.lseq in
      if not (Seq.subset inst s) then fail "lemma %s: not an instance" name;
      axiom ~kind:(Lemma name) s ("lemma " ^ name)

(* ------------------------------------------------------------------------- *)
(* Program rules (Fig. 4 of [1])                                            *)
(* ------------------------------------------------------------------------- *)

let papp conc name prems = mk_app ~kind:Program conc name prems

(** tar(tau) = F in the antecedent. *)
let tar_of (s : Seq.t) tau =
  let target = tar tau in
  FS.fold
    (fun f acc ->
      match (acc, f) with
      | Some _, _ -> acc
      | None, Lab ({ base = Eps; path = [] }, Cmp (Eq, Num n, t)) | None, Lab ({ base = Eps; path = [] }, Cmp (Eq, t, Num n)) ->
          if t = target then Some n else None
      | _ -> None)
    s.ante None

(** The procedure of the frame tau, if it is declared: only then do the
    program rules apply in tau. *)
let cur_proc (s : Seq.t) tau =
  match tar_of s tau with Some id when declared !prog id -> Some (find_proc !prog id) | _ -> None

let () = cur_proc_ref := cur_proc

let tar_eq tau n = rigid (eq (tar tau) (Num n))
let cond_at tau i c = norm_sf (Lab (tau +/ L i, c))
let ncond_at tau i c = norm_sf (Lab (tau +/ L i, Not c))
let present (s : Seq.t) f = f = Seq.true_sf || FS.mem f s.ante

(** Q(tau) in the succedent: in a countermodel, tau does not exist. *)
let succQ (s : Seq.t) tau = FS.mem (mkQ tau) s.succ

let expand (s : Seq.t) name adds =
  let p = Seq.add_ante adds s in
  if Seq.equal p s then fail "%s: nothing new" name;
  papp s name [ p ]

let split_last (tau : st) = match List.rev tau.path with a :: r -> Some ({ tau with path = List.rev r }, a) | [] -> None

(** After the return of the call at ti with the arguments [args]: z is &n of
    the callee if it is passed by reference at position n, else unchanged. *)
let positional_return ti z args =
  let rec go n = function
    | ByRef y :: _ when y = z -> Some (DAt (ti +/ Hash, "&" ^ string_of_int n))
    | _ :: rest -> go (n + 1) rest
    | [] -> Some (DAt (ti, z))
  in
  go 1 args

(** The forward symbolic execution rules iter, exit, call, return, assign, repeat (Fig. 4
    of [1]) for the state [x]: the rule whose requirements
    mention x as the executed state. *)
let step_forward (s : Seq.t) (x : st) =
  if not (Seq.hasQ s x) then fail "step: Q(%s) missing" (string_of_st x);
  match split_last x with
  | None -> fail "step: root"
  | Some (tau, a) -> (
      match a with
      | Dollar -> expand s "iter" [ mkQ (x +/ L 0) ]
      | Hash -> (
          (* tau.# : either exit (tau = sigma.$) or return of a call tau = sigma.i *)
          match split_last tau with
          | Some (sigma, Dollar) -> expand s "exit" [ mkQ (sigma +/ Hash) ]
          | Some (sigma, L i) -> (
              match cur_proc s sigma with
              | Some p -> (
                  match stmt_at p i with
                  | Some (Call _) -> expand s "return" [ mkQ (sigma +/ L (i + 1)) ]
                  | _ -> fail "return")
              | None -> fail "return: procedure unknown")
          | _ -> fail "step at #")
      | L i -> (
          match cur_proc s tau with
          | None -> fail "step: procedure of %s unknown" (string_of_st tau)
          | Some p -> (
              match stmt_at p i with
              | Some (Assign _) -> expand s "assign" [ mkQ (tau +/ L (i + 1)) ]
              | Some (Call (e, _)) -> expand s "call" [ mkQ (x +/ L 0); rigid (eq (tar x) (AtT (x, e))) ]
              | Some Repeat -> expand s "repeat" [ mkQ (tau +/ Dollar); rigid (eq (tar (tau +/ Dollar)) (tar tau)) ]
              | Some (IfRet _) -> fail "step: if is a branching rule"
              | None -> fail "step: no line %d" i)))

let start (s : Seq.t) = if Seq.hasQ s eps then expand s "start" [ mkQ (eps +/ L 0) ] else fail "start"
let root (s : Seq.t) = expand s "root" [ mkQ eps ]

(** The branching rule if (Fig. 4 of [1]). The return premise has
    Q(tau.(i+1)) in the succedent: the next line is not reached (re-ifret
    requires it). *)
let if_ (s : Seq.t) (x : st) =
  match split_last x with
  | Some (tau, L i) -> (
      match cur_proc s tau with
      | Some p when Seq.hasQ s x -> (
          match stmt_at p i with
          | Some (IfRet c) ->
              papp s "if"
                [ Seq.add_succ [ mkQ (tau +/ L (i + 1)) ] (Seq.add_ante [ cond_at tau i c; mkQ (tau +/ Hash) ] s);
                  Seq.add_ante [ ncond_at tau i c; mkQ (tau +/ L (i + 1)) ] s ]
          | _ -> fail "if: not an if")
      | _ -> fail "if: requirements")
  | _ -> fail "if"

(** Predecessor rules pred-line, pred-call, pred-iter (Fig. 4 of [1]) for
    [x]. *)
let pred (s : Seq.t) (x : st) =
  if not (Seq.hasQ s x) then fail "pred: Q missing";
  match split_last x with
  | Some (tau, L i1) when i1 >= 1 -> (
      let i = i1 - 1 in
      match cur_proc s tau with
      | Some p when i < n_of p -> (
          let ti = tau +/ L i in
          match p.body.(i) with
          | Assign _ | IfRet _ -> expand s "pred-line" [ mkQ ti ]
          | Call _ -> expand s "pred-call" [ mkQ (ti +/ Hash) ]
          | Repeat -> fail "pred-line")
      | _ -> fail "pred-line: requirements")
  | Some (tau, Dollar) -> (
      match cur_proc s tau with
      | Some p -> expand s "pred-iter" [ mkQ (tau +/ L (n_of p)) ]
      | None -> fail "pred-iter: requirements")
  | _ -> fail "pred"

(** pred-return (Fig. 4 of [1]): tau.# comes from tau.$.# or from the if of
    some line i returning: Q(tau.i), and the next line is not reached,
    Q(tau.(i+1)) in the succedent. *)
let pred_return (s : Seq.t) (tau : st) =
  match cur_proc s tau with
  | Some p when Seq.hasQ s (tau +/ Hash) ->
      let ifs = List.filter_map (fun i -> match p.body.(i) with IfRet c -> Some (i, c) | _ -> None) (List.init (n_of p) Fun.id) in
      papp s "pred-return"
        (Seq.add_ante [ mkQ (tau +/ Dollar +/ Hash) ] s
        :: List.map
             (fun (i, c) -> Seq.add_succ [ mkQ (tau +/ L (i + 1)) ] (Seq.add_ante [ mkQ (tau +/ L i); cond_at tau i c ] s))
             ifs)
  | _ -> fail "pred-return"

(** Closing rules no-child, no-call, no-line (Fig. 4 of [1]). *)
let closing (s : Seq.t) =
  let r =
    FS.exists
      (fun f ->
        match destQ f with
        | Some w -> (
            match split_last w with
            | Some (t, _) when (match split_last t with Some (_, Hash) -> true | _ -> false) -> true (* no-child *)
            | Some (ti, L 0) -> (
                (* no-call *)
                match split_last ti with
                | Some (tau, L i) -> (
                    match cur_proc s tau with
                    | Some p -> ( match stmt_at p i with Some (Call _) -> false | _ -> true)
                    | None -> false)
                | _ -> false)
            | Some (tau, L i1) when i1 >= 1 -> (
                (* no-line *)
                match cur_proc s tau with Some p -> i1 - 1 >= n_of p | None -> false)
            | _ -> false)
        | None -> false)
      s.ante
  in
  if r then axiom ~kind:Program s "no-child/no-call/no-line" else fail "closing"

(* ------------------------------------------------------------------------- *)
(* Instances of the rewrite rules and of fn (Fig. 4 of [1])                 *)
(* ------------------------------------------------------------------------- *)

(** The replacement of the rewrite rule re-r of some row r for the basic
    term @t' z, if the requirements of the row are in the sequent. The rows
    of "if c return" at line i do not refer to c: re-ifret (tau.# from
    tau.i) needs Q(tau.i) in the antecedent and Q(tau.(i+1)) in the
    succedent; re-ifnext (tau.(i+1) from tau.i) needs Q(tau.i) and
    Q(tau.(i+1)) in the antecedent. *)
let keep_repl (s : Seq.t) (t' : st) (z : string) : des option =
  let hasQ = Seq.hasQ s in
  let mk p = { t' with path = List.rev p } in
  (* the argument &n is parameter n in a frame of a known procedure with at
     least n parameters (Program.positional) *)
  let z =
    match (Program.positional z, split_last t') with
    | Some n, Some (frame, _) -> (
        match cur_proc s frame with Some p when n <= List.length p.params -> List.nth p.params (n - 1) | _ -> z)
    | _ -> z
  in
  match List.rev t'.path with
  | L 0 :: Dollar :: rest ->
      let d = mk (Dollar :: rest) in
      if hasQ d then Some (DAt (d, z)) else None
  | L 0 :: L i :: rest -> (
      (* param *)
      let tau = mk rest in
      let ti = tau +/ L i in
      match cur_proc s tau with
      | Some p when hasQ ti -> (
          match (stmt_at p i, tar_of s ti) with
          | Some (Call (_, args)), _ when Program.positional z <> None ->
              (* &n is the n-th argument, whatever the target *)
              let n = Option.get (Program.positional z) in
              if n <= List.length args then Some (DAt (ti, arg_var (List.nth args (n - 1)))) else None
          | Some (Call (_, args)), Some hid when declared !prog hid ->
              let h = find_proc !prog hid in
              let rec find ps as_ =
                match (ps, as_) with
                | pj :: ps, a :: as_ -> if pj = z then Some (DAt (ti, arg_var a)) else find ps as_
                | _ -> None
              in
              find h.params args
          | _ -> None)
      | _ -> None)
  | Hash :: rest -> (
      let tau = mk rest in
      let ex = tau +/ Dollar +/ Hash in
      if hasQ ex then Some (DAt (ex, z))
      else
        match cur_proc s tau with
        | Some p ->
            List.find_map
              (fun i ->
                match p.body.(i) with
                (* the if of line i returned: Q(tau.i) in Gamma and
                   Q(tau.(i+1)) in Delta *)
                | IfRet _ when hasQ (tau +/ L i) && succQ s (tau +/ L (i + 1)) -> Some (DAt (tau +/ L i, z))
                | _ -> None)
              (List.init (n_of p) Fun.id)
        | None -> None)
  | Dollar :: rest -> (
      let tau = mk rest in
      match cur_proc s tau with Some p when hasQ (tau +/ L (n_of p)) -> Some (DAt (tau +/ L (n_of p), z)) | _ -> None)
  | L i1 :: rest when i1 >= 1 -> (
      let tau = mk rest and i = i1 - 1 in
      let ti = tau +/ L i in
      match cur_proc s tau with
      | Some p -> (
          match stmt_at p i with
          | Some (Assign (x, e1, e2)) when hasQ ti ->
              if z = x then Some (DUpd (DAt (ti, x), dist_t ti e1, dist_t ti e2)) else Some (DAt (ti, z))
          (* the if of line i continued: Q(tau.i), Q(tau.(i+1)) in Gamma *)
          | Some (IfRet _) when hasQ ti && hasQ (tau +/ L i1) -> Some (DAt (ti, z))
          | Some (Call (_, args)) when hasQ (ti +/ Hash) -> (
              match tar_of s ti with
              | Some hid when not (declared !prog hid) ->
                  (* unknown code: the n-th argument by reference gets &n of
                     the callee at its return, which nothing but an
                     assumption or a contract restricts *)
                  positional_return ti z args
              | Some hid ->
                  let h = find_proc !prog hid in
                  let rec go ps as_ =
                    match (ps, as_) with
                    | pj :: ps, ByRef y :: as_ -> if y = z then Some pj else go ps as_
                    | _ :: ps, _ :: as_ -> go ps as_
                    | _ -> None
                  in
                  Some (match go h.params args with Some pj -> DAt (ti +/ Hash, pj) | None -> DAt (ti, z))
              | None ->
                  (* a target that is not known: the n-th argument by
                     reference gets &n of the callee at its return *)
                  positional_return ti z args)
          | _ -> None)
      | None -> None)
  | _ -> None

(** Instances of the rule fn (Fig. 4 of [1]) for the terms fn(tau.a) of the
    formulas: fn(tau.a) = tar(tau) = fn(tau.0). *)
let fn_instances (fs : form list) =
  let acc = ref [] in
  let rec t = function
    | LocFn tau -> (
        match split_last tau with
        | Some (sigma, a) when a <> L 0 -> acc := eq (LocFn tau) (LocFn (sigma +/ L 0)) :: !acc
        | _ -> ())
    | Loc (_, _, i) | Neg i -> t i
    | Add (a, b) | Sub (a, b) | Mul (a, b) -> t a; t b
    | Cond g -> f g
    | Sel (d, i) -> dd d; t i
    | _ -> ()
  and dd = function DUpd (d, i, v) -> dd d; t i; t v | _ -> ()
  and f = function
    | Cmp (_, a, b) -> t a; t b
    | Not g | ExI (_, g) | AllI (_, g) -> f g
    | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> f a; f b
    | Perm (a, b, l, h) -> dd a; dd b; t l; t h
    | Pred (_, ts) -> List.iter t ts
    | _ -> ()
  in
  List.iter f fs;
  List.sort_uniq compare (List.map (fun g -> match norm_sf (Lab (eps, g)) with Lab (_, g) -> g | _ -> g) !acc)

(* ------------------------------------------------------------------------- *)
(* Derived rules with a proof by hand (doc/calculus.md)                      *)
(* ------------------------------------------------------------------------- *)

(* in-eps-L on every occurrence, and re*, fn, arith: each application is a
   sequence of applications of the primitive rules in-eps-L, of the
   rewrite rules and fn, and arith, whose length depends on the sequent; their
   proofs are in doc/calculus.md. *)

(** in-eps-L (Fig. 3 of [1]) applied to every occurrence: with x in t.eps
    (or t in x.eps) in the antecedent, where x is a state variable not
    occurring in t, replace x by t everywhere else. *)
let rep (s : Seq.t) f =
  require_ante s f "rep";
  let x, t =
    match f with
    | Mem ({ base = SV x; path = [] }, t, REps) when not (List.mem x (fst (fv_sf (Mem (t, t, REps))))) -> (x, t)
    | Mem (t, { base = SV x; path = [] }, REps) when not (List.mem x (fst (fv_sf (Mem (t, t, REps))))) -> (x, t)
    | _ -> fail "rep: not an equation of a state variable"
  in
  let sub g = if g = f then g else subst_sf ~st:[ (x, t) ] g in
  let p = Seq.mk (List.map sub (Seq.ante s)) (List.map sub (Seq.succ s)) in
  if Seq.equal p s then fail "rep: nothing replaced";
  let tps = tp_map ~f:(Seq.subst_tv ~st:[ (x, t) ]) s p in
  { conc = s; name = "in-eps-L*"; kind = Logical; prems = [ (p, tps, Tagpairs.empty) ]; nest = true; eig = [] }

(** re*: the normal form of a rigid formula under the rewrite rules whose
    requirements are present. Every replacement goes to an earlier state
    (Def. 6.1 of [1]), so this terminates; a budget guards against size. *)
let keep_normaliser (s : Seq.t) : form -> form =
  let budget = ref 20000 in
  (* memo tables for s (the normal form depends only on the antecedent and
     the Q(tau) of the succedent): the normal forms of terms and designators, and the replacements
     (each keep_repl looks up the procedures of frames in the whole
     antecedent) *)
  let repl_memo = Hashtbl.create 64 and t_memo = Hashtbl.create 64 and d_memo = Hashtbl.create 64 in
  let repl t' z =
    if !budget <= 0 then None
    else
      match Hashtbl.find_opt repl_memo (t', z) with
      | Some r -> r
      | None ->
          let r = keep_repl s t' z in
          Hashtbl.replace repl_memo (t', z) r;
          r
  in
  let rec kt t =
    match t with
    | Num _ | LV _ | LocFn _ | Var _ | Fn -> t
    | _ -> (
        match Hashtbl.find_opt t_memo t with
        | Some r -> r
        | None ->
            let r = kt' t in
            Hashtbl.replace t_memo t r;
            r)
  and kt' t =
    match t with
    | Loc (t', z, i) -> (
        let i = kt i in
        match repl t' z with
        | Some d -> decr budget; kt (mk_sel (kd d) i)
        | None -> Loc (t', z, i))
    | Sel (d, i) -> mk_sel (kd d) (kt i)
    | Num _ | LV _ | LocFn _ | Var _ | Fn -> t
    | AtT (s', u) -> AtT (s', kt u)
    | Add (a, b) -> Add (kt a, kt b)
    | Sub (a, b) -> Sub (kt a, kt b)
    | Mul (a, b) -> Mul (kt a, kt b)
    | Neg a -> Neg (kt a)
    | Cond f -> Cond (kf f)
  and kd d =
    match d with
    | DCur _ -> d
    | _ -> (
        match Hashtbl.find_opt d_memo d with
        | Some r -> r
        | None ->
            let r = kd' d in
            Hashtbl.replace d_memo d r;
            r)
  and kd' d =
    match d with
    | DAt (t', z) -> ( match repl t' z with Some d' -> decr budget; kd d' | None -> d)
    | DUpd (a, i, v) -> DUpd (kd a, kt i, kt v)
    | DCur _ -> d
  and kf f =
    match f with
    | Cmp (op, a, b) -> Cmp (op, kt a, kt b)
    | Tru | Fls -> f
    | Not g -> Not (kf g)
    | And (a, b) -> And (kf a, kf b)
    | Or (a, b) -> Or (kf a, kf b)
    | Imp (a, b) -> Imp (kf a, kf b)
    | Iff (a, b) -> Iff (kf a, kf b)
    | ExI (k, g) -> ExI (k, kf g)
    | AllI (k, g) -> AllI (k, kf g)
    | Perm (a, b, l, h) -> Perm (kd a, kd b, kt l, kt h)
    | Pred (r, ts) -> Pred (r, List.map kt ts)
    | At _ | ExB _ | AllB _ | Dia _ | Box _ | Meta _ -> f
  in
  fun g ->
    budget := 20000;
    let g' = kf g in
    if g' = g then g else match norm_sf (Lab (eps, g')) with Lab (_, g'') -> g'' | Mem _ -> g'

(* the normaliser of the most recent antecedent: re*, fn, arith is tried
   many times on the same antecedent (hypotheses, goals, branches) *)
let last_normaliser : (FS.t * FS.t * (form -> form)) option ref = ref None

let keep_norm (s : Seq.t) (g : form) : form =
  (* the rewrite rules depend on the antecedent and on the Q(tau) of the
     succedent *)
  let qs = FS.filter isQ s.succ in
  let k =
    match !last_normaliser with
    | Some (a, q, k) when (a == s.ante || FS.equal a s.ante) && FS.equal q qs -> k
    | _ ->
        let k = keep_normaliser s in
        last_normaliser := Some (s.ante, qs, k);
        k
  in
  k g

(** re*, fn, arith: the rigid formulas in normal form under the rewrite rules, with
    instances of fn, are arithmetically valid (derived: cuts with the
    normal forms and the fn instances, whose other premises close by re
    rules, fn and id). [hyps] and [goals] restrict the formulas (wk). *)
let keep_arith ?hyps ?goals ?(quick = false) (s : Seq.t) =
  let hyps = match hyps with Some h -> h | None -> Seq.rigid s.ante in
  let goals = match goals with Some g -> g | None -> Seq.rigid s.succ in
  List.iter (fun h -> if not (FS.mem (Lab (eps, h)) s.ante) then fail "re*: hypothesis not in the sequent") hyps;
  List.iter (fun g -> if not (FS.mem (Lab (eps, g)) s.succ) then fail "re*: goal not in the sequent") goals;
  let hk = List.sort_uniq compare (List.map (keep_norm s) hyps) in
  let gk = List.map (keep_norm s) goals in
  let hk = hk @ fn_instances (hk @ gk) in
  let ok = if quick then Smt.valid_quick hk gk else Smt.valid hk gk in
  if ok then axiom ~kind:Program s "re*, fn, arith" else fail "re*, arith: not proved"

(* ------------------------------------------------------------------------- *)
(* Schemas of derived rules                                                  *)
(* ------------------------------------------------------------------------- *)

(* A schema is a rule C / P1 ... Pn whose formulas contain metavariables:
   state and logic variables whose names begin with ?, formula
   metavariables (Meta, applied to state terms and terms), relation
   metavariables (RMeta) and sequent-formula metavariables ([meta_sf]). It
   is checked once by a derivation of C from P1, ..., Pn and some leaves,
   built from applications of the rules of this module to the schematic
   sequents ([make_schema]). The leaves are closed on each instance
   ([apply]), by an axiom (arith, a lemma, a membership axiom).

   An instance of the schema in a sequent S: an instantiation eta of the
   metavariables with eta(C) contained in S; with the context K := S
   minus eta(C), the premises are K, eta(Pi) and the leaves K, eta(Lj).
   This is sound because the derivation of C stays a derivation when the
   metavariables are instantiated and every sequent is extended by K
   (doc/calculus.md, "Derived rules"): the rules used are sound for every
   value of a metavariable, and their side conditions hold in the instance
   (eigenvariables are fresh: they are ?-names, which no sequent of a
   proof contains, or instantiated by fresh variables; logic variables are
   instantiated by rigid terms). Substitution (subst) is not used, so the
   values of the variables of S are kept along the derivation and the
   thread pairs of the instance are computed as for any rule. *)

type pf = PRule of app * pf list | POpen of int | PLeaf

type schema = {
  sname : string;
  sconc : Seq.t;
  sprems : Seq.t list;
  sleaves : Seq.t list;
  seigen_st : string list;  (** variables of premises and leaves not in the conclusion *)
  seigen_lv : string list;
  spf : pf;  (** the derivation *)
}

type inst = {
  i_st : (string * st) list;
  i_lv : (string * term) list;
  i_fm : (string * (string list * string list * form)) list;
      (** ?P := fun (sigma1..., k1...) -> body *)
  i_rl : (string * rel) list;
  i_sf : (string * sf) list;
}

let no_inst = { i_st = []; i_lv = []; i_fm = []; i_rl = []; i_sf = [] }
let is_meta_name v = String.length v > 0 && v.[0] = '?'

(** A sequent-formula metavariable (a formula or a membership atom). *)
let meta_sf n = Lab (sv n, Meta (n, [], []))

let rec rel_metas acc = function
  | RMeta n -> n :: acc
  | RSeq (a, b) | RAlt (a, b) -> rel_metas (rel_metas acc a) b
  | RStar a -> rel_metas acc a
  | RLet _ | RAny | REmpty | REps -> acc

let rec form_metas acc = function
  | Meta (n, _, ts) -> List.fold_left term_metas (n :: acc) ts
  | Cmp (_, a, b) -> term_metas (term_metas acc a) b
  | Tru | Fls -> acc
  | Not g | At (_, g) | ExI (_, g) | AllI (_, g) -> form_metas acc g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> form_metas (form_metas acc a) b
  | ExB (r, _, g) | AllB (r, _, g) | Dia (r, g) | Box (r, g) -> form_metas (rel_metas acc r) g
  | Perm (a, b, l, h) -> term_metas (term_metas (des_metas (des_metas acc a) b) l) h
  | Pred (_, ts) -> List.fold_left term_metas acc ts

and term_metas acc = function
  | Num _ | LV _ | Fn | LocFn _ -> acc
  | Var (_, i) | AtT (_, i) | Loc (_, _, i) | Neg i -> term_metas acc i
  | Add (a, b) | Sub (a, b) | Mul (a, b) -> term_metas (term_metas acc a) b
  | Cond f -> form_metas acc f
  | Sel (d, i) -> term_metas (des_metas acc d) i

and des_metas acc = function DCur _ | DAt _ -> acc | DUpd (d, i, v) -> term_metas (term_metas (des_metas acc d) i) v

let seq_metas (s : Seq.t) =
  FS.fold (fun f acc -> match f with Lab (_, g) -> form_metas acc g | Mem (_, _, r) -> rel_metas acc r) (FS.union s.ante s.succ) []

let is_meta_sf = function Lab ({ base = SV n; path = [] }, Meta (n', [], [])) -> n = n' | _ -> false

(** The free state and logic variables, without the labels of
    sequent-formula metavariables. *)
let seq_names (s : Seq.t) =
  let s = { Seq.ante = FS.filter (fun f -> not (is_meta_sf f)) s.ante; succ = FS.filter (fun f -> not (is_meta_sf f)) s.succ } in
  Seq.state_vars s @ Seq.logic_vars s

(** Check the derivation [d] of [conc] from [prems] and make the schema. *)
let make_schema name ~conc ~prems (d : pf) =
  let prems_a = Array.of_list prems in
  let leaves = ref [] and nodes = ref [] and eigs = ref [] in
  let rec go (s : Seq.t) = function
    | PRule (a, kids) ->
        eigs := a.eig @ !eigs;
        if not (Seq.equal a.conc s) then fail "schema %s: %s is not applied to its node" name a.name;
        if not a.nest then fail "schema %s: %s may not be used in a schema" name a.name;
        if a.kind <> Logical then fail "schema %s: %s is not a logical rule" name a.name;
        if List.length kids <> List.length a.prems then fail "schema %s: %s: number of premises" name a.name;
        nodes := s :: !nodes;
        List.iter2 (fun (p, _, _) k -> go p k) a.prems kids
    | POpen i ->
        if i < 0 || i >= Array.length prems_a || not (Seq.equal s prems_a.(i)) then
          fail "schema %s: open leaf is not premise %d:\n  %s" name i (Seq.to_string s);
        nodes := s :: !nodes
    | PLeaf ->
        leaves := s :: !leaves;
        nodes := s :: !nodes
  in
  go conc d;
  let cnames = seq_names conc in
  List.iter
    (fun s ->
      List.iter (fun v -> if not (List.mem v cnames || is_meta_name v) then fail "schema %s: variable %s is not a schema variable" name v) (seq_names s))
    !nodes;
  let outer = prems @ !leaves in
  (* the eigenvariables that occur in premises or leaves; each is a schema
     name, not free in the conclusion (checked above for all nodes, and by
     the freshness condition of the rule) *)
  let eig vars = List.sort_uniq compare (List.filter (fun v -> List.exists (fun s -> List.mem v (vars s)) outer) !eigs) in
  { sname = name; sconc = conc; sprems = prems; sleaves = List.rev !leaves; seigen_st = eig Seq.state_vars; seigen_lv = eig Seq.logic_vars; spf = d }

let schema_leaves sc = sc.sleaves

let rec inst_rel e = function
  | RMeta n -> ( match List.assoc_opt n e.i_rl with Some r -> r | None -> fail "instance: relation %s" n)
  | RSeq (a, b) -> RSeq (inst_rel e a, inst_rel e b)
  | RAlt (a, b) -> RAlt (inst_rel e a, inst_rel e b)
  | RStar a -> RStar (inst_rel e a)
  | (RLet _ | RAny | REmpty | REps) as r -> r

(* formula and relation metavariables (after the substitution of the state
   and logic variables): the body of a formula metavariable gets fresh bound
   names first, so that its arguments are not captured *)
let rec inst_meta e f =
  let im = inst_meta e in
  match f with
  | Meta (n, ss, ts) -> (
      match List.assoc_opt n e.i_fm with
      | Some (ps, ks, body) when List.length ps = List.length ss && List.length ks = List.length ts ->
          subst_form ~st:(List.combine ps ss) ~lv:(List.combine ks ts) (canon_f ~prefix:"_z" body)
      | _ -> fail "instance: formula %s" n)
  | Cmp _ | Tru | Fls | Perm _ | Pred _ -> f
  | Not g -> Not (im g)
  | And (a, b) -> And (im a, im b)
  | Or (a, b) -> Or (im a, im b)
  | Imp (a, b) -> Imp (im a, im b)
  | Iff (a, b) -> Iff (im a, im b)
  | At (s, g) -> At (s, im g)
  | ExB (r, x, g) -> ExB (inst_rel e r, x, im g)
  | AllB (r, x, g) -> AllB (inst_rel e r, x, im g)
  | ExI (k, g) -> ExI (k, im g)
  | AllI (k, g) -> AllI (k, im g)
  | Dia (r, g) -> Dia (inst_rel e r, im g)
  | Box (r, g) -> Box (inst_rel e r, im g)

let inst_sf e f =
  match f with
  | Lab ({ base = SV n; path = [] }, Meta (n', [], [])) when n = n' && List.mem_assoc n e.i_sf -> List.assoc n e.i_sf
  | _ -> (
      match subst_sf ~st:e.i_st ~lv:e.i_lv f with
      | Lab (tau, g) -> Lab (tau, inst_meta e g)
      | Mem (a, b, r) -> Mem (a, b, inst_rel e r))

let inst_seq e (q : Seq.t) = Seq.mk (List.map (inst_sf e) (Seq.ante q)) (List.map (inst_sf e) (Seq.succ q))

(* names that a value of an instantiation must not contain free: schema
   names and the bound names of normal forms *)
let reserved v =
  let bound p = String.length v > 2 && String.sub v 0 2 = p && String.for_all (fun c -> c >= '0' && c <= '9') (String.sub v 2 (String.length v - 2)) in
  is_meta_name v || bound "_b" || bound "_z" || bound "_d"

(** The context and the instances of the premises and leaves of [sc] in
    [s] under [e]. *)
let instance (sc : schema) (e : inst) (s : Seq.t) =
  List.iter (fun v -> if is_meta_name v then fail "%s: the sequent contains schema names" sc.sname) (seq_names s);
  let check_names what names = List.iter (fun v -> if reserved v then fail "%s: %s contains %s" sc.sname what v) names in
  List.iter (fun (_, t) -> check_names "a state term" (match t.base with SV v -> [ v ] | Eps -> [])) e.i_st;
  List.iter (fun (_, t) -> let sv, lv = fv_form (Cmp (Eq, t, t)) in check_names "a term" (sv @ lv)) e.i_lv;
  List.iter
    (fun (_, (ps, ks, body)) ->
      let sv, lv = fv_form body in
      check_names "a formula" (List.filter (fun v -> not (List.mem v ps)) sv @ List.filter (fun v -> not (List.mem v ks)) lv))
    e.i_fm;
  List.iter (fun (_, f) -> let sv, lv = fv_sf f in check_names "a formula" (sv @ lv)) e.i_sf;
  (* eigenvariables: distinct fresh variables *)
  let names = seq_names s in
  let fresh_var what v x =
    if List.mem x names || reserved x then fail "%s: eigenvariable %s := %s is not fresh" sc.sname v x;
    x
  in
  let est =
    List.map
      (fun v -> match List.assoc_opt v e.i_st with Some { base = SV x; path = [] } -> fresh_var "state" v x | _ -> fail "%s: eigenvariable %s" sc.sname v)
      sc.seigen_st
  and elv =
    List.map (fun v -> match List.assoc_opt v e.i_lv with Some (LV x) -> fresh_var "logic" v x | _ -> fail "%s: eigenvariable %s" sc.sname v) sc.seigen_lv
  in
  if List.length (List.sort_uniq compare (est @ elv)) <> List.length est + List.length elv then fail "%s: eigenvariables not distinct" sc.sname;
  let other_values =
    List.concat_map (fun (v, t) -> if List.mem v sc.seigen_st then [] else match t.base with SV x -> [ x ] | Eps -> []) e.i_st
    @ List.concat_map (fun (v, t) -> if List.mem v sc.seigen_lv then [] else let a, b = fv_form (Cmp (Eq, t, t)) in a @ b) e.i_lv
    @ List.concat_map (fun (_, (ps, ks, body)) -> let a, b = fv_form body in a @ b) e.i_fm
    @ List.concat_map (fun (_, f) -> let a, b = fv_sf f in a @ b) e.i_sf
  in
  List.iter (fun x -> if List.mem x other_values then fail "%s: eigenvariable %s occurs in the instantiation" sc.sname x) (est @ elv);
  (* logic variables: rigid terms *)
  List.iter (fun (v, t) -> if not (List.mem v sc.seigen_lv) && not (rigid_witness t) then fail "%s: %s := %s not rigid" sc.sname v (string_of_term t)) e.i_lv;
  let c = inst_seq e sc.sconc in
  if not (Seq.subset c s) then fail "%s: the conclusion is not an instance" sc.sname;
  let k = { Seq.ante = FS.diff s.ante c.ante; succ = FS.diff s.succ c.succ } in
  let with_k q =
    let q = inst_seq e q in
    if seq_metas q <> [] || List.exists is_meta_name (seq_names q) then fail "%s: incomplete instantiation" sc.sname;
    { Seq.ante = FS.union k.ante q.ante; succ = FS.union k.succ q.succ }
  in
  (List.map with_k sc.sprems, List.map with_k sc.sleaves)

(** The instance of [sc] in [s] under [e]; [closers] close its leaves. *)
let apply ?name (sc : schema) (e : inst) (s : Seq.t) (closers : app list) =
  let prems, leaves = instance sc e s in
  if List.length closers <> List.length leaves then fail "%s: leaves" sc.sname;
  List.iter2
    (fun l a -> if a.prems <> [] || not (Seq.equal a.conc l) then fail "%s: a leaf is not closed" sc.sname)
    leaves closers;
  let kind =
    List.fold_left (fun k a -> match (a.kind, k) with Lemma n, _ -> Lemma n | Program, Logical -> Program | _ -> k) Logical closers
  in
  { (mk_app ~kind s (Option.value name ~default:sc.sname) prems) with nest = false }

let string_of_schema sc =
  let b = Buffer.create 1024 in
  let rec go ind (s : Seq.t) = function
    | PRule (a, kids) ->
        Printf.bprintf b "%s%s (%s)\n" ind (Seq.to_string s) a.name;
        List.iter2 (fun (p, _, _) k -> go (ind ^ "  ") p k) a.prems kids
    | POpen i -> Printf.bprintf b "%s%s (premise %d)\n" ind (Seq.to_string s) (i + 1)
    | PLeaf -> Printf.bprintf b "%s%s (leaf: closed in each instance)\n" ind (Seq.to_string s)
  in
  Printf.bprintf b "%s\n" sc.sname;
  List.iteri (fun i p -> Printf.bprintf b "  premise %d:  %s\n" (i + 1) (Seq.to_string p)) sc.sprems;
  Printf.bprintf b "  conclusion: %s\n" (Seq.to_string sc.sconc);
  if sc.seigen_st @ sc.seigen_lv <> [] then Printf.bprintf b "  eigenvariables: %s\n" (String.concat ", " (sc.seigen_st @ sc.seigen_lv));
  Printf.bprintf b "  derivation:\n";
  go "    " sc.sconc sc.spf;
  Buffer.contents b
