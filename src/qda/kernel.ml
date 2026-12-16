(* The rules of the calculus: the primitive rules (Figs. 2-4 of Graetz 2027,
   and the definitions of the abbreviations of Sect. 3), two derived rules
   with a proof by hand (in-eps-L on every occurrence, and re*, arith;
   doc/qda/calculus.md), and the schemas of the other derived rules: their
   derivations are checked here, and their applications are instances
   ([make_schema], [apply]). The schemas themselves are made in [Derived],
   which is not trusted.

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
     Graetz 2027), the membership, label and binder rules (Fig. 3), of those
     for # and $ (Fig. 4) in-o-L, and in-o-R for a state written tau.o, the
     definitions, and the rules derived from them;
   - [Program]: the program rules (Fig. 4): symbolic execution rules
     (forward and backward, branching, among them in-any-L, and closing) and
     rewrite rules (re-r); and re*, arith;
   - [Lemma n]: the proved sequent n under a substitution, with weakening.
   The cyclic prover (Assertion_prover) may only use [Logical] and [Lemma], the
   symbolic execution prover (Symex_prover) only [Logical] and [Program].

   The label rules are built into the normal form of formulas; the rewrite
   rules are only used inside re*, arith ([keep_repl] gives their
   instances).

   References are those of doc/qda/README.md. *)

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

let prog : program ref = ref { procs = []; externs = []; vars = []; names = [] }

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
(* Thread pairs (Def. 6.8 of Graetz 2027)                                   *)
(* ------------------------------------------------------------------------- *)

let tag = Seq.tag_of

(** Item 1 and 2 of Def. 6.8 of Graetz 2027 for a rule edge: identical values,
    and pairs (v, v') of rigid terms with v' < v (progress) or v' <= v in the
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

(* ------------------------------------------------------------------------- *)
(* Well-formed sequents (doc/qda/calculus.md)                                *)
(* ------------------------------------------------------------------------- *)

(** tau.# and tau.$ denote words for every tau (doc/qda/calculus.md): tau.n_F
    and tau.(n_F - 1) if tau is a frame of F (n_F >= 1 for $), otherwise
    words tau.k, tau.k' chosen by the structure. So no rule needs a condition on the terms it brings in, and
    no rule may rely on the choice. *)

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

(** in-any* (extension, doc/qda/calculus.md): tau' in tau.alpha [f] and
    sigma in tau'.(any* ) [g], with Q(sigma), give sigma in tau.(any* ),
    for every relation alpha: a state below a state below tau is below tau
    (tau' = tau.w, sigma = tau'.v, and w.v is a word of any* ). *)
let mem_any_star (s : Seq.t) f g =
  require_ante s f "in-any*";
  require_ante s g "in-any*";
  match (f, g) with
  | Mem (t', t, _), Mem (sigma, t'', RStar RAny) when t'' = t' ->
      if not (Seq.hasQ s sigma) then fail "in-any*: Q(%s) missing" (string_of_st sigma);
      let p = Seq.add_ante [ Mem (sigma, t, RStar RAny) ] s in
      if Seq.equal p s then fail "in-any*: nothing new";
      mk_app s "in-any*" [ p ]
  | _ -> fail "in-any*"

(** nom (Fig. 3 of Graetz 2027): the nominal @tau tau' is the membership tau'
    in tau.eps (tau' is tau), in the antecedent or the succedent. *)
let nom (s : Seq.t) f =
  match f with
  | Lab (tau, Nom t') ->
      let m = Mem (t', tau, REps) in
      if FS.mem f s.ante then mk_app s "nom" [ Seq.add_ante [ m ] (Seq.rem_ante f s) ]
      else if FS.mem f s.succ then mk_app s "nom" [ Seq.add_succ [ m ] (Seq.rem_succ f s) ]
      else fail "nom: not in the sequent"
  | _ -> fail "nom"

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
(* Structural rules (Fig. 2 of Graetz 2027)                                 *)
(* ------------------------------------------------------------------------- *)

let wk (s : Seq.t) (p : Seq.t) =
  if not (Seq.subset p s) then fail "wk: premise is not a subset";
  if Seq.equal p s then fail "wk: nothing weakened";
  mk_app s "wk" [ p ]

(** A rigid term (after distribution). *)
let rigid_witness t = rt (match norm_sf (Lab (eps, Cmp (Le, t, t))) with Lab (_, Cmp (_, a, _)) -> a | _ -> t) || rt t

(** The condition of subst (Fig. 2 of Graetz 2027): Q(eta(sigma)) is in the
    antecedent [ante] of the conclusion for every sigma of [vars] that eta
    does not map to a state variable (state variables denote states). *)
let subst_q_ok ante vars st =
  List.for_all
    (fun (x, (t : st)) ->
      (not (List.mem x vars)) || (match t with { base = SV _; path = [] } -> true | _ -> FS.mem (mkQ t) ante))
    st

(** subst: the conclusion is the premise [p] under the substitution. *)
let subst (s : Seq.t) (p : Seq.t) ~st ~lv =
  List.iter (fun (k, t) -> if not (rigid_witness t) then fail "subst: %s := %s not rigid" k (string_of_term t)) lv;
  if not (subst_q_ok s.ante (Seq.state_vars p) st) then fail "subst: Q of a substituted state term missing";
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
(* Logical rules (Fig. 2 of Graetz 2027)                                    *)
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

(** The abbreviations of Sect. 3 of Graetz 2027, unfolded once at the top:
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
(* Binder rules (Fig. 3 of Graetz 2027)                                     *)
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
      { (mk_app s "exists-alpha-L" [ Seq.add_ante [ Mem (rho, tau, r); lab tau (subst_form ~st:[ (sg, rho) ] phi) ] s' ]) with
        eig = [ (match rho.base with SV v -> v | Eps -> "") ] }
  | Lab (tau, ExI (k, phi)) when nonrigid f ->
      let k' = match fresh with Some k' when fresh_lv_in s k' -> k' | _ -> fail "exists-k-L: fresh variable" in
      { (mk_app s "exists-k-L" [ Seq.add_ante [ lab tau (subst_form ~lv:[ (k, LV k') ] phi) ] s' ]) with eig = [ k' ] }
  | _ -> fail "binder L"

(** Q-var (Fig. 3 of Graetz 2027): a state variable denotes a state. *)
let q_var (s : Seq.t) v =
  if v = "" || Seq.hasQ s (sv v) then fail "Q-var: Q(%s) present" v;
  mk_app s "Q-var" [ Seq.add_ante [ mkQ (sv v) ] s ]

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
(* Membership rules (Fig. 3 of Graetz 2027)                                 *)
(* ------------------------------------------------------------------------- *)

(** in-.-L, in-a-L, in-u-L on an atom of the antecedent; [fresh] names the
    state of in-.-L. *)
let mem_l ?fresh (s : Seq.t) f =
  require_ante s f "membership L";
  let s' = Seq.rem_ante f s in
  match f with
  | Mem (t', t, RSeq (a, b)) ->
      if not (Seq.hasQ s t') then fail "in-.-L: Q(%s) missing" (string_of_st t');
      let mu = match fresh with Some v when fresh_in s v -> sv v | _ -> fail "in-.-L: fresh variable" in
      { (mk_app s "in-.-L" [ Seq.add_ante [ Mem (mu, t, a); Mem (t', mu, b) ] s' ]) with eig = [ (match mu.base with SV v -> v | Eps -> "") ] }
  | Mem (t', t, RLet a) -> mk_app s "in-a-L" [ Seq.add_ante [ Mem (t', t +/ a, REps) ] s' ]
  | Mem (t', t, RAlt (a, b)) -> mk_app s "in-u-L" [ Seq.add_ante [ Mem (t', t, a) ] s'; Seq.add_ante [ Mem (t', t, b) ] s' ]
  | _ -> fail "membership L"

(** in-*-L: the source of descent. The thread value t' in t.a* progresses
    to t' in mu.a* in the second premise (item 3 of Def. 6.8 of
    Graetz 2027). *)
let star_l ?fresh (s : Seq.t) f =
  require_ante s f "in-*-L";
  match f with
  | Mem (t', t, (RStar a as r)) ->
      if not (Seq.hasQ s t') then fail "in-*-L: Q(%s) missing" (string_of_st t');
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

(** parent (Fig. 3 of Graetz 2027): every state other than eps has a parent.
    With Q(tau): tau in eps.eps, or Q(mu), tau in mu.any for a fresh mu. *)
let parent ?fresh (s : Seq.t) tau =
  if not (Seq.hasQ s tau) then fail "parent: Q(%s) missing" (string_of_st tau);
  let mu = match fresh with Some v when fresh_in s v && v <> "" -> v | _ -> fail "parent: fresh variable" in
  { (mk_app s "parent" [ Seq.add_ante [ Mem (tau, eps, REps) ] s; Seq.add_ante [ mkQ (sv mu); Mem (tau, sv mu, RAny) ] s ]) with eig = [ mu ] }

(** free, free-eps (Fig. 3 of Graetz 2027): tau.a in tau'.b.eps with a <> b,
    or tau.a in eps.eps, in the antecedent: states are words. *)
let free (s : Seq.t) =
  let r =
    FS.exists
      (function
        | Mem (t1, t2, REps) -> (
            match (List.rev t1.path, List.rev t2.path) with
            (* two numeric last letters; tau.# and tau.$ stand for numbers
               that depend on the frame (doc/qda/calculus.md) *)
            | L i :: _, L j :: _ -> i <> j
            | _ :: _, _ :: _ -> false
            | _ :: _, [] -> t2.base = Eps
            | _ -> false)
        | _ -> false)
      s.ante
  in
  if r then axiom s "free" else fail "free"

(** cancel (Fig. 3 of Graetz 2027): tau.a in tau'.a.eps gives tau in
    tau'.eps. *)
let cancel (s : Seq.t) f =
  require_ante s f "cancel";
  match f with
  | Mem (t1, t2, REps) -> (
      match (List.rev t1.path, List.rev t2.path) with
      | a :: r1, b :: r2 when a = b ->
          let p = Seq.add_ante [ Mem ({ t1 with path = List.rev r1 }, { t2 with path = List.rev r2 }, REps) ] s in
          if Seq.equal p s then fail "cancel: nothing new";
          mk_app s "cancel" [ p ]
      | _ -> fail "cancel")
  | _ -> fail "cancel"

(** The right membership rules (Fig. 3 of Graetz 2027) for tau' in tau.alpha
    in the succedent: in-eps (axiom), in-a-R, in-.-R (with the intermediate
    state [mu]), in-u-R, in-*-R and in-any-R (with the letter [letter]). *)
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
      (* subst (after wk with the Q atoms) and wk *)
      if not (subst_q_ok s.ante (Seq.state_vars l.lseq) st) then fail "lemma %s: Q of a substituted state term missing" name;
      axiom ~kind:(Lemma name) s ("lemma " ^ name)

(* ------------------------------------------------------------------------- *)
(* Program rules (Fig. 4 of Graetz 2027)                                    *)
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

(** The procedure F of the frame tau, if @tau tar = F is in the antecedent
    and F is declared: then End_F(n) holds for n = n_F (the program is read
    directly, Appendix I of Graetz 2027). *)
let cur_proc (s : Seq.t) tau =
  match tar_of s tau with Some id when declared !prog id -> Some (find_proc !prog id) | _ -> None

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

(** The state tau.i of line i of the frame tau, written tau.# for i = n_F
    if the procedure F of tau is known (the normal form, [norm_letters]). *)
let line_st (s : Seq.t) tau i = match cur_proc s tau with Some p when i = n_of p -> tau +/ Hash | _ -> tau +/ L i

(** Theta_F(tau.i) with F = p: Q(tau.i) and @tau tar = F. *)
let theta (s : Seq.t) tau i = match cur_proc s tau with Some p when Seq.hasQ s (line_st s tau i) -> Some p | _ -> None

(** The line of the letter [a] after the frame tau: i for i, n_F for #
    and n_F - 1 for $ (if the procedure F of tau is known; n_F >= 1). *)
let line_of (s : Seq.t) tau a =
  match a with
  | L i -> Some i
  | Hash -> Option.map n_of (cur_proc s tau)
  | Dollar -> Option.map (fun p -> n_of p - 1) (cur_proc s tau)

(** The return state tau# in Req (Fig. 4 of Graetz 2027): the state term tau.#
    (tau.n_F, doc/qda/calculus.md) if Q(tau.#) is in the antecedent. *)
let return_of (s : Seq.t) tau = if Seq.hasQ s (tau +/ Hash) then Some (tau +/ Hash) else None

(** A return state: tau.# for a frame tau. *)
let frame_of_return (rho : st) = match split_last rho with Some (tau, Hash) -> Some tau | _ -> None

(** Line i of the procedure of tau: a call or a repeat (the extension: a
    call of the procedure itself with every variable by reference,
    doc/qda/calculus.md). *)
let callee_at (p : proc) i = match stmt_at p i with Some (Call (g, _)) -> Some g | Some Repeat -> Some p.id | _ -> None

(** The forward symbolic execution rules (Fig. 4 of Graetz 2027) for the state
    [x], with Q(x) in the antecedent: frame (if @x tar = G is known),
    otherwise the rule for x as a line tau.i of F: assign (also for the end),
    or tar at a call (for a repeat, with target F). *)
let step_forward (s : Seq.t) (x : st) =
  if not (Seq.hasQ s x) then fail "step: Q(%s) missing" (string_of_st x);
  match tar_of s x with
  | Some _ when not (Seq.hasQ s (x +/ L 0)) -> expand s "frame" [ mkQ (x +/ L 0) ]
  | _ -> (
      match split_last x with
      | None -> fail "step: root"
      | Some (tau, a) -> (
          match cur_proc s tau with
          | None -> fail "step: procedure of %s unknown" (string_of_st tau)
          | Some p -> (
              let i = match line_of s tau a with Some i -> i | None -> -1 in
              match stmt_at p i with
              | Some (Assign _ | End) -> expand s "assign" [ mkQ (line_st s tau (i + 1)) ]
              | Some (Call (g, _)) -> expand s "tar" [ tar_eq x g ]
              | Some Repeat -> expand s "tar" [ tar_eq x p.id ]
              | Some (IfRet _) -> fail "step: if is a branching rule"
              | None -> fail "step: line %d is the end" i)))

(** return (Fig. 4 of Graetz 2027): Q(tau.i#) gives Q(tau.(i+1)), for the
    return state [rho] = tau.i.# of the frame tau.i. *)
let return_ (s : Seq.t) (rho : st) =
  if not (Seq.hasQ s rho) then fail "return: Q(%s) missing" (string_of_st rho);
  let r =
    match frame_of_return rho with
    | Some t -> (
        match split_last t with
        | Some (tau, a) -> (
            match line_of s tau a with
            | Some i when not (Seq.hasQ s (line_st s tau (i + 1))) -> Some (line_st s tau (i + 1))
            | _ -> None)
        | None -> None)
    | None -> None
  in
  match r with Some t -> expand s "return" [ mkQ t ] | None -> fail "return"

let root (s : Seq.t) =
  if Seq.hasQ s eps then fail "root: nothing new";
  mk_app s "root" [ Seq.add_ante [ mkQ eps ] s ]

(** tar-Q (Fig. 4 of Graetz 2027): @tau tar = G gives Q(tau). *)
let tar_q (s : Seq.t) tau =
  match tar_of s tau with Some _ -> expand s "tar-Q" [ mkQ tau ] | None -> fail "tar-Q"

(** n_o for o in {#, $}: n_# = n, n_$ = n - 1. *)
let n_o o n = match o with RHash -> n | _ -> n - 1

(** The letter of o in {#, $} in state terms. *)
let letter_o = function RHash -> Hash | _ -> Dollar

(** in-o-L (Fig. 4 of Graetz 2027) for o in {#, $}: tau' in tau.o gives tau'
    in tau.o.eps, with the abbreviation tau.o of tau.n_o (doc/qda/calculus.md;
    tau.o is the only element of tau.o, if any). *)
let mem_o_l (s : Seq.t) f =
  require_ante s f "in-o-L";
  match f with
  | Mem (t', tau, ((RHash | RDollar) as o)) -> (
      let name = "in-" ^ string_of_rel o ^ "-L" in
      mk_app s name [ Seq.add_ante [ Mem (t', tau +/ letter_o o, REps) ] (Seq.rem_ante f s) ])
  | _ -> fail "in-o-L"

(** in-o-tar (Fig. 4 of Graetz 2027): tau' in tau.o splits on the procedure of
    the frame tau, @tau tar = G for every G in Proc. *)
let mem_o_tar (s : Seq.t) f =
  require_ante s f "in-o-tar";
  match f with
  | Mem (_, tau, (RHash | RDollar)) ->
      if tar_of s tau <> None then fail "in-o-tar: tar(%s) known" (string_of_st tau);
      let ids = List.map snd !prog.names in
      papp s "in-o-tar" (List.map (fun g -> Seq.add_ante [ tar_eq tau g ] s) ids)
  | _ -> fail "in-o-tar"

(** in-o-R (Fig. 4 of Graetz 2027): with @tau tar = F and End_F(n) in the
    antecedent, tau' in tau.o follows from tau' in tau.n_o.eps. If tau' is
    written tau.o, the number n_o is not needed, so F may be extern. Nothing is
    read from the program then: the rule is logical, as in-o-L is. *)
let mem_o_r (s : Seq.t) f =
  require_succ s f "in-o-R";
  match f with
  | Mem (t', tau, ((RHash | RDollar) as o)) -> (
      let by ?(kind = Program) a = mk_app ~kind s ("in-" ^ string_of_rel o ^ "-R") [ Seq.add_succ [ Mem (t', tau +/ a, REps) ] (Seq.rem_succ f s) ] in
      match cur_proc s tau with
      | _ when st_suffix ~prefix:tau t' = Some [ letter_o o ] && tar_of s tau <> None -> by ~kind:Logical (letter_o o)
      | Some p -> by (L (n_o o (n_of p)))
      | None -> fail "in-o-R: procedure of %s unknown" (string_of_st tau))
  | _ -> fail "in-o-R"

(** The abbreviations # and $ in state terms (doc/qda/calculus.md): with @tau
    tar = F and End_F(n) in the antecedent, tau.n_F is written tau.# and
    tau.$ is written tau.(n_F - 1), everywhere in the sequent, until
    nothing changes. *)
let norm_letters (s : Seq.t) =
  let once (s : Seq.t) =
    let g (t : st) =
      let rec go (pre : st) = function
        | [] -> pre
        | a :: rest ->
            let a' =
              match (a, cur_proc s pre) with
              | L i, Some p when i = n_of p -> Hash
              | Dollar, Some p -> L (n_of p - 1)
              | _ -> a
            in
            go (pre +/ a') rest
      in
      go { t with path = [] } t.path
    in
    (Seq.mk (List.map (map_st_sf g) (Seq.ante s)) (List.map (map_st_sf g) (Seq.succ s)), g)
  in
  let rec fix s gs n =
    let s', g = once s in
    if Seq.equal s' s || n = 0 then (s, gs) else fix s' (g :: gs) (n - 1)
  in
  let s', gs = fix s [] 8 in
  (s', fun t -> List.fold_right (fun g t -> g t) gs t)

(** tar-norm: the conclusion with its state terms in the normal form of
    [norm_letters] (the premise says the same, doc/qda/calculus.md). *)
let tar_norm (s : Seq.t) =
  let p, g = norm_letters s in
  if Seq.equal p s then fail "tar-norm: nothing to change";
  let map_tv = function
    | Seq.TTerm t -> (
        match norm_sf (Lab (eps, Cmp (Le, Num 0, map_st_term g t))) with
        | Lab (_, Cmp (Le, Num 0, t')) -> Some (Seq.TTerm t')
        | _ -> None)
    | Seq.TMem (a, b, r) -> Some (Seq.TMem (g a, g b, r))
  in
  { conc = s; name = "tar-norm"; kind = Program; prems = [ (p, tp_map ~f:map_tv s p, Tagpairs.empty) ]; nest = true; eig = [] }

(** The branching rule in-any-L (Fig. 4 of Graetz 2027): with Q(t'), Q(t) and
    tar(t) = F in the antecedent, t' in t.any splits into t' in t.a for the
    letters a in {0, ..., n_F}. *)
let mem_any_l (s : Seq.t) f =
  require_ante s f "in-any-L";
  match f with
  | Mem (t', t, RAny) -> (
      if not (Seq.hasQ s t') then fail "in-any-L: Q(%s) missing" (string_of_st t');
      if not (Seq.hasQ s t) then fail "in-any-L: Q(%s) missing" (string_of_st t);
      match cur_proc s t with
      | Some p ->
          let letters = List.init (n_of p + 1) (fun i -> if i = n_of p then Hash else L i) in
          let s' = Seq.rem_ante f s in
          papp s "in-any-L" (List.map (fun a -> Seq.add_ante [ Mem (t', t, RLet a) ] s') letters)
      | None -> fail "in-any-L: procedure of %s unknown" (string_of_st t))
  | _ -> fail "in-any-L"

(** in-inner-L (doc/qda/calculus.md): with tar(t) = F in the
    antecedent, t' in t.inner splits into t' in t.i for the lines
    i in {0, ..., n_F - 2} (no premise if n_F < 2). *)
let mem_inner_l (s : Seq.t) f =
  require_ante s f "in-inner-L";
  match f with
  | Mem (t', t, RInner) -> (
      match cur_proc s t with
      | Some p ->
          let s' = Seq.rem_ante f s in
          let ps = List.init (n_of p - 1) (fun i -> Seq.add_ante [ Mem (t', t, RLet (L i)) ] s') in
          if ps = [] then axiom ~kind:Program s "in-inner-L" else papp s "in-inner-L" ps
      | None -> fail "in-inner-L: procedure of %s unknown" (string_of_st t))
  | _ -> fail "in-inner-L"

(** in-inner-R (doc/qda/calculus.md): with tar(t) = F in the
    antecedent, t' in t.inner follows from t' in t.i for a line
    i < n_F - 1. *)
let mem_inner_r (s : Seq.t) f i =
  require_succ s f "in-inner-R";
  match f with
  | Mem (t', t, RInner) -> (
      match cur_proc s t with
      | Some p when 0 <= i && i < n_of p - 1 -> papp s "in-inner-R" [ Seq.add_succ [ Mem (t', t, RLet (L i)) ] (Seq.rem_succ f s) ]
      | Some _ -> fail "in-inner-R: %d is not a line below n_F - 1" i
      | None -> fail "in-inner-R: procedure of %s unknown" (string_of_st t))
  | _ -> fail "in-inner-R"

(** The branching rule if (Fig. 4 of Graetz 2027). The return premise has
    Q(tau.(i+1)) in the succedent: the next line is not reached (re-ret
    requires it). *)
let if_ (s : Seq.t) (x : st) =
  match split_last x with
  | Some (tau, L i) -> (
      match theta s tau i with
      | Some p -> (
          match stmt_at p i with
          | Some (IfRet c) ->
              papp s "if"
                [ Seq.add_succ [ mkQ (line_st s tau (i + 1)) ] (Seq.add_ante [ cond_at tau i c; mkQ (tau +/ Hash) ] s);
                  Seq.add_ante [ ncond_at tau i c; mkQ (line_st s tau (i + 1)) ] s ]
          | _ -> fail "if: not an if")
      | _ -> fail "if: requirements")
  | _ -> fail "if"

(** pred-frame (Fig. 4 of Graetz 2027): Q(tau.#) gives Q(tau.0). *)
let pred_frame (s : Seq.t) tau =
  if Seq.hasQ s (tau +/ Hash) then expand s "pred-frame" [ mkQ (tau +/ L 0) ] else fail "pred-frame"

(** pred-line (Fig. 4 of Graetz 2027): Q(tau.(i+1)), @tau tar = F and
    F[i+1] <> end give Q(tau.i). *)
let pred_line (s : Seq.t) (x : st) =
  if not (Seq.hasQ s x) then fail "pred-line: Q missing";
  match split_last x with
  | Some (tau, L i1) when i1 >= 1 -> (
      match cur_proc s tau with
      | Some p when i1 < n_of p -> expand s "pred-line" [ mkQ (tau +/ L (i1 - 1)) ]
      | _ -> fail "pred-line: requirements")
  | _ -> fail "pred-line"

(** pred-call (Fig. 4 of Graetz 2027): Theta_F(tau.i), F[i] = call (or repeat)
    and Q(tau.(i+1)) give Q(tau.i.#). *)
let pred_call (s : Seq.t) tau i =
  match theta s tau i with
  | Some p when callee_at p i <> None && Seq.hasQ s (line_st s tau (i + 1)) ->
      let ti = tau +/ L i in
      if return_of s ti <> None then fail "pred-call: %s# present" (string_of_st ti);
      expand s "pred-call" [ mkQ (ti +/ Hash) ]
  | _ -> fail "pred-call: requirements"

(** pred-return (Fig. 4 of Graetz 2027): with Theta_F(tau.i) and Q(tau#), the
    next line is reached, or F[i] = ifret or F[i] = end and it is not (the
    second premise; for other lines it closes by the description rules, the
    program being read directly). *)
let pred_return (s : Seq.t) (tau : st) i =
  match theta s tau i with
  | Some p when return_of s tau <> None ->
      let next = mkQ (line_st s tau (i + 1)) in
      let ends = match stmt_at p i with Some (IfRet _) | None -> true | _ -> false in
      papp s "pred-return" (Seq.add_ante [ next ] s :: (if ends then [ Seq.add_succ [ next ] s ] else []))
  | _ -> fail "pred-return"

(** The closing rules (Fig. 4 of Graetz 2027): no-child (Q(tau'), tau' in
    tau#.any; or tau' = rho.a with rho in tau.#), no-call (Q(tau'), tau' =
    tau.i.a or tau' in tau.i.any, line i not a call or repeat), no-line
    (Q(tau.i), Q(tau.(i+1)), F[i] = end). For tau' = rho.a, tau' in rho.any is
    derived by in-any-R, in-a-R and tau in tau. *)
let closing (s : Seq.t) =
  let is_return rho = frame_of_return rho <> None in
  let not_call (rho : st) =
    match split_last rho with
    | Some (tau, a) -> (
        match line_of s tau a with
        | Some i -> ( match theta s tau i with Some p -> callee_at p i = None | None -> false)
        | None -> false)
    | None -> false
  in
  let parents (t' : st) =
    (match split_last t' with Some (rho, _) -> [ rho ] | None -> [])
    @ FS.fold (fun f acc -> match f with Mem (a, rho, (RAny | RInner)) when a = t' -> rho :: acc | _ -> acc) s.ante []
  in
  let r =
    FS.fold
      (fun f acc ->
        match acc with
        | Some _ -> acc
        | None -> (
            match destQ f with
            | Some t' ->
                let ps = parents t' in
                if List.exists is_return ps then Some "no-child"
                else if List.exists not_call ps then Some "no-call"
                else (
                  match split_last t' with
                  | Some (tau, L i1) when i1 >= 1 -> (
                      match theta s tau (i1 - 1) with Some p when i1 - 1 >= n_of p -> Some "no-line" | _ -> None)
                  | _ -> None)
            | None -> None))
      s.ante None
  in
  match r with Some n -> axiom ~kind:Program s n | None -> fail "closing"

(* ------------------------------------------------------------------------- *)
(* Instances of the rewrite rules (Fig. 4 of Graetz 2027)                   *)
(* ------------------------------------------------------------------------- *)

(** The replacement of the rewrite rule re-r of some row r for the basic
    term @t' z, if the requirements of the row are in the sequent. A repeat
    passes every variable by reference: re-param gives @tau.i.0 z ~>
    @tau.i z and re-arg @tau.(i+1) z ~> @tau.i# z for every z (the
    extension, doc/qda/calculus.md). *)
let keep_repl (s : Seq.t) (t' : st) (z : string) : des option =
  let hasQ = Seq.hasQ s in
  let mk p = { t' with path = List.rev p } in
  let by_line =
    match List.rev t'.path with
    | L 0 :: a :: rest when line_of s (mk rest) a <> None -> (
        (* re-param *)
        let tau = mk rest in
        let i = Option.get (line_of s tau a) in
        let ti = tau +/ L i in
        match theta s tau i with
        | Some p -> (
            match stmt_at p i with
            | Some (Call (g, args)) when has_params !prog g ->
                let h = find_proc !prog g in
                let rec find ps as_ =
                  match (ps, as_) with
                  | pj :: ps, a :: as_ -> if pj = z then Some (DAt (ti, arg_var a)) else find ps as_
                  | _ -> None
                in
                find h.params args
            | Some Repeat -> Some (DAt (ti, z))
            | _ -> None)
        | None -> None)
    | a :: rest when (match line_of s (mk rest) a with Some i1 -> i1 >= 1 | None -> false) -> (
        let tau = mk rest in
        let i = Option.get (line_of s tau a) - 1 in
        let ti = tau +/ L i in
        match theta s tau i with
        | Some p -> (
            match stmt_at p i with
            (* re-assign, re-keep *)
            | Some (Assign (x, e1, e2)) ->
                if z = x then Some (DUpd (DAt (ti, x), dist_t ti e1, dist_t ti e2)) else Some (DAt (ti, z))
            (* re-end *)
            | Some End -> Some (DAt (ti, z))
            (* re-ifnext *)
            | Some (IfRet _) when hasQ t' -> Some (DAt (ti, z))
            | Some (Call (g, args)) when hasQ t' && has_params !prog g -> (
                (* re-arg, re-return (also for an extern procedure: they only
                   need its parameters) *)
                let h = find_proc !prog g in
                let rec go ps as_ =
                  match (ps, as_) with
                  | pj :: ps, ByRef y :: as_ -> if y = z then Some pj else go ps as_
                  | _ :: ps, _ :: as_ -> go ps as_
                  | _ -> None
                in
                match go h.params args with
                | Some pj -> Option.map (fun rho -> DAt (rho, pj)) (return_of s ti)
                | None -> Some (DAt (ti, z)))
            | Some Repeat when hasQ t' -> Option.map (fun rho -> DAt (rho, z)) (return_of s ti)
            | _ -> None)
        | None -> None)
    | _ -> None
  in
  match by_line with
  | Some d -> Some d
  | None when hasQ t' -> (
      (* re-ret: Q(tau.i), Q(tau.#) in Gamma and Q(tau.(i+1)) in Delta, for
         t' = tau.# *)
      Option.bind (frame_of_return t')
        (fun tau ->
          match cur_proc s tau with
          | Some p ->
              List.find_map
                (fun i -> if hasQ (tau +/ L i) && succQ s (line_st s tau (i + 1)) then Some (DAt (tau +/ L i, z)) else None)
                (List.init (n_of p) Fun.id)
          | None ->
              (* the procedure of tau need not be known: any i with the
                 requirements *)
              FS.fold
                (fun f acc ->
                  match (acc, destQ f) with
                  | None, Some ({ path = _ :: _; _ } as ti) -> (
                      match split_last ti with
                      | Some (t0, L i) when t0 = tau && succQ s (tau +/ L (i + 1)) -> Some (DAt (ti, z))
                      | _ -> None)
                  | _ -> acc)
                s.ante None))
  | None -> None

(* ------------------------------------------------------------------------- *)
(* Derived rules with a proof by hand (doc/qda/calculus.md)                  *)
(* ------------------------------------------------------------------------- *)

(* in-eps-L on every occurrence, and re*, arith: each application is a
   sequence of applications of the primitive rules in-eps-L, of the
   rewrite rules, and arith, whose length depends on the sequent; their
   proofs are in doc/qda/calculus.md. *)

(** in-eps-L (Fig. 3 of Graetz 2027) applied to every occurrence: with x in
    t.eps (or t in x.eps) in the antecedent, where x is a state variable not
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
    (Def. 6.1 of Graetz 2027), so this terminates. *)
let keep_normalizer (s : Seq.t) : form -> form =
  (* memo tables for s (the normal form depends only on the antecedent and
     the Q(tau) of the succedent): the normal forms of terms and designators, and the replacements
     (each keep_repl looks up the procedures of frames in the whole
     antecedent) *)
  let repl_memo = Hashtbl.create 64 and t_memo = Hashtbl.create 64 and d_memo = Hashtbl.create 64 in
  let repl t' z =
    match Hashtbl.find_opt repl_memo (t', z) with
    | Some r -> r
    | None ->
        let r = keep_repl s t' z in
        Hashtbl.replace repl_memo (t', z) r;
        r
  in
  let rec kt t =
    match t with
    | Num _ | LV _ | LocTar _ | Var _ | Tar -> t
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
        | Some d -> kt (mk_sel (kd d) i)
        | None -> Loc (t', z, i))
    | Sel (d, i) -> mk_sel (kd d) (kt i)
    | Num _ | LV _ | LocTar _ | Var _ | Tar -> t
    | AtT (s', u) -> AtT (s', kt u)
    | Add (a, b) -> Add (kt a, kt b)
    | Sub (a, b) -> Sub (kt a, kt b)
    | Mul (a, b) -> Mul (kt a, kt b)
    | Div (a, b) -> Div (kt a, kt b)
    | Mod (a, b) -> Mod (kt a, kt b)
    | Neg a -> Neg (kt a)
    | Abs a -> Abs (kt a)
    | Cond f -> Cond (kf f)
    | Ite (f, a, b) -> Ite (kf f, kt a, kt b)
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
    | DAt (t', z) -> ( match repl t' z with Some d' -> kd d' | None -> d)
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
    | At _ | ExB _ | AllB _ | Dia _ | Box _ | Nom _ | Meta _ -> f
  in
  fun g ->
    let g' = kf g in
    if g' = g then g else match norm_sf (Lab (eps, g')) with Lab (_, g'') -> g'' | Mem _ -> g'

(* the normalizer of the most recent antecedent: re*, arith is tried
   many times on the same antecedent (hypotheses, goals, branches) *)
let last_normalizer : (FS.t * FS.t * (form -> form)) option ref = ref None

let keep_norm (s : Seq.t) (g : form) : form =
  (* the rewrite rules depend on the antecedent and on the Q(tau) of the
     succedent *)
  let qs = FS.filter isQ s.succ in
  let k =
    match !last_normalizer with
    | Some (a, q, k) when (a == s.ante || FS.equal a s.ante) && FS.equal q qs -> k
    | _ ->
        let k = keep_normalizer s in
        last_normalizer := Some (s.ante, qs, k);
        k
  in
  k g

(** re*, arith: the rigid formulas in normal form under the rewrite rules
    are arithmetically valid (derived: cuts with the normal forms, whose
    other premises close by re rules and id). [hyps] and [goals] restrict
    the formulas (wk). *)
let keep_arith ?hyps ?goals ?(quick = false) (s : Seq.t) =
  let hyps = match hyps with Some h -> h | None -> Seq.rigid s.ante in
  let goals = match goals with Some g -> g | None -> Seq.rigid s.succ in
  List.iter (fun h -> if not (FS.mem (Lab (eps, h)) s.ante) then fail "re*: hypothesis not in the sequent") hyps;
  List.iter (fun g -> if not (FS.mem (Lab (eps, g)) s.succ) then fail "re*: goal not in the sequent") goals;
  let hk = List.sort_uniq compare (List.map (keep_norm s) hyps) in
  let gk = List.map (keep_norm s) goals in
  let ok = if quick then Smt.valid_quick hk gk else Smt.valid hk gk in
  if ok then axiom ~kind:Program s "re*, arith" else fail "re*, arith: not proved"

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
   (doc/qda/calculus.md, "Derived rules"): the rules used are sound for every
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
  skind : kind;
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
  | RLet _ | RAny | RInner | RHash | RDollar | REmpty | REps -> acc

let rec form_metas acc = function
  | Meta (n, _, ts) -> List.fold_left term_metas (n :: acc) ts
  | Cmp (_, a, b) -> term_metas (term_metas acc a) b
  | Tru | Fls | Nom _ -> acc
  | Not g | At (_, g) | ExI (_, g) | AllI (_, g) -> form_metas acc g
  | And (a, b) | Or (a, b) | Imp (a, b) | Iff (a, b) -> form_metas (form_metas acc a) b
  | ExB (r, _, g) | AllB (r, _, g) | Dia (r, g) | Box (r, g) -> form_metas (rel_metas acc r) g
  | Perm (a, b, l, h) -> term_metas (term_metas (des_metas (des_metas acc a) b) l) h
  | Pred (_, ts) -> List.fold_left term_metas acc ts

and term_metas acc = function
  | Num _ | LV _ | Tar | LocTar _ -> acc
  | Var (_, i) | AtT (_, i) | Loc (_, _, i) | Neg i | Abs i -> term_metas acc i
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> term_metas (term_metas acc a) b
  | Cond f -> form_metas acc f
  | Ite (f, a, b) -> term_metas (term_metas (form_metas acc f) a) b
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
  let leaves = ref [] and nodes = ref [] and eigs = ref [] and kind = ref Logical in
  let rec go (s : Seq.t) = function
    | PRule (a, kids) ->
        eigs := a.eig @ !eigs;
        if not (Seq.equal a.conc s) then fail "schema %s: %s is not applied to its node" name a.name;
        if not a.nest then fail "schema %s: %s may not be used in a schema" name a.name;
        (match a.kind with Lemma _ -> fail "schema %s: %s is a lemma" name a.name | Program -> kind := Program | Logical -> ());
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
  { sname = name; sconc = conc; sprems = prems; sleaves = List.rev !leaves; seigen_st = eig Seq.state_vars; seigen_lv = eig Seq.logic_vars; skind = !kind; spf = d }

let rec inst_rel e = function
  | RMeta n -> ( match List.assoc_opt n e.i_rl with Some r -> r | None -> fail "instance: relation %s" n)
  | RSeq (a, b) -> RSeq (inst_rel e a, inst_rel e b)
  | RAlt (a, b) -> RAlt (inst_rel e a, inst_rel e b)
  | RStar a -> RStar (inst_rel e a)
  | (RLet _ | RAny | RInner | RHash | RDollar | REmpty | REps) as r -> r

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
  | Cmp _ | Tru | Fls | Perm _ | Pred _ | Nom _ -> f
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
    List.fold_left (fun k a -> match (a.kind, k) with Lemma n, _ -> Lemma n | Program, Logical -> Program | _ -> k) sc.skind closers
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

(* ------------------------------------------------------------------------- *)
(* Derivations                                                               *)
(* ------------------------------------------------------------------------- *)

(** Trees of rule applications, with buds (leaves with a back-link to a
    companion) and open leaves. The type is private outside: a node is
    only made by [rule], which checks that the application is made for its
    sequent and that its premises are the sequents of the children. So every
    derivation is made of kernel rule applications, and [check] lets Cyclist
    check the global thread condition (Def. 6.8). A lemma is registered only
    with a derivation that passes [check]. *)
module Derivation = struct
  exception Mismatch of string

  type t = { seq : Seq.t; label : string option; step : step }

  and step =
    | Open
    | Bud of string
    | Rule of app * t list

  let open_ s = { seq = s; label = None; step = Open }

  let rule (s : Seq.t) (a : app) (kids : t list) =
    if not (Seq.equal a.conc s) then raise (Mismatch (a.name ^ ": applied to another sequent"));
    if List.length kids <> List.length a.prems then raise (Mismatch (a.name ^ ": number of premises"));
    List.iter2
      (fun (p, _, _) k -> if not (Seq.equal p k.seq) then raise (Mismatch (a.name ^ ": premise differs:\n  " ^ Seq.to_string p ^ "\n  " ^ Seq.to_string k.seq)))
      a.prems kids;
    { seq = s; label = None; step = Rule (a, kids) }

  let axiom s a = if a.prems <> [] then raise (Mismatch "axiom with premises") else rule s a []
  let with_label l d = { d with label = Some l }
  let bud s l = { seq = s; label = None; step = Bud l }

  let rec backlinks d = match d.step with Bud _ -> 1 | Open -> 0 | Rule (_, ks) -> List.fold_left (fun n k -> n + backlinks k) 0 ks

  let rec map_open (f : Seq.t -> t) d =
    match d.step with
    | Open ->
        let d' = f d.seq in
        if not (Seq.equal d'.seq d.seq) then raise (Mismatch "map_open: sequent changed");
        { d' with label = (match d.label with Some l -> Some l | None -> d'.label) }
    | Bud _ -> d
    | Rule (a, ks) -> { d with step = Rule (a, List.map (map_open f) ks) }

  module Proof = Proof.Make (Seq)

  (* The Cyclist proof of a closed derivation. Buds become back-links to the
     labeled node; Cyclist checks that their sequents are equal. *)
  let to_proof (d : t) : Proof.t =
    let labels = Hashtbl.create 16 in
    let buds = ref [] in
    let prf = ref (Proof.mk d.seq) in
    let rec go idx (n : t) =
      (match n.label with Some l -> Hashtbl.replace labels l idx | None -> ());
      match n.step with
      | Open -> raise (Mismatch "open leaf")
      | Bud l -> buds := (idx, l, n.seq) :: !buds
      | Rule (a, []) -> prf := Proof.add_axiom idx a.name !prf
      | Rule (a, ks) ->
          let idxs, p = Proof.add_inf idx a.name a.prems !prf in
          prf := p;
          List.iter2 go idxs ks
    in
    go 0 d;
    List.iter
      (fun (idx, l, s) ->
        match Hashtbl.find_opt labels l with
        | Some target ->
            let tps = Tagpairs.mk (Seq.tags s) in
            prf := Proof.add_backlink idx ("back-link to " ^ l) target tps !prf
        | None -> raise (Mismatch ("bud without companion " ^ l)))
      !buds;
    !prf

  let check (d : t) =
    match to_proof d with
    | prf -> if backlinks d = 0 then true else Proof.check prf
    | exception Mismatch _ -> false

  let register_lemma name (d : t) =
    if not (check d) then raise (Mismatch ("lemma " ^ name ^ " is not proved"));
    register_lemma name d.seq
end
