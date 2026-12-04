# The calculus as implemented

References [n] are those of [../README.md](../README.md#references). Rule
names are those of [1].

## Sequents

A sequent `Gamma => Delta` (Def. 6.3 of [1]) has sets of labelled formulas
`@tau phi` and membership atoms `tau' in tau.alpha`. Formulas are kept in a
normal form: a labelled formula without binders is distributed into a rigid
formula (Def. 6.4 of [1]; the label rules are invertible), bound variables have
canonical names and constants are folded. `Q(tau)` is `@tau exists<eps> s.
TRUE`.

Thread values (Def. 6.8 of [1]) are the rigid terms `t` with `0 <= t` in `Gamma`
and the atoms `tau' in tau.alpha*` in `Gamma`. They are the tags of the
Cyclist sequent; each rule application lists the pairs of thread values of
conclusion and premise that continue a thread, and those that progress
(`t' < t` in the premise, or `in-*-L`).

## Kinds of rules

Every rule application has a kind:

| Kind | Rules |
|------|-------|
| logical | Fig. 2 of [1] (`id`, `wk`, `subst`, `cut`, `->L`, `->R`, `arith`), Fig. 3 of [1] (membership rules including `in-eps-L` and `prefix`, label and binder rules), the definitions of the abbreviations, and the derived rules built from them |
| program | Fig. 4 of [1]: symbolic execution rules, forward (`root`, `fn`, `start`, `iter`, `exit`, `call`, `return`, `assign`, `repeat`), backward (`pred-line`, `pred-call`, `pred-iter`), branching (`if`, `pred-return`, `in-any-L`) and closing (`no-child`, `no-call`, `no-line`); rewrite rules (`re-iter`, `re-exit`, `re-param`, `re-arg`, `re-return`, `re-assign`, `re-keep`, `re-repeat`, `re-ifret`, `re-ifnext`); and `re*, fn, arith` |
| lemma | a proved sequent, applied by `subst` and `wk` (and the lemma rule built on it) |

The cyclic prover uses no program rule, the symbolic execution prover no
lemma and no back-link; `Deriv` and the provers check this for every
derivation they accept.

## Primitive rules (`Kernel`)

`Kernel` implements the rules of Figs. 2–4 of [1] as stated, and
the definitions of the abbreviations of Sect. 3 of [1] (`def`: a formula is
joined by its definition, unfolded once: `!A := A -> FALSE`,
`A /\ B := !(A -> !B)`, `A \/ B := !A -> B`,
`A <-> B := (A -> B) /\ (B -> A)`, `<alpha>A := exists<alpha> s. @s A`,
`[alpha]A := !<alpha>!A`, `forall[alpha] s. A := !exists<alpha> s. !A`,
`forall k. A := !exists k. !A`). The label rules of Fig. 3 of [1] are built into
the normal form of formulas (below). A lemma is applied by `lemma_ax`:
a proved sequent `G => D` closes `Gamma => Delta` if `G eta` is contained
in `Gamma` and `D eta` in `Delta` (`subst` and `wk`). A proved sequent is
registered only by `Deriv.register_lemma`, which checks its proof.

For `if c return` at line `i` of a frame `tau`, the return premise of
`if` is `Gamma, @tau.i c, Q(tau.#) => Q(tau.(i+1)), Delta` (the next line
is not reached), the other premise `Gamma, @tau.i !c, Q(tau.(i+1)) =>
Delta`; the case of `pred-return` for a return at line `i` is
`Gamma, Q(tau.i) => Q(tau.(i+1)), Delta`. The rewrite rules do not refer
to the condition `c`: the values at `tau.#` are those at `tau.i` if
`Q(tau.i)` is in `Gamma` and `Q(tau.(i+1))` in `Delta` (`re-ifret`; in a
countermodel, `tau.i` exists and `tau.(i+1)` does not, so the `if`
returned); the values at `tau.(i+1)` are those at `tau.i` if `Q(tau.i)`
and `Q(tau.(i+1))` are in `Gamma` (`re-ifnext`). `pred-line` gives
`Q(tau.i)` only; the negated condition follows by `if`, whose return
premise closes by `id`.

Positional arguments extend the language: `&n` (n >= 1) is a variable of
every frame. In a frame of a declared procedure with at least n
parameters it is parameter n; otherwise the call sets it to the n-th
argument and the program does not change it (programs cannot name it),
except in a frame of unknown code (an undeclared procedure), where it is
arbitrary at the return. At the return, the n-th argument by reference gets
`&n` of the callee. The rewrite rules follow: `&n` is replaced by parameter n
in a frame of a known procedure; at the entry of a call, `@tau.i.0 &n` is
the n-th argument at `tau.i` whatever the target; after a call whose target
is undeclared or not known, the n-th argument by reference is `@tau.i.# &n`
and the other variables are those at `tau.i` (before, the arguments by
reference were arbitrary after unknown code: now they are named, and only a
contract or an assumption restricts them). The rule `return` no longer
needs a known target. The kernel tests check these replacements.

A rule application (`Kernel.app`) is a private type: it can only be made
by a rule of `Kernel`, which checks the side conditions. It records its
conclusion, and `Deriv` only puts it at a node with that sequent.

## Derived rules (`Derived`)

A derived rule is a *schema*: a rule `C / P1 ... Pn` whose formulas
contain metavariables, namely state and logic variables whose names begin
with `?`, formula metavariables applied to state terms and terms
(`?P(s)`), relation metavariables (`?R`) and sequent-formula
metavariables. `Derived` builds the schema of each rule (for the
families, of each shape that occurs: a word, a number of lemma
alternatives, a membership goal) together with a derivation of `C` from
`P1, ..., Pn` and some leaves, by applying the rules of `Kernel` to the
schematic sequents. `Kernel.make_schema` checks this derivation: every
node is an application of a rule of `Kernel` to the sequent of the node,
every open leaf is a premise `Pi` or a leaf, and only schema variables are
introduced. `subst` and applications of other derived rules are not
allowed in it. `cyclist qda rules` prints the schemas with their
derivations; `cyclist qda prove` checks all schemas of fixed shape before
it starts.

An application of a derived rule in a sequent `S` is an instance made by
`Kernel.apply`: an instantiation `eta` of the metavariables with
`eta(C)` contained in `S`; with the context `K := S` minus `eta(C)`, the
premises are `K, eta(Pi)`, and each leaf `K, eta(Lj)` must be closed by
an axiom (`arith`, a lemma, a membership axiom). The instance is sound:

1. The rules of `Kernel` are sound for every value of a metavariable (a
   formula metavariable stands for an arbitrary set of worlds, a relation
   metavariable for an arbitrary set of words), so the derivation of the
   schema remains a derivation after `eta` (substitution of formulas,
   relations and state terms for metavariables; `eta` must not capture:
   its values contain no schema names and no bound names of normal forms,
   and the bodies of formula metavariables get fresh bound names).
2. Adding the context `K` to every sequent of the derivation gives
   instances of the same rules, since every rule holds for arbitrary
   `Gamma` and `Delta`, provided the eigenvariables stay fresh: those that
   occur only inside the derivation are `?`-names, which `S` does not
   contain; those that occur in premises or leaves are instantiated by
   distinct variables that are not in `S` and not in the other values of
   `eta`. Logic variables are instantiated by rigid terms, as in `subst`.
3. The derivation has no `subst`, so a countermodel of the conclusion
   gives a countermodel of a premise under the same values of the
   variables of `S` (extended by the eigenvariables). Therefore the thread
   pairs of the instance are computed as for every rule (identical thread
   values, `t' < t` and `t' <= t` in the premise).

The derived rules:

* `/\L`, `/\R`, `\/L`, `\/R`, `!L`, `!R`, `<->L`, `<->R`: `def` with
  `->L`, `->R` and `id`.
* `<alpha>L`, `<alpha>R`, `[alpha]L`, `[alpha]R`, `forall-alpha-L/R`,
  `forall-k-L/R` (Fig. 6 of [1]): `def` with the binder rules of Fig. 3 of [1].
  For a word `w` (`<a>L`, `[a]R`, `exists-alpha-L (word)`,
  `forall-alpha-R (word)`), the state is `tau.w` itself: also `in-.-L`,
  `in-a-L` and `in-eps-L`.
* `exists-alpha-R`, `<alpha>R`, `[alpha]L`, `forall-alpha-L` with a
  witness `tau'` whose membership `tau' in tau.alpha` is not in `Gamma`
  but derivable: a cut with it, the first premise a leaf closed by the
  membership axioms (as in the caption of Fig. 3 of [1]).
* `prefix` for a syntactic prefix `tau' = tau.v`: a cut with
  `tau' in tau.v` (a leaf, closed by the membership axioms) and `prefix`.
* The membership axioms: an atom `tau' in tau.alpha` of `Delta` derived by
  `in-eps`, `in-a-R`, `in-.-R`, `in-u-R`, `in-*-R`, `in-any-R`
  from atoms of `Gamma` (one schema per goal and atoms used, with the state
  variables renamed to schema variables).
* The lemma rule: for a proved `G => D1, ..., Dn` and a substitution `eta`
  with `G eta` contained in `Gamma`, the premises `Gamma, Di eta => Delta`
  for the `Di eta` not in `Delta`: `n` cuts, the last premise
  `Gamma => D1 eta, ..., Dn eta, Delta` a leaf closed by `lemma_ax`. A
  `Di eta` that is already in `Gamma` still gives a premise, which is then
  the conclusion itself.
* A cut with a rigid formula whose first premise closes by `arith`
  (`cut_arith` in `Logic`): `cut` and `arith`, two rules of `Kernel`.

## Derived rules with a proof by hand

Two derived rules are in `Kernel`, with this proof:

* `in-eps-L` on every occurrence: with `x in t.eps` (or `t in x.eps`) in
  `Gamma`, where `x` is a state variable not occurring in `t`, `x` is
  replaced by `t` in every other formula. This is one application of
  `in-eps-L` per free occurrence of `x`. A thread value `v` of
  the conclusion continues as `v[t/x]`: under the atom, `x` and `t` denote
  the same word, so both have the same value.
* `re*, fn, arith`: the sequent closes if `H', F => G'` is
  arithmetically valid, where `H` and `G` are rigid formulas of `Gamma`
  and `Delta`, `H'` and `G'` are their normal forms under the rewrite
  rules and `F` are instances `fn(tau.a) = fn(tau.0)` of `fn` for terms of
  `H'` and `G'`. The normal form replaces a basic term `@tau' z` by
  the replacement of the rewrite rule of the row of Fig. 4 of [1] whose requirements
  `Req` are in the sequent (in `Gamma`, and for the return of an `if`
  `Q(tau.(i+1))` in `Delta`), repeatedly (`keep_repl` is that table; every
  replacement refers to an earlier state, Def. 6.1 of [1], so this terminates; a
  budget may stop it early, which only gives fewer replacements). Proof:
  apply `fn` (a symbolic execution rule; `tar(tau) = fn(tau.0)`) for the
  instances `F`; then, for each replacement, the rewrite rule (the
  requirements contain no basic terms, so they stay in the sequent for later
  replacements); this gives a sequent with `H', F` in the antecedent and `G'`
  in the succedent, which closes by `wk` and `arith`. The rule closes a
  leaf, so no thread passes through it. The
  normaliser shares results between formulas of the same sequent (a
  cache keyed by the antecedent and the `Q(tau)` of the succedent, on
  which `keep_repl` only depends).

## Normal form of formulas

Sequents are sets of formulas in the normal form of `Ast.norm_sf`. Every
rule therefore also relies on these equivalences, which hold in every
structure: the label rules of Fig. 3 of [1] and the distribution of labels over
binder-free formulas (Def. 6.4 of [1]: `@tau` is pushed to the basic terms, with
`@tau @tau' t = @tau' t`); renaming of bound variables (canonical names);
and simplifications that evaluate constant arithmetic and comparisons,
`t <= t`, `t == t` (true), `t < t` (false), orient equations, remove `TRUE`
and `FALSE` from connectives, remove double negation, and read a written
array position (`f[t := v][t] = v`, and `f[n := v][m] = f[m]` for distinct
numerals). A metavariable is opaque: a formula that contains one is not
distributed.

## What is trusted

The soundness of a proof rests on: the primitive rules and the two rules
with a proof by hand in `Kernel`; the checking and instantiation of
schemas (`make_schema`, `apply`); the normal form (`Ast.norm_sf`) and
substitution; `Deriv` (derivations and their conversion to Cyclist
proofs, lemma registration); the arithmetic oracle (`Smt`, Z3); and the
soundness check of Cyclist. Beyond the implementation, the input may add
trusted premises: the axioms of its relations (asserted in every query of
the oracle that mentions a relation) and its assumptions (registered as
lemmas without proof, `Kernel.assume_lemma`, listed in
`Kernel.assumptions`). A result is relative to them. `Derived` and the provers (`Symex`, `Logic`,
`Plan`) are not trusted: they can only make derivations from applications
of `Kernel`.

`dune test src/qda` runs tests of the kernel: the schemas are checked, and
unsound schemas, derivations and instances (among them the lemma rule
without the premise of a conclusion already in `Gamma`, an error found
before) are rejected.

## The arithmetic oracle

`arith` is decided by Z3 (`Smt`): rigid formulas with integer arrays per
state and variable, `fn` per state, and `Perm` with the axioms of App. C of
[1]. A query that Z3 does not decide within the limit counts as not valid,
which is safe.
