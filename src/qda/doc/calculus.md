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
| program | Fig. 4 of [1] (see [Program rules](#program-rules)) with the rules for the implicit repeat (see [The implicit repeat](#the-implicit-repeat)); and `re*, arith` |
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

The rules of Fig. 3 of [1] with a condition on `Q`: `subst` (Fig. 2)
requires `Q(eta(sigma))` in the antecedent of the conclusion for every
state variable `sigma` of the premise that `eta` maps to a state term other
than a state variable; `lemma_ax` (a lemma under `subst` and `wk`) has the
same condition; `in-.-L` and `in-*-L` require `Q(tau')`; `exists-alpha-L`
adds `tau' in tau.alpha` and `@tau' phi` for the fresh `tau'`, and `Q-var`
adds `Q(sigma)` for a state variable `sigma` (the derived binder rules
apply it after `exists-alpha-L`).

## Program rules

The program enters the rules through `&tar` and the program itself: the
side conditions `F[i] = ...` and `param G_k = x` of Fig. 4 of [1] are
read from the program, for the procedure `F` with `@tau &tar == F` in the
antecedent. `&tar` occurs in formulas only as `&tar == F` or `&tar != F`
for a procedure `F` (the parser accepts nothing else); `tar(tau)` is the
term `@tau &tar`, and internally every procedure is a number.

`Theta_F(tau.i)` is `Q(tau.i)` and `@tau &tar == F`. The rules of Fig. 4
of [1], with their row in the figure:

| Rule | Fig. 4 of [1] | `Kernel` |
|---|---|---|
| `root` | forward | `root` |
| `frame` | forward | `step_forward` (`@tau &tar == G` and `Q(tau)` give `Q(tau.0)`) |
| `return` | forward | `step_forward` (`Q(tau.i.#)` gives `Q(tau.(i+1))`) |
| `assign` | forward | `step_forward` |
| `tar` | forward | `step_forward` (`Theta_F(tau.i)`, `F[i] = call G` give `@tau.i &tar == G`) |
| `tar-Q` | forward | `tar_q` |
| `pred-line` | backward | `pred` |
| `pred-frame` | backward | `pred_frame` |
| `pred-call` | backward | `pred` |
| `if` | branching | `if_` |
| `in-any-L` (`∈•L`) | branching | `mem_any_l` |
| `pred-return` | branching | `pred_return` |
| `no-child`, `no-call`, `no-line` | closing | `closing` |
| `re-param`, `re-arg`, `re-return`, `re-keep`, `re-assign`, `re-ifnext`, `re-ret` | rewrite rules | `keep_repl` (inside `re*, arith`) |

For `if c return` at line `i` of a frame `tau`, the return premise of
`if` is `Gamma, @tau.i c, Q(tau.#) => Q(tau.(i+1)), Delta` (the next line
is not reached), the other premise `Gamma, @tau.i !c, Q(tau.(i+1)) =>
Delta`. `pred-return` at line `i` has the premises `Gamma, Q(tau.(i+1))
=> Delta` and, if line `i` is an if, `Gamma => Q(tau.(i+1)), Delta`; for
any other line its second premise is closed by the description rules
(Fig. 5 of [1]), so it is left out. `done` is `if TRUE return`. The
rewrite rules do not refer to the condition `c`: the values at `tau.#`
are those at `tau.i` if `Q(tau.i)` and `Q(tau.#)` are in `Gamma` and
`Q(tau.(i+1))` in `Delta` (`re-ret`); the values at `tau.(i+1)` are those
at `tau.i` if `Q(tau.i)` and `Q(tau.(i+1))` are in `Gamma` (`re-ifnext`).
`pred-line` gives `Q(tau.i)` only; the negated condition follows by `if`,
whose return premise closes by `id`.

## The implicit repeat

The programs of [1] end every body with `end` (`F[n] = end`). Here a body
of `n` lines has the implicit statement `repeat` at line `n` instead: a
body that is not to loop ends with `done` (`if TRUE return`), so line `n`
is not reached. This is not in [1]; the rules for it are:

| Rule | Requirements | Adds |
|---|---|---|
| `repeat` (forward) | `Theta_F(tau.n)` | `Q(tau.$)`, `@tau.$ &tar == F` |
| `exit` (forward) | `Q(tau.$.#)` | `Q(tau.#)` |
| `pred-iter` (backward) | `Q(tau.$)`, `@tau &tar == F` | `Q(tau.n)` |
| `pred-exit` (backward) | `Q(tau.#)`, `Q(tau.$)` | `Q(tau.$.#)` |
| `re-iter` | `Q(tau.$)` | `@tau.$.0 z ~> @tau.$ z` |
| `re-exit` | `Q(tau.$.#)` | `@tau.# z ~> @tau.$.# z` |
| `re-repeat` | `Theta_F(tau.n)` | `@tau.$ z ~> @tau.n z` |

The iteration `tau.$` is a frame of `F` again (its line `0` is `tau.$.0`),
and the frame `tau` returns when the iteration returns. The other rules
change at the line `n`: `no-line` closes `Theta_F(tau.i), Q(tau.(i+1))`
for `i >= n` (the line after the repeat), `in-any-L` has the letters `0,
..., n, $, #`, and `pred-return` and `re-ret` are applied at lines `i <
n` only.

An extern procedure `extern G(p1, ..., pm)` (unknown code) has the
descriptions `param G_k = p_k` but none of its body (App. L of [1]: a
procedure without description). So `re-param`, `re-arg` and `re-return`
apply at its calls as at the calls of any procedure, while no program rule
applies in its frames (`@tau &tar == G` gives no procedure with a body).
The kernel tests check these replacements.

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
* `re*, arith`: the sequent closes if `H' => G'` is
  arithmetically valid, where `H` and `G` are rigid formulas of `Gamma`
  and `Delta`, and `H'` and `G'` are their normal forms under the rewrite
  rules. The normal form replaces a basic term `@tau' z` by
  the replacement of the rewrite rule of the row of Fig. 4 of [1] whose requirements
  `Req` are in the sequent (in `Gamma`, and for `re-ret`
  `Q(tau.(i+1))` in `Delta`), repeatedly (`keep_repl` is that table; every
  replacement refers to an earlier state, Def. 6.1 of [1], so this terminates; a
  budget may stop it early, which only gives fewer replacements). Proof:
  for each replacement, apply the rewrite rule (the requirements contain no
  basic terms, so they stay in the sequent for later replacements); this
  gives a sequent with `H'` in the antecedent and `G'` in the succedent,
  which closes by `wk` and `arith`. The rule closes a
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
state and variable, an integer `@tau &tar` per state, and `Perm` with the axioms of App. C of
[1]. A query that Z3 does not decide within the limit counts as not valid,
which is safe.
