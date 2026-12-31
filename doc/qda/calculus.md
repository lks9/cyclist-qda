# The Calculus as Implemented

References refer to [README.md](README.md#references). Rule
names, figures, definitions, sections, tables and appendices are those of
Grätz 2027.

---

## Table of Contents

* [Sequents & Thread Values](#sequents--thread-values)
* [Rule Kinds & Layer Separation](#rule-kinds--layer-separation)
* [Primitive Rules (`Kernel`)](#primitive-rules-kernel)
  * [Core Logical & Membership Rules](#core-logical--membership-rules)
  * [The Relation `∘` (`inner`)](#the-relation--inner)
  * [Calculus Extensions (`in-any*`, `use_proved`)](#calculus-extensions-in-any-use_proved)
* [Program Rules](#program-rules)
  * [The Letters `$` and `#`](#the-letters--and-)
  * [Rule Mapping (Fig. 2)](#rule-mapping-fig-2)
  * [Integer Operations (Extension)](#integer-operations-extension)
  * [The End](#the-end)
  * [The `repeat` Statement](#the-repeat-statement)
* [Derived Rules (`Derived`)](#derived-rules-derived)
  * [Schema Checking & Instantiation](#schema-checking--instantiation)
  * [List of Derived Rules](#list-of-derived-rules)
  * [Derived Rules Proved by Hand](#derived-rules-proved-by-hand)
* [Normal Form of Formulas](#normal-form-of-formulas)
* [Trust & the Arithmetic Oracle](#trust--the-arithmetic-oracle)

---

## Sequents & Thread Values

A sequent `Gamma => Delta` (Def. 4.3) consists of sets of
labeled formulas `@tau phi` and membership atoms `tau' in tau.alpha`. Formulas
are maintained in a normal form: binder-free labeled formulas are distributed
into rigid formulas (Def. 4.4; the label rules are invertible), as are
`@tau t` and `@tau phi` below a binder, bound variables receive canonical
names, and constants are folded. `Q(tau)` is
defined as `@tau exists<eps> s. TRUE`.

**Thread values** (Def. 4.8) are the rigid terms `t` with
`0 <= t` in `Gamma` together with the membership atoms `tau' in tau.alpha*` in
`Gamma`. These serve as the tags of the Cyclist sequent: each rule application
records the pairs of thread values between conclusion and premise that
continue a thread, as well as those that progress (`t' < t` in the premise, or
`in-*-L`).

---

## Rule Kinds & Layer Separation

Every rule application carries a kind that enforces strict separation between
the two proving layers:

| Kind | Rules |
| :--- | :--- |
| **logical** | Fig. 1 (`id`, `wk`, `subst`, `cut`, `->L`, `->R`, `arith`, membership rules including `in-eps-L` and `prefix`, label and binder rules), abbreviation definitions, and derived rules built solely from them. |
| **program** | The other rules of Fig. 2 (see [Program Rules](#program-rules)), including at a `repeat` (see [The `repeat` Statement](#the-repeat-statement)); `re*, arith`; and any derived rule whose derivation uses a program rule. |
| **lemma** | A proved sequent (`Kernel.lemma`), its instances by `subst` and `wk` (`Deriv.lemma`), and the derived lemma rule built on it. While an assertion is proved, only a lemma that rests on what it names after `by`. |

* The **cyclic prover** uses no `program` rule.
* The **symbolic execution prover** (`Symex_prover`) uses no `lemma`
  application and no back-link.
* A program rule in a cyclic proof would not affect soundness, as the
  program rules are sound. `Lemmas.register` prints a warning for it, and the
  test suite fails on it.

---

## Primitive Rules (`Kernel`)

### Core Logical & Membership Rules

`Kernel` implements the rules of Figs. 1–2 as stated, together
with the abbreviation definitions of Sect. 3 (`def`: a formula
is joined by its definition, unfolded once):

```text
!A           :=  A -> FALSE
A /\ B       :=  !(A -> !B)
A \/ B       :=  !A -> B
A <-> B      :=  (A -> B) /\ (B -> A)
<alpha>A     :=  exists<alpha> s. @s A
[alpha]A     :=  !<alpha>!A
forall[alpha] s. A  :=  !exists<alpha> s. !A
forall k. A  :=  !exists k. !A
```

* **Built-in label rules:** The label rules of Fig. 1 are built
  into the formula normal form (see [Normal Form of
  Formulas](#normal-form-of-formulas)).
* **Lemmas (`Kernel.lemma`):** A proved sequent `G => D` is an axiom for
  `G => D` only. `Deriv.lemma` derives an instance in `Gamma => Delta`, with
  `G eta` in `Gamma` and `D eta` in `Delta`, by `wk` (adding `Q(sigma)` for
  the condition of `subst`), `subst` and `wk`. Proved sequents are registered
  only through `Kernel.Derivation.register_lemma`, which checks their proofs.
* **Rules with `Q` conditions (Fig. 1):**
  * `subst` (Fig. 1) requires `Q(eta(sigma))` in the antecedent of the
    conclusion for every state variable `sigma` of the premise mapped by
    `eta` to a state term other than a state variable.
  * `in-.-L` and `in-*-L` require `Q(tau')`.
  * `exists-alpha-L` introduces `tau' in tau.alpha` and `@tau' phi` for a
    fresh `tau'`, while `Q-var` introduces `Q(sigma)` for a state variable
    `sigma` (the derived binder rules apply it after `exists-alpha-L`).
* **Nominals (`Kernel.nom`):** The nominal `sigma` (written `&state == sigma`)
  is `Nom` in `Ast`; the rewrite `@tau tau' ~> tau' in tau.eps`
  (`nom`, Fig. 1) is implemented by `Kernel.nom` on either side
  of a sequent.
* **Word structure rules:** `parent`, `free`, `free-eps`, and `cancel` of
  Fig. 1 (encoding that states are words and every non-`eps`
  state has a parent) are implemented as `Kernel.parent` (premises
  `tau in eps.eps`, and `Q(mu), tau in mu.any` for fresh `mu`), `Kernel.free`
  (axiom for `tau.a in tau'.b.eps` with letters `a != b` of `Σ = ℕ ∪ {$, #}`,
  and for `tau.a in eps.eps`), and `Kernel.cancel`.

---

### The Relation `∘` (`inner`)

`u.inner` denotes `{u.i | i ∈ ℕ}`, the numbered lines of one iteration:
not `$` (the next iteration) nor `#` (out of the frame). Its rules are
`in-inner-R` (Fig. 1, logical) and `in-inner-L` (Fig. 2, given `Q(tau')`,
`Q(tau)` and `@tau &tar == F`):

```text
Gamma, tau' in tau.0 => Delta   ...   Gamma, tau' in tau.(n_F - 1) => Delta
--------------------------------------------------------------------------- in-inner-L
Gamma, tau' in tau.inner => Delta

Gamma => tau' in tau.i, Delta
-------------------------------- in-inner-R  (i a number)
Gamma => tau' in tau.inner, Delta
```

Like `any`, `inner` gives one formula for the frames of every procedure
(used by `onlyKnownCalls` in `examples/qda/interactive/atm/atm.qda.md`).

---

### Calculus Extensions (`in-any*`, `use_proved`)

#### Transitivity of `any*` (`in-any*`)

`Kernel.mem_any_star` extends Grätz 2027: a state below a state below `tau` is
below `tau`, for every relation `alpha`:

```text
Gamma, tau' in tau.alpha, sigma in tau'.(any*), sigma in tau.(any*) => Delta
-------------------------------------------------------------------------- in-any*  (Q(sigma) in Gamma)
Gamma, tau' in tau.alpha, sigma in tau'.(any*) => Delta
```

* **Soundness:** Memberships are about words: `tau' = tau.w` for a word `w`
  of `alpha` and `sigma = tau'.v`, so `sigma = tau.w.v`, and every word is in
  `any*`.
* **Admissibility in the cyclic calculus:** With `Q(sigma)`, `Q(tau')` follows
  (`prefix`), and the left membership rules decompose `tau' in tau.alpha` by
  the structure of `alpha` (`in-eps-L`, `in-empty-L`, `in-a-L`,
  `in-.-L`, `in-u-L`; for a star, `in-*-L` with a back-link from
  `mu in tau.beta`, `tau' in mu.beta*` to the conclusion at `mu`). Each case
  gives `tau' in tau.(any*)` by the right rules (`in-any-R`, `in-*-R`); then
  `sigma in tau.(any*)` by `in-.-R` with `tau'` and `in-*-R` (the
  transitivity of `any*`, again a cycle over `in-*-L`).
* **Why primitive:** The rule only spares these cycles, which a finite
  derived-rule schema cannot hold: `Kernel.make_schema` has no buds, and a
  back-link via `subst` is not sound under the context of an instance.
* **Use:** Currently unused by the provers, as hypotheses about the frames
  below are derived at frames that are words below (see
  [strategy.md](strategy.md#hypotheses-about-the-frames-below)).

#### Modular Composition (`use_proved`)

When an input file reads another file via `use_proved`:

* A formula of the read file means here what it meant in its own proof: a
  plain name is a program variable in every file, an abbreviation `\N` has
  one definition among the files read together, its body uses only its
  parameters (so a binder around a use binds only what the arguments name),
  and only a predicate of the read file (a predicate over its arguments
  without a definition there) may get its definition from the input file,
  by a formula about its arguments alone.
* An assumption `A` of the read file that the input file proves by
  `assert A;` is an **assertion** (proof obligation) of the input file, as
  an assumption `A := &tar == G && ... -> ...` about a procedure `G` that is
  `extern` in its program and has a body in the program of the input file,
  or an assumption about a predicate that the input file defines.
* Each assertion `B -> psi` (or `psi`) that is read, of the read file or of
  a file that it reads, becomes an assumption `B && R -> psi`, with
  `R := exists<0> e. [any*] A` (`e` not free in `A`), or `R := <0> A` for a
  closed `A` (about numbers and predicates only: it holds at a frame iff `A`
  holds), for each such `A` that the proof of the assertion rests on (that
  its `by` names give, directly or through assertions of these files).
* **Soundness:** The read file proves `B -> psi` at every state of every
  execution in which `A` holds at every state, for every program that agrees
  with its own on the procedures with a body there (for a closed `A`: for
  every meaning of the predicates that satisfies `A`, in particular
  that of the definitions of the input file if `A` holds). Let `B && R` hold at `w`
  in an execution of the input file's program. By `R`, `w` is a frame, of
  `F` say, and `A` holds at `w` and at every state below it. The main
  statement `call F(...)` with the values at the entry of `w` as input
  (an assertion holds for every main statement and input, deviation (1) of
  App. F; `repeat` acts like a call of `F`) gives a copy of the execution
  below `w` with `w` as the root. `A` holds at all its states, so `B -> psi`
  holds at its root, and so at `w`: a formula at `w` talks only about the
  states below `w`. This does not depend on how the read file was proved.
* **Cycles:** The input file proves `A` itself, for its body of `G`. Where
  that proof uses an assertion of the read file, it has `R` to discharge, and
  a cycle through them needs progress, which Cyclist checks (see
  [strategy.md](strategy.md#body-specifications--callbacks)).

---

## Program Rules

The program enters the calculus through `&tar` and the side conditions
`F[i] = ...` and `param G_k = x` of Fig. 2, read from the
program for the procedure `F` with `@tau &tar == F` in the antecedent
(deviation (1) of App. F: no procedure descriptions, so the
description rules of Fig. 3 are not needed).

* `&tar` appears in formulas only in `&tar == F` or `&tar != F` for a
  procedure `F` (the parser accepts nothing else); `tar(tau)` denotes
  `@tau &tar`, and internally each procedure is a number.
* A body of `n` lines `F[0], ..., F[n-1]` has `F[n] = end`, so `End_F(n)`
  holds for the procedure of a frame.
* `Theta_F(tau.i)` abbreviates `Q(tau.i)` and `@tau &tar == F`.

---

### The Letters `$` and `#`

As in Def. 2.3, `Σ = ℕ ∪ {$, #}`: `tau.$` is the state of the `repeat` of
the frame `tau`, and `tau.#` its return state. Both are letters, with the
rules `in-a-L` and `in-a-R`; `free` separates them from each other and from
every number. A procedure that ends with `repeat` has no state at the line
`n_F - 1` of the `repeat` (`no-line` closes it), and one that ends with the
end has no state `tau.$` (`no-rep`).

---

### Rule Mapping (Fig. 2)

| Rule | Category in Fig. 2 | `Kernel` Function & Notes |
| :--- | :--- | :--- |
| `root` | Symbolic execution | `root` |
| `frame` | Symbolic execution | `step_forward` (`@tau &tar == G` and `Q(tau)` give `Q(tau.0)`) |
| `return` | Symbolic execution | `return_` (`Theta_F(tau.i)` and `Q(tau.i.#)` give `Q(tau.i+)`) |
| `step` | Symbolic execution | `step_forward` (an assignment or the end, then `Q(tau.#)`) |
| `tar` | Symbolic execution | `step_forward` (`Theta_F(tau.i)` and `F[i] = call G` give `@tau.i &tar == G`) |
| `tar-rep` | Symbolic execution | `step_forward` (`Theta_F(tau.$)` gives `@tau.$ &tar == F`) |
| `tar-Q` | Symbolic execution | `tar_q` |
| `pred-line` | Symbolic execution | `pred_line` (`Theta_F(tau.b)` gives `Q(tau.i)` for the line `i` before `b`, neither a `repeat` nor the end) |
| `pred-frame` | Symbolic execution | `pred_frame` |
| `pred-call` | Symbolic execution | `pred_call` (`Theta_F(tau.i)`, `Q(tau.i.0)` and `Q(tau.i+)` give `Q(tau.i.#)`) |
| `if` | Branching | `if_` (`Q(tau.#)` in the first premise) |
| `in-any-L` (`∈•L`) | Branching | `mem_any_l` (letters `0, ..., n_F - 1, $, #`) |
| `in-inner-L` (`∈∘L`) | Branching | `mem_inner_l` (letters `0, ..., n_F - 1`) |
| `pred-return` | Branching | `pred_return` |
| `no-child`, `no-call`, `no-line`, `no-rep` | Closing | `closing` |
| `re-param`, `re-arg`, `re-return`, `re-keep`, `re-assign`, `re-ifnext`, `re-ret`, `re-end`, `re-rep`, `re-rep-ret` | Rewrite rules | `keep_repl` (inside `re*, arith`) |

#### Implementation Notes on Program Rules

* **`if c return`:** Takes a quantifier-free condition `c` (deviation (2) of
  App. F) with `C := @tau.i c`. Its premises are
  `Gamma, Lambda, C, Q(tau.#) => Q(tau.i+), Delta` and
  `Gamma, Lambda, !C, Q(tau.i+) => Delta`. `pred-line` yields `Q(tau.i)`
  alone; the negated condition follows via `if` (whose first premise closes
  by `id`).
* **`pred-return`:** The first premise adds `Q(tau.i+)`; the second, with
  `Q(tau.i+)` in the succedent, exists only when `F[i]` is an `if` (in
  Fig. 2 it has `F[i] = ifret`, false for any other line, read from the
  program).
* **`no-child`, `no-call`, `no-line`:** Only the forms of Fig. 2, for
  `tau' in rho.any` and `tau' in rho.inner`; `no-line` closes `Q(tau.j)`
  with `j >= n_F` or `F[j] = repeat`. `no-call` does not apply at the root,
  as the main statement is not read (deviation (1) of App. F). For
  `Q(rho.a)`, the prover derives `rho.a in rho.any` first (a `cut`, then
  `in-any-R`, `in-a-R` and `tau in tau`).
* **Rewrite rules:** Do not refer to the condition `c`. `re-ret` replaces
  `@tau.# y` by `@tau.i y` when `F[i]` is an `if`, `Q(tau.i)` and
  `Q(tau.#)` are in `Gamma` and `Q(tau.i+)` is in `Delta`; `re-ifnext`
  replaces `@tau.i+ y` by `@tau.i y`.

---

### Integer Operations (Extension)

Formulas and programs may use `t * t'`, `t / t'`, `t % t'`, `abs(t)`, and
`phi ? t : t'` without adding new calculus rules: they map directly to `*`,
`div`, `mod`, `abs`, and `ite` of the SMT-LIB theory of integers, which the
arithmetic oracle (`Smt`, the rule `arith`) gets unchanged.

* **Euclidean division:** `t = t' * (t / t') + t % t'` and
  `0 <= t % t' < |t'|` for `t' != 0`. For `t' = 0`, `t / t'` and `t % t'`
  are some unspecified function of `t` (so a sequent is valid only if it
  holds for every such function; `Exec` evaluates both to `0`).
* **Nonlinearity:** Products of variables produce nonlinear SMT queries that
  Z3 may not decide within its resource limit (`--rlimit`).

---

### The End

As in Def. 2.2, a body that does not end with `repeat` ends with the end, an
implicit line of its own after the last statement, also after a call and in
an empty body; the parser adds it, and it cannot be written (the trusted
kernel relies on this, `Program.proc`). So `n_F >= 1`, and the last line is
a `repeat` or the end. At the end, `step` gives `Q(tau.#)`, and `re-end`
gives `@tau.# z ~> @tau.i z` for every variable `z` (`keep_repl`).

---

### The `repeat` Statement

A procedure `F` of `n` lines may end with `F[n-1] = repeat` (only as its last
line). The `repeat` is executed in the state `tau.$`, not `tau.(n-1)`; the
next iteration starts at its first line with all values, and when it
returns, the frame returns with all its values. The rules of Fig. 2 for a
`repeat`:

| Rule | Behavior at `F[n-1] = repeat` |
| :--- | :--- |
| `step`, `return` after line `n-2` | Give `Q(tau.$)`. |
| `tar-rep` | `Theta_F(tau.$)` derives `@tau.$ &tar == F`. |
| `pred-call`, `return` | As at a call, at `tau.$`, with the next state `tau.#`. |
| `re-rep` | `@tau.$.0 z ~> @tau.$ z` for every variable `z`. |
| `re-rep-ret` | `@tau.# z ~> @tau.$.# z` for every variable `z`. |
| `no-line` | Closes `Q(tau.(n-1))`. |

* **Iterations:** The iterations of a frame `tau` are thus `tau.$*`, where
  `tau.$` is the frame of the `repeat` (a frame of `F` again) and `tau`'s
  return is that of its last iteration.
* **Semantics:** `Exec` follows Table 1.
* **`extern` procedures:** For `extern G(p1, ..., pm)` (unknown code), the
  descriptions `param G_k = p_k` are known but none of its body (App. F: a
  procedure without description). So `re-param`, `re-arg`, and `re-return`
  apply at calls to `G` as at the calls of any procedure, while
  no program rule that reads a line applies in its frames.
* **Tests:** The kernel tests check the rules of Fig. 2 at a `repeat`, an
  `if`, a call and the end, that `free` separates `$`, `#` and the numbers,
  and the replacements at the calls of `extern` procedures.

---

## Derived Rules (`Derived`)

### Schema Checking & Instantiation

A derived rule is a *schema* `C / P1 ... Pn` over metavariables:
`?`-prefixed state and logic variables, formula metavariables applied to
state terms and terms (`?P(s)`), relation metavariables (`?R`), and
sequent-formula metavariables.

* **Build-time verification (`Kernel.make_schema`):** `Derived` constructs
  each schema (for rule families, one per shape that occurs—a word, a number
  of lemma alternatives, a membership goal) along with a derivation of `C`
  from `P1, ..., Pn` and some leaves, by applying `Kernel` rules to the
  schematic sequents. `Kernel.make_schema` checks that every node is an
  application of a `Kernel` rule to the sequent of the node, every open leaf
  is a premise `Pi` or a leaf, and only schema variables are introduced;
  `subst`, lemmas, and applications of other derived rules are not allowed.
  Q-var is applied only to an eigenvariable of a rule above it, which every
  instance maps to a variable (Q-var holds for a variable, not for a state
  term such as `eps.0.3`).
  A schema whose derivation uses a program rule is a program rule itself,
  so the cyclic prover cannot use it. (`cyclist qda rules` prints all
  schemas with their derivations; `cyclist qda prove` checks the schemas of
  fixed shape at startup.)
* **Instantiation (`Kernel.apply`):** To apply a schema to a sequent `S`
  under an instantiation `eta` of the metavariables with `eta(C)` contained
  in `S` and the context `K := S` minus `eta(C)`, `Kernel.apply` produces the
  premises `K, eta(Pi)` and requires each leaf `K, eta(Lj)` to close by an
  axiom (`arith`, a lemma, or a membership axiom).

**Why an instance is sound:**

1. **Metavariables:** `Kernel` rules are sound for every value of a
   metavariable, except Q-var, which is sound for a variable only and so is
   applied to eigenvariables only (a formula metavariable stands for an arbitrary set of
   worlds, a relation metavariable for an arbitrary set of words), so the
   derivation of the schema remains a derivation after `eta`. `eta` must not
   capture: its values contain no schema names and no bound names of normal
   forms, and the bodies of formula metavariables get fresh bound names.
2. **Context:** Adding `K` to every sequent of the derivation gives instances
   of the same rules, since every rule holds for arbitrary `Gamma` and
   `Delta`, provided the eigenvariables stay fresh: those that occur only
   inside the derivation are `?`-names, which `S` does not contain; those
   that occur in premises or leaves are instantiated by distinct variables
   that are not in `S` and not in the other values of `eta`. Logic variables
   are instantiated by rigid terms, as in `subst`.
3. **Threads:** The derivation has no `subst`, so a countermodel of the
   conclusion gives a countermodel of a premise under the same values of the
   variables of `S` (extended by the eigenvariables). Therefore thread pairs
   are computed as for primitive rules (identical thread values, `t' < t` and
   `t' <= t` in the premise).

### List of Derived Rules

* **Propositional rules:** `/\L`, `/\R`, `\/L`, `\/R`, `!L`, `!R`, `<->L`,
  `<->R`, by `def` with `->L`, `->R`, and `id`. With one premise, if `A` or `B`
  is known (true on the left, false on the right): `->L1`, `->L2`, `\/L1`,
  `\/L2`, `/\R1`, `/\R2`; for example `A, A -> B => ` from `A, B => `.
* **Modal & quantifier rules:** `<alpha>L`, `<alpha>R`, `[alpha]L`,
  `[alpha]R`, `forall-alpha-L/R`, `forall-k-L/R` (Fig. 6), by
  `def` with the binder rules of Fig. 1. For a word `w` (`<a>L`,
  `[a]R`, `exists-alpha-L (word)`, `forall-alpha-R (word)`), the state is
  `tau.w` itself: `in-.-L`, `in-a-L`, and `in-eps-L` are used too.
* **Witnessed modalities:** `exists-alpha-R`, `<alpha>R`, `[alpha]L`, and
  `forall-alpha-L` with a witness `tau'` whose membership `tau' in tau.alpha`
  is not in `Gamma` but derivable: a cut with it, the first premise a leaf
  closed by the membership axioms (as in the caption of Fig. 1).
* **One-point (`one_point`):** `forall k. (G -> P)` in `Gamma`, also with
  further quantifiers `forall k'.` before `G -> P`, where the guard `G`, or
  a conjunct of it, is `t == k` (`k` not in `t`) at `tau`, or at the end of
  a word `w` (`<w>(t == k)`): the instance with the only value `G` allows,
  `t` at `tau` or at `tau.w`, as a word reaches one state (`forall-k-L`).
  The instance is equivalent to the formula.
* **Quantifiers over values moved inward (`inward`, `inward_tac`):** for a
  formula `forall ks. phi` in `Gamma` with value quantifiers, its next form:
  a modality or binder of `l.alpha` in `phi` at its state `tau.l`, if that
  is known (one of `alpha` at `tau.l`, now under the quantifiers); a rigid
  antecedent moved into a box (`G -> [r]C` is `[r](G -> C)`); the
  quantifiers moved under a box (`forall ks. [r]C` is `[r] forall ks. C`,
  as the values are the same at every state). `inward_tac` derives the new
  form from the old by taking both apart with the rules above; symbolic
  execution uses it as a cut whose first premise is that derivation (not a
  schema, as derived rules do not nest in schemas), and then drops the old
  form (`wk`), as the two are equivalent.
* **Syntactic prefix:** For a syntactic prefix `tau' = tau.v`, a cut with
  `tau' in tau.v` (a leaf closed by the membership axioms) and `prefix`.
* **Membership axioms:** An atom `tau' in tau.alpha` of `Delta` derived from
  atoms of `Gamma` by `in-eps`, `in-a-R`, `in-.-R`, `in-u-R`, `in-*-R`,
  `in-any-R` and `in-inner-R` (one schema per goal and atoms used, with the
  state variables renamed to schema variables).
* **Lemma rule:** For a proved lemma `G => D1, ..., Dn` and a substitution
  `eta` with `G eta` contained in `Gamma`, the premises `Gamma, Di eta =>
  Delta` for each `Di eta` not in `Delta`: `n` cuts, the last premise
  `Gamma => D1 eta, ..., Dn eta, Delta` closed by `Deriv.lemma`. A
  `Di eta` already in `Gamma` still gives a premise, which is then the
  conclusion itself.
* **Arithmetic cut (`cut_arith` in `Proof_helpers`):** A cut with a rigid
  formula whose first premise closes by `arith`: `cut` and `arith`, two rules
  of `Kernel`.

### Derived Rules Proved by Hand

Two derived rules live directly in `Kernel` with a proof by hand:

1. **`in-eps-L` on every occurrence:** Given `x in t.eps` (or `t in x.eps`)
   in `Gamma`, where `x` is a state variable not occurring in `t`, `x` is
   replaced by `t` in every other formula: one application of `in-eps-L` per
   free occurrence of `x`. Each thread value `v` of the conclusion continues
   as `v[t/x]`: under the atom, `x` and `t` denote the same word, so both have
   the same value.
2. **`re*, arith`:** Closes a sequent when `H' => G'` is arithmetically
   valid, where `H` and `G` are rigid formulas of `Gamma` and `Delta`, and
   `H'` and `G'` are their normal forms under the rewrite rules.
   * *Normal form:* A basic term `@tau' z` is replaced by the replacement of
     the rewrite rule of the row of Fig. 2 whose requirements
     `Req` are in the sequent (in `Gamma`, and for `re-ret` `Q(tau.(i+1))` in
     `Delta`), repeatedly (`keep_repl` is that table). Every replacement
     refers to an earlier state (Def. 4.1), so this terminates.
   * *Proof:* For each replacement, apply the rewrite rule (the requirements
     contain no basic terms, so they stay in the sequent for later
     replacements). This gives a sequent with `H'` in the antecedent and `G'`
     in the succedent, which closes by `wk` and `arith`. Since the rule
     closes a leaf, no thread passes through it.
   * *Cache:* The normalizer shares results between formulas of the same
     sequent (keyed by the antecedent and the `Q(tau)` of the succedent, on
     which `keep_repl` only depends).

---

## Normal Form of Formulas

Sequents store formulas normalized by `Ast.norm_sf`. Every rule therefore
also relies on the following equivalences, which hold in every structure:

* **Label distribution:** The label rules of Fig. 1 and the
  distribution of `@tau` over binder-free formulas down to basic terms
  (Def. 4.4, with `@tau @tau' t = @tau' t`). Below a binder, a term
  `@tau t` and a formula `@tau phi` with `t`, `phi` binder-free are
  distributed as well (an extension of Def. 4.4: their value does not depend
  on the state), so the normal form is unique also there. A metavariable is
  opaque: a formula that contains one is not distributed.
* **Canonical bound variables:** Renaming of bound variables to canonical
  names, before the simplifications below, so that the orientation of an
  equation does not depend on the names the bound variables had.
* **Constant folding & simplifications:** Evaluation of constant arithmetic
  and comparisons (`t <= t`, `t == t` to `TRUE`; `t < t` to `FALSE`),
  equation orientation, removal of `TRUE` and `FALSE` from connectives,
  double-negation elimination, and reading a written array position
  (`f[t := v][t] = v`, and `f[n := v][m] = f[m]` for distinct numerals).

---

## Trust & the Arithmetic Oracle

### What Is Trusted

Soundness rests on:

* `Kernel`: the primitive rules, the two rules proved by hand, schema
  checking and instantiation (`make_schema`, `apply`), and derivations
  (`Kernel.Derivation`). A rule application (`Kernel.app`) is a private type:
  it can only be made by a rule of `Kernel`, which checks the side
  conditions. A derivation is a private type, too: a node is only made by
  `rule`, which checks that the application is made for the node's sequent
  and that its premises are the sequents of the children. `check` converts a
  derivation to a Cyclist proof, and a lemma is registered only with a
  derivation that passes it.
* `Ast.norm_sf` (formula normal form) and substitution.
* `Smt` (the translation to Z3, with the instances of the axioms of `Perm`),
  Z3, and Cyclist's soundness checker.

Modularity (`use_proved`, `cyclist qda link`, `cyclist qda run`) adds to
these:

* `Parse`: the formulas of the files read as assumptions `B && R -> psi`
  (the hypotheses `R` by what an assertion rests on, `rests_on`), the
  obligations `assert NAME;`, and the checks that make a formula read
  mean what it meant in its own proof (unique names, one definition of an
  abbreviation, one declaration of a predicate, the definition of a
  predicate about its arguments alone), see
  [Modular Composition](#modular-composition-use_proved); the loading of
  the programs of a file and of the files it reads as one program, each
  file once, so that a procedure has one body and the same parameters in
  all (`program_of_texts`, also for several `program` statements and for
  the files linked); and the checksum of a file (`file_sum`: its
  formulas, its program with its includes, and the files it reads).
* The `by` lists given to the kernel (`Kernel.proving`, set by
  `Prove.prove_goal`): the kernel then applies only lemmas that rest on
  the assertion being proved and the assumptions and assertions its `by`
  names (`Kernel.lemma`), and registers its proof as resting on itself
  only (`Derivation.register_lemma ~root`). A lemma rests on itself if it
  is an assumption or the proof of an assertion, otherwise on what the
  lemmas used in its proof rest on, which the kernel records. What an
  assertion rests on (`rests_on`, and so the hypotheses `R` and the
  discharge in `Link`) goes by its `by`.
* `Link`: which assertion discharges which assumption (in rounds, only by
  assertions whose own assumptions are discharged), that the programs of
  all files given and read are linked, and one definition of each
  predicate.
* The verdicts (`Prove`, `Link`): every assumption not discharged is
  listed.

`Derived`, `Deriv` (helpers for derivations) and the provers
(`Symex_prover` and the cyclic prover) are not trusted: they can construct
derivations only through `Kernel`.

Beyond the implementation, the input may add trusted premises, and a result
is relative to them:

* its assumptions (registered as lemmas without proof,
  `Kernel.assume_lemma`, listed in `Kernel.assumptions` and in the output);
  a closed assumption (about numbers and predicates only) is asserted instead
  in every query of the oracle for an assertion that names it after `by`.
* the `.verified` records of the files that it reads by `use_proved` (and,
  for `cyclist qda link` and `cyclist qda run`, of the files given): a
  record says that its file was proved, by a prover of the same trust
  version, with its present contents (the checksum). The proof is not
  made again, so a record written by hand, or by a faulty prover of that
  trust version, makes the assertions of its file count as proved.

`dune test src/qda` runs tests of the kernel: the schemas are checked, and
unsound schemas, derivations, and instances (among them the lemma rule
without the premise of a conclusion already in `Gamma`, an error found
before) are rejected.

### Arithmetic Oracle (`Smt`)

The `arith` rule is decided by Z3 (`Smt`) over rigid formulas with integer
arrays per state and variable, an integer `@tau &tar` per state, and `Perm`
with the axioms of App. D. A query that Z3 does not decide
within its limit (`--rlimit`) counts as not valid, which is safe.
