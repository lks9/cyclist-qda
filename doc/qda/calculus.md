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
  * [The Letters `#` and `$` (Extension)](#the-letters--and--extension)
  * [Rule Mapping (Fig. 4)](#rule-mapping-fig-4-of-grätz-2027)
  * [Integer Operations (Extension)](#integer-operations-extension)
  * [The `pass` Statement (Extension)](#the-pass-statement-extension)
  * [The `repeat` Statement (Extension)](#the-repeat-statement-extension)
* [Derived Rules (`Derived`)](#derived-rules-derived)
  * [Schema Checking & Instantiation](#schema-checking--instantiation)
  * [List of Derived Rules](#list-of-derived-rules)
  * [Derived Rules Proved by Hand](#derived-rules-proved-by-hand)
* [Normal Form of Formulas](#normal-form-of-formulas)
* [Trust & the Arithmetic Oracle](#trust--the-arithmetic-oracle)

---

## Sequents & Thread Values

A sequent `Gamma => Delta` (Def. 6.3) consists of sets of
labeled formulas `@tau phi` and membership atoms `tau' in tau.alpha`. Formulas
are maintained in a normal form: binder-free labeled formulas are distributed
into rigid formulas (Def. 6.4; the label rules are invertible),
bound variables receive canonical names, and constants are folded. `Q(tau)` is
defined as `@tau exists<eps> s. TRUE`.

**Thread values** (Def. 6.8) are the rigid terms `t` with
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
| **logical** | Fig. 2 (`id`, `wk`, `subst`, `cut`, `->L`, `->R`, `arith`), Fig. 3 (membership rules including `in-eps-L` and `prefix`, label and binder rules), `in-o-L` and, for a state written `tau.o`, `in-o-R`, abbreviation definitions, and derived rules built solely from them. |
| **program** | The other rules of Fig. 4 (see [Program Rules](#program-rules)), including at a `repeat` (see [The `repeat` Statement](#the-repeat-statement-extension)); `re*, arith`; and any derived rule whose derivation uses a program rule. |
| **lemma** | A proved sequent applied via `subst` and `wk` (and the derived lemma rule built on it). |

* The **cyclic prover** uses no `program` rule.
* The **symbolic execution prover** (`Symex_prover`) uses no `lemma`
  application and no back-link.
* A program rule in a cyclic proof would not affect soundness, as the
  program rules are sound. `Lemmas.register` prints a warning for it, and the
  test suite fails on it.

---

## Primitive Rules (`Kernel`)

### Core Logical & Membership Rules

`Kernel` implements the rules of Figs. 2–4 as stated, together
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

* **Built-in label rules:** The label rules of Fig. 3 are built
  into the formula normal form (see [Normal Form of
  Formulas](#normal-form-of-formulas)).
* **Lemma application (`lemma_ax`):** A proved sequent `G => D` closes
  `Gamma => Delta` if `G eta` is contained in `Gamma` and `D eta` is
  contained in `Delta` (`subst` and `wk`). Proved sequents are registered
  only through `Kernel.Derivation.register_lemma`, which checks their proofs.
* **Rules with `Q` conditions (Fig. 3):**
  * `subst` (Fig. 2) and `lemma_ax` require `Q(eta(sigma))` in the
    antecedent of the conclusion for every state variable `sigma` of the
    premise mapped by `eta` to a state term other than a state variable.
  * `in-.-L` and `in-*-L` require `Q(tau')`.
  * `exists-alpha-L` introduces `tau' in tau.alpha` and `@tau' phi` for a
    fresh `tau'`, while `Q-var` introduces `Q(sigma)` for a state variable
    `sigma` (the derived binder rules apply it after `exists-alpha-L`).
* **Nominals (`Kernel.nom`):** The nominal `sigma` (a state variable used as a
  formula) is `Nom` in `Ast`; the rewrite `@tau tau' ~> tau' in tau.eps`
  (`nom`, Fig. 3) is implemented by `Kernel.nom` on either side
  of a sequent.
* **Word structure rules:** `parent`, `free`, `free-eps`, and `cancel` of
  Fig. 3 (encoding that states are words and every non-`eps`
  state has a parent) are implemented as `Kernel.parent` (premises
  `tau in eps.eps`, and `Q(mu), tau in mu.any` for fresh `mu`), `Kernel.free`
  (axiom for `tau.a in tau'.b.eps` with numbers `a != b`, and for
  `tau.a in eps.eps`), and `Kernel.cancel`.

---

### The Relation `∘` (`inner`)

For a frame `u` with `tar(u) = F`, `u.inner` denotes `{u.0, ..., u.(n_F - 2)}`—all
letters of `any` except `#` (`n_F`) and `$` (`n_F - 1`), i.e., steps into
lines of the frame rather than out of the frame or into the next iteration.
Its rules are `Kernel.mem_inner_l` and `Kernel.mem_inner_r`, given
`@tau &tar == F` in `Gamma` (read from the program, as the side conditions of
the program rules):

```text
Gamma, tau' in tau.0 => Delta   ...   Gamma, tau' in tau.(n_F - 2) => Delta
--------------------------------------------------------------------------- in-inner-L
Gamma, tau' in tau.inner => Delta

Gamma => tau' in tau.i, Delta
-------------------------------- in-inner-R  (0 <= i < n_F - 1)
Gamma => tau' in tau.inner, Delta
```

* `in-inner-L` has zero premises when `n_F = 1`.
* **Soundness:** By the semantics of `inner`. At a frame of `F`, `inner` is the
  relation `0 | ... | (n_F - 2)`, and the rules are those of this relation
  (`in-u-L`, `in-u-R`).
* Like `any`, `inner` gives one formula for the frames of every procedure
  (used by `oneDispense` in `examples/qda/interactive/atm.qda`).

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
  the structure of `alpha` (`in-eps-L`, `in-empty-L`, `in-a-L`, `in-o-L`,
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

* An assumption `A := &tar == G && ... -> ...` of the read file about a
  procedure `G` that is `extern` in its program and has a body in the program
  of the input file becomes an **assertion** (proof obligation) of the input
  file.
* Each assertion `B -> psi` (or `psi`) of the read file becomes an
  assumption `B && R -> psi` with `R := exists<0> e. [any*] A` (`e` not free
  in `A`).
* **Soundness:** The read file proves `psi` at a frame `w` for every program
  that agrees with its own on the procedures with a body there and satisfies
  `A` at every frame of `G`. Its derivation is a proof of `@w psi` from the
  lemma of `A`, and every instance of that lemma in it is at a frame that its
  symbolic execution reaches from `w` through the bodies of its program, a
  frame below `w` (the relations of QDA lead down, and the assertions have no
  other free states). So `psi` holds at `w` in every model of the input
  file's program in which `A` holds at the frames below `w`, which is `@w R`.
* **Cycles:** The input file proves `A` itself, for its body of `G`. Where
  that proof uses an assertion of the read file, it has `R` to discharge, and
  a cycle through them needs progress, which Cyclist checks (see
  [strategy.md](strategy.md#body-specifications--callbacks)).

---

## Program Rules

The program enters the calculus through `&tar` and the side conditions
`F[i] = ...` and `param G_k = x` of Fig. 4, read from the
program for the procedure `F` with `@tau &tar == F` in the antecedent
(deviation (1) of App. I: no procedure descriptions, so the
description rules of Fig. 5 are not needed).

* `&tar` appears in formulas only in `&tar == F` or `&tar != F` for a
  procedure `F` (the parser accepts nothing else); `tar(tau)` denotes
  `@tau &tar`, and internally each procedure is a number.
* A body of `n` lines `F[0], ..., F[n-1]` has `F[n] = end`, so `End_F(n)`
  holds for the procedure of a frame.
* `Theta_F(tau.i)` abbreviates `Q(tau.i)` and `@tau &tar == F`.

---

### The Letters `#` and `$` (Extension)

The alphabet remains `Σ = ℕ`. After a state term `tau`, `#` and `$` serve as
abbreviations: `tau.#` stands for `tau.n_F` and `tau.$` for `tau.(n_F - 1)`
where `F = tar(tau)` (Def. 6.2 defines the relations `#` and `$`
the same way; `tau.o` is the one state of `tau.o`). Keeping `#` and `$` as
letters while `F` is unknown avoids introducing fresh state variables for
returns (App. I):

* **Return states:** `tau#` of Fig. 4 is represented directly as
  `tau.#`. Rules that introduce it (`pred-call`, `if`) add `Q(tau.#)`; rules
  that require it (`Kernel.return_of`, `Kernel.frame_of_return`) check
  `Q(tau.#)` in the antecedent.
* **Normal form (`tar-norm`):** Once `@tau &tar == F` is in the antecedent,
  `tau.n_F` is written `tau.#` and `tau.$` is written `tau.(n_F - 1)`
  (`Kernel.line_st`, `Kernel.norm_letters`). `Kernel.tar_norm` (kind
  program, since it uses `End_F(n)`) rewrites a sequent to this normal form;
  its premise is the conclusion with each state term replaced by the equal
  one, so it is sound by Leibniz' law for state terms denoting the same
  state. Rules adding a state of line `n_F` add it in normal form, so
  `tar-norm` is needed only where `tar(tau)` becomes known later.
* **Definite descriptions (`in-o-L`):** For `o` in `#`, `$`, `in-o-L` derives
  `tau' in tau.o.eps` from `tau' in tau.o` (kind logical, since `tau.o` is the
  unique state of the relation; it never closes the branch as `n_F >= 1`, see
  [`pass`](#the-pass-statement-extension)). `in-eps-L` then substitutes
  `tau.o` for `tau'`.
* **Memberships (`in-o-R`):** `tau' in tau.o` follows from `tau' in
  tau.n_o.eps` if `F` is declared. If `tau'` is written `tau.o`, the number
  `n_o` is not needed, so `F` may also be `extern`: whatever its code is, it
  has a last line (`n_F >= 1`), so `tau.o` denotes the one state of the
  relation. Nothing is read from the program then, so this case is logical:
  the cyclic prover needs it to go from an iteration to the next one, `tau.$`.
  `@tau &tar == F` must be in the antecedent, as `tau` might be no frame
  otherwise, and the relation empty.
* **No syntactic distinction:** Since `n_F` may be any number while `F` is
  unknown, no rule may tell `tau.#` or `tau.$` from `tau.k` syntactically:
  `free` only distinguishes two numeric final letters.
* **Total denotation:** If `tau` is not a frame, `tau.#` and `tau.$` stand for
  some `tau.k` and `tau.k'`, fixed by the structure for each `tau`. A sequent
  is valid if it is true for every such choice.
  * Where `tau` is not a frame, these words are no states (a word that is not
    a frame has no child in `Q`), so `Q(tau.o)` is false there; labels at
    them have arbitrary values, like labels at any other word that is no
    state.
  * Every state term thus denotes a word, and no rule needs a condition on
    the terms it brings in (`cut` included). No rule may rely on the choice:
    rules that use `n_F` require `@tau &tar == F` (`in-o-R`, `tar-norm`) or
    `Q` of the return state (`Kernel.return_of`).
  * QDA formulas have no such terms (the parser reads `#` and `$` only as
    relations); the calculus brings them in. The test semantics (`Exec`)
    takes the choice `k = 0`, `k' = 1`.
* **`extern` procedures:** `n_F` is unknown for an `extern` procedure, so
  its return state remains `tau.#`.

---

### Rule Mapping (Fig. 4)

| Rule | Category in Fig. 4 | `Kernel` Function & Notes |
| :--- | :--- | :--- |
| `root` | Symbolic execution | `root` |
| `frame` | Symbolic execution | `step_forward` (`@tau &tar == G` and `Q(tau)` give `Q(tau.0)`) |
| `return` | Symbolic execution | `return_` (`Q(tau.i#)` gives `Q(tau.(i+1))`) |
| `assign` | Symbolic execution | `step_forward` (also at a `pass`) |
| `in-o-L` (`∈oL`, `o` in `#`, `$`) | Symbolic execution | `mem_o_l` (`tau' in tau.o.eps`) |
| `tar` | Symbolic execution | `step_forward` (`Theta_F(tau.i)` and `F[i] = call G` give `@tau.i &tar == G`) |
| `tar-Q` | Symbolic execution | `tar_q` |
| `pred-line` | Symbolic execution | `pred_line` (`F[i+1] != end`, i.e., `i + 1 < n_F`) |
| `pred-frame` | Symbolic execution | `pred_frame` |
| `pred-call` | Symbolic execution | `pred_call` (`Q(tau.i.#)`) |
| `if` | Branching | `if_` (`Q(tau.#)` in the first premise) |
| `in-any-L` (`∈•L`) | Branching | `mem_any_l` (letters `0, ..., n_F - 1, #`) |
| `in-inner-L` (`∈∘L`) | Branching | `mem_inner_l` (letters `0, ..., n_F - 2`) |
| `tar-norm` (ext.) | Symbolic execution | `tar_norm` |
| `pred-return` | Branching | `pred_return` |
| `in-o-tar` (`∈otar`) | Branching | `mem_o_tar` |
| `in-o-R` (`∈oR`) | Branching (1 premise) | `mem_o_r` (logical if `tau'` is `tau.o`; `F` may be `extern` then) |
| `no-child`, `no-call`, `no-line` | Closing | `closing` |
| `re-param`, `re-arg`, `re-return`, `re-keep`, `re-assign`, `re-ifnext`, `re-ret` | Rewrite rules | `keep_repl` (inside `re*, arith`) |

#### Implementation Notes on Program Rules

* **`if c return`:** Takes a quantifier-free condition `c` (deviation (2) of
  App. I) with `C := @tau.i c`. Its premises are
  `Gamma, Lambda, C, Q(tau.#) => Q(tau.(i+1)), Delta` and
  `Gamma, Lambda, !C, Q(tau.(i+1)) => Delta`. `pred-line` yields `Q(tau.i)`
  alone; the negated condition follows via `if` (whose first premise closes
  by `id`).
* **`pred-return`:** Has its second premise only when `F[i]` is an `if` or
  `end` (as in Fig. 4: the premise contains
  `F[i] = ifret \/ F[i] = end`, which is false for any other line, read from
  the program).
* **`in-o-L`:** Applies to a state variable `tau'`; `in-eps-L` then replaces
  it by `tau.o`, and `tar-norm` by `tau.(n_F - 1)` for `$`.
* **`no-child`, `no-call`, `no-line`:** Besides the forms of Fig. 4
  (`Q(tau'), tau' in rho.any` with `rho = tau.#` for `no-child`,
  resp. `rho = tau.i` with a line that is not a call for `no-call`; also with
  `rho.inner`, a subset of `rho.any`), they accept the syntactic forms
  `Q(rho.a)` and `Q(tau.i.a)`, since `rho.a in rho.any` follows by `in-any-R`,
  `in-a-R`, and `tau in tau` (deviation (4) of App. I).
  `no-line` closes `Theta_F(tau.i), Q(tau.(i+1))` when `i >= n_F` (there is no
  line after `end`).
* **Rewrite rules:** Do not refer to the condition `c`. `re-ret` replaces
  `@tau.# y` by `@tau.i y` when `Q(tau.i)` and `Q(tau.#)` are in `Gamma` and
  `Q(tau.(i+1))` is in `Delta`; `re-ifnext` replaces `@tau.(i+1) y` by
  `@tau.i y`.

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

### The `pass` Statement (Extension)

`pass` has no effect: `Theta_F(tau.i)` with `F[i] = pass` gives `Q(tau.(i+1))`
(`step_forward`, as `assign`), and `@tau.(i+1) z ~> @tau.i z` for every variable
`z` (`keep_repl`, as `re-keep`). It behaves as an assignment `x = x`, so the
rules are sound as those for an assignment.

Every body has a last line, which is a call, a `repeat` or a `pass`: after an
assignment or an `if`, and in an empty body, the parser adds a `pass` (the
trusted kernel relies on this, `Program.proc`). So `n_F >= 1` and `$` always
denotes a line. `tau.$` is the frame of a tail call or of the next iteration,
or, at a `pass`, the state before `tau.#`, in which every variable has the
same value as in `tau.#`. A frame that returns at an `if` reaches `tau.#`, but
not `tau.$`.

---

### The `repeat` Statement (Extension)

A procedure `F` of `n` lines may end with `F[n-1] = repeat` (only as its last
line). No new rules are needed: `repeat` at line `n - 1` is treated as a
self-call passing every variable by reference,
`call F(ref z1, ..., ref zk)` for all variables `z1, ..., zk`, with every
variable a parameter of the iteration. That is, the iteration jumps to the
start of the procedure with all values, and when it returns, the frame
returns with all its values. The rules of Fig. 4 for a call
apply with this reading:

| Rule | Behavior at `F[n-1] = repeat` |
| :--- | :--- |
| `tar` | `Theta_F(tau.(n-1))` derives `@tau.(n-1) &tar == F`. |
| `pred-call`, `return` | Same as at a standard call. |
| `re-param` | `@tau.(n-1).0 z ~> @tau.(n-1) z` for every variable `z`. |
| `re-arg` | `@tau.# z ~> @tau.(n-1).# z` for every variable `z`. |
| `no-call` | Does not apply (the line is a call). |
| `re-return` | Does not apply (no argument is passed by value). |

* **Iterations:** The iterations of a frame `tau` are thus `tau.$*`, where
  `tau.$` is the frame of the `repeat` (a frame of `F` again) and `tau`'s
  return is that of its last iteration—as for a recursive call in the last
  line of a procedure (tail recursion).
* **Semantics:** `Exec` follows Table 1 with this reading.
* **`extern` procedures:** For `extern G(p1, ..., pm)` (unknown code), the
  descriptions `param G_k = p_k` are known but none of its body (App. I: a
  procedure without description). So `re-param`, `re-arg`, and `re-return`
  apply at calls to `G` as at the calls of any procedure, while
  no program rule that reads a line applies in its frames. No `End_G(n)` is
  known, so its return state stays `tau.#` (and its last line `tau.$`);
  `in-o-L` and `in-o-R` apply to them in this form.
* **Tests:** The kernel tests check `tar`, `re-param` and `re-arg` at a
  `repeat`, `in-#-L`, `in-$-L`, `tar-norm`, that `free` and `tar-norm` do not
  relate `tau.#` and `tau.k` without `tar(tau)`, and the replacements at the
  calls of `extern` procedures.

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
  A schema whose derivation uses a program rule (e.g., a membership axiom
  with `in-o-R` for a line number) is a program rule itself, so the cyclic prover cannot use
  it. (`cyclist qda rules` prints all schemas with their derivations;
  `cyclist qda prove` checks the schemas of fixed shape at startup.)
* **Instantiation (`Kernel.apply`):** To apply a schema to a sequent `S`
  under an instantiation `eta` of the metavariables with `eta(C)` contained
  in `S` and the context `K := S` minus `eta(C)`, `Kernel.apply` produces the
  premises `K, eta(Pi)` and requires each leaf `K, eta(Lj)` to close by an
  axiom (`arith`, a lemma, or a membership axiom).

**Why an instance is sound:**

1. **Metavariables:** `Kernel` rules are sound for every value of a
   metavariable (a formula metavariable stands for an arbitrary set of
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
  `[alpha]R`, `forall-alpha-L/R`, `forall-k-L/R` (Fig. 7), by
  `def` with the binder rules of Fig. 3. For a word `w` (`<a>L`,
  `[a]R`, `exists-alpha-L (word)`, `forall-alpha-R (word)`), the state is
  `tau.w` itself: `in-.-L`, `in-a-L`, and `in-eps-L` are used too.
* **Witnessed modalities:** `exists-alpha-R`, `<alpha>R`, `[alpha]L`, and
  `forall-alpha-L` with a witness `tau'` whose membership `tau' in tau.alpha`
  is not in `Gamma` but derivable: a cut with it, the first premise a leaf
  closed by the membership axioms (as in the caption of Fig. 3).
* **Syntactic prefix:** For a syntactic prefix `tau' = tau.v`, a cut with
  `tau' in tau.v` (a leaf closed by the membership axioms) and `prefix`.
* **Membership axioms:** An atom `tau' in tau.alpha` of `Delta` derived from
  atoms of `Gamma` by `in-eps`, `in-a-R`, `in-.-R`, `in-u-R`, `in-*-R`,
  `in-any-R`, and, for `#`, `$`, and `inner` with the `@tau &tar == F` they
  need, `in-o-R` and `in-inner-R` (one schema per goal and atoms used, with the
  state variables renamed to schema variables).
* **Lemma rule:** For a proved lemma `G => D1, ..., Dn` and a substitution
  `eta` with `G eta` contained in `Gamma`, the premises `Gamma, Di eta =>
  Delta` for each `Di eta` not in `Delta`: `n` cuts, the last premise
  `Gamma => D1 eta, ..., Dn eta, Delta` a leaf closed by `lemma_ax`. A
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
     the rewrite rule of the row of Fig. 4 whose requirements
     `Req` are in the sequent (in `Gamma`, and for `re-ret` `Q(tau.(i+1))` in
     `Delta`), repeatedly (`keep_repl` is that table). Every replacement
     refers to an earlier state (Def. 6.1), so this terminates.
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

* **Label distribution:** The label rules of Fig. 3 and the
  distribution of `@tau` over binder-free formulas down to basic terms
  (Def. 6.4, with `@tau @tau' t = @tau' t`). A metavariable is
  opaque: a formula that contains one is not distributed.
* **Canonical bound variables:** Renaming of bound variables to canonical
  names.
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

`Derived`, `Deriv` (helpers for derivations) and the provers
(`Symex_prover` and the cyclic prover) are not trusted: they can construct
derivations only through `Kernel`.

Beyond the implementation, the input may add trusted premises, and a result
is relative to them:

* the axioms of its relations (asserted in every query of the oracle that
  mentions a relation);
* its assumptions (registered as lemmas without proof,
  `Kernel.assume_lemma`, listed in `Kernel.assumptions` and in the output).

`dune test src/qda` runs tests of the kernel: the schemas are checked, and
unsound schemas, derivations, and instances (among them the lemma rule
without the premise of a conclusion already in `Gamma`, an error found
before) are rejected.

### Arithmetic Oracle (`Smt`)

The `arith` rule is decided by Z3 (`Smt`) over rigid formulas with integer
arrays per state and variable, an integer `@tau &tar` per state, and `Perm`
with the axioms of App. C. A query that Z3 does not decide
within its limit (`--rlimit`) counts as not valid, which is safe.
