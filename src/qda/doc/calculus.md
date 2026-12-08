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
| program | Fig. 4 of [1] (see [Program rules](#program-rules)), also at a repeat (see [The repeat statement](#the-repeat-statement-extension)); `re*, arith`; and the derived rules whose derivation contains one of them |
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

The nominal `sigma` (a state variable as a formula) is `Nom` in `Ast`;
the rewrite rule `nom` of Fig. 3 of [1], `@tau tau' ~> tau' in tau.eps`, is
`Kernel.nom`, on either side of a sequent.

The rules `parent`, `free`, `free-eps` and `cancel` of Fig. 3 of [1]
(states are words, and every state other than `eps` has a parent) are
`Kernel.parent` (premises `tau in eps.eps`, and `Q(mu), tau in mu.any`
for a fresh `mu`), `Kernel.free` (an axiom for `tau.a in tau'.b.eps` with
numbers `a != b`, and for `tau.a in eps.eps`) and `Kernel.cancel`.

**`in-any*` (extension).** `Kernel.mem_any_star` is a rule not in [1]:

    Gamma, tau' in tau.alpha, sigma in tau'.(any* ), sigma in tau.(any* ) => Delta
    ---------------------------------------------------------------------- in-any*  (Q(sigma) in Gamma)
    Gamma, tau' in tau.alpha, sigma in tau'.(any* ) => Delta

for every relation `alpha`: a state below a state below `tau` is below
`tau`. It is sound: memberships are about words; `tau' = tau.w` for a
word `w` of `alpha` and `sigma = tau'.v`, so `sigma = tau.w.v`, and
every word is in `any*`. It is admissible in the cyclic calculus: with
`Q(sigma)`, `Q(tau')` follows (`prefix`), and the left membership rules
decompose `tau' in tau.alpha` by the structure of `alpha` (`in-eps-L`,
`in-empty-L`, `in-a-L`, `in-o-L`, `in-.-L`, `in-u-L`; for a star,
`in-*-L` with a back-link from `mu in tau.beta`, `tau' in mu.beta*` to the
conclusion at `mu`), each case giving `tau' in tau.(any* )` by the right
rules (`in-any-R`, `in-*-R`); then `sigma in tau.(any* )` by `in-.-R`
with `tau'` and `in-*-R` (the transitivity of `any*`, again a cycle over
`in-*-L`). The rule only spares these cycles, which a finite schema of a
derived rule cannot hold (`Kernel.make_schema` has no buds, and a
back-link by `subst` is not sound under the context of an instance). The
provers do not use it at present: hypotheses about the frames below are
derived at frames that are words below (doc/strategy.md, "Hypotheses
about the frames below").

**`num` (extension).** The relation `num` (`∘`) is not in [1]: for a
frame `u` with `tar(u) = F`, `u.num` is the set of the lines
`u.0, ..., u.(n_F - 2)`, the letters of `any` but `#` (`n_F`) and `$`
(`n_F - 1`): the steps into a line of the frame, not out of the frame and
not into the next iteration. `Kernel.mem_num_l` and `Kernel.mem_num_r`
are its rules, with `@tau &tar == F` in `Gamma` (read from the program,
as the side conditions of the program rules):

    Gamma, tau' in tau.0 => Delta   ...   Gamma, tau' in tau.(n_F - 2) => Delta
    --------------------------------------------------------------------------- in-num-L
    Gamma, tau' in tau.num => Delta

    Gamma => tau' in tau.i, Delta
    -------------------------------- in-num-R  (0 <= i < n_F - 1)
    Gamma => tau' in tau.num, Delta

`in-num-L` has no premise if `n_F < 2`. Both are sound by the semantics
of `num`. At a frame of `F`, `num` is the relation `0 | ... | (n_F - 2)`,
and the rules are those of this relation (`in-u-L`, `in-u-R`); `num`
gives one formula for the frames of every procedure, as `any` does.
`examples/qda/interactive/atm.qda` uses it (`oneDispense`).

**`assume_file` (extension).** An assumption `A := &tar == G && ... ->
...` of a file read by `assume_file`, about a procedure `G` that is
`extern` in the program of that file and has a body in the program of
the input file, is an assertion of the input file, and each assertion
`B -> psi` (or `psi`) of the read file becomes the assumption `B && R ->
psi` with `R := exists<0> e. [any*] A` (`e` not free in `A`). This is
sound: the read file proves `psi` at a frame `w` for every program that
agrees with its own on the procedures with a body there and satisfies `A`
at every frame of `G`; its derivation is a proof of `@w psi` from the
lemma of `A`, and every instance of that lemma in it is at a frame that
its symbolic execution reaches from `w` through the bodies of its
program, a frame below `w` (the relations of QDA lead down, and the
assertions have no other free states). So `psi` holds at `w` in every
model of the input file's program in which `A` holds at the frames below
`w`, which is `@w R`. The input file proves `A` itself, for its body of
`G`; where that proof uses an assertion of the read file, it has `R` to
discharge, and a cycle through them needs progress, which Cyclist checks
(doc/strategy.md, "Body specifications").

## Program rules

The program enters the rules through `&tar` and the program itself: the
side conditions `F[i] = ...` and `param G_k = x` of Fig. 4 of [1] are
read from the program, for the procedure `F` with `@tau &tar == F` in the
antecedent (deviation (1) of App. K of [1]: no descriptions, so the
description rules of Fig. 5 are not needed). `&tar` occurs in formulas
only as `&tar == F` or `&tar != F` for a procedure `F` (the parser
accepts nothing else); `tar(tau)` is the term `@tau &tar`, and internally
every procedure is a number. A body of `n` lines `F[0], ..., F[n-1]` has
`F[n] = end`, so `End_F(n)` holds for the procedure of a frame.

`Theta_F(tau.i)` is `Q(tau.i)` and `@tau &tar == F`.

**The letters `#` and `$` (extension, App. K).** The alphabet stays
`Σ = ℕ`. In a state term, the letters `#` and `$` after `tau` are
abbreviations: `tau.#` stands for `tau.n_F` and `tau.$` for
`tau.(n_F - 1)`, with `F = tar(tau)` (Def. 6.2 of [1] defines the
relations `#` and `$` the same way; `tau.o` is the one state of
`tau.o`). The calculus keeps them as letters as long as `F` is not
known, so that a return state needs no fresh variable:

* The return state `tau#` of Fig. 4 of [1] is the state term `tau.#`.
  Where a rule adds it (`pred-call`, `if`), it adds `Q(tau.#)`; where a rule requires it, it is `Q(tau.#)` in the
  antecedent (`Kernel.return_of`, `Kernel.frame_of_return`).
* The normal form: where `@tau &tar == F` is in the antecedent, `tau.n_F`
  is written `tau.#` and `tau.$` is written `tau.(n_F - 1)`
  (`Kernel.line_st`, `Kernel.norm_letters`). `tar-norm` (`Kernel.tar_norm`,
  kind Program, since it uses `End_F(n)`) rewrites a sequent to this
  normal form; its premise is the conclusion with each state term
  replaced by the equal one, so it is sound by Leibniz' law for state
  terms denoting the same state. Rules that add a state of line `n_F`
  add it in normal form, so `tar-norm` is needed only where `tar` becomes
  known later.
* `in-o-L` gives `tau' in tau.o.eps` for `tau' in tau.o` (`o` in `#`,
  `$`): `tau.o` is the one state of the relation (a definite
  description), so the rule is Logical. It closes (kind Program) if `F`
  is known and `n_o < 0`. `in-eps-L` then replaces `tau'` by `tau.o`.
* Since `n_F` may be any number while `F` is unknown, no rule may tell
  `tau.#` or `tau.$` from `tau.k` syntactically: `free` only applies to
  two numeric last letters.
* If `tau` is not a frame (or, for `$`, the frame of a procedure
  without a line), `tau.#` and `tau.$` stand for some `tau.k` and
  `tau.k'`, fixed by the structure for each `tau`. A sequent is valid
  if it is true for every such choice. Where `tau` is not a frame, these
  words are no states (a word that is not a frame has no child in `Q`),
  so `Q(tau.o)` is false there; labels at them have arbitrary values,
  like labels at any other word that is no state. At a frame without a
  line, `tau.$` may be the return state `tau.0`; no rule reads it as a
  line there (`Kernel.line_of`). Every state term thus denotes a word, and no
  rule needs a condition on the terms it brings in (`cut` included). No
  rule may rely on the choice: rules that use `n_F` require `@tau &tar
  == F` (`in-o-R`, `tar-norm`) or `Q` of the return state
  (`Kernel.return_of`). QDA formulas have no such terms (the parser reads `#`
  and `$` only as relations); the calculus brings them in. The test
  semantics (`Exec`) takes the choice `k = 0`, `k' = 1`.

For an extern procedure `n_F` is not known; its return state is
`tau.#` all the same.

The rules of Fig. 4 of [1], with their row in the figure:

| Rule | Fig. 4 of [1] | `Kernel` |
|---|---|---|
| `root` | symbolic execution | `root` |
| `frame` | symbolic execution | `step_forward` (`@tau &tar == G` and `Q(tau)` give `Q(tau.0)`) |
| `return` | symbolic execution | `return_` (`Q(tau.i#)` gives `Q(tau.(i+1))`) |
| `assign` | symbolic execution | `step_forward` |
| `in-o-L` (`∈oL`, `o` in `#`, `$`) | symbolic execution | `mem_o_l` (`tau' in tau.o.eps`; closes if `n_o < 0`) |
| `tar` | symbolic execution | `step_forward` (`Theta_F(tau.i)`, `F[i] = call G` give `@tau.i &tar == G`) |
| `tar-Q` | symbolic execution | `tar_q` |
| `pred-line` | symbolic execution | `pred_line` (`F[i+1] != end`: `i+1 < n_F`) |
| `pred-frame` | symbolic execution | `pred_frame` |
| `pred-call` | symbolic execution | `pred_call` (`Q(tau.i.#)`) |
| `if` | branching | `if_` (`Q(tau.#)` in the first premise) |
| `in-any-L` (`∈•L`) | branching | `mem_any_l` (letters `0, ..., n_F - 1, #`) |
| `in-num-L` (`∈∘L`, extension) | branching | `mem_num_l` (letters `0, ..., n_F - 2`) |
| `tar-norm` (extension) | symbolic execution | `tar_norm` |
| `pred-return` | branching | `pred_return` |
| `in-o-tar` (`∈otar`) | branching | `mem_o_tar` |
| `in-o-R` (`∈oR`) | branching (one premise) | `mem_o_r` |
| `no-child`, `no-call`, `no-line` | closing | `closing` |
| `re-param`, `re-arg`, `re-return`, `re-keep`, `re-assign`, `re-ifnext`, `re-ret` | rewrite rules | `keep_repl` (inside `re*, arith`) |

Notes on the rows:

* `if c return` takes a quantifier-free condition `c` (deviation (2) of
  App. K of [1]): `C := @tau.i c`. The first premise of `if` is
  `Gamma, Lambda, C, Q(tau.#) => Q(tau.(i+1)), Delta`, the second `Gamma, Lambda, !C, Q(tau.(i+1)) => Delta`.
  `pred-line` gives `Q(tau.i)` only; the negated condition follows by
  `if`, whose first premise closes by `id`.
* `pred-return` has its second premise only if `F[i]` is an if or `end`
  (as in Fig. 4 of [1]: the premise contains `F[i] = ifret \/ F[i] = end`,
  which is false for any other line, read from the program).
* `in-o-L` is applied to a state variable `tau'`; `in-eps-L` then
  replaces it by `tau.o`, and `tar-norm` by `tau.(n_F - 1)` for `$`.
* `no-child` and `no-call` have, besides the forms of Fig. 4 of [1]
  (`Q(tau'), tau' in rho.any` with `rho = tau.#`, resp. `rho = tau.i`
  with a line that is not a call; also with `rho.num`, a subset of
  `rho.any`), the syntactic forms `Q(rho.a)` and
  `Q(tau.i.a)`: `rho.a in rho.any` follows by `in-any-R`, `in-a-R` and
  `tau in tau` (deviation (4) of App. K of [1]). `no-line` closes
  `Theta_F(tau.i), Q(tau.(i+1))` for `i >= n_F` (there is no line after
  `end`).
* The rewrite rules do not refer to the condition `c`: `re-ret` replaces
  `@tau.# y` by `@tau.i y` if `Q(tau.i)` and `Q(tau.#)` are in `Gamma` and `Q(tau.(i+1))` is in `Delta`; `re-ifnext` replaces
  `@tau.(i+1) y` by `@tau.i y`.

## Integer operations (extension)

Terms, in formulas and in programs, may use `t * t'`, `t / t'`, `t % t'`,
`abs(t)` and `phi ? t : t'`, an extension of the language of [1] with no
new rule: they are the operations `*`, `div`, `mod`, `abs` and `ite` of
the SMT-LIB theory of integers, which the arithmetic oracle (`Smt`, the
rule `arith`) gets unchanged. Division is Euclidean: `t = t' * (t / t') + t % t'` and
`0 <= t % t' < |t'|` for `t' != 0`; for `t' = 0`, `t / t'` and `t % t'`
are some function of `t` (unspecified, so a sequent is valid if it holds
for every such function). `Exec` takes 0 for them. Products of variables
make the queries nonlinear, which the solver may not decide within its
limit (`--rlimit`).

## The repeat statement (extension)

A body may end with `repeat` (only as its last line, `F[n-1]`). This is
an extension of the language of [1], with no new rule: `repeat` at line
`n-1` of `F` is treated as a call of `F` itself that passes every
variable by reference, `call F(ref z1, ..., ref zk)` for all variables
`z1, ..., zk`, with every variable a parameter of the iteration. That is,
the iteration jumps to the start of the procedure with all values, and
when it returns, the frame returns with all its values. The rules of
Fig. 4 of [1] for a call apply with this reading:

| Rule | at `F[n-1] = repeat` |
|---|---|
| `tar` | `Theta_F(tau.(n-1))` gives `@tau.(n-1) &tar == F` |
| `pred-call`, `return` | as at a call |
| `re-param` | `@tau.(n-1).0 z ~> @tau.(n-1) z` for every variable `z` |
| `re-arg` | `@tau.# z ~> @tau.(n-1).# z` for every variable `z` |
| `no-call` | does not apply (the line is a call) |

`re-return` does not apply, since no argument is by value. The
iterations of a frame `tau` are thus the states `tau.$*`: `tau.$` is the
frame of the repeat, a frame of `F` again, and the return of `tau` is
that of its last iteration. A recursive call in the last line of a
procedure (tail recursion) gives iterations `tau.$*` in the same way. The
semantics (`Exec`) follows Table 1 of [1] with this reading. The kernel
tests check `tar`, `re-param` and `re-arg` at a repeat, `in-#-L`,
`in-$-L`, `tar-norm`, and that `free` and `tar-norm` do not relate
`tau.#` and `tau.k` without `tar(tau)`.

An extern procedure `extern G(p1, ..., pm)` (unknown code) has the
descriptions `param G_k = p_k` but none of its body (App. K of [1]: a
procedure without description). So `re-param`, `re-arg` and `re-return`
apply at its calls as at the calls of any procedure, while no program rule
applies in its frames and `in-o-L` does not apply to them (no `End_G(n)`
is known): its return state stays `tau.#`.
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
introduced. `subst`, lemmas and applications of other derived rules are
not allowed in it. A schema whose derivation contains a program rule
(e.g. a membership axiom with `in-o-R`) is a program rule itself, so the
cyclic prover cannot use it. `cyclist qda rules` prints the schemas with their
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
  `forall-k-L/R` (Fig. 7 of [1]): `def` with the binder rules of Fig. 3 of [1].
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
  `in-eps`, `in-a-R`, `in-.-R`, `in-u-R`, `in-*-R`, `in-any-R` and,
  for `#`, `$` and `num` with the `@tau &tar == F` they need, `in-o-R`
  and `in-num-R`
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
