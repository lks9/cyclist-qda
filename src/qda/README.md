# QDA: quantified dependent assertions for Repeat_arr

`cyclist qda prove FILE` proves dependent assertions, formulas of quantified
dependent assertion logic (QDA) [1], about programs of the language
Repeat_arr [1]. A proof has two layers, as proposed for dependent assertions
in [2]:

1. **Basic dependent assertions** are proved by *symbolic execution* of the
   program (module `Symex`): finite derivations, without back-links, from the
   logical and the program rules of the calculus.
2. **The assertions** are derived from the basic dependent assertions by the
   *cyclic prover* (module `Logic`): cyclic derivations from the logical rules
   and lemma applications only. No program rule (Fig. 4 of [1]) occurs
   here, so this layer does not depend on the program; every cycle (induction
   over the iterations of a loop, termination, recursion) is in this layer.

Cyclist checks the global soundness condition of every cyclic derivation.

Contents:

* [Input](#input)
* [Usage](#usage)
* [Design](#design)
* [Limitations](#limitations)
* [Tests](#tests)
* [References](#references)

## Input

An input file names the program and states the assertions; see
`examples/qda/`. It contains

```
program "insertion_sort.repeat";       // the program, relative to this file
define Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define sortPre := &tar == SORT;         // an abbreviation (formula or term)
assert sortPost: sortPre -> exists<0> old.
  <#>(Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
```

Every assertion is a QDA formula; nothing else is accepted, and every QDA
formula is accepted. An assertion holds if it holds at the root of every
execution. Abbreviations are expanded where they are used.

A variant for the termination of a loop or a recursion of a procedure `G`
is given by an ordinary assertion, the *variant assertion*:

```
assert V: &tar == G && <0>I -> exists<0> s. [$.0](0 <= @s t && t < @s t);
assert V: &tar == G && <0>I -> exists<0> s. [i.0](0 <= @s t && t < @s t);
```

The first form is for a loop: if there is a next iteration, `t` was
non-negative at this entry and decreases to the next one (the last
iteration, which exits, need not satisfy the bound). The second is for a
recursive call of `G` at line `i`. `V` is about one
iteration or call and is proved like every other assertion; once proved, it
is a hypothesis at every frame of `G`, and `t` is tried first as the
variant of `G`. A wrong variant assertion is not proved and not used. See
`examples/qda/gcd.qda`.

ASCII syntax of formulas (precedence from weak to strong):

| QDA [1]                   | ASCII                              |
|---------------------------|------------------------------------|
| `φ ↔ ψ`, `φ → ψ`          | `phi <-> psi`, `phi -> psi`        |
| `φ ∨ ψ`, `φ ∧ ψ`, `¬φ`    | `phi \|\| psi`, `phi && psi`, `!phi` |
| `∃k. φ`, `∀k. φ`          | `exists k. phi`, `forall k. phi`   |
| `∃⟨α⟩σ. φ`, `∀[α]σ. φ`    | `exists<alpha> s. phi`, `forall[alpha] s. phi` |
| `⟨α⟩φ`, `[α]φ`            | `<alpha>phi`, `[alpha]phi`         |
| `@σ φ`, `@σ t`            | `@s phi`, `@s t`                   |
| `t ≤ t'`, `<`, `=`, ...   | `t <= t'`, `<`, `==`, `!=`, `>=`, `>` |
| `tar = F`, `tar ≠ F`      | `&tar == F`, `&tar != F` (`F` a procedure) |
| `x[t]`, `x`               | `x[t]`, `x` (= `x[0]`)             |
| `Perm(A, B, l, h)`        | `Perm(a, @s a, l, h)`              |
| `TRUE`, `FALSE`           | `TRUE`, `FALSE`                    |

In a state term (`@s.$.0 i`), `#` and `$` abbreviate the return and the
last line of the frame (`n_F` and `n_F - 1`). Relations: letters `0`,
`1`, ... (lines), `$` (iteration), `#` (return),
`any` (any letter), `empty`, `eps`, and `alpha.beta`, `alpha | beta`,
`alpha*`, with parentheses. The state `eps` is the root.

Programs (`.repeat`) have procedures with numbered lines:

```
fn SORT_LOOP(a, len, pos)
  0 if len <= pos return
  1 call INSERT(ref a, pos)
  2 pos = pos + 1
  3 repeat
```

After the last line `n - 1` of a body comes `end` at line `n` (as in
[1]): the frame returns. A body may end with `repeat` (a loop, not in
[1]; see [doc/calculus.md](doc/calculus.md#the-repeat-statement-extension)):
it starts the next iteration of the procedure with all values, and
returns them when the iteration returns. The last line may not be an
`if`. The target of a call is a procedure, declared by `fn` or by
`extern`; a call has one argument per parameter.

Unknown code is a procedure declared by `extern F(p1, ..., pm)`: its
parameters are known, its body is not (App. L of [1]: a procedure without
description). Its call need not return, and at the return its parameters
are arbitrary, so the argument passed by reference to `pk` gets `@tau.#
pk` of the callee. Only a contract or an assumption says more. An input
file may declare uninterpreted relations, axioms about them, and
assumptions:

```
relation Le/2;                                   // a relation symbol, arity 2
axiom leTrans: forall x. forall y. forall z. (Le(x, y) && Le(y, z) -> Le(x, z));
assume cmpSpec: &tar == CMP -> exists<0> old.
  <#>(c == 1 <-> Le(@old (a[i]), @old (a[j])));
```

Here `CMP` is declared by `extern CMP(a, i, j, c)` in the program: a call
`call CMP(a, j, pos, ref c)` is unknown code, and what it does is only
known from the assumption.

A relation is applied to terms in formulas (not in programs). An axiom is
closed and about numbers and relations only (no states, no program
variables). An assumption is a QDA formula that is not proved; like a
proved assertion it is a hypothesis, and if it is of the form `&tar == F
&& ... -> ...` it is a contract at the frames of `F`. Axioms and assumptions
are trusted: an assertion that is proved holds for every interpretation of
the relations that satisfies the axioms and every program (every
implementation of the extern procedures) that satisfies the assumptions.
The output lists them (`AXIOM`, `ASSUMED`). See `examples/qda/adt_sort.qda`.

## Usage

```
cyclist qda prove FILE        # prove every assertion
cyclist qda prove FILE -p     # and print the derivations
cyclist qda prove FILE --trace
cyclist qda prove FILE --free-companions
cyclist qda rules             # the derived rules and their derivations
```

With `--free-companions`, the cycle of the termination of a loop
(Fig. 6 of [1]) is found by the search from the loop contract instead of
from a termination lemma of fixed shape; see
[doc/future.md](doc/future.md#option---free-companions).

For every assertion the result is `NAME: PROVED` or `NAME: NOT PROVED`.
With `-p`, a proved assertion is followed by its derivation and by every
lemma it depends on: the cyclic proofs of the loop, recursion and contract
lemmas, and the basic dependent assertions with their symbolic executions.
Z3 must be on the path. Axioms and assumptions of the input are listed as
`NAME: AXIOM` and `NAME: ASSUMED`.

Environment variables:

| Variable | Effect |
|----------|--------|
| `QDA_CYCBOUND=n` | depth bound of the proof search (default: 24 for loops, `12 + 4k` for a recursion through `k` call sites) |
| `QDA_STATS=1` | statistics after the results: basic dependent assertions, Z3 calls, every search with its rounds |
| `QDA_SMT_DUMP=DIR` | write every query of the arithmetic oracle to `DIR` |
| `QDA_CYCDEBUG=1` | print every rule application of the proof search |

## Design

The modules, in order of dependence:

| Module    | Contents |
|-----------|----------|
| `Ast`, `Program`, `Parse` | formulas, programs, the parsers |
| `Exec`    | executions (Table 1 of [1]), for testing |
| `Smt`     | the arithmetic oracle (Z3), with the theory of `Perm` |
| `Seq`     | sequents; their thread values (Def. 6.8 of [1]) are the Cyclist tags |
| `Kernel`  | the primitive rules (Figs. 2–4 of [1]); each rule computes the premises of a conclusion and checks its side conditions; the checking and instantiation of schemas of derived rules |
| `Derived` | the derived rules as schemas with their derivations from primitive rules (not trusted: checked by `Kernel`), and `Kernel` included: the provers use this module |
| `Deriv`   | derivations made of rule applications; conversion to Cyclist proofs |
| `Symex`   | the symbolic execution prover (basic dependent assertions) |
| `Plan`    | reads loop invariants and exit assertions from the assertions |
| `Logic`   | the cyclic prover; the loop, termination and recursion lemmas |
| `Prove`   | the command |

Soundness rests on `Kernel` (whose rule applications are a private type),
`Deriv`, the normal form of formulas, `Smt` and the soundness check of
Cyclist. A derivation can only be built from applications of rules of
`Kernel`, and every rule application has a kind: logical, program, or lemma
(a proved sequent, under a substitution, with weakening). `Logic` accepts
only derivations without program rules; `Symex` only derivations without
back-links and lemmas. A lemma is registered only after its derivation has
been checked, so lemmas cannot depend on each other cyclically.

Rules that are not in [1] are derived from rules of [1]. Each derived rule
is a schema whose derivation from primitive rules `Kernel` checks once (for
each shape: a word, a number of alternatives); its applications are
instances of the schema. Two derived rules (`in-eps-L` on every occurrence,
and `re*, arith`) have a proof by hand instead. The details are in
[doc/calculus.md](doc/calculus.md).

How the assertions are proved, the lemmas that are generated from them, and
the basic dependent assertions are described in
[doc/strategy.md](doc/strategy.md).

## Limitations

* The cyclic prover finds loop invariants only in the assertions: an
  assertion `... [w.$*.0] I` with `w` leading to a frame of a procedure
  whose last line is a `repeat` or a call of itself. Loops without such an assertion are unrolled by symbolic execution,
  at most 10 iterations deep; this succeeds only if the branches decide the
  number of iterations. Recursive calls are never unrolled.
* Variants are taken from variant assertions (see below), then generated
  from the exit conditions: `if a <= b return` and `if a < b return` give
  `a - b`, `if a == b return` gives `a - b` and `b - a`.
* The arithmetic oracle is incomplete (quantifiers, `Perm`): a valid basic
  dependent assertion may fail.

Planned work is described in [doc/future.md](doc/future.md).

## Tests

`dune test src/qda` tests the kernel: the schemas of the derived rules
are checked, and unsound schemas, derivations and instances are rejected.

`make -C benchmarks/qda` runs the examples of `examples/qda` and compares
the proved assertions with the expected ones (`benchmarks/qda/tests.txt`),
including negative tests (wrong assertions, buggy programs).
`make -C benchmarks/qda archive` packs the results of a run, with a description of the machine, into
a `tar.gz` archive; `results/times.tsv` has the wall clock and CPU times
per file, and every log ends with the statistics of the run
(`QDA_STATS=1`). Timings belong in such archives, not in the
documentation.

## Use of generative AI

See [AI-DECLARATION.md](AI-DECLARATION.md).

## References

[1] L. Grätz. *Cyclic Proofs for Quantified Dependent Assertion Logic.*
    Unpublished manuscript.

[2] L. Grätz. *Dependent Assertion Logic for Modular Software Verification.*
    In: Theoretical Aspects of Software Engineering (TASE 2025), LNCS 15841,
    pp. 30–48. Springer, 2025.

[3] L. Grätz. *Dependent Assertions for Specification and Control Flow
    Verification.* Doctoral thesis, Technische Universität Darmstadt, 2025.

[4] L. Grätz. *Towards Quantified Dependent Assertion Logic.* In: Automated
    Reasoning in Quantified Non-Classical Logics (ARQNL 2026), Lisbon, 2026.
