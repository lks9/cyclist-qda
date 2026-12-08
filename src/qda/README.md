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

Termination needs no variant in the input: the candidates are the
differences of the exit conditions and, if they give no proof, the
parameters, of which one may decrease on one path and another on another
(`examples/qda/arith/gcd.qda`; see [doc/strategy.md](doc/strategy.md#recursion)).
A variant the prover does not find can be given by an ordinary assertion,
the *variant assertion*:

```
assert V: &tar == G && <0>I -> exists<0> s. [$.0](t < @s t);
assert V: &tar == G && <0>I -> exists<0> s. [i.0](t < @s t);
```

The first form is for a loop: if there is a next iteration, `t` decreases
from this entry to the next one. The second is for a recursive call of `G`
at line `i`. The bound `0 <= t` need not be stated: the termination proof
shows it where it needs it (not at the last iteration, which exits). `V` is about one
iteration or call and is proved like every other assertion; once proved, it
is a hypothesis at every frame of `G`, and `t` is tried first as the
variant of `G`. A wrong variant assertion is not proved and not used.

ASCII syntax of formulas (precedence from weak to strong):

| QDA [1]                   | ASCII                              |
|---------------------------|------------------------------------|
| `φ ↔ ψ`, `φ → ψ`          | `phi <-> psi`, `phi -> psi`        |
| `φ ∨ ψ`, `φ ∧ ψ`, `¬φ`    | `phi \|\| psi`, `phi && psi`, `!phi` |
| `∃k. φ`, `∀k. φ`          | `exists k. phi`, `forall k. phi`   |
| `∃⟨α⟩σ. φ`, `∀[α]σ. φ`    | `exists<alpha> s. phi`, `forall[alpha] s. phi` |
| `↓σ φ`                    | `here s. phi`                      |
| `σ` (nominal)             | `s` (a bound state variable as a formula) |
| `⟨α⟩φ`, `[α]φ`            | `<alpha>phi`, `[alpha]phi`         |
| `@σ φ`, `@σ t`            | `@s phi`, `@s t`                   |
| `t ≤ t'`, `<`, `=`, ...   | `t <= t'`, `<`, `==`, `!=`, `>=`, `>` |
| `tar = F`, `tar ≠ F`      | `&tar == F`, `&tar != F` (`F` a procedure) |
| `@σ tar = F`              | `@s &tar == F`, `@s &tar != F`     |
| `x[t]`, `x`               | `x[t]`, `x` (= `x[0]`)             |
| `t + t'`, `-`, `·`        | `t + t'`, `t - t'`, `t * t'`, `-t` |
| `t div t'`, `t mod t'`, `\|t\|` | `t / t'`, `t % t'`, `abs(t)` (SMT-LIB, see [doc/calculus.md](doc/calculus.md#integer-operations-extension)) |
| `ite(φ, t, t')`           | `phi ? t : t'` (weakest, as in C)  |
| `t ≠ 0`, `ite(φ, 1, 0)`    | `t` where a formula is expected, `phi` where a term is expected (as in C) |
| `Perm(A, B, l, h)`        | `Perm(a, @s a, l, h)`              |
| `TRUE`, `FALSE`           | `TRUE`, `FALSE`                    |

Relations: letters `0`, `1`, ... (lines), `$` (iteration), `#` (return),
`any` (any letter), `num` (any letter but `#` and `$`: a line `0`, ...,
`n_F - 2` of the frame; an extension, see [doc/calculus.md](doc/calculus.md)),
`empty`, `eps`, and `alpha.beta`, `alpha | beta`, `alpha*`, with
parentheses. The state `eps` is the root. In Unicode output, `any` is `•` and
`num` is `∘`.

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
`if`. Expressions in programs are the terms above without `@` and
`&tar`, also with `*`, `/`, `%`, `abs` and `?:`. The target of a call is a procedure, declared by `fn` or by
`extern`; a call has one argument per parameter.

A program may take the procedures of another by `include "file.repeat";`
(relative to it); its own procedures have other names. So a variant of a
program states only what it adds, as the negative tests do
(`examples/qda/interactive/negative/atm_fourtries.repeat` adds `ATM_BUG`, `ATM` of
`atm.repeat` with four attempts). The checksum of a proved input file
covers the programs included.

Unknown code is a procedure declared by `extern F(p1, ..., pm)`: its
parameters are known, its body is not (App. K of [1]: a procedure without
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
The output lists them (`AXIOM`, `ASSUMED`). See `examples/qda/interactive/phone.qda`.

The bounds of the proof search for an input file can be given in the
file, as on the command line (*Budget*, *Bounds of the search* and
*Effort of the steps* below; an option given on the command line wins):

```
options --steps 220000 --rlimit 1000000;
```

They are part of the file and so of its checksum; the output lists those
in effect (`options: ...`). See `examples/qda/libraries/negative/adt_wrongrely.qda`.

An assumption that another input file proves is read from that file:

```
assume_file "adt_sort.qda";
define Le(x, y) := y <= x;
```

The assertions of `adt_sort.qda` (path relative to the input file) and
its assumptions are assumptions here, with its abbreviations; an
assertion declared by `assert_helper` instead of `assert` is proved the
same way but not read (e.g. the loop invariants of a library procedure).
A relation of that file is replaced by an abbreviation of the same name
and arity defined here (before or after the `assume_file`): then the axioms of that
file about it are assertions here (proof obligations), otherwise its
relations and axioms are read as such. Its assertions are about its own
program: a procedure in both programs must have the same parameters, and
if it has a body in both, the same body; a procedure that is `extern`
there may be anything here (`examples/qda/libraries/adt_sort_asc.qda` reads the
library `adt_sort.qda`, `examples/qda/libraries/sum.qda` reads `fold.qda`). A file read by `assume_file` may read others itself; what it reads is
read with it, and a relation of such a file that it defines is replaced
there (the axioms about it are its assertions). Each file is read once
for an input file: a file reached twice, by a cycle or by two ways, is an
error (`examples/qda/libraries/sum_twice.qda` reads `sum.qda`, which reads
`fold.qda`). A file read must be proved (its checksum record, below); the
verdict names the assumptions of the files read that are not proved.

An assumption of that file about a procedure `G` (`&tar == G && ... ->
...`) that is `extern` there and has a body here is an assertion here (a
proof obligation, proved from the code of `G`), and each assertion of
that file read here has it as a hypothesis about the frames below its
own, the conjunct `exists<0> e. [any*](...)` (a body specification): the
library `adt_sort.qda` assumes `cmpSpec` of its comparison `CMP`, which
`adt_sort_asc.qda` implements and proves (doc/calculus.md, "assume_file").

Unknown code may call procedures of the program back. A *body
specification*

```
assume childrenBody: &tar == CHILDREN
    && (exists<0> entry. [any*](&tar == COUNT && <0>(height < @entry height)
                                -> <#>(0 <= count && (0 < height -> 1 <= count))))
  -> <#>(0 <= count);
```

says: if every frame of `COUNT` inside `CHILDREN` that the condition
admits (here: with a smaller `height` than `CHILDREN` got, `entry` its
entry) returns with a count as stated, then `CHILDREN` returns with
`0 <= count`. It may have one such conjunct for each procedure that
`CHILDREN` may call back, also `CHILDREN` itself. It is the body of
`CHILDREN` in the recursion of the procedures that call each other through
it (doc/strategy.md, "Recursion"); the contract of `CHILDREN` is the same
formula without these conjuncts, and termination follows from the
conditions. As an assertion about a procedure with a body, a body
specification is proved from its code, and then the recursion uses it
instead of the code. See `examples/qda/libraries/tree_count*.qda`, and
`examples/qda/libraries/sum.qda` and `examples/qda/libraries/fold.qda` for a library procedure
that calls back a procedure of the program.

A hypothesis of an assertion may also be about the calls of a procedure
by a path, `[alpha](&tar == G && <0>pre -> psi)`: the calls of `STEP` by
the library `FOLD_RANGE` through its loop are `[1.$*.1]`
(`examples/qda/libraries/fold_range.qda`). For unknown code (here: `FOLD_RANGE` in
`examples/qda/libraries/count_compositions.qda`, which reads the library) it is a
body specification of these calls, and `STEP` may call `FOLD_RANGE` back:
a recursion through the library, whose progress comes from a contract of
the library about the same calls (`rangeBound`, doc/strategy.md,
"Callbacks by a path").

## Usage

```
cyclist qda prove FILE [--proofs] [--trace] [OPTION]...
cyclist qda rules
cyclist qda run FILE... PROC [INPUT...] [--steps N] [--trace] [--seed N]
```

`cyclist qda prove` proves the assertions of the input file `FILE`
(`.qda`); Z3 must be on the path. It lists the axioms and assumptions of
the file and those of the files it reads that are not proved here
(`NAME: AXIOM`, `NAME: ASSUMED`), the files it reads
(`FILE: VERIFIED (checksum)` if proved, by the checksum below, otherwise
`FILE: UNVERIFIED`), then for every assertion `NAME: PROVED`,
`NAME: FAILED` (the search ended without a proof) or `NAME: TIMEOUT` (not
proved within the budget), each with its time (as `(340 ms)`; for an
assertion that gives a loop record, with the time of its lemmas; with
`--stats` also its steps and solver units, as `(4771 ms, 12289 steps,
rlimit 5.4M)`). A failed assertion is followed by the bounds of the
search that it hit, most important first, as `FAILED (12 ms;
--search-depth --symex-nodes)`: raising one of them may find a proof. And
then, below a line of dashes, the verdict, if every assertion is proved
and every file read by `assume_file` is proved: `VERIFIED (4 proved)`;
with axioms of the file or of the files read that are not proved here,
`VERIFIED (4 proved | for: ordTrans, ordTotal)` (the result holds for
every interpretation of the relations that satisfies them); with
assumptions not proved here, `VERIFIED CONDITIONALLY (2 proved |
assuming: cardRet, pinRet, ...)` (each list: the first two, all are
listed above). An axiom about a relation defined here and an
assumption about a procedure implemented here are proof obligations, not
in the lists. Otherwise the verdict is `FAILURE (3 proved, 1 failed, 1
timeout)`, or `FAILURE (4 proved | adt_sort.qda unverified)` if a file
read is not proved; a count that is 0 is left out.

A file read is proved if its record `FILE.verified` has the checksum of
its present contents, its program and the files it reads: a run that
verifies a file writes this record. With `--recursive`, the files read
are proved first, each by a run of its own with the same options. With `--proofs`, a proved assertion is
followed by its derivation and every lemma it depends on (the cyclic
proofs of the loop, recursion and contract lemmas, the basic dependent
assertions with their symbolic executions); with `--trace`, the search
is printed on stderr, also where it fails. After a lemma is cut off, an
assertion that is not proved is `TIMEOUT` too, as it may lack the lemma.

The options of `cyclist qda prove` (also in `cyclist qda prove --help`),
by kind and importance:

*Output*:

| Option | Output |
|--------|--------|
| `--proofs` | the derivation of each proved assertion and every lemma it depends on |
| `--stats` | the steps and solver units of each assertion, and statistics after the results: basic dependent assertions, solver calls, every search with its rounds, the bounds hit (how often) and the largest values reached (depths of Cyclist's searches, of a solver query, nodes of symbolic execution, unrolled iterations), to choose the options |

*Debugging* (the inside of the search):

| Option | Output |
|--------|--------|
| `--trace` | the search on stderr, also where it fails |
| `--trace-cyclic` | every rule application of Cyclist's proof searches on stderr |
| `--smt-dump DIR` | every query of the arithmetic oracle, as files in `DIR` |
| `--records` | the loop records that the planner reads from the assertions (loop, invariant, exit assertion, variants) |

*Budget* (resources, not bounds of the search; the steps and the solver
limit do not depend on the speed of the machine, the seconds do):

| Option | Default | Limit |
|--------|---------|-------|
| `--steps N` | none | the steps of each assertion, and of each contract and invariant lemma of a loop or recursion (search steps, rule applications of the cyclic search, steps of symbolic execution and of the matching of members, solver queries) |
| `--timeout S` | none | the seconds of each assertion, as with `--steps` |
| `--rlimit N` | 5000000 | each solver query (Z3's rlimit; a lower one may fail queries that the default proves) |

*Bounds of the search* (they decide whether a proof is found; larger ones
may find more proofs and take longer, doc/strategy.md):

| Option | Default | Bound |
|--------|---------|-------|
| `--search-depth N` | 60 | the proof search for an assertion, before a leaf is a basic dependent assertion |
| `--invariant-depth N` | 24 | Cyclist's search for the invariant lemma of a loop |
| `--recursion-depth N` | 12 | Cyclist's search for a recursion through `k` call sites: `N + M k` |
| `--recursion-depth-per-call M` | 4 | ... with `M` per call site |
| `--body-depth N` | 24 | the derivation of the hypotheses of a body specification from contracts |
| `--unroll N` | 10 | the iterations of a loop that symbolic execution unrolls |

*Effort of the steps* (limits that rarely decide a proof):

| Option | Default | Limit |
|--------|---------|-------|
| `--symex-fuel N` | 3000 | the rule applications of symbolic execution per branch of a basic dependent assertion |
| `--symex-nodes N` | 2000 | the search nodes of symbolic execution per basic dependent assertion |
| `--smt-instances F` | 1 | a factor on the instances of the axioms given to the solver with a query (chains of relations of depth 5 and 400 targets, 2000 swaps for `Perm`) |
| `--contract-instances N` | 8 | the instances of the parameters of a contract offered at a frame |
| `--quick-rlimit N` | 100000 | the solver limit of the quick checks that decide branches |

`cyclist qda rules` prints the derived rules and their derivations.

`cyclist qda run` runs the procedure `PROC` of the program `FILE` (a
`.repeat` file; several are linked: a procedure `extern` in one has the
body of another, as for a library) on a concrete input with the
semantics of `Exec` (Table 1 of [1]) and prints the memory of its frame
at the return. An input is `x=5`, `a[3]=7` or `a=[3,1,2]` (from index
0); every other value of `PROC` at its entry is 0. The other values are
arbitrary, as in the semantics: the locals at the entry of a called
frame and the parameters of extern procedures at their return; they come
from a seed, printed first (`--seed N` repeats a run). With `--trace`,
every state of the execution is printed with its line. For example, `cyclist qda run examples/qda/sorting/quick.repeat
QSORT 'a=[3,1,2]' lo=0 hi=3`, or with the library ASORT, `cyclist qda run
examples/qda/libraries/adt_sort_desc.repeat examples/qda/libraries/adt_sort.repeat ASORT
'a=[3,1,2]' len=3`.


## Design

The modules, in order of dependence:

| Module    | Contents |
|-----------|----------|
| `Ast`, `Program`, `Parse` | formulas, programs, the parsers |
| `Exec`    | executions (Table 1 of [1]) |
| `Smt`     | the arithmetic oracle (Z3), with the theory of `Perm` |
| `Seq`     | sequents; their thread values (Def. 6.8 of [1]) are the Cyclist tags |
| `Kernel`  | the primitive rules (Figs. 2–4 of [1]); each rule computes the premises of a conclusion and checks its side conditions; the checking and instantiation of schemas of derived rules |
| `Derived` | the derived rules as schemas with their derivations from primitive rules (not trusted: checked by `Kernel`), and `Kernel` included: the provers use this module |
| `Deriv`   | derivations made of rule applications; conversion to Cyclist proofs |
| `Symex`   | the symbolic execution prover (basic dependent assertions) |
| `Plan`    | reads loop invariants and exit assertions from the assertions |
| `Logic`   | the cyclic prover; the invariant lemmas and the search for recursions (contracts of loops and recursive procedures) |
| `Prove`   | the commands `prove` and `rules` |
| `Run`     | the command `run`, with `Exec` |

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
(`--stats`, by `PROVE_OPTS`). Timings belong in such archives, not in the
documentation.

## Use of generative AI

See [AI-DECLARATION.md](AI-DECLARATION.md).

## References

[1] L. Grätz. *Quantified Dependent Assertion Logic for Software
    Verification with Cyclic Proofs.* Unpublished manuscript.

[2] L. Grätz. *Dependent Assertion Logic for Modular Software Verification.*
    In: Theoretical Aspects of Software Engineering (TASE 2025), LNCS 15841,
    pp. 30–48. Springer, 2025.

[3] L. Grätz. *Dependent Assertions for Specification and Control Flow
    Verification.* Doctoral thesis, Technische Universität Darmstadt, 2026.
    doi:10.26083/tuda-8042.

[4] L. Grätz. *Towards Quantified Dependent Assertion Logic.* In: Automated
    Reasoning in Quantified Non-Classical Logics (ARQNL 2026), Lisbon, 2026.
