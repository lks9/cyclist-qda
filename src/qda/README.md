# QDA: Quantified Dependent Assertions for `Repeat_arr`

`cyclist qda prove <FILE>` verifies dependent assertions—formulas of
**Quantified Dependent Assertion Logic (QDA)** [1, 4]—about programs written in
the **`Repeat_arr`** language.

---

## Quickstart

> **Prerequisite:** `z3` must be installed and available on your `PATH`.

```bash
# Verify a specification against a Repeat_arr program
cyclist qda prove examples/qda/sorting/insertion_sort.qda

# Verify and print full cyclic derivations and symbolic execution trees
cyclist qda prove examples/qda/sorting/insertion_sort.qda --proofs

# Execute a Repeat_arr procedure on concrete inputs
cyclist qda run examples/qda/sorting/quick.repeat QSORT 'a=[3,1,2]' lo=0 hi=3
```

---

## Documentation

* **[`Repeat_arr` Language Guide](doc/repeat.md)** — Syntax, numbered lines,
  `repeat` loops, `ref` parameters, `extern` procedures, `include`, and
  concrete execution (`cyclist qda run`).
* **[QDA Specification Guide](doc/specification.md)** — `.qda` file format,
  states and paths, ASCII formula syntax and precedence, path relations, termination variants,
  axioms/assumptions, modular verification (`use_proved`), and callbacks.
* **[CLI & Tuning Reference](doc/cli.md)** — Commands, verification verdicts,
  `.verified` checksums, what to do when a proof fails, resource budgets, and
  search-bound flags.
* **[Proof Calculus](doc/calculus.md)** — Primitive rules, machine-checked
  derived rule schemas, and extensions (`repeat`, integer ops).
* **[Proof Search Strategy](doc/strategy.md)** — How `Plan`, `Logic`, and
  `Symex` decompose specifications into lemmas and basic dependent assertions.
* **[Future Work](doc/future.md)** — Known gaps and planned improvements.
* **[Examples](../../examples/qda/README.md)** — All examples by topic, with
  the negative tests and what each shows.

---

## How It Works

Verifying a program against a QDA specification happens in three steps:

```text
  Specification (.qda) & Program (.repeat)
                     │
                     ▼
        ┌─────────────────────────┐
        │   1. Planning           │  Orders assertions bottom-up;
        │      (Plan)             │  extracts loops, invariants, variants
        └────────────┬────────────┘
                     │  formulas & terms of the lemmas
                     ▼
        ┌─────────────────────────┐
        │  2. Cyclic Prover       │  Program-independent proof logic;
        │     (Logic / Cyclist)   │  handles induction & recursion
        └────────────┬────────────┘
                     │  loop-free proof obligations
                     ▼
        ┌─────────────────────────┐
        │  3. Symbolic Execution  │  Steps through program lines
        │     (Symex + Z3)        │  and verifies arithmetic
        └─────────────────────────┘
```

1. **Planning (`Plan`):** The planner reads your assertions and the program to
   identify loops, loop invariants, exit conditions, and termination measures.
   It orders the assertions from bottom to top along the call graph, so helper
   procedures are verified before their callers, and it provides the call
   structure of the program (the calls of each line, the call sites of a
   recursion), so that `Logic` never reads the program itself. It generates
   the formulas and terms the later steps work with: for each loop or
   recursion the invariant with the frame equations, the exit assertion, the
   hypotheses about the frames below, the candidate termination terms, and the
   parameters of the lemmas.
2. **Cyclic Reasoning (`Logic`):** In this order, instead of reasoning about
   code and induction at the same time, the cyclic prover handles all
   high-level logic (such as loop induction, recursion, and termination) on its
   own. Whenever it reaches a point that depends on the actual program code
   (like checking that a loop invariant holds across one iteration), it leaves
   that check as a small, cycle-free subgoal called a *basic dependent
   assertion* [2]. It builds these subgoals from the formulas and terms of
   `Plan`, with the frames, labels and hypotheses they need.
3. **Symbolic Execution (`Symex`):** Each basic dependent assertion is
   handled by forward symbolic execution, which steps through program states
   and explores branches. Expressions are evaluated backward along
   execution states. An SMT solver (Z3) handles array theory and arithmetic.
   The symex prover does not use cyclic reasoning or induction.

This split keeps the rules for program statements out of the cyclic proofs,
while Cyclist's soundness checker guarantees that every inductive cycle is
valid.

---

## Design & Architecture

### Modules (in dependency order)

| Module(s) | Responsibility |
| :--- | :--- |
| `Ast`, `Program`, `Parse` | Abstract syntax trees for formulas and programs, plus parsers. |
| `Exec` | Concrete operational semantics for `Repeat_arr` (Table 1 of [1]). |
| `Smt` | Arithmetic oracle interface (Z3), including the theory of `Perm`. |
| `Seq` | Sequent representation; thread values (Def. 6.8 of [1]) map to Cyclist tags. |
| `Kernel` | Primitive calculus rules (Figs. 2–4 of [1]), premise computation, side-condition checking, and schema validation/instantiation. |
| `Derived` | Derived rule schemas bundled with primitive derivations (checked by `Kernel`, not trusted); re-exports `Kernel` to provers. |
| `Deriv` | Proof derivation trees and translation to Cyclist proofs. |
| `Symex` | Symbolic execution prover for basic dependent assertions. |
| `Plan` | Extracts loop invariants, exit assertions, and variants from assertions. |
| `Logic` | Cyclic theorem prover; handles invariant lemmas and recursion/loop contract search. |
| `Prove` | Implements the `prove` and `rules` CLI subcommands. |
| `Run` | Implements the `run` CLI subcommand using `Exec`. |

### Trusted Kernel & Soundness

Soundness rests on `Kernel` (where rule applications are a private type),
`Deriv`, formula normalization, `Smt`, and Cyclist's global soundness check:

* **Strict Layer Separation:** Every rule application is tagged as *logical*,
  *program*, or *lemma* (a proved sequent under substitution and weakening).
  `Logic` rejects derivations containing program rules; `Symex` rejects
  derivations containing back-links or lemmas.
* **Acyclic Lemma Dependencies:** A lemma is registered only after its own
  derivation has been completely checked, preventing circular dependencies.
* **Machine-Checked Derived Rules:** Rules beyond [1] are encoded as schemas
  whose derivations from primitive rules are verified once by `Kernel` (per
  shape: word length, number of alternatives) and instantiated on demand. Only
  two derived rules (`in-eps-L` across all occurrences, and `re*, arith`) rely
  on manual proofs (see [doc/calculus.md](doc/calculus.md)).

---

## Limitations

* **Loop Invariant Discovery:** The cyclic prover only extracts loop
  invariants explicitly stated in assertions of the form `... [w.$*.0] I`
  (where `w` reaches a frame ending in `repeat` or a self-call). Loops and
  recursion without a matching invariant or contract are unrolled by symbolic
  execution, up to `--unroll` (default `10`) frames entered again per
  procedure, which succeeds only if branch conditions determine the number
  of iterations.
* **Variant Generation:** Termination variants are taken first from explicit
  variant assertions, then inferred from exit conditions (`if a <= b return`
  and `if a < b return` yield `a - b`; `if a == b return` yields `a - b` and
  `b - a`), and finally from the parameters of the procedure.
* **Oracle Incompleteness:** Because the Z3 arithmetic oracle is incomplete in
  the presence of quantifiers and `Perm`, valid basic dependent assertions may
  occasionally fail to prove.

---

## Tests & Benchmarks

* **Kernel & Unit Tests:**
  ```bash
  dune test src/qda
  ```
  Verifies all derived rule schemas and ensures unsound schemas, derivations,
  and instances are rejected.

* **Benchmark Suite:**
  ```bash
  make -C benchmarks/qda
  ```
  Runs all examples in `examples/qda` (including negative tests with wrong
  assertions or buggy programs) and compares results against
  `benchmarks/qda/tests.txt`.

* **Archiving Results:**
  ```bash
  make -C benchmarks/qda archive
  ```
  Packages benchmark logs, machine specs, per-file wall-clock/CPU timings
  (`results/times.tsv`), and `--stats` summaries into a `.tar.gz` archive.

---

## Use of Generative AI

See [AI-DECLARATION.md](AI-DECLARATION.md).

---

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
