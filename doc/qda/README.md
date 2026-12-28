# QDA: Quantified Dependent Assertions for `Repeat_arr`

`cyclist qda prove <FILE>` verifies dependent assertions—formulas of
**Quantified Dependent Assertion Logic (QDA)** [1, 4]—about programs written in
the **`Repeat_arr`** language.

---

## Quickstart

> **Prerequisite:** `z3` must be installed and available on your `PATH`.

```bash
# Verify a specification against a Repeat_arr program
cyclist qda prove examples/qda/sorting/insertion_sort/insertion_sort.qda.md

# Verify and print full cyclic derivations and symbolic execution trees
cyclist qda prove examples/qda/sorting/insertion_sort/insertion_sort.qda.md --proofs

# Link and verify the program of a proved file, then execute a procedure
cyclist qda run examples/qda/sorting/quick/qsort.qda.md QSORT 'a=[3,1,2]' lo=0 hi=3
```

---

## Documentation

* **[`Repeat_arr` Language Guide](repeat.md)** — Syntax,
  numbered lines, `repeat` loops, `ref` parameters, `extern` procedures,
  `include`, and concrete execution (`cyclist qda run`).
* **[QDA Specification Guide](specification.md)** — `.qda.md` file
  format, states and paths, ASCII formula syntax and precedence, path
  relations, termination variants, assumptions, modular verification
  (`use_proved`), and callbacks.
* **[CLI & Tuning Reference](cli.md)** — Commands, verification
  verdicts, `.verified` checksums, what to do when a proof fails, and the
  limits of the proof search.
* **[Proof Calculus](calculus.md)** — Primitive rules,
  machine-checked derived rule schemas, and extensions (`repeat`, integer
  ops).
* **[Proof Search Strategy](strategy.md)** — How the provers
  decompose specifications into lemmas and basic dependent assertions.
* **[Future Work](future.md)** — Known gaps and planned
  improvements.
* **[Examples](../../examples/qda/README.md)** — All examples by topic, with
  the negative tests and what each shows.

---

## How It Works

Verifying a program against a QDA specification has three parts:

```text
  Specification (.qda.md) & Program (.repeat)
                     │
                     ▼
        ┌─────────────────────────┐
        │  1. Planning            │  Reads off the calls, variants and
        │     (Plan, Prove)       │  body specifications; hands out
        └────────────┬────────────┘  the assertions
                     │  call structure & variants
                     ▼
        ┌─────────────────────────┐
        │  2. Cyclic Prover       │  Program-independent proof logic;
        │     (Assertion_prover)  │  handles induction & recursion
        └────────────┬────────────┘
                     │  cycle-free proof obligations
                     ▼
        ┌─────────────────────────┐
        │  3. Symbolic Execution  │  Steps through program lines
        │     (Symex_prover + Z3) │  and verifies arithmetic
        └─────────────────────────┘
```

1. **Planning (`Plan`, `Prove`):** `Plan` reads off the program which
   procedures call each other and which terms may decrease (from the exit
   conditions and from variant assertions), so that the cyclic prover never
   reads the program itself. `Prove` hands each assertion to the provers, with
   the assumptions and assertions it names, in the order of the file or in
   parallel jobs (`--jobs`), and decides the verdict.
2. **Cyclic Reasoning (`Assertion_prover`):** Instead of reasoning about code
   and induction at the same time, the cyclic prover handles all high-level
   logic (loop induction, recursion, and termination) on its own. Whenever it
   reaches a point that depends on the actual program code (like what one
   iteration of a loop does), it leaves that check as a small, cycle-free
   subgoal called a *basic dependent assertion* (Grätz 2025).
3. **Symbolic Execution (`Symex_prover`):** Each basic dependent assertion is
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
| `Exec` | Concrete operational semantics for `Repeat_arr` (Table 1 of Grätz 2027). |
| `Smt` | Arithmetic oracle interface (Z3), including the theory of `Perm`. |
| `Seq` | Sequent representation; thread values (Def. 4.8 of Grätz 2027) map to Cyclist tags. |
| `Kernel` | Primitive calculus rules (Figs. 1–2 of Grätz 2027), premise computation, side-condition checking, schema validation/instantiation, and derivations (`Kernel.Derivation`: checked nodes, translation to Cyclist proofs, registration of lemmas). |
| `Derived` | Derived rule schemas bundled with primitive derivations (checked by `Kernel`, not trusted); re-exports `Kernel` to provers. |
| `Deriv` | Helpers for derivations (not trusted): applying rules, traversals, printing. |
| `Symex_prover` | Symbolic execution prover for basic dependent assertions. |
| `Plan` | Reads off the program its calls and exit conditions, and off the assertions their variants and body specifications. |
| `Proof_helpers` | Small steps of derivations in the cyclic prover. |
| `Lemmas` | What is proved or assumed, and what each assertion is used for. |
| `Modal_prover` | The cyclic tableau for the modal part of QDA (modalities over paths, named states); makes all cycles. A program is its theory, given by `Iteration_prover` and `Contract_prover`. |
| `Basic_assertions` | Basic dependent assertions: chooses formulas and contracts for `Symex_prover`. |
| `Iteration_prover` | Proves invariants and other assertions about iterations or nested calls. |
| `Contract_prover` | Proves contracts of loops and recursive procedures. |
| `Assertion_prover` | Proof steps for an assertion: by logic alone, its contract instances and parts, and its root form. |
| `Prove` | Implements the `prove` and `rules` CLI subcommands: the order of the attempts (logic alone, the two provers above, or one question to `Symex_prover`), the assertions of a file in order or in jobs, and the verdict. |
| `Run` | Implements the `run` CLI subcommand using `Exec`. |

### Trusted Kernel & Soundness

Soundness rests on `Kernel` (where rule applications and derivations are
private types), formula normalization, `Smt`, and Cyclist's global soundness
check:

* **Strict Layer Separation:** Every rule application is tagged as *logical*,
  *program*, or *lemma* (a proved sequent; its instances follow by `subst`
  and `wk`).
  The cyclic prover uses no program rule, and warns about a cyclic proof that
  contains one; `Symex_prover` makes no back-links and applies no lemmas.
* **Acyclic Lemma Dependencies:** A lemma is registered only after its own
  derivation has been completely checked, preventing circular dependencies.
* **Machine-Checked Derived Rules:** Rules beyond Grätz 2027 are encoded as
  schemas whose derivations from primitive rules are verified once by `Kernel`
  (per shape: word length, number of alternatives) and instantiated on demand.
  Only two derived rules (`in-eps-L` across all occurrences, and `re*, arith`)
  rely on manual proofs (see
  [calculus.md](calculus.md)).

---

## Limitations

* **Loop Contracts:** The contract of a loop or recursion must be stated; it is
  not found. Without one that fits, a loop is unrolled by symbolic execution
  (without end, unless `--unroll` limits it), which succeeds only if branch
  conditions determine the number of iterations.
* **Variant Generation:** Termination variants are taken from variant assertions
  and exit conditions (`if a <= b return` and `if a < b return` yield `a - b`;
  `if a == b return` yields `a - b` and `b - a`). Others must be stated.
* **Values of Outer Procedures:** The contract of a loop can name values of the
  procedure that calls the loop, but not of those further up.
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
  `benchmarks/qda/tests.txt`. A test also fails at a warning (each run has
  `--fatal-warnings`, so the first warning stops it), without a verdict, or
  at a timeout.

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

* A. Das and M. Girlando (2022). *Cyclic proofs, hypersequents, and transitive
  closure logic.* In: IJCAR 2022, LNCS 13385, pp. 509–528. Springer.
* J.-C. Filliâtre and N. Magaud (1999). *Certification of sorting algorithms
  in the Coq system.* In: Theorem Proving in Higher Order Logics: Emerging
  Trends.
* L. Grätz (2025). *Dependent Assertion Logic for Modular Software
  Verification.* In: Theoretical Aspects of Software Engineering (TASE 2025),
  LNCS 15841, pp. 30–48. Springer.
* L. Grätz (2026). *Towards Quantified Dependent Assertion Logic.* In:
  Automated Reasoning in Quantified Non-Classical Logics (ARQNL 2026), Lisbon.
* L. Grätz (2027). *Quantified Dependent Assertion Logic for Software
  Verification with Cyclic Proofs.* Unpublished manuscript.
* L. Grätz, R. Hähnle and R. Bubel (2022). *Finding semantic bugs fast.* In:
  Fundamental Approaches to Software Engineering (FASE 2022), LNCS 13241, pp.
  145–154. Springer.
* R. E. Ladner (1977). *The computational complexity of provability in systems
  of modal propositional logic.* SIAM Journal on Computing 6(3):467–480.
* C. S. Lee, N. D. Jones and A. M. Ben-Amram (2001). *The size-change
  principle for program termination.* In: POPL 2001, pp. 81–92. ACM.
* P. H. Schmitt and R. Bubel (2016). *Theories.* In: W. Ahrendt, B. Beckert,
  R. Bubel, R. Hähnle, P. H. Schmitt and M. Ulbrich (eds.), Deductive Software
  Verification – The KeY Book, LNCS 10001, pp. 149–166. Springer.
* K. Segerberg (1977). *A completeness theorem in the modal logic of
  programs.* Notices of the American Mathematical Society 24(6):A-552.
