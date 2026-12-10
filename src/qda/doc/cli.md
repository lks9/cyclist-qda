# Command Line

References `[n]` refer to [../README.md](../README.md#references).

---

## Table of Contents

* [Commands](#commands)
* [Verdicts & Output Format](#verdicts--output-format)
* [Proof Inspection](#proof-inspection)
* [When a Proof Fails](#when-a-proof-fails)
* [Options (`cyclist qda prove`)](#options-cyclist-qda-prove)
  * [Output](#output)
  * [Debugging](#debugging)
  * [Budget](#budget)
  * [Bounds of the Search](#bounds-of-the-search)
  * [Effort of the Steps](#effort-of-the-steps)
* [Inspecting Derived Rules (`cyclist qda rules`)](#inspecting-derived-rules-cyclist-qda-rules)

---

## Commands

```bash
cyclist qda prove FILE [--proofs] [--trace] [OPTION]...
cyclist qda rules
cyclist qda run FILE... PROC [INPUT...] [--steps N] [--trace] [--seed N]
```

> **Prerequisite:** `z3` must be available on your system `PATH`.

* **`cyclist qda prove`:** Verifies all assertions in `FILE` (`.qda`).
* **`cyclist qda rules`:** Prints all derived calculus rules and their
  derivations.
* **`cyclist qda run`:** Executes a `.repeat` procedure on concrete inputs
  (see [repeat.md](repeat.md#running-programs-cyclist-qda-run)).

---

## Verdicts & Output Format

When running `cyclist qda prove FILE`, Cyclist prints results in four stages:

1. **Trusted Hypotheses:** Lists the axioms (`NAME: AXIOM`) and assumptions
   (`NAME: ASSUMED`) of `FILE` and those of the files it reads that are not
   proved here.
2. **Imported File Status:** Prints `FILE: VERIFIED (checksum)` if a matching
   `.verified` record exists, or `FILE: UNVERIFIED` otherwise.
3. **Per-Assertion Results:** Each assertion is reported with its elapsed
   time (including lemma times for assertions with loop records; `--stats`
   also adds search steps and Z3 `rlimit`, e.g.,
   `(4771 ms, 12289 steps, rlimit 5.4M)`):
   * `NAME: PROVED (340 ms)` — Proof succeeded.
   * `NAME: FAILED (12 ms; --search-depth --symex-nodes)` — Search ended
     without a proof; the listed flags are the bounds it hit, most important
     first (raising one of them may find a proof).
   * `NAME: TIMEOUT` — Budget (`--steps` or `--timeout`) was exhausted, or a
     lemma it may need was cut off.
4. **Final Verdict** (printed below a line of dashes):
   * `VERIFIED (4 proved)` — Every assertion and every file read by
     `use_proved` is proved, with no unproved axioms or assumptions.
   * `VERIFIED (4 proved | for: ordTrans, ordTotal)` — Proved under the
     listed trusted axioms (the result holds for every interpretation of the
     relations that satisfies them).
   * `VERIFIED CONDITIONALLY (2 proved | assuming: cardRet, pinRet, ...)` —
     Proved under the listed unproved assumptions.
   * `FAILURE (3 proved, 1 failed, 1 timeout)` — Verification failed.
     A failed or timed-out assertion is not shown to be
     false and there are bounds limiting the proof search
     (see [When a Proof Fails](#when-a-proof-fails)). Soundness implies
     FAILURE when hitting e.g. the loop unroll bound without closing the
     proof, *unlike* in bounded model checking.
   * `FAILURE (4 proved | adt_sort.qda unverified)` — A file read is not
     proved.

   Each list names the first two; all are listed above. Axioms about
   relations defined in `FILE` and assumptions about procedures implemented in
   `FILE` are proof obligations and do not appear in these lists.

---

## Proof Inspection

* **Recursive verification (`--recursive`):** Proves the files read by
  `use_proved` first, each by a run of its own with the same options.
  Without it, a file read must be proved already; otherwise the verdict is
  `FAILURE`.
* **Proof derivations (`--proofs`):** Prints each proved assertion followed
  by its derivation and every lemma it depends on (cyclic proofs of loop,
  recursion, and contract lemmas, plus basic dependent assertions with their
  symbolic executions).
* **Search trace (`--trace`):** Streams search progress to `stderr`,
  including where a search fails.
* **Cut-off lemmas:** After a lemma is cut off by a budget limit, an
  assertion that is not proved is also reported as `TIMEOUT`, as it may lack
  the lemma.

---

## When a Proof Fails

A failed proof does not show that the assertion is false: the search may
have been too small, or the prover may need a helper assertion. In order:

1. **Bounds named after `FAILED`:** `NAME: FAILED (40.9 s; --unroll)` lists
   the bounds the search hit, most important first. Raise the first one
   (e.g., `--search-depth 80`); to keep the setting with the file, put it in
   an `options` line ([specification.md](specification.md#file-level-search-options)).
   `--stats` shows all bounds hit and how close the search came to the
   others.
2. **`TIMEOUT`:** Raise `--steps` or `--timeout`. If an earlier lemma was cut
   off, the assertion may only lack that lemma; the lemma's assertion is the
   one to look at.
3. **`FAILED` without a bound:** The search ended within all bounds. Look for
   a reason with:
   * **`cyclist qda run`** on small inputs
     ([repeat.md](repeat.md#running-programs-cyclist-qda-run)): if the
     program does not do what the assertion says, the assertion (or the
     program) is wrong. `--trace` shows the states, named as in
     [specification.md](specification.md#states--paths).
   * **`--trace`** on the prover: `[logic] basic dependent assertion: …`
     followed by `not proved` names a sequent that symbolic execution could
     not prove, and `[symex] stuck: …` shows the sequent where it stopped.
     A missing fact there points to a missing hypothesis.
4. **Add a helper:** State what is missing as an `assert_helper` in the same
   file. It is proved like an assertion and used for the others, but not
   exported by `use_proved`:
   * a loop invariant `&tar == F && <0>pre -> [i.$*.0] I` for the loop
     called at line `i`, if the loop does not keep the facts the proof needs
     (see [strategy.md](strategy.md#loop--recursion-records-plan));
   * a contract `&tar == G && <0>pre -> <#>post` of a called procedure `G`,
     if the proof needs a fact about `G` that no assertion states;
   * a variant assertion, if termination is not found
     ([specification.md](specification.md#termination-variants)).
5. **Imported file unverified:** For `FAILURE (… | FILE.qda unverified)`, prove
   the `FILE.qda` first, or pass `--recursive`. It got imported by
   `use_proved "FILE.qda";` and counts as proved if its checksum file
   `FILE.qda.verified` matches the current checksum. The
   checksum comes from `FILE.qda`, and all programs and all specifications
   it depends on. A run that verifies a file automatically writes this
   record.

The negative examples (`examples/qda/*/negative/`) show typical failures,
each with the reason in its header comment.

---

## Options (`cyclist qda prove`)

*(Also available via `cyclist qda prove --help`, ordered by kind and
importance.)* The kinds *Budget*, *Bounds of the Search* and *Effort of the
Steps* may also be given in the input file
([specification.md](specification.md#file-level-search-options)).

### Output

| Option | Output |
| :--- | :--- |
| `--proofs` | Print the derivation of each proved assertion and every lemma it depends on. |
| `--stats` | Print steps and solver units per assertion, plus summary statistics after the results (basic dependent assertions, solver calls, search rounds, bounds hit and their counts, and max depths/nodes/unrolled iterations reached) to help tune options. |

### Debugging

*Inspect the internal behavior of the proof search.*

| Option | Output |
| :--- | :--- |
| `--trace` | Print the proof search on `stderr`, including where it fails. |
| `--trace-cyclic` | Print every rule application of Cyclist's proof searches on `stderr`. |
| `--smt-dump DIR` | Write every query of the arithmetic oracle as files in `DIR`. |
| `--records` | Print the loop records that `Plan` reads from the assertions (loop, invariant, exit assertion, variants). |

### Budget

*Budgets cap resource consumption; they are not bounds of the search.
`--steps` and `--rlimit` are independent of machine speed; `--timeout`
depends on it.*

| Option | Default | Limit |
| :--- | :--- | :--- |
| `--steps N` | *none* | Max steps per assertion and per contract/invariant lemma of a loop or recursion (search steps, cyclic rule applications, symbolic execution steps, member matching, and solver queries). |
| `--timeout S` | *none* | Max seconds per assertion (and per lemma, as with `--steps`). |
| `--rlimit N` | `5000000` | Z3 resource limit (`rlimit`) per solver query (a lower value may fail queries that the default proves). |

### Bounds of the Search

*Search bounds determine whether a proof is found; raising them may find more
proofs at the cost of longer runtimes (see [strategy.md](strategy.md)).*

| Option | Default | Bound |
| :--- | :--- | :--- |
| `--search-depth N` | `60` | Proof search depth for an assertion before a leaf becomes a basic dependent assertion. |
| `--invariant-depth N` | `24` | Cyclist's search depth for the invariant lemma of a loop. |
| `--recursion-depth N` | `12` | Base depth of Cyclist's search for a recursion through `k` call sites (`N + M * k`). |
| `--recursion-depth-per-call M` | `4` | Additional recursion search depth `M` added per call site. |
| `--body-depth N` | `24` | Depth for deriving the hypotheses of a body specification from contracts. |
| `--unroll N` | `10` | Max frames that symbolic execution enters again (loop iterations and recursive calls), per procedure. |

### Effort of the Steps

*Fine-grained limits that rarely decide whether a proof exists.*

| Option | Default | Limit |
| :--- | :--- | :--- |
| `--symex-fuel N` | `3000` | Symbolic execution rule applications per branch of a basic dependent assertion. |
| `--symex-nodes N` | `2500` | Symbolic execution search nodes per basic dependent assertion. |
| `--smt-instances F` | `1` | Scaling factor on axiom instances sent to Z3 with a query (chains of relations of depth 5 and 400 targets; 2000 swaps for `Perm`). |
| `--contract-instances N` | `8` | Max instances of a contract's parameters offered at a frame. |
| `--quick-rlimit N` | `100000` | Solver `rlimit` for quick feasibility checks that decide branches. |

---

## Inspecting Derived Rules (`cyclist qda rules`)

```bash
cyclist qda rules
```

Prints all derived calculus rules along with their kernel-checked derivations
(see [calculus.md](calculus.md#derived-rules-derived)).
