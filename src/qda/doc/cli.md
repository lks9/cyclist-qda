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
  * [Limits](#limits)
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
   * `NAME: FAILED (12 ms; --unroll)` — Search ended without a proof; the
     listed flags are the limits it hit (raising one of them may find a
     proof).
   * `NAME: TIMEOUT` — `--steps` or `--timeout` was exhausted, or a lemma it
     may need was cut off. The lines below show where the proof was.
   * `NAME: ABORTED` — The run was stopped (Ctrl-C or `kill`). The lines
     below show where the proof was. The assertions after it are listed as
     `not tried`: with `--steps` or `--timeout`, an assertion that does not
     end is given up and the next one is tried.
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
     false (see [When a Proof Fails](#when-a-proof-fails)). Soundness implies
     FAILURE when hitting e.g. the limit of loop unrolling without closing the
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
* **Cut-off lemmas:** After a lemma is cut off by `--steps` or `--timeout`, an
  assertion that is not proved is also reported as `TIMEOUT`, as it may lack
  the lemma.

---

## When a Proof Fails

A failed proof does not show that the assertion is false: the search may
have been too small, or the prover may need a helper assertion. In order:

1. **The proof does not end:** By default the search has no limit. Stop it
   with Ctrl-C (or set `--steps` or `--timeout`): the prover reports what it
   was proving and how far it was, for example

   ```text
   p: loop L entered again 10 times: is an invariant missing?
   p: ABORTED
     proving: p
     loop L: entered again 32 times
     goal: @_w (<#>(m <= i0 && m <= i1))
   ```

   * `loop L: entered again N times` with a growing `N`: the loop is unrolled
     because no invariant or contract fits. The warning (`--unroll-warn`)
     shows this early. State an invariant (step 4), or a stronger one.
   * `search: ..., at depth N` with a growing `N`: the cyclic search finds no
     cycle. The invariant may not be preserved, or no term decreases at the
     recursive calls.
2. **Limits named after `FAILED`:** `NAME: FAILED (761 ms; --unroll)` lists
   the limits the search hit. Raise them or leave them out; to keep a setting
   with the file, put it in an `options` line
   ([specification.md](specification.md#file-level-search-options)).
   `--rlimit` is hit whenever Z3 gives up on a query, which is also common
   for queries that are just not valid.
3. **`FAILED` without a limit:** The search tried everything it can. Look for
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
importance.)* Those under *Limits* may also be given in the input file
([specification.md](specification.md#file-level-search-options)).

### Output

| Option | Output |
| :--- | :--- |
| `--proofs` | Print the derivation of each proved assertion and every lemma it depends on. |
| `--stats` | Print steps and solver units per assertion, plus summary statistics after the results (basic dependent assertions, solver calls, search rounds, limits hit and their counts, and the largest depths, nodes and unrolled iterations reached). |

### Debugging

*Inspect the internal behavior of the proof search.*

| Option | Output |
| :--- | :--- |
| `--trace` | Print the proof search on `stderr`, including where it fails. |
| `--trace-cyclic` | Print every rule application of Cyclist's proof searches on `stderr`. |
| `--smt-dump DIR` | Write every query of the arithmetic oracle as files in `DIR`. |
| `--records` | Print the loop records that `Plan` reads from the assertions (loop, invariant, exit assertion, variants). |

### Limits

*By default only the solver queries are limited: the search goes on until it
finds a proof, has tried everything, or is stopped. All limits but
`--timeout` are independent of the speed of the machine.*

| Option | Default | Meaning |
| :--- | :--- | :--- |
| `--unroll N` | *none* | Max frames that symbolic execution enters again (loop iterations and recursive calls), per procedure. An assertion that needs more is `FAILED`. |
| `--unroll-warn N` | `10` | Print a warning on `stderr` when a procedure is entered again for the `N`th time (once per assertion and procedure; `0`: never). It does not limit the search. |
| `--steps N` | *none* | Max steps per assertion and per contract/invariant lemma of a loop or recursion (search steps, cyclic rule applications, symbolic execution steps, member matching, and solver queries). An assertion that needs more is `TIMEOUT`. |
| `--timeout S` | *none* | Max seconds per assertion (and per lemma, as with `--steps`). |
| `--rlimit N` | `1000000` | Z3 resource limit (`rlimit`) per solver query. Z3 may not end on a query without it; a query that reaches it counts as not proved. |

---

## Inspecting Derived Rules (`cyclist qda rules`)

```bash
cyclist qda rules
```

Prints all derived calculus rules along with their kernel-checked derivations
(see [calculus.md](calculus.md#derived-rules-derived)).
