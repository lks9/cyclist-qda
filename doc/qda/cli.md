# Command Line

References refer to [README.md](README.md#references).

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
cyclist qda prove FILE [--proofs] [--proof-trace] [--quiet | --silent]
                  [OPTION]...
cyclist qda rules
cyclist qda run FILE... PROC [INPUT...] [--steps N] [--run-trace]
                [--seed N] [--unsafe] [OPTION]...
cyclist qda link FILE... [--prove-recursive] [OPTION]...
```

> **Prerequisite:** `z3` must be available on your system `PATH`.

* **`cyclist qda prove`:** Verifies all assertions in `FILE` (`.qda.md`).
* **`cyclist qda rules`:** Prints all derived calculus rules and their
  derivations.
* **`cyclist qda run`:** Links and verifies the program (as `cyclist qda
  link`), then executes a procedure on concrete inputs
  (see [repeat.md](repeat.md#running-programs-cyclist-qda-run)).
* **`cyclist qda link`:** Links the programs of `.repeat` files and the
  programs that `.qda.md` files name (also those of the files they read),
  checks that they fit together, and
  verifies the linked program: the input files are proved and all their
  assumptions are discharged
  (see [repeat.md](repeat.md#linking-programs-cyclist-qda-link)).

---

## Verdicts & Output Format

When running `cyclist qda prove FILE`, Cyclist prints results in four stages.
Each line starts with `ok`, `FAIL` or `trust`, padded to the same width,
then the subject, what holds of it, and the details in brackets:

1. **Trusted Hypotheses:** Lists the assumptions (`trust NAME: assumed`)
   of `FILE` and those of the files it reads that are not proved here.
2. **Imported File Status:** Prints `ok    FILE: proof up to date (used
   checksum)` if its `.verified` record has the trust version of the prover
   and the checksum of its present contents (the file is not proved again),
   otherwise `FAIL  FILE: no proof (checksum missing)` (no record),
   `FAIL  FILE: outdated proof (checksum wrong)` (the record has the
   checksum of an earlier version) or `FAIL  FILE: outdated proof (trust
   version 0, now 1)` (the record was written by a prover before a
   soundness bug was fixed).
3. **Per-Assertion Results:** Each assertion is reported with its elapsed
   time (`--stats`
   also adds search steps and Z3 `rlimit`, e.g.,
   `(4771 ms, 12289 steps, rlimit 5.4M)`):
   * `ok    NAME: proved (340 ms)` — Proof succeeded.
   * `FAIL  NAME: not proved (12 ms; --unroll)` — Search ended without a
     proof; the listed flags are the limits it hit (raising one of them may
     find a proof).
   * `FAIL  NAME: timeout (12 ms)` — `--proof-steps` or `--timeout` was
     exhausted,
     or a lemma it may need was cut off. The lines below show where the
     proof was.
   * `FAIL  NAME: aborted` — The run was stopped (Ctrl-C or `kill`). The
     lines below show where the proof was. The assertions after it are
     listed as `FAIL  NAME, NAME: not tried`: with `--proof-steps` or
     `--timeout`,
     an assertion that does not end is given up and the next one is tried.
4. **Final Verdict** (printed between two lines of dashes):
   * `VERIFIED (4 proved)` — Every assertion and every file read by
     `use_proved` is proved, with no unproved assumptions, and the
     files read are about the same program.
   * `CONDITIONALLY VERIFIED (4 proved | assuming: inputRet, connectRet,
     ...)` — Proved under the listed unproved assumptions, here about the
     environment of `examples/qda/interactive/phone/phone.qda.md` (under one
     about predicates, as `ordTotal` in
     `examples/qda/modularity/sort_api/insertion_sort.qda.md`, the result
     holds for every meaning of the predicates that satisfies it). `cyclist
     qda link` discharges them
     ([repeat.md](repeat.md#linking-programs-cyclist-qda-link)).
   * `CONDITIONALLY VERIFIED (2 proved | link to verify)` —
     A file read by `use_proved` is about another program: the result
     holds for a program linked with it, which
     `cyclist qda link` checks
     ([repeat.md](repeat.md#linking-programs-cyclist-qda-link)).
   * `FAILURE (3 proved, 1 not proved, 1 timeout)` — Verification failed.
     An assertion not proved or timed out is not shown to be
     false (see [When a Proof Fails](#when-a-proof-fails)). Soundness implies
     FAILURE when hitting e.g. the limit of loop unrolling without closing the
     proof, *unlike* in bounded model checking.
   * `FAILURE (5 proved | sort_api.qda.md: no proof)` — The assertions
     are proved, but a file read by `use_proved` is not. It is
     `sort_api.qda.md: outdated proof` if this file, its program or a file
     that it reads was changed after its proof.
   * `FAILURE (1 error)` — `FILE` is not accepted: a syntax error, an error
     in its options or in a file it reads, reported above the verdict, as
     `error: bad.qda.md:3:3: expected ':' (found 'TRUE')`. Nothing is
     proved.

   Each list names the first two; all are listed above. An assumption of a
   file read that `FILE` proves (`assert NAME;`) does not appear in these
   lists.

   The exit statuses follow the Unix conventions, also for `cyclist qda
   link` and `cyclist qda run`: 0 for `VERIFIED` and `CONDITIONALLY
   VERIFIED`, 1 for `FAILURE`, and 2 for trouble: an error (`error: …`,
   `FAILURE (1 error)`), an error of the command line, a warning that
   stops the run (`--fatal-warnings`) or an internal error. A run stopped
   by Ctrl-C gives 130, by `kill` (SIGTERM) 143. The `--help` of each
   command lists them (`EXIT STATUS`).

---

## Proof Inspection

* **Recursive verification (`--prove-recursive`):** Proves the files read
  by `use_proved` whose proof is missing or outdated first, each by a run of
  its own with the same options (the files they read first), after a line
  `...proving FILE`.
  Without it, a file read must be proved already; otherwise the verdict is
  `FAILURE`.
* **Proof derivations (`--proofs`):** Prints each proved assertion followed
  by its derivation and every lemma it depends on (cyclic proofs of loop,
  recursion, and contract lemmas, plus basic dependent assertions with their
  symbolic executions).
* **Search trace (`--proof-trace`):** Streams search progress to `stderr`,
  including where a search fails.

---

## When a Proof Fails

A failed proof does not show that the assertion is false: the search may
have been too small, or the prover may need a helper assertion. In order:

1. **The proof does not end:** By default the search has no limit. Stop it
   with Ctrl-C (or set `--proof-steps` or `--timeout`): the prover reports
   what it was proving and how far it was, for example

   ```text
   warning: p: loop L entered again 10 times: is an invariant missing?
   FAIL  p: aborted
           proving: p
           loop L: entered again 32 times
           goal: @_w (<#>(m <= i0 && m <= i1))
   ```

   * `loop L: entered again N times` with a growing `N`: the loop is unrolled
     because no contract fits: there is none, its precondition does not hold
     here, or it was not proved. The warning (`--unroll-warn`) shows this early.
     State a contract (step 4), or one with a weaker precondition.
2. **Limits named after `not proved`:**
   `FAIL  NAME: not proved (761 ms; --unroll)` lists the limits the search
   hit. Raise them or leave them out; to keep a setting with the file, put
   it in an `options` line
   ([specification.md](specification.md#file-level-search-options)).
   `--rlimit` is hit whenever Z3 gives up on a query, which is also common
   for queries that are just not valid.
3. **`not proved` without a limit:** The search tried everything it can.
   Look for a reason with:
   * **`cyclist qda run --unsafe`** on small inputs (only linked, not
     verified, as the file is not proved;
     [repeat.md](repeat.md#running-programs-cyclist-qda-run)): if the
     program does not do what the assertion says, the assertion (or the
     program) is wrong. `--run-trace` shows the states, named as in
     [specification.md](specification.md#states--paths).
   * **`--proof-trace`** on the prover: `[logic] basic dependent assertion: …`
     followed by `not proved` names a sequent that symbolic execution could
     not prove, and `[symex] stuck: …` shows the sequent where it stopped.
     A missing fact there points to a missing hypothesis.
4. **Add a helper:** State what is missing as an `assert_helper` in the same
   file, before the assertions that need it, and name it after their `by`.
   If a helper is not proved, its result names the main assertions that
   need it, as `FAIL  loopPerm: not proved (…; helper of sortPost)`, and
   theirs say `uses loopPerm, not proved`: look at the helper first. A
   helper that no main assertion names after `by` (directly or through
   other helpers) gives a warning. A helper may be:
   * a contract `&tar == G && <0>pre -> <#>post` of a called procedure or
     loop `G`; for a loop, `pre` must hold at the start of every iteration
     (see [specification.md](specification.md#contracts--invariants));
   * a stronger `post`, if the proof needs a fact about `G` that no assertion
     states, e.g. what `G` does not change;
   * a variant assertion, if termination is not found
     ([specification.md](specification.md#termination-variants)).
5. **Imported file not proved:** For
   `FAILURE (… | FILE.qda.md: no proof)` or
   `FAILURE (… | FILE.qda.md: outdated proof)`, prove `FILE.qda.md` first,
   or pass `--prove-recursive`. It got imported by
   `use_proved "FILE.qda.md";` and counts as proved if its record
   `FILE.qda.md.verified` has the trust version of the prover and the
   current checksum. The checksum comes from `FILE.qda.md`, and all
   programs and all specifications it depends on. A run that verifies a
   file automatically writes this record if the checksum is the same at
   the end of the run as when the file was read, three lines:

   ```
   cyclist QDA
   trust version 1
   checksum 58853a5e1a0730e0043f8181957e6e29
   ```

   The trust version is raised whenever a soundness bug of the prover is
   fixed, so a record of an older trust version, one without a version
   included (version 0), does not count: the file is proved again. A
   record of a newer trust version does not count either
   (`obsolete prover`): it comes from a prover with more fixes.

The negative examples (listed in `examples/qda/README.md`, section
"Negative tests") show typical failures, each with the reason in its text.

---

## Options (`cyclist qda prove`)

*(Also available via `cyclist qda prove --help`, ordered by kind and
importance.)* Those under *Limits* and `--jobs` may also be given in the
input file ([specification.md](specification.md#file-level-search-options)).
An option has the same meaning in every command: `cyclist qda link` takes
these options too, for the proofs that discharge the assumptions (made as
those of assertions, without a program) and for the runs of
`cyclist qda prove` with `--prove-recursive` (the input files given and the
files they read whose proof is missing or outdated); `cyclist qda run`
passes them to its linking (with `--unsafe`, one given is a usage error).
`cyclist qda link --help` and `cyclist qda run --help` list only their own
options and refer to this list.

### Output

| Option | Output |
| :--- | :--- |
| `--prove-recursive` | Prove the files read whose proof is missing or outdated first (see [Proof Inspection](#proof-inspection)). |
| `--proofs` | Print the derivation of each proved assertion and every lemma it depends on. |
| `--stats` | Print steps and solver units per assertion, plus summary statistics after the results (basic dependent assertions, solver calls, limits hit and their counts, and the largest numbers of nodes and unrolled iterations reached). |
| `--fatal-warnings` | Stop at the first warning. The test suite uses it. |
| `--quiet` | Print only the problems (the `FAIL` lines, a warning or an error) and the verdict. |
| `--silent` | Print nothing: the exit status gives the verdict (0, 1 for `FAILURE`, 2 for an error). |

### Jobs

| Option | Default | Effect |
| :--- | :--- | :--- |
| `--jobs N`, `-j N` | `1` | Prove up to `N` assertions at a time, each in a process of its own. An assertion uses only what it names after `by`, by its statement, so no proof waits for another; one counts as proved if its proof is found and what it names counts as proved. A result is reported as soon as its proof and those of the assertions it names are done. An input file may give it ([specification.md](specification.md#file-level-search-options)). |

### Debugging

*Inspect the internal behavior of the proof search.*

| Option | Output |
| :--- | :--- |
| `--proof-trace` | Print the proof search on `stderr`, including where it fails. |
| `--smt-dump DIR` | Write every query of the arithmetic oracle as files in `DIR`. |

### Limits

*By default only the solver queries are limited: the search goes on until it
finds a proof, has tried everything, or is stopped. All limits but
`--timeout` are independent of the speed of the machine.*

| Option | Default | Meaning |
| :--- | :--- | :--- |
| `--unroll N` | *none* | Max frames that symbolic execution enters again (loop iterations and recursive calls), per procedure. An assertion that needs more is `not proved`. |
| `--unroll-warn N` | `10`; `0` with `--unroll` | Print a warning on `stderr` when a procedure is entered again for the `N`th time (once per assertion and procedure; `0`: never). It does not limit the search. With `--unroll`, the unrolling is intended, so there is no warning unless asked. |
| `--proof-steps N` | *none* | Max steps per assertion (search steps, rule applications, symbolic execution steps, member matching, and solver queries). An assertion that needs more is a `timeout`. |
| `--timeout S` | *none* | Max seconds per assertion. |
| `--rlimit N` | `1000000` | Z3 resource limit (`rlimit`) per solver query. Z3 may not end on a query without it; a query that reaches it counts as not proved. |

---

## Inspecting Derived Rules (`cyclist qda rules`)

```bash
cyclist qda rules
```

Prints all derived calculus rules along with their kernel-checked derivations
(see [calculus.md](calculus.md#derived-rules-derived)).
