# Future Work

References `[n]` refer to [../README.md](../README.md#references).

---

## Unifying Invariant Search with Recursion Search

Currently, assertions over all loop iterations (`[$*.0] chi`) are proved via
a dedicated invariant lemma (Lemma 8.1 of [1]). The recursion search could
prove these directly as well—using `[$*.0] chi` as the goal and the
membership `u in z.$*` as the progressing thread (a variant would require
termination). Because this produces the same cycle as Lemma 8.1, it would
move the cycle into the recursion search rather than eliminate it.

---

## Role of Variant Assertions

None of the positive examples currently require a manual variant assertion
(`gcd.qda` is proved automatically via per-path parameter decrease); only the
negative test `gcd_noterm.qda` still uses one. Variant assertions remain
supported as user hints for termination measures that automatic inference
does not discover.

---

## Reducing Contract & Comparison Overhead

Progress comparisons at a call site symbolically execute the procedure body up
to that call. When multiple contracts for the same procedure have different
precondition conjuncts over a variant term's variables, this execution is
repeated (for example, costing roughly 10 s per contract in `qselect`).
Combining the records of a single loop into one joint search—using the
conjunction of their invariants and exit assertions—could avoid this
redundant work.
