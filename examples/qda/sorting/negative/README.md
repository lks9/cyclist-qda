Negative tests. Each file differs from one of the examples in `..` (or uses a
program that differs from the example's program) in one place; exactly the
assertions affected by the change fail (see `benchmarks/qda/tests.txt` for the
expected results). A program of a negative test includes the program of the
example (`include`) and adds the changed procedure, and the procedures
that lead to it, under new names (`_BUG`); its input file has the
assertions that fail, with the contracts of the loops, also those that are still
proved. Where unknown
code calls the changed procedure back (`sum_wrongstep`,
`count_compositions_noprogress`), the program is a copy, as the callback
keeps its name.

| File | Change |
|---|---|
| `wrongcmp.qda` / `insert_wrongcmp.repeat` | INSERT returns if `a[prev] >= a[pos]` (line 2 is `d = val - a[prev]`) |
| `noswap.qda` / `insert_noswap.repeat` | INSERT line 5 is `a[prev] = a[pos]`: sorted, but no permutation |
| `noinc.qda` / `loop_noinc.repeat` | SORT_LOOP line 3 is `pos = pos + 0`: does not terminate |
| `pos0.qda` / `sort_pos0.repeat` | SORT line 1 is `pos = pos + 0`: SORT_LOOP starts with `pos = 0` |
| `wrong_post.qda` | `sortPost` claims sortedness up to `@old len + 1` |
| `sel_noswap.qda` / `sel_noswap.repeat` | the swap of SEL writes `a[i]` twice, so the array is not changed: the permutation still holds, sortedness fails |
| `sel_minbound.qda` / `sel_minbound.repeat` | MIN stops one element too early |
| `sel_weak_invariant.qda` | the contract `selSort` of SEL without `Part(a, i, len)` in the precondition: it does not hold |
| `qsort_loop.qda` / `qsort_loop.repeat` | QSORT calls itself with the same bounds (non-terminating recursion) |
| `cmp_wrongcmp.qda` / `cmp_wrongcmp.repeat` | CMP compares the wrong way round (`a[i] <= a[i-1]`): its contract does not hold and the array is not sorted |
| `merge_wrongcmp.qda` / `merge_wrongcmp.repeat` | TRYL takes the larger head (`a[i] < a[j]` instead of `a[j] < a[i]`): the merge is not sorted |
