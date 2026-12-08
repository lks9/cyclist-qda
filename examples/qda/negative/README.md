Negative tests. Each file differs from one of the examples in `..` (or uses a
program that differs from the example's program) in one place; exactly the
assertions affected by the change fail (see `benchmarks/qda/tests.txt` for the
expected results).

| File | Change |
|---|---|
| `min_wrong.qda` | `aRes` assumes `a >= b` instead of `a <= b`; `minPost` with the branches of `?:` swapped |
| `wrongcmp.qda` / `insert_wrongcmp.repeat` | INSERT returns if `a[prev] >= a[pos]` (line 2 is `d = val - a[prev]`) |
| `noswap.qda` / `insert_noswap.repeat` | INSERT line 5 is `a[prev] = a[pos]`: sorted, but no permutation |
| `noinc.qda` / `loop_noinc.repeat` | SORT_LOOP line 3 is `pos = pos + 0`: does not terminate |
| `pos0.qda` / `sort_pos0.repeat` | SORT line 1 is `pos = pos + 0`: SORT_LOOP starts with `pos = 0` |
| `wrong_post.qda` | `sortPost` claims sortedness up to `@old len + 1` |
| `sel_noswap.qda` / `sel_noswap.repeat` | the swap of SEL writes `a[i]` twice, so the array is not changed: the permutation still holds, sortedness fails |
| `sel_minbound.qda` / `sel_minbound.repeat` | MIN stops one element too early |
| `sel_weak_invariant.qda` | invariant `selSort` without `Part(a, i, len)`: not inductive |
| `twice_wrong.qda` | `twice.qda` with two wrong assertions: `old` instead of `mid` (sorting twice is not the identity) and `mid` bound to line 0 |
| `qsort_loop.qda` / `qsort_loop.repeat` | QSORT calls itself with the same bounds (non-terminating recursion) |
| `cmp_wrongcmp.qda` / `cmp_wrongcmp.repeat` | CMP compares the wrong way round (`a[i] <= a[i-1]`): its contract does not hold and the array is not sorted |
| `adt_wrongcmp.qda` (uses `../adt_sort_desc.repeat`, `../adt_sort.qda`) | a client of adt_sort with `Le` ascending but CMP descending: the contract of CMP does not hold, so the rely of `asortBody` is not known; only the axioms of `Le` are proved |
| `adt_wrongrely.qda` (uses `../adt_sort.repeat`) | the rely of `asortBody` the wrong way round (`c == 1` iff `Le(a[j], a[i])`): ASORT does not sort in `Le` |
| `merge_wrongcmp.qda` / `merge_wrongcmp.repeat` | TRYL takes the larger head (`a[i] < a[j]` instead of `a[j] < a[i]`): the merge is not sorted |
| `gcd_noterm.qda` / `gcd_noterm.repeat` | SUB does not subtract: GCD does not terminate if `a != b`; the variant assertion `gcdVar` and `gcdRet` are false |
| `gcd_noabs.qda` / `gcd_noabs.repeat` | gcd_mod without `abs`: a negative argument stays negative |
| `isqrt_hi.qda` / `isqrt_hi.repeat` | ISQRT starts with `hi = n` instead of `n + 1`: for `n` 0 or 1, `n < hi * hi` fails at the entry of the loop |
