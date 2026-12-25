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
| `adt_wrongcmp.qda.md` (uses `../adt_sort_desc.repeat`, `../adt_sort_api.qda.md`) | a client of the sort interface with `Ord` ascending but CMP descending: `cmpPost` (`cmpSpec` for this CMP) does not hold, so the hypothesis of `adtSortBody` is not known; only the assumptions about `Ord` are proved |
| `adt_wrongrely.qda.md` (uses `../adt_sort.repeat`) | `cmpSpec` the wrong way round (`c == 1` iff `Ord(a[j], a[i])`): SORT does not sort in `Ord` |
| `count_compositions_noprogress.qda.md` / `count_compositions_noprogress.repeat` | STEP counts the compositions of n instead of i: the recursion through FOLD_RANGE makes no progress, `stepPost` and `countPost` fail |

A negative test of linking: `two_bodies.qda.md` reads assertions about two
bodies of `A`, `two_bodies_one.qda.md` and `two_bodies_two.qda.md` (with
their programs). `cyclist qda prove` proves its assertion `setThree` only
conditionally (`link to verify`), and `cyclist qda link`
fails, as `A` has a body in two files.
