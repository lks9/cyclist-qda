# The Main Program of the Sort

`MAIN` sorts an array of six numbers by `SORT`. `SORT` and `CMP` are unknown
code here, known only by the interface [`sort_api.qda.md`](sort_api.qda.md),
which it reads (`use_proved`): by its assumptions `cmpPost` (every frame of
`CMP` is a comparison) and `sortBody` (then `SORT` returns, sorted), `MAIN`
returns normally (`mainReturns`). `cyclist qda link main.qda.md
ascending.qda.md quicksort.qda.md` links the main program with a client (the
order and `CMP`: [`ascending.qda.md`](ascending.qda.md) or
[`descending.qda.md`](descending.qda.md)) and a library (the sort:
[`quicksort.qda.md`](quicksort.qda.md) or
[`insertion_sort.qda.md`](insertion_sort.qda.md)), and `cyclist qda run` runs
it.

```qda
program "main.repeat";

use_proved "sort_api.qda.md";

assert mainReturns by sortBody, cmpPost:
  &tar == MAIN -> <#>TRUE;
```
