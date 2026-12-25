# The Main Program of the Sort

`MAIN` sorts an array of six numbers by `SORT`. `SORT` and `CMP` are unknown
code here, known only by the interface
[`adt_sort_api.qda.md`](adt_sort_api.qda.md), which it reads
(`use_proved`): by its assumptions `cmpPost` (every frame of `CMP` is a
comparison) and `adtSortBody` (then `SORT` returns, sorted), `MAIN` returns
normally (`mainReturns`). `cyclist qda link adt_sort_main.qda.md
adt_sort_asc.qda.md adt_qsort.qda.md` links the main program with a client
(the order and `CMP`: [`adt_sort_asc.qda.md`](adt_sort_asc.qda.md) or
[`adt_sort_desc.qda.md`](adt_sort_desc.qda.md)) and a library (the sort:
[`adt_qsort.qda.md`](adt_qsort.qda.md) or [`adt_sort.qda.md`](adt_sort.qda.md)),
and `cyclist qda run` runs it.

```qda
program "adt_sort_main.repeat";

use_proved "adt_sort_api.qda.md";

assert mainReturns by adtSortBody, cmpPost:
  &tar == MAIN -> <#>TRUE;
```
