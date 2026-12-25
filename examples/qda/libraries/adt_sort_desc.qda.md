# Using the Sort in Descending Order

A client of the interface [`adt_sort_api.qda.md`](adt_sort_api.qda.md)
(descending order): `SORT` is unknown code here, known only by the assumption
`adtSortBody` of the interface, which a library proves for every order
`Ord` with its assumptions and every comparison `CMP`. The order `Ord` is
defined; then the assumptions of the interface about it are proved here
(`assert ordTrans;`, `assert ordTotal;`), and `cmpSpec` from the code of
`CMP` at all frames below (`cmpPost`, the hypothesis of `adtSortBody`).
With it, the result of `SORT` (`adtSortPost`) follows
from `adtSortBody` without executing `SORT`. `cyclist qda link` of this file
and either library ([`adt_sort.qda.md`](adt_sort.qda.md), insertion sort, or
[`adt_qsort.qda.md`](adt_qsort.qda.md), quicksort) gives `VERIFIED`: there
each assumption of the interface is discharged by the assertion of the same
name.

```qda
program "adt_sort_desc.repeat";

use_proved "adt_sort_api.qda.md";

define Ord(x, y) := y <= x;
assert ordTrans;
assert ordTotal;
assert cmpPost:
  [any*] cmpSpec;
assert adtSortPost by adtSortBody, cmpPost:
  adtSortSpec;
```
