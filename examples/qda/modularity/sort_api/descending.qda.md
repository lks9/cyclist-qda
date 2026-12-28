# Using the Sort in Descending Order

A client of the interface [`sort_api.qda.md`](sort_api.qda.md) (descending
order): `SORT` is unknown code here, known only by the assumption `sortBody`
of the interface, which a library proves for every order `\Ord` with its
assumptions and every comparison `CMP`. The order `\Ord` is defined; then the
assumptions of the interface about it are proved here (`assert ordTrans;`,
`assert ordTotal;`), and the assumption `cmpPost` of the interface from the
code of `CMP` (`assert cmpPost;`: every frame of `CMP` below is a comparison,
the hypothesis of `sortBody`). With it, the result of `SORT` (`sortPost`)
follows from `sortBody` without executing `SORT`. `cyclist qda link` of this
file and either library ([`insertion_sort.qda.md`](insertion_sort.qda.md),
insertion sort, or [`quicksort.qda.md`](quicksort.qda.md), quicksort) gives
`VERIFIED`: there each assumption of the interface is discharged by the
assertion of the same name.

```qda
program "descending.repeat";

use_proved "sort_api.qda.md";

define \Ord(x, y) := y <= x;
assert ordTrans;
assert ordTotal;
assert cmpPost;
assert sortPost by sortBody, cmpPost:
  &tar == SORT -> \SortSpec(a, len);
```
