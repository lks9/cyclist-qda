# Using the Sort in Descending Order

The client of [`adt_sort.qda.md`](adt_sort.qda.md) (descending order): `SORT`
is unknown code here, known only by the body specification `adtSortBody` that
[`adt_sort.qda.md`](adt_sort.qda.md) proves for every order `Ord` with its
axioms (`use_proved`). The order `Ord` is defined; then the axioms of
[`adt_sort.qda.md`](adt_sort.qda.md) about it (`ordTrans`, `ordTotal`) are
assertions here. `cmpSpec`, the hypothesis of `adtSortBody` about the frames
of `CMP` inside `SORT`, is proved from the code of `CMP` (`cmpPost`); with it,
the result of `SORT` (`adtSortPost`) follows from `adtSortBody` without
executing `SORT`.

```qda
program "adt_sort_desc.repeat";

use_proved "adt_sort.qda.md";

define Ord(x, y) := y <= x;
assert cmpPost:
  cmpSpec;
assert adtSortPost by adtSortBody, cmpPost:
  adtSortSpec;
```
