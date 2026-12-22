# Sorting with a Comparison in the Wrong Order

**Negative test:** [`adt_sort_asc.qda.md`](../adt_sort_asc.qda.md) with the
program of [`adt_sort_desc.repeat`](../adt_sort_desc.repeat): the order `Ord`
is ascending, but `CMP` compares in descending order. The obligation `cmpPost`
(`cmpSpec` of [`adt_sort.qda.md`](../adt_sort.qda.md) for this `CMP`) does not
hold, so the hypothesis of `adtSortBody` is not known and `SORT` is not known
to sort; only the axioms of `Ord` are proved.

```qda
program "../adt_sort_desc.repeat";

use_proved "../adt_sort.qda.md";

define Ord(x, y) := x <= y;

assert cmpPost:
  cmpSpec;
assert adtSortPost:
  adtSortSpec;
```
