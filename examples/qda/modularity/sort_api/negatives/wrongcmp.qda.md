# Sorting with a Comparison in the Wrong Order

**Negative test:** [`ascending.qda.md`](../ascending.qda.md) with the
program of [`descending.repeat`](../descending.repeat): the order `\Ord`
is ascending, but `CMP` compares in descending order. The assumption `cmpPost`
of [`sort_api.qda.md`](../sort_api.qda.md) does not hold for this `CMP`,
so the hypothesis of `sortBody` is not known and `SORT` is not known to
sort; only the assumptions of the interface about `\Ord` are proved.

```qda
program "../descending.repeat";

use_proved "../sort_api.qda.md";

define \Ord(x, y) := x <= y;

assert ordTrans;
assert ordTotal;
assert cmpPost;
assert sortPost by sortBody, cmpPost:
  &tar == SORT -> \SortSpec(a, len);
```
