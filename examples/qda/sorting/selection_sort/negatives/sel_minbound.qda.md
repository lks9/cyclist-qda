# Selection Sort: The Minimum Stops Too Early

**Negative test:** [`selection_sort.qda.md`](../selection_sort.qda.md) for a
program where `MIN` stops one element too early
([`sel_minbound.repeat`](sel_minbound.repeat)): its contract `minPost` does
not hold, and the others depend on it.

```qda
program "sel_minbound.repeat";
```

A loop without a fitting contract is unrolled: without this limit, the search
does not end.

```qda
options --unroll 5;

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \MinAt(A, m, l, h) := forall k. (l <= k && k < h -> A[m] <= A[k]);
define \Part(A, i, h) := forall k. forall l. (0 <= k && k < i && i <= l && l < h -> A[k] <= A[l]);

assert minPost:
  &tar == MIN_BUG && <0>(i <= m && m < j && j <= len && \MinAt(a, m, i, j))
    -> exists<0> e. <#>(@e i <= m && m < @e len && \MinAt(a, m, @e i, @e len)
                      && (forall k. a[k] == @e (a[k])));

assert selSort:
  &tar == SEL_BUG && <0>(0 <= i && \Sorted(a, 0, i) && \Part(a, i, len))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert selPerm:
  &tar == SEL_BUG && <0>(0 <= i)
    -> exists<0> e. <#>Perm(a, @e a, 0, @e len);

assert ssSorted:
  &tar == SSORT_BUG -> exists<0> old. <#>\Sorted(a, 0, @old len);

assert ssPerm:
  &tar == SSORT_BUG -> exists<0> old. <#>Perm(a, @old a, 0, @old len);
```
