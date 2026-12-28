# Selection Sort with a Weak Invariant

**Negative test:** [`selection_sort.qda.md`](../selection_sort.qda.md) with
the contract of `SEL` without `\Part(a, i, len)`: `a[0..i)` is sorted, but may
be above the rest, so `selSort` does not hold.

```qda
program "../selection_sort.repeat";
```

A loop without a fitting contract is unrolled: without this limit, the search
does not end.

```qda
options --unroll 5;

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \MinAt(A, m, l, h) := forall k. (l <= k && k < h -> A[m] <= A[k]);
define \Part(A, i, h) := forall k. forall l. (0 <= k && k < i && i <= l && l < h -> A[k] <= A[l]);

assert_helper minPost:
  &tar == MIN && <0>(i <= m && m < j && j <= len && \MinAt(a, m, i, j))
    -> exists<0> e. <#>(@e i <= m && m < @e len && \MinAt(a, m, @e i, @e len)
                      && (forall k. a[k] == @e (a[k])));

assert selSort:
  &tar == SEL && <0>(0 <= i && \Sorted(a, 0, i))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert_helper selPerm by minPost:
  &tar == SEL && <0>(0 <= i)
    -> exists<0> e. <#>Perm(a, @e a, 0, @e len);

assert ssSorted:
  &tar == SSORT -> exists<0> old. <#>\Sorted(a, 0, @old len);

assert ssPerm by selPerm:
  &tar == SSORT -> exists<0> old. <#>Perm(a, @old a, 0, @old len);
```
