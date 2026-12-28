# Merge Sort Taking the Larger Head

**Negative test:** [`mergesort.qda.md`](../mergesort.qda.md) for a merge that
takes the larger head ([`merge_wrongcmp.repeat`](merge_wrongcmp.repeat)): the
contract of `MLOOP` and what depends on it fail; `HALF`, its loop and `CLOOP`
are proved.

```qda
program "merge_wrongcmp.repeat";
```

A loop without a fitting contract is unrolled: without this limit, the search
does not end.

```qda
options --unroll 5;

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \Down(l, a, old) := forall k. (k < l -> a[k] == @old (a[k]));
define \Up(h, a, old)   := forall k. (h <= k -> a[k] == @old (a[k]));

define \halfPre(lo, hi)  := &tar == HALF && <0>(lo + 2 <= hi);
define \mergePre(lo, mid, hi, a) := &tar == MERGE_BUG && <0>(lo < mid && mid < hi
                       && \Sorted(a, lo, mid) && \Sorted(a, mid, hi));
define \msPre(lo, hi)    := &tar == MSORT_BUG && <0>(0 <= lo && lo <= hi);

assert hloopPost:
  &tar == HLOOP && <0>(m <= k) -> exists<0> e.
    <#>(@e m <= m && m <= @e k && (@e m + 1 < @e k -> @e m < m && m < @e k));

assert halfPost by hloopPost:
  \halfPre(lo, hi) -> exists<0> old. <#>(@old lo < m && m < @old hi);

assert mloopPost:
  &tar == MERGE_BUG -> exists<0> p.
    [3](&tar == MLOOP_BUG
        && <0>(@p lo <= i && i <= mid && mid <= j && j <= hi && k == i + j - mid
               && \Sorted(a, @p lo, mid) && \Sorted(a, mid, hi) && \Sorted(b, @p lo, k)
               && (@p lo < k && i < mid -> b[k-1] <= a[i])
               && (@p lo < k && j < hi -> b[k-1] <= a[j]))
        -> exists<0> e. <#>\Sorted(b, @p lo, @e hi));

assert cloopPost:
  &tar == CLOOP && <0>(i <= hi) -> exists<0> e.
    <#>((forall k. (@e i <= k && k < @e hi -> a[k] == @e (b[k])))
        && (forall k. (k < @e i -> a[k] == @e (a[k])))
        && (forall k. (@e hi <= k -> a[k] == @e (a[k]))));

assert mergePost:
  \mergePre(lo, mid, hi, a) -> exists<0> old.
    <#>(\Sorted(a, @old lo, @old hi) && \Down(@old lo, a, old) && \Up(@old hi, a, old));

assert msSort:
  \msPre(lo, hi) -> exists<0> old.
    <#>(\Sorted(a, @old lo, @old hi) && \Down(@old lo, a, old) && \Up(@old hi, a, old));
```
