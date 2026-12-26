# Merge Sort

Merge sort with dependent assertions: sortedness and the frame. The loops
`HLOOP`, `MLOOP` and `CLOOP` have contracts, that of `MLOOP` is stated at its
call in `MERGE` (`p` is the entry of `MERGE`); `PICK` and `TRYL` are loop-free
and executed; `MSORT` is recursive.

```qda
program "mergesort.repeat";

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \Down(l, a, old) := forall k. (k < l -> a[k] == @old (a[k]));
define \Up(h, a, old)   := forall k. (h <= k -> a[k] == @old (a[k]));

define \halfPre(lo, hi)  := &tar == HALF && <0>(lo + 2 <= hi);
define \mergePre(lo, mid, hi, a) := &tar == MERGE && <0>(lo < mid && mid < hi
                       && \Sorted(a, lo, mid) && \Sorted(a, mid, hi));
define \msPre(lo, hi)    := &tar == MSORT && <0>(0 <= lo && lo <= hi);
```

`HLOOP` (line 2 of `HALF`) moves `m` and `k` to the middle.

```qda
assert_helper hloopPost:
  &tar == HLOOP && <0>(m <= k) -> exists<0> e.
    <#>(@e m <= m && m <= @e k && (@e m + 1 < @e k -> @e m < m && m < @e k));
```

The contract of `HALF`.

```qda
assert_helper halfPost by hloopPost:
  \halfPre(lo, hi) -> exists<0> old. <#>(@old lo < m && m < @old hi);
```

`MLOOP` (line 3 of `MERGE`): if `b[lo..k)` is sorted and not larger than the
heads, then `b[lo..hi)` is sorted at the end.

```qda
assert_helper mloopPost:
  &tar == MERGE -> exists<0> p.
    [3](&tar == MLOOP
        && <0>(@p lo <= i && i <= mid && mid <= j && j <= hi && k == i + j - mid
               && \Sorted(a, @p lo, mid) && \Sorted(a, mid, hi) && \Sorted(b, @p lo, k)
               && (@p lo < k && i < mid -> b[k-1] <= a[i])
               && (@p lo < k && j < hi -> b[k-1] <= a[j]))
        -> exists<0> e. <#>\Sorted(b, @p lo, @e hi));
```

`CLOOP` (line 5 of `MERGE`) copies `b[i..hi)` to `a` and keeps the rest of
`a`.

```qda
assert_helper cloopPost:
  &tar == CLOOP && <0>(i <= hi) -> exists<0> e.
    <#>((forall k. (@e i <= k && k < @e hi -> a[k] == @e (b[k])))
        && (forall k. (k < @e i -> a[k] == @e (a[k])))
        && (forall k. (@e hi <= k -> a[k] == @e (a[k]))));
```

The contract of `MERGE`.

```qda
assert_helper mergePost by mloopPost, cloopPost:
  \mergePre(lo, mid, hi, a) -> exists<0> old.
    <#>(\Sorted(a, @old lo, @old hi) && \Down(@old lo, a, old) && \Up(@old hi, a, old));
```

`MSORT` sorts `a[lo..hi)` and keeps `a` outside (recursive). The frame alone
is not a separate assertion: `MERGE` keeps the frame only if both halves are
sorted (`\mergePre`).

```qda
assert msSort by halfPost, mergePost:
  \msPre(lo, hi) -> exists<0> old.
    <#>(\Sorted(a, @old lo, @old hi) && \Down(@old lo, a, old) && \Up(@old hi, a, old));
```
