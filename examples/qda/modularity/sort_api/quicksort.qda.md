# Quicksort for Any Order

Quicksort (Lomuto partitioning, as in
[`../../sorting/quick/qsort.qda.md`](../../sorting/quick/qsort.qda.md)) by a
comparison `CMP` of the caller (unknown code), an implementation of `SORT` for
the interface [`sort_api.qda.md`](sort_api.qda.md), which it reads
(`use_proved`), as [`insertion_sort.qda.md`](insertion_sort.qda.md) does for
insertion sort. The proof is that of `../../sorting/quick/qsort.qda.md` with
`\Ord` in place of `<=`; unlike insertion sort, it needs both assumptions
about `\Ord`.

```qda
program "quicksort.repeat";

use_proved "sort_api.qda.md";

define \Down(l, a, old) := forall k. (k < l -> a[k] == @old (a[k]));
define \Up(h, a, old)   := forall k. (h <= k -> a[k] == @old (a[k]));
```

`a[lo..i)` is strictly below `x` (not above it), `a[i..j)` is not below it.

```qda
define \Below(l, i, x, a) := forall k. (l <= k && k < i -> !\Ord(x, a[k]));
define \Above(i, j, x, a) := forall k. (i <= k && k < j -> \Ord(x, a[k]));
```

The same frames for the entry `e` of the loop frame.

```qda
define \DownE(l, a, e) := forall k. (k < l -> a[k] == @e (a[k]));
define \UpE(h, a, e)   := forall k. (h <= k -> a[k] == @e (a[k]));
```

A bound of `a[lo..hi)` just outside it stays a bound.

```qda
define \LoKept(old, lo, hi, a) :=
    (forall k. (@old lo <= k && k < @old hi -> \Ord(@old (a[lo - 1]), @old (a[k]))))
                 -> (forall k. (@old lo <= k && k < @old hi -> \Ord(a[@old lo - 1], a[k])));
define \HiKept(old, lo, hi, a) :=
    (forall k. (@old lo <= k && k < @old hi -> \Ord(@old (a[k]), @old (a[hi]))))
                 -> (forall k. (@old lo <= k && k < @old hi -> \Ord(a[k], a[@old hi])));
```

`CMP` is a comparison: a precondition of each procedure, about the calls of
`CMP` below it, by their path: from `QSORT` through its recursive calls
(`(2 | 4)*`), its call of `PART`, the loop `PLOOP` there and its calls of
`STEP`, which calls `CMP` in line 0.

```qda
define \partPre(c, a, i, j, lo, hi) :=
    &tar == PART && [4.$*.1.0] \cmpSpec(c, a, i, j) && <0>(0 <= lo && lo < hi);
define \qsPre(c, a, i, j, lo, hi) :=
    &tar == QSORT && [(2 | 4)*.1.4.$*.1.0] \cmpSpec(c, a, i, j) && <0>(0 <= lo && lo <= hi);
```

The partitioning loop of `PART`: `a[lo..i)` is below the pivot `piv`,
which stays at `a[h]`, and `a[i..j)` is not.

```qda
define \PloopPre(lo, i, j, h, a, piv) := 0 <= lo && lo <= i && i <= j && j <= h && a[h] == piv;
assert_helper ploopSplit:
  &tar == PLOOP && [$*.1.0] \cmpSpec(c, a, i, j)
    && <0>(\PloopPre(lo, i, j, h, a, piv) && \Below(lo, i, piv, a) && \Above(i, j, piv, a))
    -> exists<0> e. <#>(\Below(@e lo, i, @e piv, a) && \Above(i, @e h, @e piv, a));
```

It only permutes `a[lo..h)`.

```qda
assert_helper ploopKeep by ploopSplit:
  &tar == PLOOP && [$*.1.0] \cmpSpec(c, a, i, j) && <0>\PloopPre(lo, i, j, h, a, piv)
    -> exists<0> e. <#>(@e lo <= i && i <= @e h && Perm(a, @e a, 0, @e h) && \DownE(@e lo, a, e)
                        && \UpE(@e h, a, e)
                        && Perm(a, @e a, @e lo, @e h));
```

The contract of `PART`, in four parts: `p` is in `[lo, hi)`, `a` is unchanged
outside `a[lo..hi)`, a permutation inside, and partitioned around `a[p]`
(below it means not above it, by `ordTotal`).

```qda
assert_helper partBounds by ploopSplit, ploopKeep:
  \partPre(c, a, i, j, lo, hi) -> exists<0> old. <#>(@old lo <= p && p < @old hi);
assert_helper partFrame by ploopSplit, ploopKeep:
  \partPre(c, a, i, j, lo, hi)
    -> exists<0> old. <#>(\Down(@old lo, a, old) && \Up(@old hi, a, old));
assert_helper partPerm by ploopSplit, ploopKeep:
  \partPre(c, a, i, j, lo, hi) -> exists<0> old. <#>(Perm(a, @old a, @old lo, @old hi));
assert_helper partSplit by ploopSplit, ploopKeep, ordTotal:
  \partPre(c, a, i, j, lo, hi) -> exists<0> old.
    <#>((forall k. (@old lo <= k && k < p -> \Ord(a[k], a[p])))
        && (forall k. (p < k && k < @old hi -> \Ord(a[p], a[k]))));
```

Kept bounds and frames (recursive). A bound of `a[lo..hi)` is one of
`a[p]`, which bounds the part after the recursive call on the other side of
`p` (`ordTrans`).

```qda
assert_helper qsKept by ordTrans, ploopSplit, ploopKeep, partBounds, partFrame, partPerm,
                        partSplit:
  \qsPre(c, a, i, j, lo, hi) -> exists<0> old.
    <#>(\Down(@old lo, a, old) && \Up(@old hi, a, old)
        && \LoKept(old, lo, hi, a) && \HiKept(old, lo, hi, a));
```

Sortedness and permutation (recursive; uses `qsKept` at the recursive calls).

```qda
assert_helper qsSort by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit,
                        qsKept:
  \qsPre(c, a, i, j, lo, hi) -> exists<0> old.
    <#>(\Sorted(a, @old lo, @old hi) && Perm(a, @old a, 0, @old hi)
        && \Down(@old lo, a, old) && \Up(@old hi, a, old) && Perm(a, @old a, @old lo, @old hi));
```

`SORT` sorts if the frames of `CMP` on the path of its calls are
comparisons (`SORT` returns at once for fewer than two elements, so `QSORT`
is called with `lo <= hi`).

```qda
assert_helper qsortBody by qsSort:
  &tar == SORT && [2.(2 | 4)*.1.4.$*.1.0] \cmpSpec(c, a, i, j) -> \SortSpec(a, len);
```

So it sorts if all frames of `CMP` below are comparisons: the assumption
`sortBody` of the interface.

```qda
assert sortBody by qsortBody;
```
