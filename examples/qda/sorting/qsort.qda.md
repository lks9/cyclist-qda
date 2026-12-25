# Quicksort

Quicksort (Lomuto partitioning) with dependent assertions.

A contract of the helper `PART` (four parts) and two of its loop `PLOOP`
(called in line 4). `STEP` and `SWAP` are loop-free and executed. `QSORT` is
recursive: its assertions are used at the recursive calls; the variant is read
off the exit condition.

```qda
program "quick.repeat";

define Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define Down(l) := forall k. (k < l -> a[k] == @old (a[k]));
define Up(h)   := forall k. (h <= k -> a[k] == @old (a[k]));
define Below(l, i, x) := forall k. (l <= k && k < i -> a[k] < x);
define Above(i, j, x) := forall k. (i <= k && k < j -> x <= a[k]);
```

The same frames for the entry `e` of the loop frame.

```qda
define DownE(l) := forall k. (k < l -> a[k] == @e (a[k]));
define UpE(h)   := forall k. (h <= k -> a[k] == @e (a[k]));

define LoKept := (forall k. (@old lo <= k && k < @old hi -> @old (a[lo - 1]) <= @old (a[k])))
                 -> (forall k. (@old lo <= k && k < @old hi -> a[@old lo - 1] <= a[k]));
define HiKept := (forall k. (@old lo <= k && k < @old hi -> @old (a[k]) <= @old (a[hi])))
                 -> (forall k. (@old lo <= k && k < @old hi -> a[k] <= a[@old hi]));

define partPre := &tar == PART && <0>(0 <= lo && lo < hi);
define qsPre :=   &tar == QSORT && <0>(0 <= lo && lo <= hi);
```

The partitioning loop of `PART`: `a[lo..i)` is below `piv`, `a[i..j)` is not.

```qda
define PloopPre := 0 <= lo && lo <= i && i <= j && j <= h;
assert_helper ploopSplit:
  &tar == PLOOP && <0>(PloopPre && Below(lo, i, piv) && Above(i, j, piv))
    -> exists<0> e. <#>(Below(@e lo, i, @e piv) && Above(i, @e h, @e piv));
```

It only permutes `a[lo..h)`.

```qda
assert_helper ploopKeep by ploopSplit:
  &tar == PLOOP && <0>PloopPre
    -> exists<0> e. <#>(@e lo <= i && i <= @e h && Perm(a, @e a, 0, @e h) && DownE(@e lo)
                        && UpE(@e h)
                        && Perm(a, @e a, @e lo, @e h));
```

The contract of `PART`, in four parts: `p` is in `[lo, hi)`, `a` is unchanged
outside `a[lo..hi)`, a permutation inside, and partitioned around `a[p]`.

```qda
assert_helper partBounds by ploopSplit, ploopKeep:
  partPre -> exists<0> old. <#>(@old lo <= p && p < @old hi);
assert_helper partFrame by ploopSplit, ploopKeep:
  partPre -> exists<0> old. <#>(Down(@old lo) && Up(@old hi));
assert_helper partPerm by ploopSplit, ploopKeep:
  partPre -> exists<0> old. <#>(Perm(a, @old a, @old lo, @old hi));
assert_helper partSplit by ploopSplit, ploopKeep:
  partPre -> exists<0> old.
    <#>((forall k. (@old lo <= k && k < p -> a[k] <= a[p]))
        && (forall k. (p < k && k < @old hi -> a[p] <= a[k])));
```

Kept bounds and frames (recursive).

```qda
assert qsKept by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit:
  qsPre -> exists<0> old.
    <#>(Down(@old lo) && Up(@old hi) && LoKept && HiKept);
```

Sortedness and permutation (recursive; uses `qsKept` at the recursive calls).

```qda
assert qsSort by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit, qsKept:
  qsPre -> exists<0> old.
    <#>(Sorted(a, @old lo, @old hi) && Perm(a, @old a, 0, @old hi)
        && Down(@old lo) && Up(@old hi) && Perm(a, @old a, @old lo, @old hi));
```
