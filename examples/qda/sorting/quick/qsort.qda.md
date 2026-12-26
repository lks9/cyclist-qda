# Quicksort

Quicksort (Lomuto partitioning) with dependent assertions.

A contract of the helper `PART` (four parts) and two of its loop `PLOOP`
(called in line 4). `STEP` and `SWAP` are loop-free and executed. `QSORT` is
recursive: its assertions are used at the recursive calls; the variant is read
off the exit condition.

```qda
program "quick.repeat";

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \Down(l, a, old) := forall k. (k < l -> a[k] == @old (a[k]));
define \Up(h, a, old)   := forall k. (h <= k -> a[k] == @old (a[k]));
define \Below(l, i, x, a) := forall k. (l <= k && k < i -> a[k] < x);
define \Above(i, j, x, a) := forall k. (i <= k && k < j -> x <= a[k]);
```

The same frames for the entry `e` of the loop frame.

```qda
define \DownE(l, a, e) := forall k. (k < l -> a[k] == @e (a[k]));
define \UpE(h, a, e)   := forall k. (h <= k -> a[k] == @e (a[k]));

define \LoKept(old, lo, hi, a) :=
    (forall k. (@old lo <= k && k < @old hi -> @old (a[lo - 1]) <= @old (a[k])))
                 -> (forall k. (@old lo <= k && k < @old hi -> a[@old lo - 1] <= a[k]));
define \HiKept(old, lo, hi, a) :=
    (forall k. (@old lo <= k && k < @old hi -> @old (a[k]) <= @old (a[hi])))
                 -> (forall k. (@old lo <= k && k < @old hi -> a[k] <= a[@old hi]));

define \partPre(lo, hi) := &tar == PART && <0>(0 <= lo && lo < hi);
define \qsPre(lo, hi) :=   &tar == QSORT && <0>(0 <= lo && lo <= hi);
```

The partitioning loop of `PART`: `a[lo..i)` is below `piv`, `a[i..j)` is not.

```qda
define \PloopPre(lo, i, j, h) := 0 <= lo && lo <= i && i <= j && j <= h;
assert_helper ploopSplit:
  &tar == PLOOP && <0>(\PloopPre(lo, i, j, h) && \Below(lo, i, piv, a) && \Above(i, j, piv, a))
    -> exists<0> e. <#>(\Below(@e lo, i, @e piv, a) && \Above(i, @e h, @e piv, a));
```

It only permutes `a[lo..h)`.

```qda
assert_helper ploopKeep by ploopSplit:
  &tar == PLOOP && <0>\PloopPre(lo, i, j, h)
    -> exists<0> e. <#>(@e lo <= i && i <= @e h && Perm(a, @e a, 0, @e h) && \DownE(@e lo, a, e)
                        && \UpE(@e h, a, e)
                        && Perm(a, @e a, @e lo, @e h));
```

The contract of `PART`, in four parts: `p` is in `[lo, hi)`, `a` is unchanged
outside `a[lo..hi)`, a permutation inside, and partitioned around `a[p]`.

```qda
assert_helper partBounds by ploopSplit, ploopKeep:
  \partPre(lo, hi) -> exists<0> old. <#>(@old lo <= p && p < @old hi);
assert_helper partFrame by ploopSplit, ploopKeep:
  \partPre(lo, hi) -> exists<0> old. <#>(\Down(@old lo, a, old) && \Up(@old hi, a, old));
assert_helper partPerm by ploopSplit, ploopKeep:
  \partPre(lo, hi) -> exists<0> old. <#>(Perm(a, @old a, @old lo, @old hi));
assert_helper partSplit by ploopSplit, ploopKeep:
  \partPre(lo, hi) -> exists<0> old.
    <#>((forall k. (@old lo <= k && k < p -> a[k] <= a[p]))
        && (forall k. (p < k && k < @old hi -> a[p] <= a[k])));
```

Kept bounds and frames (recursive).

```qda
assert qsKept by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit:
  \qsPre(lo, hi) -> exists<0> old.
    <#>(\Down(@old lo, a, old) && \Up(@old hi, a, old)
        && \LoKept(old, lo, hi, a) && \HiKept(old, lo, hi, a));
```

Sortedness and permutation (recursive; uses `qsKept` at the recursive calls).

```qda
assert qsSort by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit, qsKept:
  \qsPre(lo, hi) -> exists<0> old.
    <#>(\Sorted(a, @old lo, @old hi) && Perm(a, @old a, 0, @old hi)
        && \Down(@old lo, a, old) && \Up(@old hi, a, old) && Perm(a, @old a, @old lo, @old hi));
```
