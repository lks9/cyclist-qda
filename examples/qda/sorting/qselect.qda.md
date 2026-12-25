# Quickselect

Quickselect with dependent assertions.

`PART` has a contract in four parts and two short contracts saying that it
only permutes `a[lo..hi)`; its loop `PLOOP` has the contracts of
[`qsort.qda.md`](qsort.qda.md). The loop `QSEL_LOOP` (called in line 2 of
`QSELECT`) has two contracts; `UPLO` and `UPHI` are loop-free and executed.
The variants are read off the exit conditions.

```qda
program "quick.repeat";

define Down(l) := forall k. (k < l -> a[k] == @old (a[k]));
define Up(h)   := forall k. (h <= k -> a[k] == @old (a[k]));
define Below(l, i, x) := forall k. (l <= k && k < i -> a[k] < x);
define Above(i, j, x) := forall k. (i <= k && k < j -> x <= a[k]);
```

The same frames for the entry `e` of the loop frame.

```qda
define DownE(l) := forall k. (k < l -> a[k] == @e (a[k]));
define UpE(h)   := forall k. (h <= k -> a[k] == @e (a[k]));

define PreLe(l) := forall x. forall y. (0 <= x && x < l && l <= y && y < len -> a[x] <= a[y]);
define SufGe(h) := forall x. forall y. (0 <= y && y < h && h <= x && x < len -> a[y] <= a[x]);

define partPre := &tar == PART && <0>(0 <= lo && lo < hi);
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

`PART` only permutes `a[lo..hi)`: an element outside that was `<=` (`>=`) all
of `a[lo..hi)` stays so.

```qda
define InLe(x, h) := forall y. (@old lo <= y && y < h -> a[x] <= a[y]);
define InGe(x, h) := forall y. (@old lo <= y && y < h -> a[y] <= a[x]);
assert_helper partLow by partBounds, partFrame, partPerm, partSplit:
  partPre -> exists<0> old.
    <#>(forall x. (x < @old lo && @old (InLe(x, hi)) -> InLe(x, @old hi)));
assert_helper partHigh by partBounds, partFrame, partPerm, partSplit:
  partPre -> exists<0> old.
    <#>(forall x. (@old hi <= x && @old (InGe(x, hi)) -> InGe(x, @old hi)));

define qselPre := &tar == QSELECT && <0>(0 <= k && k < len);
```

The selection loop: `k` stays in `[lo, hi)`.

```qda
define Bounds := 0 <= lo && lo <= k && k < hi && hi <= len;

assert_helper loopPerm by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit,
    partLow, partHigh:
  &tar == QSEL_LOOP && <0>Bounds -> exists<0> e. <#>Perm(a, @e a, 0, @e len);
```

If the elements below `lo` and from `hi` on are on their side already, all are
partitioned around `a[k]` at the end.

```qda
assert_helper loopPart by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit,
    partLow, partHigh, loopPerm:
  &tar == QSEL_LOOP && <0>(Bounds && PreLe(lo) && SufGe(hi)) -> exists<0> old.
    <#>((forall x. (0 <= x && x < @old k -> a[x] <= a[@old k]))
        && (forall x. (@old k < x && x < @old len -> a[@old k] <= a[x])));
```

The `k`-th smallest element is at position `k`.

```qda
assert qselPost by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit, partLow,
    partHigh, loopPerm, loopPart:
  qselPre -> exists<0> old.
    <#>(Perm(a, @old a, 0, @old len)
        && (forall x. (0 <= x && x < @old k -> a[x] <= a[@old k]))
        && (forall x. (@old k < x && x < @old len -> a[@old k] <= a[x])));
```
