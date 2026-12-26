# Quickselect

Quickselect with dependent assertions.

`PART` has a contract in four parts and two short contracts saying that it
only permutes `a[lo..hi)`; its loop `PLOOP` has the contracts of
[`qsort.qda.md`](qsort.qda.md). The loop `QSEL_LOOP` (called in line 2 of
`QSELECT`) has two contracts; `UPLO` and `UPHI` are loop-free and executed.
The variants are read off the exit conditions.

```qda
program "quick.repeat";

define \Down(l, a, old) := forall k. (k < l -> a[k] == @old (a[k]));
define \Up(h, a, old)   := forall k. (h <= k -> a[k] == @old (a[k]));
define \Below(l, i, x, a) := forall k. (l <= k && k < i -> a[k] < x);
define \Above(i, j, x, a) := forall k. (i <= k && k < j -> x <= a[k]);
```

The same frames for the entry `e` of the loop frame.

```qda
define \DownE(l, a, e) := forall k. (k < l -> a[k] == @e (a[k]));
define \UpE(h, a, e)   := forall k. (h <= k -> a[k] == @e (a[k]));

define \PreLe(l, len, a) :=
    forall x. forall y. (0 <= x && x < l && l <= y && y < len -> a[x] <= a[y]);
define \SufGe(h, len, a) :=
    forall x. forall y. (0 <= y && y < h && h <= x && x < len -> a[y] <= a[x]);

define \partPre(lo, hi) := &tar == PART && <0>(0 <= lo && lo < hi);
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

`PART` only permutes `a[lo..hi)`: an element outside that was `<=` (`>=`) all
of `a[lo..hi)` stays so.

```qda
define \InLe(x, h, old, lo, a) := forall y. (@old lo <= y && y < h -> a[x] <= a[y]);
define \InGe(x, h, old, lo, a) := forall y. (@old lo <= y && y < h -> a[y] <= a[x]);
assert_helper partLow by partBounds, partFrame, partPerm, partSplit:
  \partPre(lo, hi) -> exists<0> old.
    <#>(forall x. (x < @old lo && @old (\InLe(x, hi, old, lo, a))
        -> \InLe(x, @old hi, old, lo, a)));
assert_helper partHigh by partBounds, partFrame, partPerm, partSplit:
  \partPre(lo, hi) -> exists<0> old.
    <#>(forall x. (@old hi <= x && @old (\InGe(x, hi, old, lo, a))
        -> \InGe(x, @old hi, old, lo, a)));

define \qselPre(k, len) := &tar == QSELECT && <0>(0 <= k && k < len);
```

The selection loop: `k` stays in `[lo, hi)`.

```qda
define \Bounds(lo, k, hi, len) := 0 <= lo && lo <= k && k < hi && hi <= len;

assert_helper loopPerm by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit,
    partLow, partHigh:
  &tar == QSEL_LOOP && <0>\Bounds(lo, k, hi, len) -> exists<0> e. <#>Perm(a, @e a, 0, @e len);
```

If the elements below `lo` and from `hi` on are on their side already, all are
partitioned around `a[k]` at the end.

```qda
assert_helper loopPart by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit,
    partLow, partHigh, loopPerm:
  &tar == QSEL_LOOP && <0>(\Bounds(lo, k, hi, len) && \PreLe(lo, len, a) && \SufGe(hi, len, a))
    -> exists<0> old. <#>((forall x. (0 <= x && x < @old k -> a[x] <= a[@old k]))
        && (forall x. (@old k < x && x < @old len -> a[@old k] <= a[x])));
```

The `k`-th smallest element is at position `k`.

```qda
assert qselPost by ploopSplit, ploopKeep, partBounds, partFrame, partPerm, partSplit, partLow,
    partHigh, loopPerm, loopPart:
  \qselPre(k, len) -> exists<0> old.
    <#>(Perm(a, @old a, 0, @old len)
        && (forall x. (0 <= x && x < @old k -> a[x] <= a[@old k]))
        && (forall x. (@old k < x && x < @old len -> a[@old k] <= a[x])));
```
