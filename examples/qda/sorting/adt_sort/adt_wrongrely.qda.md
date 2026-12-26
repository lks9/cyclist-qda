# Sorting with a Wrong Contract of the Comparison

**Negative test:** [`adt_sort.qda.md`](adt_sort.qda.md) with `\cmpSpec` the
wrong way round: `c = 1` iff `a[j]` is not above `a[i]`. Then `CMP` says 1
where `SORT` must swap, and the array is not sorted in `\Ord`; it is still a
permutation.

```qda
program "adt_sort.repeat";
predicate \Ord(x, y);
assume ordTrans: forall x. forall y. forall z. (\Ord(x, y) && \Ord(y, z) -> \Ord(x, z));
assume ordTotal: forall x. forall y. (\Ord(x, y) || \Ord(y, x));
define \Sorted(A, l, h) := forall k. (l < k && k < h -> \Ord(A[k-1], A[k]));
define \cmpSpec(c, a, j, i) :=
    &tar == CMP -> exists<0> old. <#>(c == 1 <-> \Ord(@old (a[j]), @old (a[i])));
define \SortSpec(a, len) :=
    exists<0> old. <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
define \adtSortSpec(a, len) := &tar == SORT -> \SortSpec(a, len);
define \InsertPre(p, pos, a) := 1 <= pos && pos <= @p pos && \Sorted(a, 0, pos)
                       && \Sorted(a, pos, @p pos + 1)
                       && (pos < @p pos -> \Ord(a[pos-1], a[pos+1]));

assert insertSort by ordTotal:
  &tar == LOOP -> exists<0> p.
    [1](&tar == INSERT && [$*.1] \cmpSpec(c, a, j, i) && <0>\InsertPre(p, pos, a)
        -> <#>\Sorted(a, 0, @p pos + 1));

assert insertKeep:
  &tar == INSERT && [$*.1] \cmpSpec(c, a, j, i) && <0>(1 <= pos)
    -> exists<0> e. <#>(Perm(a, @e a, 0, @e pos + 1)
        && forall k. (@e pos < k -> a[k] == @e (a[k])));

assert loopSort:
  &tar == LOOP && [$*.1.$*.1] \cmpSpec(c, a, j, i) && <0>(1 <= pos && \Sorted(a, 0, pos))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert loopPerm by insertKeep:
  &tar == LOOP && [$*.1.$*.1] \cmpSpec(c, a, j, i) && <0>(1 <= pos)
    -> exists<0> e. <#>Perm(a, @e a, 0, @e len);

assert adtSortBody:
  &tar == SORT && [1.$*.1.$*.1] \cmpSpec(c, a, j, i) -> \SortSpec(a, len);
```
