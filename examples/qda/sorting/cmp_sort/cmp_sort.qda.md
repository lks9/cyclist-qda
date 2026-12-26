# Insertion Sort with a Comparison Procedure

Insertion sort with loops (repeat) and a comparison procedure: the assertions
of [`insertion_sort.qda.md`](../insertion_sort/insertion_sort.qda.md) for the loops. The sort
uses the contract of `CMP` (`cmpSpec`) at its calls, not its body.

```qda
program "cmp_sort.repeat";

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
```

The contract of the comparison.

```qda
assert_helper cmpSpec:
  (&tar == CMP && <0>(1 <= i)) -> exists<0> old.
    <#>(c == 1 <-> @old (a[i-1]) <= @old (a[i]));
```

`CINSERT` at the start of an iteration, with the state `p` of the caller:
`a[0..pos)` and `a[pos..p.pos]` are sorted, and so they are without `a[pos]`.

```qda
define \InsertPre(p, pos, a) := 1 <= pos && pos <= @p pos && \Sorted(a, 0, pos)
                       && \Sorted(a, pos, @p pos + 1)
                       && (pos < @p pos -> a[pos-1] <= a[pos+1]);
```

`CINSERT`, called in line 1 of `CLOOP` at `p`, sorts `a[0..p.pos]`.

```qda
assert_helper insertSort by cmpSpec:
  &tar == CLOOP -> exists<0> p.
    [1](&tar == CINSERT && <0>\InsertPre(p, pos, a) -> <#>\Sorted(a, 0, @p pos + 1));
```

`CINSERT` permutes `a[0..pos]` and keeps the rest.

```qda
assert_helper insertKeep by cmpSpec:
  &tar == CINSERT && <0>(1 <= pos)
    -> exists<0> e. <#>(Perm(a, @e a, 0, @e pos + 1)
        && forall k. (@e pos < k -> a[k] == @e (a[k])));
```

`CLOOP` sorts the array if `a[0..pos)` is sorted, and permutes it.

```qda
assert_helper loopSort by cmpSpec, insertSort, insertKeep:
  &tar == CLOOP && <0>(1 <= pos && \Sorted(a, 0, pos))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert_helper loopPerm by cmpSpec, insertSort, insertKeep, loopSort:
  &tar == CLOOP && <0>(1 <= pos) -> exists<0> e. <#>Perm(a, @e a, 0, @e len);

assert cSortPost by cmpSpec, insertSort, insertKeep, loopSort, loopPerm:
  &tar == CSORT -> exists<0> old.
    <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
```
