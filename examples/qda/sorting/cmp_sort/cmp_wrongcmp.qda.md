# Insertion Sort with a Wrong Comparison Procedure

**Negative test:** [`cmp_sort.qda.md`](cmp_sort.qda.md) for a program where
`CMP` compares the wrong way round
([`cmp_wrongcmp.repeat`](cmp_wrongcmp.repeat)): `cmpSpec` does not hold and
the array does not get sorted; it is still a permutation.

```qda
program "cmp_wrongcmp.repeat";
define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);

assert cmpSpec:
  (&tar == CMP_BUG && <0>(1 <= i)) -> exists<0> old.
    <#>(c == 1 <-> @old (a[i-1]) <= @old (a[i]));
define \InsertPre(p, pos, a) := 1 <= pos && pos <= @p pos && \Sorted(a, 0, pos)
                       && \Sorted(a, pos, @p pos + 1)
                       && (pos < @p pos -> a[pos-1] <= a[pos+1]);

assert insertSort:
  &tar == CLOOP_BUG -> exists<0> p.
    [1](&tar == CINSERT_BUG && <0>\InsertPre(p, pos, a) -> <#>\Sorted(a, 0, @p pos + 1));

assert insertKeep:
  &tar == CINSERT_BUG && <0>(1 <= pos)
    -> exists<0> e. <#>(Perm(a, @e a, 0, @e pos + 1)
        && forall k. (@e pos < k -> a[k] == @e (a[k])));

assert loopSort:
  &tar == CLOOP_BUG && <0>(1 <= pos && \Sorted(a, 0, pos))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert loopPerm by insertKeep:
  &tar == CLOOP_BUG && <0>(1 <= pos) -> exists<0> e. <#>Perm(a, @e a, 0, @e len);

assert cSortPost:
  &tar == CSORT_BUG -> exists<0> old.
    <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
```
