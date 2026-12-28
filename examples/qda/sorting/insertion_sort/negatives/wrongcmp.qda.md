# Insertion Sort in the Wrong Order

**Negative test:** [`insertion_sort.qda.md`](../insertion_sort.qda.md) for a
program where `INSERT` compares the wrong way round
([`insert_wrongcmp.repeat`](insert_wrongcmp.repeat)): the array is still a
permutation, but it does not get sorted, so `insertSort`, `loopSort` and
`sortPost` fail.

```qda
program "insert_wrongcmp.repeat";
define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \InsertPre(p, pos, a) := 1 <= pos && pos <= @p pos && \Sorted(a, 0, pos)
                       && \Sorted(a, pos, @p pos + 1)
                       && (pos < @p pos -> a[pos-1] <= a[pos+1]);

assert insertSort:
  &tar == LOOP_BUG -> exists<0> p.
    [2](&tar == INSERT_BUG && <0>\InsertPre(p, pos, a) -> <#>\Sorted(a, 0, @p pos + 1));

assert insertKeep:
  &tar == INSERT_BUG && <0>(1 <= pos)
    -> exists<0> e. <#>(Perm(a, @e a, 0, @e pos + 1)
        && forall k. (@e pos < k -> a[k] == @e (a[k])));

assert loopSort:
  &tar == LOOP_BUG && <0>(1 <= pos && \Sorted(a, 0, pos))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert loopPerm by insertKeep:
  &tar == LOOP_BUG && <0>(1 <= pos) -> exists<0> e. <#>Perm(a, @e a, 0, @e len);

assert sortPost:
  &tar == SORT_BUG -> exists<0> old.
    <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
```
