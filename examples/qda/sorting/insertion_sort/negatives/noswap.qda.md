# Insertion Sort without the Swap

**Negative test:** [`insertion_sort.qda.md`](../insertion_sort.qda.md) for a
program where `INSERT` copies `a[pos]` without the swap
([`insert_noswap.repeat`](insert_noswap.repeat)): the array gets sorted, but
it is no permutation, so `insertKeep`, `loopPerm` and `sortPost` fail.

```qda
program "insert_noswap.repeat";
```

A loop without a fitting contract is unrolled: without this limit, the search
does not end.

```qda
options --unroll 5;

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

assert loopSort by insertSort:
  &tar == LOOP_BUG && <0>(1 <= pos && \Sorted(a, 0, pos))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert loopPerm:
  &tar == LOOP_BUG && <0>(1 <= pos) -> exists<0> e. <#>Perm(a, @e a, 0, @e len);

assert sortPost:
  &tar == SORT_BUG -> exists<0> old.
    <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
```
