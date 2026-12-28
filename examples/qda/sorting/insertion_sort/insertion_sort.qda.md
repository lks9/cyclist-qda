# Insertion Sort

Insertion sort with dependent assertions, as in Graetz 2027: the contract of
`SORT` (`sortPost`), proved from the contracts of its loops.

Every assertion is a QDA formula; `define` introduces abbreviations. The loops
`LOOP` and `INSERT` have contracts; the variants are read off the exit
conditions.

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "insertion_sort.repeat";

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
```

`INSERT` at the start of an iteration, with the state `p` of the caller:
`a[0..pos)` and `a[pos..p.pos]` are sorted, and so they are without `a[pos]`.

```qda
define \InsertPre(p, pos, a) := 1 <= pos && pos <= @p pos && \Sorted(a, 0, pos)
                       && \Sorted(a, pos, @p pos + 1)
                       && (pos < @p pos -> a[pos-1] <= a[pos+1]);
```

`INSERT`, called in line 2 of `LOOP` at `p`, sorts `a[0..p.pos]`.

```qda
assert_helper insertSort:
  &tar == LOOP -> exists<0> p.
    [2](&tar == INSERT && <0>\InsertPre(p, pos, a) -> <#>\Sorted(a, 0, @p pos + 1));
```

`INSERT` permutes `a[0..pos]` and keeps the rest.

```qda
assert_helper insertKeep:
  &tar == INSERT && <0>(1 <= pos)
    -> exists<0> e. <#>(Perm(a, @e a, 0, @e pos + 1)
        && forall k. (@e pos < k -> a[k] == @e (a[k])));
```

`LOOP` sorts the array if `a[0..pos)` is sorted, and permutes it.

```qda
assert_helper loopSort by insertSort, insertKeep:
  &tar == LOOP && <0>(1 <= pos && \Sorted(a, 0, pos))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert_helper loopPerm by insertSort, insertKeep, loopSort:
  &tar == LOOP && <0>(1 <= pos) -> exists<0> e. <#>Perm(a, @e a, 0, @e len);
```

The contract of `SORT`.

```qda
assert sortPost by insertSort, insertKeep, loopSort, loopPerm:
  &tar == SORT -> exists<0> old.
    <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
```
