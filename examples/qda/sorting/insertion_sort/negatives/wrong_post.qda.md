# Insertion Sort with a Wrong Postcondition

**Negative test:** [`insertion_sort.qda.md`](../insertion_sort.qda.md) with
`sortPost` claiming sortedness up to `@old len + 1`; it is not proved. Only
`sortPost` is stated, without the contracts of the loops; `define` introduces
abbreviations (`\sortPre` is the precondition).

References are those of [doc/qda/README.md](../../../../../doc/qda/README.md).

```qda
program "../insertion_sort.repeat";

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);

define \sortPre := &tar == SORT;
```

The contract of `SORT`.

```qda
assert sortPost:
  \sortPre -> exists<0> old.
    <#>(\Sorted(a, 0, @old len + 1) && Perm(a, @old a, 0, @old len));
```
