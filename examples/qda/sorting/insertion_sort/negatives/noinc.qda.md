# Insertion Sort with a Loop That Does Not End

**Negative test:** [`insertion_sort.qda.md`](../insertion_sort.qda.md) for a
program whose `LOOP` does not increase `pos`
([`loop_noinc.repeat`](loop_noinc.repeat)): the loop does not end, so
`sortPost` (termination) is not proved. Only `sortPost` is stated, without
the contracts of the loops; `define` introduces abbreviations (`\sortPre` is
the precondition).

References are those of [doc/qda/README.md](../../../../../doc/qda/README.md).

```qda
program "loop_noinc.repeat";
```

The loop or recursion that no assertion summarizes is unrolled: without this
limit, the search does not end.

```qda
options --unroll 5;

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);

define \sortPre := &tar == SORT_BUG;
```

The contract of `SORT`.

```qda
assert sortPost:
  \sortPre -> exists<0> old.
    <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
```
