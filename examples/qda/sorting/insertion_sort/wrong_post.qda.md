# Insertion Sort with a Wrong Postcondition

**Negative test:** `sortPost` claims sortedness up to `@old len + 1`; the
others are proved. Insertion sort with dependent assertions: contr `SORT` and
the assertions of Graetz 2027.

Every assertion is a QDA formula; `define` introduces abbreviations
(`\sortPre` is the precondition). There are no helper contracts: the
invariants of the recursive procedures are anchored in `SORT`. From them the
prover builds lemmas (induction over the recursive calls; contracts with
variants read off the exit conditions) and the basic dependent assertions they
rest on.

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "insertion_sort.repeat";

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);

define \sortPre := &tar == SORT;
```

The contract of `SORT`.

```qda
assert sortPost:
  \sortPre -> exists<0> old.
    <#>(\Sorted(a, 0, @old len + 1) && Perm(a, @old a, 0, @old len));
```
