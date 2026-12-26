# The Interface of a Sort for Any Order

A sort `SORT(a, len)` by a comparison `CMP(a, i, j, c)` of the caller, for
any total order: `\Ord` is a predicate on integers without a definition, of
which only transitivity and totality are assumed (so also total preorders,
e.g. a comparison by a key, where different elements may be equivalent;
reflexivity follows from totality, antisymmetry is not needed). Both
procedures are unknown code here (`adt_sort_api.repeat`), and nothing is
proved: this file only states what an implementation of each of them must
satisfy, as assumptions.

* A library implements `SORT` and proves `adtSortBody` from its code
  (`assert adtSortBody by ...;`): insertion sort in
  [`adt_sort.qda.md`](adt_sort.qda.md), quicksort in
  [`adt_qsort.qda.md`](adt_qsort.qda.md).
* A client implements `CMP` and defines `\Ord`, proves the assumptions about
  `\Ord` for it (`assert ordTrans;`, `assert ordTotal;`) and `cmpPost` for
  its `CMP` (`assert cmpPost;`), and uses `adtSortBody` for the result of
  `SORT`: [`adt_sort_asc.qda.md`](adt_sort_asc.qda.md) and
  [`adt_sort_desc.qda.md`](adt_sort_desc.qda.md).
* A main program calls `SORT` and uses `adtSortBody` and `cmpPost`:
  [`adt_sort_main.qda.md`](adt_sort_main.qda.md).

`cyclist qda link` of a client and a library (and a main program)
discharges each assumption by the assertion of the same name
(`VERIFIED`); either client and either library may be linked.

```qda
program "adt_sort_api.repeat";

predicate \Ord(x, y);

assume ordTrans: forall x. forall y. forall z. (\Ord(x, y) && \Ord(y, z) -> \Ord(x, z));
assume ordTotal: forall x. forall y. (\Ord(x, y) || \Ord(y, x));
```

Sorted in `\Ord`: each element is not below the one before.

```qda
define \Sorted(A, l, h) := forall k. (l < k && k < h -> \Ord(A[k-1], A[k]));
```

The contract of a comparison `CMP(a, i, j, c)`: `c = 1` iff `a[i]` is not
above `a[j]` in the order `\Ord`.

```qda
define \cmpSpec(c, a, i, j) :=
    &tar == CMP -> exists<0> old. <#>(c == 1 <-> \Ord(@old (a[i]), @old (a[j])));
```

The contract of a sort `SORT(a, len)`.

```qda
define \SortSpec(a, len) :=
    exists<0> old. <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
define \adtSortSpec(a, len) := &tar == SORT -> \SortSpec(a, len);
```

Every frame of `CMP` below is a comparison, at every state.

```qda
assume cmpPost:
  [any*] \cmpSpec(c, a, i, j);
```

`SORT` sorts if every frame of `CMP` below it is a comparison (`[any*]`: the
frames of `CMP` are not known here; an implementation knows their paths).

```qda
assume adtSortBody:
  &tar == SORT && [any*] \cmpSpec(c, a, i, j) -> \SortSpec(a, len);
```
