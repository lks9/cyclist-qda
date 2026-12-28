# The Interface of a Sort for Any Order

A sort `SORT(a, len)` by a comparison `CMP(a, i, j, c)` of the caller, for
any total order: `\Ord` is a predicate on integers without a definition, of
which only transitivity and totality are assumed (so also total preorders,
e.g. a comparison by a key, where different elements may be equivalent;
reflexivity follows from totality, antisymmetry is not needed). Both
procedures are unknown code here (`sort_api.repeat`), and nothing is
proved: this file only states what an implementation of each of them must
satisfy, as assumptions.

* A library implements `SORT` and proves `sortBody` from its code
  (`assert sortBody by ...;`): insertion sort in
  [`insertion_sort.qda.md`](insertion_sort.qda.md), quicksort in
  [`quicksort.qda.md`](quicksort.qda.md).
* A client implements `CMP` and defines `\Ord`, proves the assumptions about
  `\Ord` for it (`assert ordTrans;`, `assert ordTotal;`) and `cmpPost` for
  its `CMP` (`assert cmpPost;`), and uses `sortBody` for the result of
  `SORT`: [`ascending.qda.md`](ascending.qda.md) and
  [`descending.qda.md`](descending.qda.md).
* A main program calls `SORT` and uses `sortBody` and `cmpPost`:
  [`main.qda.md`](main.qda.md).

`cyclist qda link` of a client and a library (and a main program)
discharges each assumption by the assertion of the same name
(`VERIFIED`); either client and either library may be linked.

```qda
program "sort_api.repeat";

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
```

Every frame of `CMP` below is a comparison, at every state.

```qda
assume cmpPost:
  [any*] \cmpSpec(c, a, i, j);
```

`SORT` sorts if every frame of `CMP` below it is a comparison (`[any*]`: the
frames of `CMP` are not known here; an implementation knows their paths).

```qda
assume sortBody:
  &tar == SORT && [any*] \cmpSpec(c, a, i, j) -> \SortSpec(a, len);
```
