# Sorting for Any Order

Insertion sort by a comparison `CMP` of the caller (unknown code), for any
total order: `Ord` is an uninterpreted relation between integers, of which
only transitivity and totality are known (so also total preorders, e.g. a
comparison by a key, where different elements may be equivalent; reflexivity
follows from totality, antisymmetry is not needed). `SORT` is a library
procedure: its contract `adtSortBody` is proved from its code, under the
assumption `cmpSpec` that `CMP` is a comparison. It holds for every
interpretation of `Ord` that satisfies the axioms and every implementation of
`CMP` that satisfies `cmpSpec`; [`adt_sort_asc.qda.md`](adt_sort_asc.qda.md)
and [`adt_sort_desc.qda.md`](adt_sort_desc.qda.md) read it (`use_proved`) for
an implementation of `CMP` each: there `cmpSpec` is a proof obligation, and
`adtSortBody` holds where the frames of `CMP` below satisfy it.

```qda
program "adt_sort.repeat";

relation Ord/2;

axiom ordTrans: forall x. forall y. forall z. (Ord(x, y) && Ord(y, z) -> Ord(x, z));
axiom ordTotal: forall x. forall y. (Ord(x, y) || Ord(y, x));
```

Antisymmetry is not needed.

```qda
define Sorted(A, l, h) := forall k. (l < k && k < h -> Ord(A[k-1], A[k]));
```

The contract of a comparison `CMP(a, i, j, c)`: `c = 1` iff `a[i]` is not
above `a[j]` in the order `Ord`.

```qda
define cmpSpec := &tar == CMP -> exists<0> old. <#>(c == 1 <-> Ord(@old (a[i]), @old (a[j])));
```

The contract of a sort `SORT(a, len)`.

```qda
define SortSpec := exists<0> old. <#>(Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
```

`CMP` is a comparison: unknown code here, so this is a precondition of each
procedure, about the calls of `CMP` below it (a proof obligation of a client
that implements `CMP`).

`INSERT` at the start of an iteration, with the state `p` of the caller:
`a[0..pos)` and `a[pos..p.pos]` are sorted, and so they are without `a[pos]`.

```qda
define InsertPre(p) := 1 <= pos && pos <= @p pos && Sorted(a, 0, pos) && Sorted(a, pos, @p pos + 1)
                       && (pos < @p pos -> Ord(a[pos-1], a[pos+1]));
```

`INSERT`, called in line 1 of `LOOP` at `p`, sorts `a[0..p.pos]`.

```qda
assert insertSort:
  &tar == LOOP -> exists<0> p.
    [1](&tar == INSERT && [$*.1] cmpSpec && <0>InsertPre(p) -> <#>Sorted(a, 0, @p pos + 1));
```

`INSERT` permutes `a[0..pos]` and keeps the rest.

```qda
assert insertKeep:
  &tar == INSERT && [$*.1] cmpSpec && <0>(1 <= pos)
    -> exists<0> e. <#>(Perm(a, @e a, 0, @e pos + 1)
        && forall k. (@e pos < k -> a[k] == @e (a[k])));
```

`LOOP` sorts the array if `a[0..pos)` is sorted, and permutes it.

```qda
assert loopSort by insertSort, insertKeep:
  &tar == LOOP && [$*.1.$*.1] cmpSpec && <0>(1 <= pos && Sorted(a, 0, pos))
    -> exists<0> e. <#>Sorted(a, 0, @e len);

assert loopPerm by insertSort, insertKeep, loopSort:
  &tar == LOOP && [$*.1.$*.1] cmpSpec && <0>(1 <= pos) -> exists<0> e. <#>Perm(a, @e a, 0, @e len);
```

Depends on `cmpSpec`.

```qda
assert adtSortBody by insertSort, insertKeep, loopSort, loopPerm:
  &tar == SORT && [1.$*.1.$*.1] cmpSpec -> SortSpec;
```

Can be proven when `cmpSpec` is proven (e.g. in
[`adt_sort_asc.qda.md`](adt_sort_asc.qda.md)).

```qda
define adtSortSpec := &tar == SORT -> SortSpec;
```
