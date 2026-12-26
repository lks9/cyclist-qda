# Sorting Twice

Sorting twice (procedure `TWICE`: two calls of `SORT`, insertion sort).

The binder `mid` names the state at line 1 of `TWICE`, after the first call
has returned and before the second one starts: the second call does not change
the array. This needs two assertions about `SORT`: sortedness, and the
identity on sorted arrays; with `old` instead of `mid` the claim is false.

The loops `LOOP` and `INSERT` have contracts: what holds at the start of any
iteration, and what then holds at the return.

```qda
program "twice.repeat";

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
```

The array is not changed.

```qda
define \Same(a, e) := forall k. a[k] == @e (a[k]);
```

## Sortedness

`INSERT`, called in line 1 of `LOOP` at `p`: before each iteration `a[0..pos)`
and `a[pos..p.pos]` are sorted, after the loop `a[0..p.pos]`.

```qda
assert_helper insertSort:
  &tar == LOOP -> exists<0> p.
    [1](&tar == INSERT && <0>(1 <= pos && pos <= @p pos && \Sorted(a, 0, pos)
                              && \Sorted(a, pos, @p pos + 1)
                              && (pos < @p pos -> a[pos-1] <= a[pos+1]))
        -> <#>\Sorted(a, 0, @p pos + 1));

assert_helper loopSort by insertSort:
  &tar == LOOP && <0>(1 <= pos && \Sorted(a, 0, pos))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert_helper sortPost by loopSort:
  &tar == SORT -> exists<0> e. <#>\Sorted(a, 0, @e len);
```

## A sorted array is not changed

```qda
assert_helper insertId:
  &tar == INSERT && <0>(a[pos-1] <= a[pos]) -> exists<0> e. <#>\Same(a, e);

assert_helper loopId by loopSort, insertId:
  &tar == LOOP && <0>(1 <= pos && \Sorted(a, 0, len)) -> exists<0> e. <#>\Same(a, e);

assert_helper idPost by loopId:
  &tar == SORT && <0>(\Sorted(a, 0, len)) -> exists<0> e. <#>\Same(a, e);
```

## Sorting twice

```qda
assert twiceIdem by sortPost, idPost:
  &tar == TWICE -> exists<1> mid. <#>(forall k. a[k] == @mid (a[k]));
```
