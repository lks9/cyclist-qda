# Wrong Assertions about Sorting Twice

**Negative test:** [`twice.qda.md`](../twice.qda.md) with two wrong assertions
about `TWICE`.

The binder `mid` names the state at line 1 of `TWICE`, after the first call
has returned and before the second one starts: the second call does not change
the array. This needs two assertions about `SORT`: sortedness, and the
identity on sorted arrays; with `old` instead of `mid` the claim is false.

```qda
program "../twice.repeat";
```

The loop or recursion that no assertion summarizes is unrolled: without this
limit, the search does not end.

```qda
options --unroll 5;
```

## Sorting twice

Wrong: the first call changes the array (`old` instead of `mid`).

```qda
assert twiceOld:
  &tar == TWICE -> exists<0> old. <#>(forall k. a[k] == @old (a[k]));
```

Wrong: `mid` bound to line 0, before the first call.

```qda
assert twiceMid0:
  &tar == TWICE -> exists<0> mid. <#>(forall k. a[k] == @mid (a[k]));
```
