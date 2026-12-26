# Insertion Sort for Any Order

Insertion sort by a comparison `CMP` of the caller (unknown code), an
implementation of `SORT` for the interface
[`adt_sort_api.qda.md`](adt_sort_api.qda.md), which it reads (`use_proved`):
the predicate `\Ord`, its assumptions, and the contracts `\cmpSpec` and
`\SortSpec` come from there. `SORT` is a library procedure: `adtSortBody` is
proved from its code. It holds for every interpretation of `\Ord` that
satisfies `ordTotal` (the only assumption needed) and every implementation
of `CMP` that satisfies `\cmpSpec`.

```qda
program "adt_sort.repeat";

use_proved "adt_sort_api.qda.md";
```

`CMP` is a comparison: unknown code here, so this is a precondition of each
procedure, about the calls of `CMP` below it, by their path (proved by a
client that implements `CMP`).

`INSERT` at the start of an iteration, with the state `p` of the caller:
`a[0..pos)` and `a[pos..p.pos]` are sorted, and so they are without `a[pos]`.

```qda
define \InsertPre(p, pos, a) := 1 <= pos && pos <= @p pos && \Sorted(a, 0, pos)
                       && \Sorted(a, pos, @p pos + 1)
                       && (pos < @p pos -> \Ord(a[pos-1], a[pos+1]));
```

`INSERT`, called in line 1 of `LOOP` at `p`, sorts `a[0..p.pos]`.

```qda
assert_helper insertSort by ordTotal:
  &tar == LOOP -> exists<0> p.
    [1](&tar == INSERT && [$*.1] \cmpSpec(c, a, i, j) && <0>\InsertPre(p, pos, a)
        -> <#>\Sorted(a, 0, @p pos + 1));
```

`INSERT` permutes `a[0..pos]` and keeps the rest.

```qda
assert_helper insertKeep:
  &tar == INSERT && [$*.1] \cmpSpec(c, a, i, j) && <0>(1 <= pos)
    -> exists<0> e. <#>(Perm(a, @e a, 0, @e pos + 1)
        && forall k. (@e pos < k -> a[k] == @e (a[k])));
```

`LOOP` sorts the array if `a[0..pos)` is sorted, and permutes it.

```qda
assert_helper loopSort by insertSort, insertKeep:
  &tar == LOOP && [$*.1.$*.1] \cmpSpec(c, a, i, j) && <0>(1 <= pos && \Sorted(a, 0, pos))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);

assert_helper loopPerm by insertSort, insertKeep, loopSort:
  &tar == LOOP && [$*.1.$*.1] \cmpSpec(c, a, i, j) && <0>(1 <= pos)
    -> exists<0> e. <#>Perm(a, @e a, 0, @e len);
```

`SORT` sorts if the frames of `CMP` on the path of its calls are
comparisons.

```qda
assert_helper insertionBody by insertSort, insertKeep, loopSort, loopPerm:
  &tar == SORT && [1.$*.1.$*.1] \cmpSpec(c, a, i, j) -> \SortSpec(a, len);
```

So it sorts if all frames of `CMP` below are comparisons: the assumption
`adtSortBody` of the interface.

```qda
assert adtSortBody by insertionBody;
```
