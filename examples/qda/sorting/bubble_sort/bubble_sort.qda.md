# Bubble Sort

Bubble sort with dependent assertions: sortedness and permutation. The outer
loop `PASS` and the inner loop `BUB` have contracts; that of `BUB` for the
sorting is stated at its call in `PASS` (`p` is the state of `PASS` at the
call); `CSWAP` is loop-free and executed.

```qda
program "bubble_sort.repeat";

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \Part(A, i, h) := forall k. forall l. (0 <= k && k < i && i <= l && l < h -> A[k] <= A[l]);
define \MaxAt(A, m, h) := forall k. (0 <= k && k < h -> A[k] <= A[m]);
```

The suffix `a[e..n)` is sorted and not smaller than the prefix, for `e` and
`n` of `PASS` at `p`.

```qda
define \Keep(p, e, a, n) := e == @p e && \Sorted(a, @p e, @p n) && \Part(a, @p e, @p n);
```

`BUB` (line 2 of every iteration of `PASS`): if `a[j-1]` is the maximum of
`a[0..j)`, then `a[e-1]` is that of `a[0..e)` at the end.

```qda
assert_helper bubPost:
  &tar == PASS -> exists<0> p.
    [2](&tar == BUB && <0>(1 <= j && j <= e && \MaxAt(a, j - 1, j) && \Keep(p, e, a, n))
        -> <#>(\MaxAt(a, @p e - 1, @p e) && \Keep(p, e, a, n)));
```

`PASS` sorts the array if its suffix `a[e..n)` is sorted and not smaller than
the prefix.

```qda
assert_helper passSort by bubPost:
  &tar == PASS && <0>(0 <= e && e <= n && \Sorted(a, e, n) && \Part(a, e, n))
    -> exists<0> p. <#>\Sorted(a, 0, @p n);
```

Both loops permute, `BUB` only below `e`.

```qda
assert_helper bubPerm:
  &tar == BUB && <0>(1 <= j)
    -> exists<0> e0. <#>(Perm(a, @e0 a, 0, @e0 e)
        && (forall k. (@e0 e <= k -> a[k] == @e0 (a[k]))));
assert_helper passPerm by bubPost, passSort, bubPerm:
  &tar == PASS && <0>(e <= n) -> exists<0> p. <#>Perm(a, @p a, 0, @p n);
```

The contract of `BSORT`.

```qda
assert bsSorted by bubPost, passSort, bubPerm, passPerm:
  &tar == BSORT && <0>(0 <= n) -> exists<0> old. <#>\Sorted(a, 0, @old n);
assert bsPerm by bubPost, passSort, bubPerm, passPerm:
  &tar == BSORT && <0>(0 <= n) -> exists<0> old. <#>Perm(a, @old a, 0, @old n);
```
