# Selection Sort

Selection sort with dependent assertions.

The loop `SEL` (called in line 1 of `SSORT`) and the nested loop `MIN` (called
in line 3 of every iteration of `SEL`) have contracts; `UPD` is loop-free and
executed. The variants are read off the exit conditions.

```qda
program "selection_sort.repeat";

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \MinAt(A, m, l, h) := forall k. (l <= k && k < h -> A[m] <= A[k]);
define \Part(A, i, h) := forall k. forall l. (0 <= k && k < i && i <= l && l < h -> A[k] <= A[l]);
```

The inner loop: `m` is a minimum, the array is not changed.

```qda
assert_helper minPost:
  &tar == MIN && <0>(i <= m && m < j && j <= len && \MinAt(a, m, i, j))
    -> exists<0> e. <#>(@e i <= m && m < @e len && \MinAt(a, m, @e i, @e len)
                      && (forall k. a[k] == @e (a[k])));
```

The outer loop: a sorted prefix of minimal elements.

```qda
assert_helper selSort by minPost:
  &tar == SEL && <0>(0 <= i && \Sorted(a, 0, i) && \Part(a, i, len))
    -> exists<0> e. <#>\Sorted(a, 0, @e len);
```

The outer loop permutes the array.

```qda
assert_helper selPerm by minPost, selSort:
  &tar == SEL && <0>(0 <= i)
    -> exists<0> e. <#>Perm(a, @e a, 0, @e len);

assert ssSorted by minPost, selSort, selPerm:
  &tar == SSORT -> exists<0> old. <#>\Sorted(a, 0, @old len);
assert ssPerm by minPost, selSort, selPerm:
  &tar == SSORT -> exists<0> old. <#>Perm(a, @old a, 0, @old len);
```
