# Counting a Tree: An Implementation

[`tree_count.qda.md`](tree_count.qda.md) with an implementation of `CHILDREN`
([`tree_count_impl.repeat`](tree_count_impl.repeat)): `childrenBody` is proved
from the code of `CHILDREN`, without a cycle (the frame of `COUNT` in line 1
has a smaller height). The contracts of `COUNT` and `CHILDREN` follow from
it as in `tree_count.qda.md`, which proves them. `COUNT` is unknown code
here; `cyclist qda link tree_count.qda.md` links `CHILDREN` with the `COUNT`
of `tree_count.repeat`.

```qda
program "tree_count_impl.repeat";

assert childrenBody:
  &tar == CHILDREN
      && (exists<0> entry. [any*](&tar == COUNT && <0>(height < @entry height)
                                  -> <#>(0 <= count && (0 < height -> 1 <= count))))
    -> <#>(0 <= count);
```
