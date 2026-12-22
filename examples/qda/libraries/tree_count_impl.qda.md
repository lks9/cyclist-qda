# Counting a Tree: An Implementation

[`tree_count.qda.md`](tree_count.qda.md) with an implementation of `CHILDREN`
([`tree_count_impl.repeat`](tree_count_impl.repeat)): `childrenBody` is proved
from the code of `CHILDREN`, without a cycle (the frame of `COUNT` in line 1
has a smaller height). `countPost` and `childrenPost` are proved from
`childrenBody`, as for unknown code: the code of `CHILDREN` is not looked into
again.

```qda
program "tree_count_impl.repeat";

assert childrenBody:
  &tar == CHILDREN
      && (exists<0> entry. [any*](&tar == COUNT && <0>(height < @entry height)
                                  -> <#>(0 <= count && (0 < height -> 1 <= count))))
    -> <#>(0 <= count);

assert countPost by childrenBody:
  &tar == COUNT -> <#>(0 <= count && (0 < height -> 1 <= count));
assert childrenPost by countPost:
  &tar == CHILDREN -> <#>(0 <= count);
```
