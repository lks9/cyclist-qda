# Counting a Tree by Siblings: An Implementation

[`tree_count_siblings.qda.md`](tree_count_siblings.qda.md) with an
implementation of `CHILDREN`
([`tree_count_siblings_impl.repeat`](tree_count_siblings_impl.repeat)):
`childrenBody` is proved from its code, and `countPost` and `childrenPost`
from `childrenBody`.

```qda
program "tree_count_siblings_impl.repeat";

assert childrenBody:
  &tar == CHILDREN
      && (exists<0> entry. [any*](&tar == COUNT && <0>(height < @entry height)
                                  -> <#>(0 <= count && (0 < height -> 1 <= count))))
      && (exists<0> entry. [any*](&tar == CHILDREN && <0>(0 <= height && height < @entry height)
                                  -> <#>(0 <= count)))
    -> <#>(0 <= count);

assert countPost by childrenBody:
  &tar == COUNT -> <#>(0 <= count && (0 < height -> 1 <= count));
assert childrenPost by countPost:
  &tar == CHILDREN -> <#>(0 <= count);
```
