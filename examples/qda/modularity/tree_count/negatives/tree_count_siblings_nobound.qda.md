# Counting a Tree by Siblings without a Bound

**Negative test:**
[`tree_count_siblings.qda.md`](../tree_count_siblings.qda.md) without the
bound `0 <= height` in the condition for `CHILDREN`: `CHILDREN` may call
itself back with smaller and smaller negative heights without end, so
`countPost` is not proved.

```qda
program "../tree_count.repeat";

assume childrenBody:
  &tar == CHILDREN
      && (exists<0> entry. [any*](&tar == COUNT && <0>(height < @entry height)
                                  -> <#>(0 <= count && (0 < height -> 1 <= count))))
      && (exists<0> entry. [any*](&tar == CHILDREN && <0>(height < @entry height)
                                  -> <#>(0 <= count)))
    -> <#>(0 <= count);

assert countPost:
  &tar == COUNT -> <#>(0 <= count && (0 < height -> 1 <= count));
```
