# Counting a Tree through Two Procedures without a Decreasing Height

**Negative test:**
[`tree_count_visitors.qda.md`](../tree_count_visitors.qda.md) with a body
specification of `SIBLING` that admits calls of `COUNT` back with the same
height (`height < @entry height`): `COUNT`, `CHILDREN` and `SIBLING` may call
each other without end, so `countPost` (termination) is not proved.

```qda
program "../tree_count_visitors.repeat";
```

The cyclic search goes deeper and deeper: without this limit, it does not end.

```qda
options --proof-steps 30000;

assume childrenBody:
  &tar == CHILDREN
      && (exists<0> entry. [any*](&tar == COUNT && <0>(height <= @entry height)
                                  -> <#>(0 <= count && (0 < height -> 1 <= count))))
      && (exists<0> entry. [any*](&tar == SIBLING && <0>(0 <= height && height < @entry height)
                                  -> <#>(0 <= count)))
    -> <#>(0 <= count);

assume siblingBody:
  &tar == SIBLING
      && (exists<0> entry. [any*](&tar == COUNT && <0>(height < @entry height)
                                  -> <#>(0 <= count && (0 < height -> 1 <= count))))
    -> <#>(0 <= count);

assert countPost:
  &tar == COUNT -> <#>(0 <= count && (0 < height -> 1 <= count));
```
