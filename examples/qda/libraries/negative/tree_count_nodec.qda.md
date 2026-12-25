# Counting a Tree without a Decreasing Height

**Negative test:** [`tree_count.qda.md`](../tree_count.qda.md) with a body
specification that admits calls of `COUNT` back with the same height
(`height <= @entry height`): `CHILDREN` may call `COUNT` again and again for
the same node, so `countPost` (termination) is not proved.

```qda
program "../tree_count.repeat";
```

The cyclic search goes deeper and deeper: without this limit, it does not end.

```qda
options --proof-steps 30000;

assume childrenBody:
  &tar == CHILDREN
      && (exists<0> entry. [any*](&tar == COUNT && <0>(height <= @entry height)
                                  -> <#>(0 <= count && (0 < height -> 1 <= count))))
    -> <#>(0 <= count);

assert countPost:
  &tar == COUNT -> <#>(0 <= count && (0 < height -> 1 <= count));
```
