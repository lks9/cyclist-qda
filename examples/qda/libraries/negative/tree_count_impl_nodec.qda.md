# Counting a Tree: An Implementation That Does Not End

**Negative test:** [`tree_count_impl.qda.md`](../tree_count_impl.qda.md) with
an implementation of `CHILDREN` that calls `COUNT` back with the same height
([`tree_count_impl_nodec.repeat`](tree_count_impl_nodec.repeat)): the call is
not admitted by the condition `height < @entry height`, so `childrenBody` is
not proved, and neither `countPost` nor `childrenPost` (`COUNT` and `CHILDREN`
do not terminate).

```qda
program "tree_count_impl_nodec.repeat";
```

The loop or recursion that no assertion summarizes is unrolled: without this
limit, the search does not end.

```qda
options --unroll 5;

assert childrenBody: &tar == CHILDREN_BUG
    && (exists<0> entry. [any*](&tar == COUNT_BUG && <0>(height < @entry height)
                                -> <#>(0 <= count && (0 < height -> 1 <= count))))
  -> <#>(0 <= count);

assert_helper countPost: &tar == COUNT_BUG -> <#>(0 <= count && (0 < height -> 1 <= count));
assert_helper childrenPost: &tar == CHILDREN_BUG -> <#>(0 <= count);
```
