# Counting a Tree through Unknown Code

A recursion through unknown code: `COUNT` calls the extern procedure
`CHILDREN`, which may call `COUNT` back. All that is known of `CHILDREN` is
its body specification `childrenBody`: if every count of a subtree inside it
(`[any*]`), of a smaller height than the node's (entry is the entry of
`CHILDREN`), is not negative and at least 1 for a positive height, the count
of `CHILDREN` is not negative. It is the body of `CHILDREN` in the recursion
of `COUNT` and `CHILDREN`; the contract of `CHILDREN` is the same formula
without that condition. No variant is given. Once `countPost` is proved, the
contract of `CHILDREN` (`childrenPost`) follows from its body specification
and `countPost`, without a recursion.

The body specifications are read from
[`tree_count_impl.qda.md`](tree_count_impl.qda.md), which proves them for an
implementation (`use_proved`).

```qda
program "tree_count.repeat";

use_proved "tree_count_impl.qda.md";

assert countPost by childrenBody:
  &tar == COUNT -> <#>(0 <= count && (0 < height -> 1 <= count));
assert childrenPost by childrenBody, countPost:
  &tar == CHILDREN -> <#>(0 <= count);
```
