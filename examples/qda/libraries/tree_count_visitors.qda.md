# Counting a Tree through Two Unknown Procedures

[`tree_count.qda.md`](tree_count.qda.md) with two procedures of unknown code
in the recursion: `CHILDREN` calls `COUNT` and `SIBLING` back, `SIBLING` calls
`COUNT` back, each with a smaller height. Both are known only by their body
specifications; `countPost` is proved from them.

The body specifications are read from
[`tree_count_visitors_impl.qda.md`](tree_count_visitors_impl.qda.md), which
proves them for an implementation (`use_proved`).

```qda
program "tree_count_visitors.repeat";

use_proved "tree_count_visitors_impl.qda.md";


assert countPost by childrenBody, siblingBody:
  &tar == COUNT -> <#>(0 <= count && (0 < height -> 1 <= count));
```
