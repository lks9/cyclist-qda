# Counting a Tree by Siblings

[`tree_count.qda.md`](tree_count.qda.md) where the unknown code `CHILDREN` may
also call itself back (for the remaining siblings). The condition for
`CHILDREN` bounds the height below (`0 <= height`): without it, `CHILDREN`
could call itself again and again with smaller and smaller negative heights,
and `childrenBody` would still hold
([`tree_count_siblings_nobound.qda.md`](negatives/tree_count_siblings_nobound.qda.md)).

The body specifications are read from
[`tree_count_siblings_impl.qda.md`](tree_count_siblings_impl.qda.md), which
proves them for an implementation (`use_proved`).

```qda
program "tree_count.repeat";

use_proved "tree_count_siblings_impl.qda.md";

assert countPost by childrenBody:
  &tar == COUNT -> <#>(0 <= count && (0 < height -> 1 <= count));
```
