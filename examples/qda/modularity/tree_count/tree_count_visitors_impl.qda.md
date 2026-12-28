# Counting a Tree through Two Procedures: An Implementation

[`tree_count_visitors.qda.md`](tree_count_visitors.qda.md) with an
implementation of `CHILDREN` and `SIBLING`
([`tree_count_visitors_impl.repeat`](tree_count_visitors_impl.repeat)): both
body specifications are proved from their code; `tree_count_visitors.qda.md`
proves the contracts from them. `COUNT` is unknown code here, as in
[`tree_count_impl.qda.md`](tree_count_impl.qda.md).

```qda
program "tree_count_visitors_impl.repeat";
```

Every frame of `COUNT` inside, of a smaller height than the entry, returns
with a count as stated.

```qda
define \CountsBelow(height, count) := exists<0> entry. [any*](&tar == COUNT
    && <0>(height < @entry height) -> <#>(0 <= count && (0 < height -> 1 <= count)));

assert childrenBody:
  &tar == CHILDREN
      && \CountsBelow(height, count)
      && (exists<0> entry. [any*](&tar == SIBLING && <0>(0 <= height && height < @entry height)
                                  -> <#>(0 <= count)))
    -> <#>(0 <= count);

assert siblingBody by childrenBody:
  &tar == SIBLING
      && \CountsBelow(height, count)
    -> <#>(0 <= count);
```
