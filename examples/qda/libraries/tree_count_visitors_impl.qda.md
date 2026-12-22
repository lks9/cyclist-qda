# Counting a Tree through Two Procedures: An Implementation

[`tree_count_visitors.qda.md`](tree_count_visitors.qda.md) with an
implementation of `CHILDREN` and `SIBLING`
([`tree_count_visitors_impl.repeat`](tree_count_visitors_impl.repeat)): both
body specifications are proved from their code, and `countPost`,
`childrenPost` and `siblingPost` from them.

```qda
program "tree_count_visitors_impl.repeat";
```

Every frame of `COUNT` inside, of a smaller height than the entry, returns
with a count as stated.

```qda
define CountsBelow := exists<0> entry. [any*](&tar == COUNT && <0>(height < @entry height)
                                -> <#>(0 <= count && (0 < height -> 1 <= count)));

assert childrenBody:
  &tar == CHILDREN
      && CountsBelow
      && (exists<0> entry. [any*](&tar == SIBLING && <0>(0 <= height && height < @entry height)
                                  -> <#>(0 <= count)))
    -> <#>(0 <= count);

assert siblingBody by childrenBody:
  &tar == SIBLING
      && CountsBelow
    -> <#>(0 <= count);

assert countPost by siblingBody:
  &tar == COUNT -> <#>(0 <= count && (0 < height -> 1 <= count));
assert childrenPost by countPost:
  &tar == CHILDREN -> <#>(0 <= count);
assert siblingPost by childrenPost:
  &tar == SIBLING -> <#>(0 <= count);
```
