# The Loop Invariant Pattern without an End

**Negative test:** the loop pattern without (7), that there is a last
iteration: the invariant holds at every iteration, but the loop need not
return.

```qda
assert loopPart:
  [any*](<0>inv -> <#>inv || <$.0>inv) && [any*](<$.#>inv -> <#>inv)
    -> <0>inv -> <#>inv;
```
