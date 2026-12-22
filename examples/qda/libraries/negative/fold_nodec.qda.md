# A Library Loop That Does Not End

**Negative test:** [`fold.qda.md`](../fold.qda.md) for a `FOLD` that repeats
with the same `n` ([`fold_nodec.repeat`](fold_nodec.repeat)): its frame inside
it is not admitted by the condition `n < @e n`, so `foldBody` is not proved.

```qda
program "fold_nodec.repeat";

assert foldBody:
  &tar == FOLD_BUG
      && (exists<0> e. [any*](&tar == STEP -> exists<0> old. <#>(@old acc <= res)))
      && (exists<0> e. [any*](&tar == FOLD_BUG && <0>(0 <= n && n < @e n)
                              -> exists<0> old. <#>(@old acc <= acc)))
    -> exists<0> old. <#>(@old acc <= acc);
```
