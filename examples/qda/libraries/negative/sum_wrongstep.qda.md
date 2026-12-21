# A Sum with a Wrong Step Function

**Negative test:** [`sum.qda.md`](../sum.qda.md) with a step function that
also adds negative elements ([`sum_wrongstep.repeat`](sum_wrongstep.repeat)):
`stepMono` does not hold, so the body specification of `FOLD` gives nothing,
and neither `foldMono` nor `sumPost` is proved.

```qda
program "sum_wrongstep.repeat";

use_proved "../fold.qda.md";

assert_helper stepMono: &tar == STEP -> exists<0> old. <#>(@old acc <= res);
assert_helper foldMono: &tar == FOLD -> exists<0> old. <#>(@old acc <= acc);
assert sumPost: &tar == SUM -> <#>(0 <= acc);
```
