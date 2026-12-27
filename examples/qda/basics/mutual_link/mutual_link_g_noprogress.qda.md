# Mutual Recursion Across Files: G Calls F with a Larger n

G calls F with `n + 1`, so `gCalls` does not hold, and `cyclist qda link
mutual_link_f.qda.md mutual_link_g_noprogress.qda.md` does not discharge
`gEnds` and `fEnds`. `gStep` and `gEnds` still hold.

```qda
program "mutual_link_g_noprogress.repeat";

assume fEnds:
  &tar == F && <0>(0 <= n) -> <#>TRUE;
assert gStep:
  &tar == G && <0>(0 <= n) && [any](<0>TRUE -> <#>TRUE) -> <#>TRUE;
assert gCalls:
  &tar == G && <0>(0 <= n)
  -> exists<0> old. [any](<any>TRUE -> &tar == F && <0>(0 <= n && n <= @old n));
assert gEnds by fEnds:
  &tar == G && <0>(0 <= n) -> <#>TRUE;
```
