# Mutual Recursion Across Files: G

G of `mutual_link_f.qda.md`, which explains the example: G ends if F does
(`gEnds`), G ends if every call that it makes ends (`gStep`), and G calls
only F, with an `n` that is not larger and not negative (`gCalls`).

```qda
program "mutual_link_g.repeat";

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
