# Mutual Recursion Across Files: F

F and G call each other, as in `features/mutual/`, but each is in a file of
its own, where the other one is unknown code. This file proves that F ends if
G does (`fEnds`, with the assumption `gEnds`), and `g.qda.md` proves that G
ends if F does. Neither file discharges the assumption of the other one, as
each rests on the other. `cyclist qda link f.qda.md g.qda.md` discharges both
from two facts about each procedure, which hold whatever the other one does:
it ends if every call that it makes ends (`fStep`), and it calls only the
other one, with an `n` that is not negative and, from F to G, smaller
(`fCalls`). The link closes the cycle F, G, F, as `n` gets smaller from F to G
and not larger from G to F. A state with a child (`<any>TRUE`) is a frame.

```qda
program "f.repeat";

assume gEnds:
  &tar == G && <0>(0 <= n) -> <#>TRUE;
assert fStep:
  &tar == F && <0>(0 <= n) && [any](<0>TRUE -> <#>TRUE) -> <#>TRUE;
assert fCalls:
  &tar == F -> exists<0> old. [any](<any>TRUE -> &tar == G && <0>(0 <= n && n < @old n));
assert fEnds by gEnds:
  &tar == F && <0>(0 <= n) -> <#>TRUE;
```
