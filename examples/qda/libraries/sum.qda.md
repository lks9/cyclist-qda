# A Sum by the Library Procedure FOLD

A program that uses a library procedure `FOLD`, of which it knows only the
body specification `foldBody` (an assumption here, proved for the library in
[`fold.qda.md`](fold.qda.md)): if every frame of `STEP` inside `FOLD` does not
decrease the sum, and every frame of `FOLD` inside it with a smaller `n` does
not either, then neither does `FOLD`. The contract of `STEP` (`stepMono`) is
proved from its code; from both, the contract of `FOLD` (`foldMono`, a
recursion through `FOLD` alone), and from that the result of `SUM`
(`sumPost`).

```qda
program "sum.repeat";

use_proved "fold.qda.md";

assert_helper stepMono:
  &tar == STEP -> exists<0> old. <#>(@old acc <= res);
assert_helper foldMono by foldBody, stepMono:
  &tar == FOLD -> exists<0> old. <#>(@old acc <= acc);
assert sumPost by foldMono:
  &tar == SUM -> <#>(0 <= acc);
```
