# Reading Proofs through Two Files

The contract of `SUM` (`sumPost`) is read from [`sum.qda.md`](sum.qda.md),
which proves it from the body specification of `FOLD` that it reads from
[`fold.qda.md`](fold.qda.md): `use_proved` reads both (the assertions of
[`sum.qda.md`](sum.qda.md), and as its assumption `foldBody`). The result of
`TWICE` follows from `sumPost` at its two calls.

```qda
program "sum_twice.repeat";

use_proved "sum.qda.md";

assert twicePost by sumPost:
  &tar == TWICE -> <#>(0 <= acc);
```
