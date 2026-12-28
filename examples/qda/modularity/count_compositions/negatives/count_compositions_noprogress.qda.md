# A Recursion without Progress

**Negative test:** [`count_compositions.qda.md`](../count_compositions.qda.md)
for a `STEP` that counts the compositions of `n` instead of `i`
([`count_compositions_noprogress.repeat`](count_compositions_noprogress.repeat)):
the recursion makes no progress, `countPost` and `stepPost` fail.

```qda
program "count_compositions_noprogress.repeat";
```

The cyclic search goes deeper and deeper: without this limit, it does not end.

```qda
options --proof-steps 30000;

use_proved "../fold_range.qda.md";

assert stepPost:
  \StepPre(i, n) -> \StepPost(acc);
assert countPost:
  &tar == COUNT_COMPOSITIONS -> <#>(1 <= count && n <= count);
```
