# A Recursion through a Library Procedure

A recursion through a library procedure: `COUNT_COMPOSITIONS` calls
`FOLD_RANGE` ([`fold_range.qda.md`](fold_range.qda.md), `use_proved`; unknown
code here), which calls `STEP` back for each `i < n`, and `STEP` calls
`COUNT_COMPOSITIONS` for `i`. The library's `rangePost` holds where its calls
of `STEP` satisfy `\StepPost`; `stepPost` proves that for `STEP`, from
`countPost` at its call of `COUNT_COMPOSITIONS`, and `countPost` from
`rangePost`: a recursion, which makes progress as `i < n`, and `n` is the
bound of `FOLD_RANGE` at its calls of `STEP` (`rangeBound`). No assumption is
left but those of the library, which it proves.

```qda
program "count_compositions.repeat";

use_proved "fold_range.qda.md";

assert stepPost by rangePost, rangeBound:
  \StepPre(i, n) -> \StepPost(acc);
assert countPost by rangePost, rangeBound, stepPost:
  &tar == COUNT_COMPOSITIONS -> <#>(1 <= count && n <= count);
```
