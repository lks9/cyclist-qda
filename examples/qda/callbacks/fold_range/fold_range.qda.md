# The Library Procedure FOLD_RANGE

The library `FOLD_RANGE` ([`fold_range.repeat`](fold_range.repeat)): it calls
the step function `STEP` of its caller (unknown code) for `i = 0`, ..., `n-1`.
If every call of `STEP` by `FOLD_RANGE` (the path `1.$*.1`: line 1 of
`FOLD_RANGE`, the iterations of `FOLD_RANGE_LOOP`, its line 1) increases
`acc`, `FOLD_RANGE` increases `acc` by at least `n` (`rangePost`); these calls
of `STEP` have the bound `n` of `FOLD_RANGE` (`rangeBound`). A client that
implements `STEP` proves the hypothesis of `rangePost`
([`count_compositions.qda.md`](count_compositions.qda.md)).

```qda
program "fold_range.repeat";

define \StepPre(i, n) := &tar == STEP && <0>(0 <= i && i < n);
define \StepPost(acc) := exists<0> old. <#>(@old acc + 1 <= acc);

assert_helper loopPost:
  &tar == FOLD_RANGE_LOOP && <0>(0 <= i) && [$*.1](\StepPre(i, n) -> \StepPost(acc))
    -> exists<0> old. <#>(@old acc + @old n - @old i <= acc);
assert_helper loopKeep by loopPost:
  &tar == FOLD_RANGE_LOOP -> exists<0> e. [$*.0](n == @e n);
assert_helper loopBound by loopKeep:
  &tar == FOLD_RANGE_LOOP
    -> exists<0> e. [$*.1](&tar == STEP -> <0>(n == @e n));

assert rangePost by loopPost:
  &tar == FOLD_RANGE && [1.$*.1](\StepPre(i, n) -> \StepPost(acc))
    -> exists<0> old. <#>(@old acc + @old n <= acc);
assert rangeBound by loopBound:
  &tar == FOLD_RANGE
    -> exists<0> e. [1.$*.1](&tar == STEP -> <0>(n == @e n));
```
