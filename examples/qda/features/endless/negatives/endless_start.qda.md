# A Loop That Never Ends, Without Its Start

The invariant of `../endless.qda.md` without its premise: the stock may be
negative at the start, so it is not proved.

```qda
program "../endless.repeat";

assert stockNotNegative:
  &tar == MACHINE -> [$*.0](0 <= stock);
```
