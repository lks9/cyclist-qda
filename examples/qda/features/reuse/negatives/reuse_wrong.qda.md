# Assertions That Do Not Follow

**Negative test:** assertions that do not follow from those before them.

```qda
program "../reuse.repeat";

assume serverPost:
  &tar == SERVER && <0>(x < y) -> <#>(0 < x);
assume loopInv:
  &tar == LOOP && <0>(0 <= x) -> [$*.0](0 <= x);
```

Only if `x < y` at the entry.

```qda
assert always:
  &tar == SERVER -> <#>(0 < x);
```

Only if `0 <= x` at the entry.

```qda
assert anyStart:
  &tar == LOOP -> [$.0](0 <= x);
```

`0 < x` does not follow from `0 <= x`, and neither the other way at the entry.

```qda
assume notNegative:
  &tar == SERVER -> <#>(0 <= y);
assert stronger:
  &tar == SERVER -> <#>(0 < y);
assert weakerEntry:
  &tar == SERVER && <0>(x <= y) -> <#>(0 < x);
```

`y == 0` is possible.

```qda
assert notPositive:
  &tar == SERVER && <#>(y <= 0) -> <1>(0 == 0);
```

`x == 5` is possible.

```qda
assert boxOnce:
  &tar == MAIN && [0]<1>(x <= 5) -> <0.1>(x <= 4);
```

An invariant of `LOOP` says nothing about `SERVER`.

```qda
assert other:
  &tar == SERVER && <0>(0 <= x) -> [#](0 <= x);
```
