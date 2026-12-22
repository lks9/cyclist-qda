# Missing Cases

**Negative test:** contracts that do not cover all cases, or not with this
result.

```qda
program "../cases.repeat";

assume negative:
  &tar == SERVER && <0>(x < 0) -> <#>(y == 1);
assume positive:
  &tar == SERVER && <0>(0 < x) -> <#>(y == 3);
```

`x == 0` is missing.

```qda
assert all:
  &tar == MAIN -> <1>(1 <= y);
```

`y == 3` is possible.

```qda
assert small:
  &tar == MAIN && <0.0>(x != 0) -> <1>(y <= 2);
```
