# Wrong Assertions about a Copied Variable

**Negative test:** assertions that do not follow from what is known about `x`.

```qda
program "../copy.repeat";

assume smaller:
  &tar == COPY -> exists<0> e. [$.0](x < @e x && y <= 9);
assume fromThree:
  &tar == COPY && <0>(x == 3) -> [$.0](1 <= x);
```

`x == 2` is possible.

```qda
assert copySmaller:
  &tar == COPY && <0>(x == 3) -> [$.0](y < 2);
```

Only if `x == 3` at the entry.

```qda
assert copyFromThree:
  &tar == COPY -> [$.0](1 <= y);
```
