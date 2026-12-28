# The Minimum with Swapped Branches

**Negative test:** wrong variants of the assertions about `min` in
[`min.qda.md`](../min.qda.md) (Graetz, Haehnle and Bubel 2022); neither is
proved. `aRes` assumes `a >= b` at the entry of `MIN` instead of `a <= b`.

References are those of [doc/qda/README.md](../../../../../doc/qda/README.md).

```qda
program "../min.repeat";

define \aGb(a, b) := &tar == MIN && <0>(a >= b);

assert aRes:
  \aGb(a, b) -> (&tar == MIN && <#>(res == a));
```

The contract of `min` with the branches swapped: the maximum.

```qda
assert minPost:
  &tar == MIN -> exists<0> o. <#>(res == (@o a <= @o b ? @o b : @o a));
```
