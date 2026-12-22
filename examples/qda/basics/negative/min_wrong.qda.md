# The Minimum with Swapped Branches

The validation of `min` with located propositions (Graetz, Haehnle and Bubel
2022). Every assertion is a QDA formula; the preconditions `aLb` and `aGb` are
abbreviations (not verified), `aRes` and `bRes` are verified, and the implicit
assertion at the termination point follows.

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "../min.repeat";

define aGb := &tar == MIN && <0>(a >= b);

assert aRes:
  aGb -> (&tar == MIN && <#>(res == a));
```

The contract of `min` with the branches swapped: the maximum.

```qda
assert minPost:
  &tar == MIN -> exists<0> o. <#>(res == (@o a <= @o b ? @o b : @o a));
```
