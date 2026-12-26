# The Minimum of Two Numbers

The validation of `min` with located propositions (Graetz, Haehnle and Bubel
2022). Every assertion is a QDA formula; the preconditions `\aLb` and `\aGb`
are abbreviations (not verified), `aRes` and `bRes` are verified, and the
implicit assertion at the termination point follows. `anyStep` and `anyWrong`
are about every state after the entry, whatever its letter (the branching rule
in-any-L, Fig. 2 of Graetz 2027).

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "min.repeat";

define \aLb(a, b) := &tar == MIN && <0>(a <= b);
define \aGb(a, b) := &tar == MIN && <0>(a >= b);

assert aRes:
  \aLb(a, b) -> (&tar == MIN && <#>(res == a));
assert bRes:
  \aGb(a, b) -> (&tar == MIN && <#>(res == b));
```

The implicit assertion with its PDNF assumption (the last step of the paper).

```qda
assert implicit by aRes, bRes:
  ((&tar == MIN && <#>(res == a)) || (&tar == MIN && <#>(res == b))) -> (&tar == MIN && <#>TRUE);
```

Every state that follows the entry has `res` equal to its value on entry, to
`a` or to `b`.

```qda
assert anyStep:
  &tar == MIN -> exists<0> o. [any](res == @o res || res == @o a || res == @o b);
```

The contract of `min` (not in the paper): `aRes` and `bRes` in one, by a
conditional term (`c ? t : t'`).

```qda
assert minPost by anyStep:
  &tar == MIN -> exists<0> o. <#>(res == (@o a <= @o b ? @o a : @o b));
```

False: in the states 3 and `#` (when `a > b`), `res` is `b`.

```qda
assert anyWrong:
  &tar == MIN -> exists<0> o. [any](res == @o res || res == @o a);
```
