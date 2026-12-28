# A Loop with an Invariant and a Variant

An invariant and a variant of a loop, to be read by other files
([`drain_end.qda.md`](drain_end.qda.md)). The exit condition gives no variant:
neither `a` nor `b` gets smaller in every iteration, but `a + b` does.

```qda
program "drain.repeat";

define \drainPre(a, b) := &tar == DRAIN && <0>(0 <= a && 0 <= b);
```

The invariant.

```qda
assert drainKeep:
  \drainPre(a, b) -> [$*.0](0 <= a && 0 <= b);
```

The variant.

```qda
assert drainLess by drainKeep:
  \drainPre(a, b) -> exists<0> e. [$.0](a + b < @e (a + b));
```
