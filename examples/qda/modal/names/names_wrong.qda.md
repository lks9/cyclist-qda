# Formulas with Named States That Are Not Valid

**Negative test:** formulas with named states that are not valid.

A later state need not have a state 0 below it.

```qda
assert noEntry:
  exists<0> e. [1*](x == @e x) -> [1*](exists<0> e. x == @e x);
```

`x` may change in the step 1.

```qda
assert change:
  <0>TRUE -> exists<0> e. [1](x == @e x);
```

`s -1-> t`, `x = 0` at `s` and 1 at `t`.

```qda
assert evenOnly:
  [(1.1)*](x == 0) -> [1*](x == 0);
```
