# Greatest Common Divisor by Subtraction

The loop of `GCD` exits only at `a == b`. The variant `a + b`, which decreases
on each path through `STEP`, is given (`gcdVar`): the terms of the exit
condition (`a - b`, `b - a`) do not decrease. The precondition
`0 < a && 0 < b` holds at every iteration, so no other helper is needed.

```qda
program "gcd.repeat";

define \gcdPre(a, b) := &tar == GCD && <0>(0 < a && 0 < b);
```

The variant.

```qda
assert_helper gcdVar:
  \gcdPre(a, b) -> exists<0> e. [$.0](a + b < @e (a + b));

assert gcdRet by gcdVar:
  \gcdPre(a, b) -> <#>(0 < a && a == b);
```
