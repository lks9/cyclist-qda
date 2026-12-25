# Greatest Common Divisor by Remainders

[`gcd.qda.md`](gcd.qda.md) with remainders instead of subtraction
([`gcd_mod.repeat`](gcd_mod.repeat)): the loop ends with `b = 0`, as `b`
decreases (`0 <= a % b < b`); no variant is given.

```qda
program "gcd_mod.repeat";

assert_helper euclidRet:
  &tar == EUCLID && <0>(0 <= a && 0 <= b) -> <#>(0 <= a && b == 0);

assert gcdRet by euclidRet:
  &tar == GCD -> <#>(0 <= a && b == 0);
```
