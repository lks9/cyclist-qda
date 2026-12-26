# Greatest Common Divisor with a Helper Procedure

[`gcd.qda.md`](gcd.qda.md) with the loop replaced by a recursion through a
helper procedure (`GCD -> GCD_HELPER -> GCD`). `GCD_HELPER` has no assertion:
the recursion passes through it, so the call site of `GCD` is the path `2.0`
(line 2 of `GCD`, then line 0 of `GCD_HELPER`). The variant `a + b` (`gcdVar`)
is stated for this path.

```qda
program "gcd_helper.repeat";

define \gcdPre(a, b) := &tar == GCD && <0>(0 < a && 0 < b);
```

The variant.

```qda
assert_helper gcdVar:
  \gcdPre(a, b) -> exists<0> e. [2.0.0](a + b < @e (a + b));

assert gcdRet by gcdVar:
  \gcdPre(a, b) -> <#>(0 < a && a == b);
```
