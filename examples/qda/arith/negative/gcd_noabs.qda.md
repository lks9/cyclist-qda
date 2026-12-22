# Greatest Common Divisor without the Absolute Value

**Negative test:** [`gcd_mod.qda.md`](../gcd_mod.qda.md) for a program without
`abs` ([`gcd_noabs.repeat`](gcd_noabs.repeat)): a negative argument stays
negative, so `gcdRet` does not hold; the loop is unchanged (`euclidRet`).

```qda
program "gcd_noabs.repeat";

assert gcdRet:
  &tar == GCD_BUG -> <#>(0 <= a && b == 0);
```
