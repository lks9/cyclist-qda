# Integer Square Root with a Wrong Start

**Negative test:** [`isqrt.qda.md`](../isqrt.qda.md) for a loop that starts
with `hi = n` ([`isqrt_hi.repeat`](isqrt_hi.repeat)): the loop is unchanged,
but `isqrtRet` does not hold for `n = 0` or `n = 1`.

```qda
program "isqrt_hi.repeat";

assert isqrtRet:
  &tar == ISQRT_BUG && <0>(0 <= n) -> <#>(lo * lo <= n && n < (lo + 1) * (lo + 1));
```
