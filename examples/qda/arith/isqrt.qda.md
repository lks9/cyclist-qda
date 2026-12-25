# Integer Square Root

The integer square root by binary search ([`isqrt.repeat`](isqrt.repeat)): the
loop keeps `lo * lo <= n < hi * hi` and `lo < hi`, and ends with
`hi = lo + 1`, as `hi - lo` decreases; `n` does not change. Each step moves
`lo` or `hi` to the middle by a conditional expression (`?:`).

```qda
program "isqrt.repeat";

assert_helper bisectRet:
  &tar == BISECT && <0>(lo < hi && lo * lo <= n && n < hi * hi)
    -> exists<0> e. <#>(n == @e n && lo * lo <= n && n < (lo + 1) * (lo + 1));

assert isqrtRet by bisectRet:
  &tar == ISQRT && <0>(0 <= n) -> <#>(lo * lo <= n && n < (lo + 1) * (lo + 1));
```
