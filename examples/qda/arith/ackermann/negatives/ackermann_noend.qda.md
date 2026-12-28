# Ackermann's Function with a Recursion That Does Not End

**Negative test:** [`ackermann.qda.md`](../ackermann.qda.md) with the program
of [`ackermann_noend.repeat`](ackermann_noend.repeat): the inner call
`A(m, n + 1)` keeps `m` and increases `n`, so no lexicographic order on
`(m, n)` decreases, and `ACK_BUG` does not return for `0 < m` (for example,
`m = 1`, `n = 1`). Neither `ackGt` nor `acknGt` is proved.

```qda
program "ackermann_noend.repeat";
```

The recursion that no assertion summarizes is unrolled, up to `--unroll`
frames of each procedure: without this limit, the search does not end.

```qda
options --unroll 5;

assert ackGt:
  (&tar == ACK_BUG && <0>(0 <= m && 0 <= n))      -> exists<0> old. <#>(@old n < r);
assert acknGt by ackGt:
  (&tar == ACKN_BUG && <0>(1 <= m && 0 <= n))     -> exists<0> old. <#>(@old n < r);
```
