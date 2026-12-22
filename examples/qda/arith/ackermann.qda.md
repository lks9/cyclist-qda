# Ackermann's Function

Ackermann's function: `A(m, n) > n`. The recursion through `ACK` and `ACKN`
terminates by the lexicographic order on `(m, n)`, which the prover does not
need to be told: `m` and `n` are threads, `m` decreases or stays at every call
and `n` decreases where `m` stays (Cyclist's global thread condition). The
inner call `A(m, n - 1)` gives the argument of the outer one, so its result is
used at the call.

```qda
program "ackermann.repeat";

assert ackGt:
  (&tar == ACK && <0>(0 <= m && 0 <= n))         -> exists<0> old. <#>(@old n < r);
assert acknGt by ackGt:
  (&tar == ACKN && <0>(1 <= m && 0 <= n))         -> exists<0> old. <#>(@old n < r);
```
