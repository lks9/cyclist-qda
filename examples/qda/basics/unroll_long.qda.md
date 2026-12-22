# Unrolling a Long Loop

A loop without an invariant, whose 30 iterations are decided by the branches:
it is unrolled. Without a limit, the prover warns from the 10th iteration on
that an invariant may be missing (`--unroll-warn`); the limit `--unroll 30`
states that the unrolling is intended.

```qda
program "unroll_long.repeat";

options --unroll 30;

assert countEnd:
  &tar == COUNT && <0>(i == 0) -> <#>(i == 30);
```
