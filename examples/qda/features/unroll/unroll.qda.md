# The Limit for Unrolling

The limit `--unroll` (none by default) counts the frames of each procedure
that symbolic execution enters again: here the 9 iterations of `LOOP`, which
is unrolled, and the 2 recursive calls of `REC`, which the contract assumed at
the calls summarizes. Each stays within the limit 10, set below; counted
together (11), they would not.

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "unroll.repeat";

options --unroll 10;
```

`REC` terminates (variant `n`, from the exit condition); the loop inside is
unrolled.

```qda
assert recEnds:
  &tar == REC -> <#>TRUE;
```
