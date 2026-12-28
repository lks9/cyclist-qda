# Two Loops, One Without a Variant

**Negative test:** [`lex_loops.qda.md`](../lex_loops.qda.md) with the program
of [`lex_loops_nodec.repeat`](lex_loops_nodec.repeat): `B_BUG` keeps `m`, so
`m` does not decrease on the path `2.$.$*.2` from `A_BUG` back to `A_BUG`
(`later` is false), and `B_BUG` repeats without end if `rand` gives 1 at
every iteration (`ends` is false). `first` still holds.

```qda
program "lex_loops_nodec.repeat";
```

The loops that no assertion summarizes are unrolled, up to `--unroll` frames
of each procedure: without this limit, the search does not end.

```qda
options --unroll 5;

assert_helper first:
  &tar == A_BUG -> exists<0> e. [2.2.0](m <= @e m && n < @e n);
assert_helper later by first:
  &tar == A_BUG -> exists<0> e. [2.$.$*.2.0](m < @e m);

assert ends by first, later:
  &tar == A_BUG || &tar == B_BUG -> <#>TRUE;
```
