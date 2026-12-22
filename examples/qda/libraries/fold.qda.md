# The Library Procedure FOLD

The library side of [`sum.qda.md`](sum.qda.md): the body specification
`foldBody`, assumed there, proved from the code of `FOLD`
([`fold.repeat`](fold.repeat)). The step function is unknown code; the loop of
`FOLD` is its repeat in the last line, a frame of `FOLD` inside `FOLD` with a
smaller `n`.

```qda
program "fold.repeat";

assert foldBody:
  &tar == FOLD
      && (exists<0> e. [any*](&tar == STEP -> exists<0> old. <#>(@old acc <= res)))
      && (exists<0> e. [any*](&tar == FOLD && <0>(0 <= n && n < @e n)
                              -> exists<0> old. <#>(@old acc <= acc)))
    -> exists<0> old. <#>(@old acc <= acc);
```
