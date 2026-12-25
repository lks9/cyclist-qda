# Two Loops with a Lexicographic Variant

Two loops that call each other, and both end: different variants decrease on
different paths. From `A` through `B` back to `A`, `n` decreases if `B` calls
`A` in its first iteration (path `2.2`); `m` decreases if `B` repeats before
(`2.$.$*.2`), but then `n` may be larger.

```qda
program "lex_loops.repeat";
```

The variants.

```qda
assert_helper first:
  &tar == A -> exists<0> e. [2.2.0](m <= @e m && n < @e n);
assert_helper later by first:
  &tar == A -> exists<0> e. [2.$.$*.2.0](m < @e m);

assert ends by first, later:
  &tar == A || &tar == B -> <#>TRUE;
```
