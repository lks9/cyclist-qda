# The Procedure foo without a Break

**Negative test:** [`foo.qda.md`](../foo.qda.md) for a loop whose if sets
`num = 5` ([`foo_nobreak.repeat`](foo_nobreak.repeat)): the else if never
breaks, the loop does not end, so neither (1) nor (3) is proved.

```qda
program "foo_nobreak.repeat";
```

The loop or recursion that no assertion summarizes is unrolled: without this
limit, the search does not end.

```qda
options --unroll 5;

assume printRet:
  &tar == print -> <#>TRUE;
assert fooPost:
  &tar == foo_BUG -> <#>(num == 4);
assert fooFromPrint:
  [any*](&tar == print -> <#>TRUE) -> (&tar == foo_BUG -> <#>(num == 4));
```
