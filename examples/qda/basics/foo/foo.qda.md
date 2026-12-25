# The Procedure foo with an Unknown print

`foo` of Graetz 2025: `foo` returns with `num == 4` (1), with the contract (2)
of `print`; the loop has two iterations and needs no invariant. The paper
proves (3) in the calculus and gets (1) from (2) and (3) in PDL; here both are
proved: (1) from the assumption (2) (the contract of `print`, called inside
the loop `_foo_loop`, which has no contract, is offered as `[any*]` (2),
[doc/qda/strategy.md](../../../../doc/qda/strategy.md)), and (3) as it stands.

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "foo.repeat";
```

The contract (2): `print` returns.

```qda
assume printRet:
  &tar == print -> <#>TRUE;
```

The property (1).

```qda
assert fooPost by printRet:
  &tar == foo -> <#>(num == 4);
```

The property (3): (1) under the contract (2) at every state.

```qda
assert fooFromPrint by printRet, fooPost:
  [any*](&tar == print -> <#>TRUE) -> (&tar == foo -> <#>(num == 4));
```
