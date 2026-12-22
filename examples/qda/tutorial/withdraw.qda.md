# Tutorial 2: Values at the Entry

Values at the entry (`exists<0> old`) and safety of the whole execution
(`[any*]`).

```qda
program "withdraw.repeat";
```

The unknown code returns.

```qda
assume dispenseRet:
  &tar == DISPENSE -> <#>TRUE;
```

The return against the entry, which the binder `old` names.

```qda
assert exactBalance by dispenseRet:
  &tar == WITHDRAW -> exists<0> old.
    <#>(ok == 1 -> bal == @old bal - @old amt);
```

No call of `DISPENSE`, at any depth, if the account is locked or not covered.

```qda
assert noUnauthDispense by dispenseRet:
  &tar == WITHDRAW && <0>(locked == 1 || bal < amt)
    -> [any*](&tar != DISPENSE);
```
