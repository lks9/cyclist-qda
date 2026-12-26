# Tutorial 1: Entry and Return

The entry (`<0>`) and the return (`<#>`) of a procedure.

```qda
program "deposit.repeat";

define \nonNeg(bal, amt) := 0 <= bal && 0 <= amt;
```

From a balance and an amount that are not negative at the entry, the balance
is not negative at the return.

```qda
assert pos:
  &tar == DEPOSIT && <0>\nonNeg(bal, amt) -> <#>(0 <= bal);
```
