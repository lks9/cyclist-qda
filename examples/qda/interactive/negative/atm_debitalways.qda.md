# Cash Machine: The Debit Is Kept

**Negative test:** [`atm.qda.md`](../atm.qda.md) for a cash machine that
debits also when `DISPENSE` reports a positive error
([`atm_debitalways.repeat`](atm_debitalways.repeat)).

```qda
program "atm_debitalways.repeat";
```

(8) No debit without money paid out: if `DISPENSE` fails (`error != 0`).

```qda
assert noCashNoDebit: &tar == ATM_BUG -> (<4.4.2>(error != 0) -> [4.4.3](&tar != DEBIT));
```
