# Cash Machine: Four Attempts

**Negative test:** [`atm.qda.md`](../atm.qda.md) for a cash machine that
allows four attempts ([`atm_fourtries.repeat`](atm_fourtries.repeat)).

```qda
program "atm_fourtries.repeat";
```

(3) At most three attempts: there is no fourth check of a PIN.

```qda
assert threeTries: &tar == ATM_BUG -> [2.$.$.$.2]FALSE;
```
