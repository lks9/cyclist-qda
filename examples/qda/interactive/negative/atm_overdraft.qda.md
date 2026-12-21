# Cash Machine: A Payout after a Refused Debit

**Negative test:** [`atm.qda.md`](../atm.qda.md) for a cash machine that pays
without checking the balance ([`atm_overdraft.repeat`](atm_overdraft.repeat)).

```qda
program "atm_overdraft.repeat";
```

(5) No overdraft: the amount paid is positive and covered by the balance that
the bank gave.

```qda
assert covered: &tar == ATM_BUG -> forall[4.2.#] queried.
  [4.4.1](&tar == DISPENSE -> <0>(0 < amount && amount <= @queried balance));
```
