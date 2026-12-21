# Cash Machine: A Wrong Debit

**Negative test:** [`atm.qda.md`](../atm.qda.md) for a cash machine that
debits the balance instead of the amount paid
([`atm_wrongdebit.repeat`](atm_wrongdebit.repeat)).

```qda
program "atm_wrongdebit.repeat";
```

(7) The amount paid out is debited from the account of the card.

```qda
assert booked: &tar == ATM_BUG -> forall[0.#] inserted. forall[4.4.1.0] dispensed.
  (<4.4.1.#>(error == 0) -> <4.4.3>(&tar == DEBIT && <0>(card == @inserted card && amount == @dispensed amount)));
```
