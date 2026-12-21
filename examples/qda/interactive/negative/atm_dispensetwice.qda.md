# Cash Machine: A Second Payout

**Negative test:** [`atm.qda.md`](../atm.qda.md) for a cash machine that pays
out a second time instead of debiting the account
([`atm_dispensetwice.repeat`](atm_dispensetwice.repeat)).

```qda
program "atm_dispensetwice.repeat";
```

(7) The amount paid out is debited from the account of the card.

```qda
assert booked: &tar == ATM_BUG -> forall[0.#] inserted. forall[4.4.1.0] dispensed.
  (<4.4.1.#>(error == 0) -> <4.4.3>(&tar == DEBIT && <0>(card == @inserted card && amount == @dispensed amount)));
```

(8a) `PAY_CHECKED` pays out at one line at most: every line that calls
`DISPENSE` is the line `s` (the nominal; `inner`: a line of the frame, not `#`
nor `$`).

```qda
assert_helper oneDispense: &tar == PAY_CHECKED_BUG
  -> forall[inner] s. (@s &tar == DISPENSE -> [inner](&tar == DISPENSE -> &state == s));
```
