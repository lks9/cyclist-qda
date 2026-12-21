# Cash Machine: The Money before the Card

**Negative test:** [`atm.qda.md`](../atm.qda.md) for a cash machine that pays
out before it ejects the card
([`atm_cashfirst.repeat`](atm_cashfirst.repeat)).

```qda
program "atm_cashfirst.repeat";
```

The cyclic search unrolls one more iteration at every depth: without this
limit, it does not end.

```qda
options --unroll 5;
```

(5) No overdraft: the amount paid is positive and covered by the balance that
the bank gave.

```qda
assert covered: &tar == ATM_BUG -> forall[4.2.#] queried.
  [4.4.1](&tar == DISPENSE -> <0>(0 < amount && amount <= @queried balance));
```

(6) The card first: money only after the card was ejected (line 3 of
`WITHDRAW_CHECKED`, before the payment in line 4).

```qda
assert cardFirst: &tar == ATM_BUG -> (<4.4.1>(&tar == DISPENSE) -> <4.3>(&tar == EJECT_CARD));
```

(7) The amount paid out is debited from the account of the card.

```qda
assert booked: &tar == ATM_BUG -> forall[0.#] inserted. forall[4.4.1.0] dispensed.
  (<4.4.1.#>(error == 0) -> <4.4.3>(&tar == DEBIT && <0>(card == @inserted card && amount == @dispensed amount)));
```

(8) No debit without money paid out: if `DISPENSE` fails (`error != 0`).

```qda
assert noCashNoDebit: &tar == ATM_BUG -> (<4.4.2>(error != 0) -> [4.4.3](&tar != DEBIT));
assert_helper sessionPay: &tar == ATM_BUG -> exists<0> e.
  (<4.4.1>(&tar == DISPENSE) -> <4.4.1.0>(amount <= @e cash));
```

No customer gets more than the cash loaded at the start: an invariant of the
frames of the iterations, as the payment is in the frame, not at its entry.

```qda
assert fillLimit: &tar == ATM_BUG -> exists<0> start.
  [$*](<4.4.1>(&tar == DISPENSE) -> <4.4.1.0>(amount <= @start cash));
```

(10) The next customer comes only after the card was either retained or
ejected.

```qda
assert nextCustomer: &tar == ATM_BUG -> (<$>TRUE -> (<3.1>(&tar == RETAIN_CARD) <-> !<4.3>(&tar == EJECT_CARD)));
```
