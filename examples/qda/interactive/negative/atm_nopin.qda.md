# Cash Machine: A Payout without a Valid PIN

**Negative test:** [`atm.qda.md`](../atm.qda.md) for a cash machine that pays
without a valid PIN ([`atm_nopin.repeat`](atm_nopin.repeat)).

```qda
program "atm_nopin.repeat";
```

(2) No money without a valid PIN for the card: if `DISPENSE` is called, the
bank accepted a PIN with that card.

```qda
assert noPinNoMoney: &tar == ATM_BUG -> forall[0.#] inserted.
  (<4.4.1>(&tar == DISPENSE) -> <2.$*.3>(ok && card == @inserted card));
```

(4) Without a valid PIN the card is retained and nothing is paid.

```qda
assert retainWithoutPin: &tar == ATM_BUG
  -> (<2.#>(!ok) -> (<3.any*>(&tar == RETAIN_CARD) && [4.4.1](&tar != DISPENSE)));
```

(10) The next customer comes only after the card was either retained or
ejected.

```qda
assert nextCustomer: &tar == ATM_BUG -> (<$>TRUE -> (<3.1>(&tar == RETAIN_CARD) <-> !<4.3>(&tar == EJECT_CARD)));
```
