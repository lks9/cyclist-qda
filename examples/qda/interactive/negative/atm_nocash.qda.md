# Cash Machine: A Payout without Enough Cash

**Negative test:** [`atm.qda.md`](../atm.qda.md) for a cash machine that pays
without checking the cash in it ([`atm_nocash.repeat`](atm_nocash.repeat)).

```qda
program "atm_nocash.repeat";
```

The cyclic search unrolls one more iteration at every depth: without this
limit, it does not end.

```qda
options --unroll 5;
```

(9) The cash in the machine never becomes negative, for no customer: an
invariant of the iterations (the induction axiom of PDL), which needs no
variant, as the machine serves without end.

```qda
assert_helper payCash: &tar == PAY_CHECKED_BUG && <0>(0 <= cash) -> [#](0 <= cash);
assert_helper withdrawCash: &tar == WITHDRAW_CHECKED_BUG && <0>(0 <= cash) -> [#](0 <= cash);
assert cashStock: &tar == ATM_BUG && <0>(0 <= cash) -> [$*.0](0 <= cash);
```

A payment does not increase the cash and pays at most the cash.

```qda
assert_helper payDown: &tar == PAY_CHECKED_BUG -> exists<0> e.
  ([#](cash <= @e cash) && [1](&tar == DISPENSE -> <0>(amount <= @e cash)));
assert_helper sessionPay: &tar == ATM_BUG -> exists<0> e.
  (<4.4.1>(&tar == DISPENSE) -> <4.4.1.0>(amount <= @e cash));
```

No customer gets more than the cash loaded at the start: an invariant of the
frames of the iterations, as the payment is in the frame, not at its entry.

```qda
assert fillLimit: &tar == ATM_BUG -> exists<0> start.
  [$*](<4.4.1>(&tar == DISPENSE) -> <4.4.1.0>(amount <= @start cash));
```
