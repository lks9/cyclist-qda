# A Cash Machine

The cash machine [`atm.repeat`](atm.repeat): properties of the calls of
unknown code (the bank, the input, the hardware) and their order, not of a
return state. No contract of the unknown code is assumed: the bank may answer
anything, and a call need not return, so the loop of the PIN ends only if the
bank answers (`authRet` is a box `[#]`, not `<#>`); (8b) states what it relies
on in its antecedents. `ATM` serves one customer per iteration without end; a
contract of `ATM` holds at each of its frames, so for every customer.

```qda
program "atm.repeat";
```

## The loop of the PIN

If `AUTHENTICATE` returns (the bank need not), then with a valid PIN or with
no attempt left.

```qda
assert_helper authRet: &tar == AUTHENTICATE && <0>(0 <= tries && tries <= 3)
  -> [#](0 <= tries && (ok || tries == 0));
```

A valid PIN at the end was accepted by the bank in some iteration (in its line
3, after the check).

```qda
assert_helper authOk: &tar == AUTHENTICATE && <0>(0 < tries && tries <= 3)
  -> (<#>(ok) -> <$*.3>(ok));
```

The card does not change in the loop.

```qda
assert_helper authCard: &tar == AUTHENTICATE -> exists<0> entry. [$*.0](card == @entry card);
```

## The properties of a customer

(1) The bank checks the PIN and gives the balance for the card that was read.

```qda
assert sameCard: &tar == ATM -> forall[0.#] inserted.
  ([2.$*.2](&tar == CHECK_PIN -> <0>(card == @inserted card))
   && [4.2](&tar == READ_BALANCE -> <0>(card == @inserted card)));
```

(2) No money without a valid PIN for the card: if `DISPENSE` is called, the
bank accepted a PIN with that card.

```qda
assert noPinNoMoney: &tar == ATM -> forall[0.#] inserted.
  (<4.4.1>(&tar == DISPENSE) -> <2.$*.3>(ok && card == @inserted card));
```

(3) At most three attempts: there is no fourth check of a PIN.

```qda
assert threeTries: &tar == ATM -> [2.$.$.$.2]FALSE;
```

(4) Without a valid PIN the card is retained and nothing is paid.

```qda
assert retainWithoutPin: &tar == ATM
  -> (<2.#>(!ok) -> (<3.any*>(&tar == RETAIN_CARD) && [4.4.1](&tar != DISPENSE)));
```

(5) No overdraft: the amount paid is positive and covered by the balance that
the bank gave.

```qda
assert covered: &tar == ATM -> forall[4.2.#] queried.
  [4.4.1](&tar == DISPENSE -> <0>(0 < amount && amount <= @queried balance));
```

(6) The card first: money only after the card was ejected (line 3 of
`WITHDRAW_CHECKED`, before the payment in line 4).

```qda
assert cardFirst: &tar == ATM -> (<4.4.1>(&tar == DISPENSE) -> <4.3>(&tar == EJECT_CARD));
```

(7) The amount paid out is debited from the account of the card.

```qda
assert booked: &tar == ATM -> forall[0.#] inserted. forall[4.4.1.0] dispensed.
  (<4.4.1.#>(error == 0) -> <4.4.3>(&tar == DEBIT && <0>(card == @inserted card && amount == @dispensed amount)));
```

(8) No debit without money paid out: if `DISPENSE` fails (`error != 0`).

```qda
assert noCashNoDebit: &tar == ATM -> (<4.4.2>(error != 0) -> [4.4.3](&tar != DEBIT));
```

(8a) `PAY_CHECKED` pays out at one line at most: every line that calls
`DISPENSE` is the line `s` (the nominal; `inner`: a line of the frame, not `#`
nor `$`).

```qda
assert_helper oneDispense: &tar == PAY_CHECKED
  -> forall[inner] s. (@s &tar == DISPENSE -> [inner](&tar == DISPENSE -> &state == s));
```

(8b) One payout at most per customer, if the unknown code never pays out
itself (rely): no frame below a call of the input, the bank or the hardware
calls `DISPENSE`, other than the frame of `DISPENSE` itself (the frames below
it: `any.any*`). The rely is a box by the paths of these calls; a procedure
relies on those of its own frame.

```qda
define NoPay := &tar != DISPENSE;
```

No payout in the procedures that do not pay ...

```qda
assert_helper authNoPay: &tar == AUTHENTICATE && [$*.(1 | 2).any*]NoPay -> [any*]NoPay;
assert_helper retainNoPay: &tar == RETAIN_CHECK && [1.any*]NoPay -> [any*]NoPay;
```

... one at most in those that do: every call of `DISPENSE` below is the call
`s` ...

```qda
define OnePay := forall[any*] s. (@s &tar == DISPENSE -> [any*](&tar == DISPENSE -> &state == s));

assert_helper payOnce: &tar == PAY_CHECKED && [(1.any | 3).any*]NoPay -> OnePay;
assert_helper withdrawOnce: &tar == WITHDRAW_CHECKED && [(1 | 2 | 3 | 4.(1.any | 3)).any*]NoPay -> OnePay;
```

... and so in an iteration of `ATM` (its lines, not the next iteration at
`$`), with the rely for all calls of unknown code (`DISPENSE` at `$*.4.4.1`).

```qda
assert onceEach: &tar == ATM && [$*.(0 | 2.$*.(1 | 2) | 3.1 | 4.(1 | 2 | 3 | 4.(1.any | 3))).any*]NoPay
  -> forall[inner.any*] s. (@s &tar == DISPENSE -> [inner.any*](&tar == DISPENSE -> &state == s));
```

(9) The cash in the machine never becomes negative, for no customer: an
invariant of the iterations (the induction axiom of PDL), which needs no
variant, as the machine serves without end.

```qda
assert_helper payCash: &tar == PAY_CHECKED && <0>(0 <= cash) -> [#](0 <= cash);
assert_helper withdrawCash: &tar == WITHDRAW_CHECKED && <0>(0 <= cash) -> [#](0 <= cash);
assert cashStock: &tar == ATM && <0>(0 <= cash) -> [$*.0](0 <= cash);
```

A payment does not increase the cash and pays at most the cash.

```qda
assert_helper payDown: &tar == PAY_CHECKED -> exists<0> e.
  ([#](cash <= @e cash) && [1](&tar == DISPENSE -> <0>(amount <= @e cash)));
assert_helper withdrawDown: &tar == WITHDRAW_CHECKED -> exists<0> e. [#](cash <= @e cash);
```

A customer does not increase the cash, and gets at most the cash at the entry
of the iteration.

```qda
assert_helper sessionDown: &tar == ATM -> exists<0> e. [$](cash <= @e cash);
assert_helper sessionPay: &tar == ATM -> exists<0> e.
  (<4.4.1>(&tar == DISPENSE) -> <4.4.1.0>(amount <= @e cash));
```

The cash at the entry of every customer is at most the cash loaded at the
start (start, the entry of the first).

```qda
assert_helper cashBound: &tar == ATM -> exists<0> start. [$*](<0>(cash <= @start cash));
```

No customer gets more than the cash loaded at the start: an invariant of the
frames of the iterations, as the payment is in the frame, not at its entry.

```qda
assert fillLimit: &tar == ATM -> exists<0> start.
  [$*](<4.4.1>(&tar == DISPENSE) -> <4.4.1.0>(amount <= @start cash));
```

(10) The next customer comes only after the card was either retained or
ejected.

```qda
assert nextCustomer: &tar == ATM -> (<$>TRUE -> (<3.1>(&tar == RETAIN_CARD) <-> !<4.3>(&tar == EJECT_CARD)));
```
