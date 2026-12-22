# The Security of the Cash Machine

The security of the cash machine ([`atm.repeat`](atm.repeat)): what the
bank, the owner of the machine and the customer must be able to rely on. Not
verified yet.

Every iteration of `ATM` serves one customer and is a frame of `ATM`. So each
assertion holds for every customer, and nothing in it can be left over from
the one before.

```qda
program "atm.repeat";
```

## Vocabulary

`<inner.any*>`: some call in this frame, at any depth, `[inner.any*]`: every
one; but not those in its later iterations (after `$`). For a frame of `ATM`:
the calls for this customer, not for the next ones; for a frame of
`AUTHENTICATE`: those of this attempt.

```qda
define AtMostOnce(alpha, phi) := forall[alpha] s. (@s phi -> [alpha](phi -> &state == s));
```

What happened in this frame: for this customer, or in this attempt.

```qda
define PinAccepted := <inner.any*>(&tar == CHECK_PIN && <#>!error);
define Booked      := <inner.any*>(&tar == DEBIT     && <#>booking_id);
define Paid        := <inner.any*>(&tar == DISPENSE  && <#>!error);
define CardTaken   := <inner.any*>(&tar == EJECT_CARD && <#>!error);
define Cancelled   := <inner.any*>(&tar == CANCEL_DEBIT);
```

`<$>TRUE` says that this customer was served to the end: the next one comes
(always, if the bank and the hardware answer, see (6b)).

The order: any call of the bank or the hardware may hang. So "if G is called,
then F has returned" says that F comes before G.

## Assumptions about the bank and the hardware

If the customer, the bank or the hardware does not react in time, this is
treated like a refusal:

- `READ_CARD` waits until a card is read, and returns its number.
- `READ_PIN` returns the PIN entered, or `timeout != 0`.
- `CHECK_PIN` returns no error only if the PIN belongs to the card.
- `READ_AMOUNT` returns the amount entered, or 0.
- `DEBIT` returns a `booking_id` other than 0 if and only if the card is
  debited. The bank books only a positive amount, and only if the balance
  covers it (the machine does not see the balance).
- `CANCEL_DEBIT` always cancels the debit, if need be later.
- `EJECT_CARD` returns no error only if the card was taken. Otherwise, it is
  drawn back and stays in the machine.
- `DISPENSE` pays out exactly the amount or nothing (`error != 0`), never more
  than there is, and counts the cash. Money that is not taken is drawn back.

```qda
assume debitPositive: &tar == DEBIT -> exists<0> entry.
  [#](booking_id -> 0 < @entry amount);

assume dispenseCash: &tar == DISPENSE -> exists<0> entry.
  [#](!error -> @entry amount <= @entry cash && cash == @entry cash - @entry amount);

assume errorNoDispense: &tar == DISPENSE -> exists<0> entry.
  [#]( error -> cash == @entry cash);
```

The bank and the hardware do only what they are called for: none of them calls
another one by itself.

```qda
define ApiCall := &tar == READ_CARD    || &tar == READ_PIN   || &tar == CHECK_PIN
               || &tar == READ_AMOUNT  || &tar == DEBIT      || &tar == DISPENSE
               || &tar == CANCEL_DEBIT || &tar == EJECT_CARD;

assume noCallback: ApiCall -> [any.any*](!ApiCall);
```

## 1. The PIN

(1a) If the PIN is checked within a session, the card was read and every check
in this session uses that card number.

```qda
assert checkInsertedCard: &tar == ATM -> here session. (<inner.any*>(&tar == CHECK_PIN)
  -> <inner.any*>(&tar == READ_CARD && exists<#> afterReading.
       @session ([inner.any*](&tar == CHECK_PIN
         -> <0>card_number == @afterReading card_number))));
```

(1b) In every attempt, only the PIN just entered is checked.

```qda
assert checkEnteredPin: &tar == AUTHENTICATE -> here attempt. (<inner.any*>(&tar == CHECK_PIN)
  -> <inner.any*>(&tar == READ_PIN && exists<#> afterReading.
       @attempt ([inner.any*](&tar == CHECK_PIN -> <0>pin == @afterReading pin))));
```

(1c) Before the bank accepted a PIN, nothing is debited and nothing is paid
out.

```qda
assert pinBeforeWithdrawal: &tar == ATM
  -> (<inner.any*>(&tar == DEBIT || &tar == DISPENSE) -> PinAccepted);
```

(1d) Prevent PIN guessing: the bank is asked at most three times (of any four
calls, two are the same).

```qda
assert atMostThreeChecks: &tar == ATM
  -> forall[inner.any*] a. forall[inner.any*] b. forall[inner.any*] c. forall[inner.any*] d.
  (@a &tar == CHECK_PIN && @b &tar == CHECK_PIN && @c &tar == CHECK_PIN && @d &tar == CHECK_PIN
    -> @a &state == b || @a &state == c || @a &state == d
    || @b &state == c || @b &state == d || @c &state == d);
```

(1e) Only `AUTHENTICATE` reads and checks PINs: the other procedures do not.

```qda
assert pinOnlyInAuthenticate: &tar == ATM || &tar == WITHDRAW_CHECKED || &tar == DISPENSE_CHECKED
  -> [inner](&tar != READ_PIN && &tar != CHECK_PIN);
```

(1f) `AUTHENTICATE` reports a valid PIN only if the bank accepted one in one
of its attempts.

```qda
assert validOnlyByBank: &tar == AUTHENTICATE
  -> (<#>!error -> <$*.inner>(&tar == CHECK_PIN && <#>!error));
```

## 2. The card

(2a) After a wrong PIN, the card is given back only after a valid one --
otherwise, a thief could insert it again and again to guess the PIN. Before
the first PIN is checked, the customer may still cancel.

```qda
assert keepAfterWrongPin: &tar == ATM
  -> (<inner.any*>(&tar == CHECK_PIN) && <inner.any*>(&tar == EJECT_CARD)
    -> PinAccepted);
```

(2b) Money is paid out only after the card was taken, so that it is not
forgotten, and nobody else gets the money if the customer has left.

```qda
assert cardBeforePayout: &tar == ATM -> (<inner.any*>(&tar == DISPENSE) -> CardTaken);
```

## 3. The debit and the payout

(3a) Only the card inserted is debited.

```qda
assert debitInsertedCard: &tar == ATM -> here session. (<inner.any*>(&tar == DEBIT)
  -> <inner.any*>(&tar == READ_CARD && exists<#> afterReading.
       @session ([inner.any*](&tar == DEBIT
         -> <0>card_number == @afterReading card_number))));
```

(3b) The card is debited only by the amount entered.

```qda
assert debitEnteredAmount: &tar == ATM -> here session. (<inner.any*>(&tar == DEBIT)
  -> <inner.any*>(&tar == READ_AMOUNT && exists<#> afterReading.
       @session ([inner.any*](&tar == DEBIT -> <0>amount == @afterReading amount))));
```

(3c) Money is paid out only after the bank booked the debit.

```qda
assert debitBeforePayout: &tar == ATM -> (<inner.any*>(&tar == DISPENSE) -> Booked);
```

(3d) Only the amount debited is paid out.

```qda
assert payoutDebitedAmount: &tar == ATM -> here session. (<inner.any*>(&tar == DISPENSE)
  -> <inner.any*>(&tar == DEBIT && exists<0> atDebit.
       @session ([inner.any*](&tar == DISPENSE -> <0>amount == @atDebit amount))));
```

(3e) A debit is cancelled only if nothing is paid out.

```qda
assert cancelWithoutPayout: &tar == ATM -> (Cancelled -> !Paid);
```

(3f) Only the debit of this customer is cancelled.

```qda
assert cancelOwnBooking: &tar == ATM -> here session. (<inner.any*>(&tar == CANCEL_DEBIT)
  -> <inner.any*>(&tar == DEBIT && exists<#> afterDebit.
       @session ([inner.any*](&tar == CANCEL_DEBIT
         -> <0>booking_id == @afterDebit booking_id))));
```

(3g) Nothing happens twice. So there is only one card and one amount, and a
card that was not taken in time is not ejected again for somebody else.

```qda
assert oneCard:   &tar == ATM -> AtMostOnce(inner.any*, &tar == READ_CARD);
assert oneEject:  &tar == ATM -> AtMostOnce(inner.any*, &tar == EJECT_CARD);
assert oneAmount: &tar == ATM -> AtMostOnce(inner.any*, &tar == READ_AMOUNT);
assert oneDebit:  &tar == ATM -> AtMostOnce(inner.any*, &tar == DEBIT);
assert onePayout: &tar == ATM -> AtMostOnce(inner.any*, &tar == DISPENSE);
assert oneCancel: &tar == ATM -> AtMostOnce(inner.any*, &tar == CANCEL_DEBIT);
```

(3h) At the end, the account is settled: the customer got the money if and
only if the debit stands.

```qda
assert accountSettled: &tar == ATM -> (<$>TRUE -> (Paid <-> Booked && !Cancelled));
```

## 4. The cash in the machine

(4a) The amount paid out is positive and covered by the cash.

```qda
assert payoutCovered: &tar == ATM -> [inner.any*](&tar == DISPENSE -> exists<0> entry.
  [#](!error -> 0 < @entry amount && @entry amount <= @entry cash));
```

(4b) The cash given to the hardware is the cash that was there before this
customer.

```qda
assert cashPassedUnchanged: &tar == ATM -> here session. exists<0> start.
  @session ([inner.any*](&tar == DISPENSE -> <0>cash == @start cash));
```

(4c) After a customer, the cash is less by exactly what was paid out.

```qda
assert cashReducedByPayout: &tar == ATM -> here session. exists<0> start.
  (Paid -> <inner.any*>(&tar == DISPENSE && exists<0> entry.
             @session ([$]cash == @start cash - @entry amount)))
  && (!Paid -> [$]cash == @start cash);
```

(4d) The cash never becomes negative, for this and all later customers.

```qda
assert cashNotNegative: &tar == ATM && <0>(0 <= cash) -> [$*](<0>(0 <= cash));
```

(4e) No customer gets more than the cash loaded at the start.

```qda
assert fillLimit: &tar == ATM -> exists<0> start.
  [$*][inner.any*](&tar == DISPENSE && <#>!error -> <0>(amount <= @start cash));
```

## 5. The secrecy of the PIN

The PIN is known only in `AUTHENTICATE` (1e). It leaves it neither by a call
nor by what `AUTHENTICATE` returns or hands on to the next attempt.

(5a) Only the bank gets the PIN: `AUTHENTICATE` calls nothing else. (Only a
call has an entry, `<0>TRUE`, the other lines have none.)

```qda
assert pinOnlyToBank: &tar == AUTHENTICATE
  -> [inner](<0>TRUE -> &tar == READ_PIN || &tar == CHECK_PIN);
```

(5b) `AUTHENTICATE` hands on only the answer of the bank and the attempts
left, to the next attempt or, after the last one, to its caller.

```qda
define AnswerHandedOn(afterCheck, entry) := tries == @entry tries - 1
  && forall k. error[k] == @afterCheck error[k]
    && card_number[k] == @entry card_number[k]
    && (k != 0 -> tries[k] == @entry tries[k]);

assert onlyAnswerHandedOn: &tar == AUTHENTICATE -> here attempt. exists<0> entry.
  [inner](&tar == CHECK_PIN -> forall[#] afterCheck.
    @attempt ([$]AnswerHandedOn(afterCheck, entry)
      && ([$]FALSE -> [#]AnswerHandedOn(afterCheck, entry))));
```

(5c) If the bank was not asked, only the timeout of `READ_PIN` is handed on.

```qda
assert onlyTimeoutHandedOn: &tar == AUTHENTICATE && [inner]&tar != CHECK_PIN && <#>TRUE
  -> here attempt. exists<0> entry.
  <inner>(&tar == READ_PIN && <#>timeout && exists<#> afterReading.
    @attempt ([#]forall k. error[k] == @afterReading timeout[k]
      && tries[k] == @entry tries[k] && card_number[k] == @entry card_number[k]));
```

## 6. The machine as a whole

(6a) The machine calls nothing but the procedures named here, so nothing is
debited, paid out or passed on in another way.

```qda
define Helper := &tar == AUTHENTICATE || &tar == WITHDRAW_CHECKED
              || &tar == DISPENSE_CHECKED;
assert onlyKnownCalls: &tar == ATM || Helper -> [inner](<0>TRUE -> Helper || ApiCall);
```

(6b) The machine never stops, not even in the middle: if the bank and the
hardware answer every call for this customer, then the next one comes.

```qda
assert everyCustomerServed: &tar == ATM -> ([inner.any*](ApiCall -> <#>TRUE) -> <$>TRUE);
```
