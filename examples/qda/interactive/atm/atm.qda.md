# The Security of the Cash Machine

The security of the cash machine ([`atm.repeat`](atm.repeat)): what the
bank, the owner of the machine and the customer must be able to rely on. Not
verified yet.

Every iteration of `ATM` serves one customer and is a frame of `ATM`. So each
assertion holds for every customer, and nothing in it can be left over from
the one before.

```qda
program "atm.repeat";
options $QDA_PARALLEL;
```

## Vocabulary

`<inner.any*>`: some call in this frame, at any depth, `[inner.any*]`: every
one; but not those in its later iterations (after `$`). For a frame of `ATM`:
the calls for this customer, not for the next ones; for a frame of
`AUTHENTICATE`: those of this attempt.

```qda
define \AtMostOnce(alpha, phi) := forall[alpha] s. (@s phi -> [alpha](phi -> &state == s));
```

What happened in this frame: for this customer, or in this attempt.

```qda
define \PinAccepted(error) := <inner.any*>(&tar == CHECK_PIN && <#>!error);
define \Booked(booking_id)      := <inner.any*>(&tar == DEBIT     && <#>booking_id);
define \Paid(error)        := <inner.any*>(&tar == DISPENSE  && <#>!error);
define \CardTaken(error)   := <inner.any*>(&tar == EJECT_CARD && <#>!error);
define \Cancelled   := <inner.any*>(&tar == CANCEL_DEBIT);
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
assume debitPositive:
  &tar == DEBIT -> exists<0> entry.
    [#](booking_id -> 0 < @entry amount);

assume dispenseCash:
  &tar == DISPENSE -> exists<0> entry.
    [#](!error -> @entry amount <= @entry cash && cash == @entry cash - @entry amount);

assume errorNoDispense:
  &tar == DISPENSE -> exists<0> entry.
    [#]( error -> cash == @entry cash);
```

The bank and the hardware do only what they are called for: none of them calls
another one by itself.

```qda
define \ApiCall := &tar == READ_CARD    || &tar == READ_PIN   || &tar == CHECK_PIN
               || &tar == READ_AMOUNT  || &tar == DEBIT      || &tar == DISPENSE
               || &tar == CANCEL_DEBIT || &tar == EJECT_CARD;

assume noCallback:
  \ApiCall -> [any.any*](!\ApiCall);
```

## 1. The PIN

(1a) If the PIN is checked within a session, the card was read and every check
in this session uses that card number.

```qda
assert checkInsertedCard by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> here session. (<inner.any*>(&tar == CHECK_PIN)
    -> <inner.any*>(&tar == READ_CARD && exists<#> afterReading.
         @session ([inner.any*](&tar == CHECK_PIN
           -> <0>card_number == @afterReading card_number))));
```

(1b) In every attempt, only the PIN just entered is checked. A helper: by
`noCallback`, nothing below the calls of an attempt is an API call.

```qda
assert_helper attemptNoCallback by noCallback:
  &tar == AUTHENTICATE -> [inner.any.any*]!\ApiCall;

assert checkEnteredPin by noCallback, attemptNoCallback:
  &tar == AUTHENTICATE -> here attempt. (<inner.any*>(&tar == CHECK_PIN)
    -> <inner.any*>(&tar == READ_PIN && exists<#> afterReading.
         @attempt ([inner.any*](&tar == CHECK_PIN -> <0>pin == @afterReading pin))));
```

(1c) Before the bank accepted a PIN, nothing is debited and nothing is paid
out. Helpers: `AUTHENTICATE` withdraws nothing and reports a valid PIN only
if the bank accepted one, and `WITHDRAW_CHECKED` withdraws nothing after a
wrong PIN.

```qda
define \Withdrawal := &tar == READ_CARD || &tar == READ_AMOUNT  || &tar == DEBIT
                  || &tar == DISPENSE  || &tar == CANCEL_DEBIT || &tar == EJECT_CARD;

assert_helper authNoWithdrawal by noCallback:
  &tar == AUTHENTICATE -> [any*]!\Withdrawal;
assert_helper validByBank by noCallback:
  &tar == AUTHENTICATE
    -> (<#>!error -> <any*>(&tar == CHECK_PIN && <#>!error));
assert_helper withdrawNeedsPin by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == WITHDRAW_CHECKED && <0>pin_error
    -> [inner.any*]!\Withdrawal;

assert pinBeforeWithdrawal by debitPositive, dispenseCash, errorNoDispense, noCallback,
    authNoWithdrawal, validByBank, withdrawNeedsPin:
  &tar == ATM
    -> (<inner.any*>(&tar == DEBIT || &tar == DISPENSE) -> \PinAccepted(error));
```

(1d) Prevent PIN guessing: the bank is asked at most three times, at line 2
of the first, second or third attempt of the `AUTHENTICATE` called at line 2.

```qda
assert atMostThreeChecks by noCallback:
  &tar == ATM -> forall[inner.any*] check.
    (@check &tar == CHECK_PIN -> <2.(eps | $ | $.$).2>&state == check);
```

(1e) Only `AUTHENTICATE` reads and checks PINs: the other procedures do not.

```qda
assert pinOnlyInAuthenticate by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM || &tar == WITHDRAW_CHECKED || &tar == DISPENSE_CHECKED
    -> [inner](&tar != READ_PIN && &tar != CHECK_PIN);
```

(1f) `AUTHENTICATE` reports a valid PIN only if the bank accepted one in one
of its attempts.

```qda
assert validOnlyByBank by noCallback:
  &tar == AUTHENTICATE
    -> (<#>!error -> <$*.inner>(&tar == CHECK_PIN && <#>!error));
```

## 2. The card

(2a) After a wrong PIN, the card is given back only after a valid one --
otherwise, a thief could insert it again and again to guess the PIN. Before
the first PIN is checked, the customer may still cancel.

```qda
assert keepAfterWrongPin by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM
    -> (<inner.any*>(&tar == CHECK_PIN) && <inner.any*>(&tar == EJECT_CARD)
      -> \PinAccepted(error));
```

(2b) Money is paid out only after the card was taken, so that it is not
forgotten, and nobody else gets the money if the customer has left.

```qda
assert cardBeforePayout by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> (<inner.any*>(&tar == DISPENSE) -> \CardTaken(error));
```

## 3. The debit and the payout

(3a) Only the card inserted is debited.

```qda
assert debitInsertedCard by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> here session. (<inner.any*>(&tar == DEBIT)
    -> <inner.any*>(&tar == READ_CARD && exists<#> afterReading.
         @session ([inner.any*](&tar == DEBIT
           -> <0>card_number == @afterReading card_number))));
```

(3b) The card is debited only by the amount entered.

```qda
assert debitEnteredAmount by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> here session. (<inner.any*>(&tar == DEBIT)
    -> <inner.any*>(&tar == READ_AMOUNT && exists<#> afterReading.
         @session ([inner.any*](&tar == DEBIT -> <0>amount == @afterReading amount))));
```

(3c) Money is paid out only after the bank booked the debit.

```qda
assert debitBeforePayout by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> (<inner.any*>(&tar == DISPENSE) -> \Booked(booking_id));
```

(3d) Only the amount debited is paid out.

```qda
assert payoutDebitedAmount by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> here session. (<inner.any*>(&tar == DISPENSE)
    -> <inner.any*>(&tar == DEBIT && exists<0> atDebit.
         @session ([inner.any*](&tar == DISPENSE -> <0>amount == @atDebit amount))));
```

(3e) A debit is cancelled only if nothing is paid out.

```qda
assert cancelWithoutPayout by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> (\Cancelled -> !\Paid(error));
```

(3f) Only the debit of this customer is cancelled.

```qda
assert cancelOwnBooking by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> here session. (<inner.any*>(&tar == CANCEL_DEBIT)
    -> <inner.any*>(&tar == DEBIT && exists<#> afterDebit.
         @session ([inner.any*](&tar == CANCEL_DEBIT
           -> <0>booking_id == @afterDebit booking_id))));
```

(3g) Nothing happens twice. So there is only one card and one amount, and a
card that was not taken in time is not ejected again for somebody else.
Helpers: `WITHDRAW_CHECKED` and `DISPENSE_CHECKED` read no card or PIN and
do each of these at most once (and `AUTHENTICATE` none, see (1c)).

```qda
define \PinCall := &tar == READ_CARD || &tar == READ_PIN || &tar == CHECK_PIN;

assert_helper withdrawNoPin by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == WITHDRAW_CHECKED -> [any*]!\PinCall;
assert_helper withdrawOnce by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == WITHDRAW_CHECKED
    -> \AtMostOnce(any*, &tar == READ_AMOUNT) && \AtMostOnce(any*, &tar == DEBIT)
    && \AtMostOnce(any*, &tar == DISPENSE) && \AtMostOnce(any*, &tar == CANCEL_DEBIT)
    && \AtMostOnce(any*, &tar == EJECT_CARD);
assert dispenseNoOther by dispenseCash, errorNoDispense, noCallback:
  &tar == DISPENSE_CHECKED
    -> [any*](!\PinCall && (\Withdrawal -> &tar == DISPENSE));
assert dispenseOnce by dispenseCash, errorNoDispense, noCallback:
  &tar == DISPENSE_CHECKED -> \AtMostOnce(any*, &tar == DISPENSE);

assert oneCard by noCallback, authNoWithdrawal, withdrawNoPin:
  &tar == ATM -> \AtMostOnce(inner.any*, &tar == READ_CARD);
assert oneEject by noCallback, authNoWithdrawal, withdrawOnce:
  &tar == ATM -> \AtMostOnce(inner.any*, &tar == EJECT_CARD);
assert oneAmount by noCallback, authNoWithdrawal, withdrawOnce:
  &tar == ATM -> \AtMostOnce(inner.any*, &tar == READ_AMOUNT);
assert oneDebit by noCallback, authNoWithdrawal, withdrawOnce:
  &tar == ATM -> \AtMostOnce(inner.any*, &tar == DEBIT);
assert onePayout by noCallback, authNoWithdrawal, withdrawOnce:
  &tar == ATM -> \AtMostOnce(inner.any*, &tar == DISPENSE);
assert oneCancel by noCallback, authNoWithdrawal, withdrawOnce:
  &tar == ATM -> \AtMostOnce(inner.any*, &tar == CANCEL_DEBIT);
```

(3h) At the end, the account is settled: the customer got the money if and
only if the debit stands. Helpers: in `WITHDRAW_CHECKED` and then in the
session, a payout comes only with a standing debit, and a debit is paid out
or cancelled, unless `WITHDRAW_CHECKED` does not return (`[#]FALSE`).

```qda
assert_helper withdrawPaidBooked by noCallback:
  &tar == WITHDRAW_CHECKED
    -> (\Paid(error) -> \Booked(booking_id) && !\Cancelled);
assert_helper withdrawBookedSettled by noCallback:
  &tar == WITHDRAW_CHECKED
    -> (\Booked(booking_id) -> \Paid(error) || \Cancelled || [#]FALSE);

assert_helper paidBooked by noCallback, authNoWithdrawal, withdrawPaidBooked:
  &tar == ATM -> (\Paid(error) -> \Booked(booking_id) && !\Cancelled);
assert_helper bookedSettled by noCallback, authNoWithdrawal, withdrawBookedSettled:
  &tar == ATM
    -> (<$>TRUE -> (\Booked(booking_id) && !\Cancelled -> \Paid(error)));

assert accountSettled by paidBooked, bookedSettled:
  &tar == ATM -> (<$>TRUE -> (\Paid(error) <-> \Booked(booking_id) && !\Cancelled));
```

## 4. The cash in the machine

(4a) The amount paid out is positive and covered by the cash.

```qda
assert payoutCovered by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> [inner.any*](&tar == DISPENSE -> exists<0> entry.
    [#](!error -> 0 < @entry amount && @entry amount <= @entry cash));
```

(4b) The cash given to the hardware is the cash that was there before this
customer.

```qda
assert cashPassedUnchanged by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> here session. exists<0> start.
    @session ([inner.any*](&tar == DISPENSE -> <0>cash == @start cash));
```

(4c) After a customer, the cash is less by exactly what was paid out.

```qda
assert cashReducedByPayout by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> here session. exists<0> start.
    (\Paid(error) -> <inner.any*>(&tar == DISPENSE && exists<0> entry.
               @session ([$]cash == @start cash - @entry amount)))
    && (!\Paid(error) -> [$]cash == @start cash);
```

(4d) The cash never becomes negative, for this and all later customers.

```qda
assert cashNotNegative by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM && <0>(0 <= cash) -> [$*](<0>(0 <= cash));
```

(4e) No customer gets more than the cash loaded at the start. Helpers: the
cash never rises, and in every session the payout is at most the cash at
its start.

```qda
assert_helper cashNotIncreasing by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM
    -> exists<0> start. [$*](<0>(cash <= @start cash));
assert_helper sessionPayoutLimit by debitPositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM -> exists<0> sessionStart.
    [inner.any*](&tar == DISPENSE && <#>!error -> <0>(amount <= @sessionStart cash));
assert_helper iterationsAtm by noCallback:
  &tar == ATM -> [$*]&tar == ATM;
assert_helper sessionsPayoutLimit by sessionPayoutLimit, iterationsAtm:
  &tar == ATM -> [$*](exists<0> sessionStart.
    [inner.any*](&tar == DISPENSE && <#>!error -> <0>(amount <= @sessionStart cash)));

assert fillLimit by noCallback, cashNotIncreasing, sessionsPayoutLimit:
  &tar == ATM -> exists<0> start.
    [$*][inner.any*](&tar == DISPENSE && <#>!error -> <0>(amount <= @start cash));
```

## 5. The secrecy of the PIN

The PIN is known only in `AUTHENTICATE` (1e). It leaves it neither by a call
nor by what `AUTHENTICATE` returns or hands on to the next attempt.

(5a) Only the bank gets the PIN: `AUTHENTICATE` calls nothing else. (Only a
call has an entry, `<0>TRUE`, the other lines have none.)

```qda
assert pinOnlyToBank by noCallback:
  &tar == AUTHENTICATE
    -> [inner](<0>TRUE -> &tar == READ_PIN || &tar == CHECK_PIN);
```

(5b) `AUTHENTICATE` hands on only the answer of the bank and the attempts
left, to the next attempt or, after the last one, to its caller.

```qda
define \AnswerHandedOn(afterCheck, entry, tries, error, card_number) := tries == @entry tries - 1
  && forall k. error[k] == @afterCheck error[k]
    && card_number[k] == @entry card_number[k]
    && (k != 0 -> tries[k] == @entry tries[k]);

assert onlyAnswerHandedOn by noCallback:
  &tar == AUTHENTICATE -> here attempt. exists<0> entry.
    [inner](&tar == CHECK_PIN -> forall[#] afterCheck.
      @attempt ([$]\AnswerHandedOn(afterCheck, entry, tries, error, card_number)
        && ([$]FALSE -> [#]\AnswerHandedOn(afterCheck, entry, tries, error, card_number))));
```

(5c) If the bank was not asked, only the timeout of `READ_PIN` is handed on.

```qda
assert onlyTimeoutHandedOn by noCallback:
  &tar == AUTHENTICATE && [inner]&tar != CHECK_PIN && <#>TRUE
    -> here attempt. exists<0> entry.
    <inner>(&tar == READ_PIN && <#>timeout && exists<#> afterReading.
      @attempt ([#]forall k. error[k] == @afterReading timeout[k]
        && tries[k] == @entry tries[k] && card_number[k] == @entry card_number[k]));
```

## 6. The machine as a whole

(6a) The machine calls nothing but the procedures named here, so nothing is
debited, paid out or passed on in another way.

```qda
define \Helper := &tar == AUTHENTICATE || &tar == WITHDRAW_CHECKED
              || &tar == DISPENSE_CHECKED;
assert onlyKnownCalls by noCallback:
  &tar == ATM || \Helper -> [inner](<0>TRUE -> \Helper || \ApiCall);
```

(6b) The machine never stops, not even in the middle: if the bank and the
hardware answer every call for this customer, then the next one comes.

```qda
assert everyCustomerServed by noCallback:
  &tar == ATM -> ([inner.any*](\ApiCall -> <#>TRUE) -> <$>TRUE);
```
