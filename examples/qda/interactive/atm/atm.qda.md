# The Security Requirements of a Cash Machine

The cash machine of [`atm.repeat`](atm.repeat), with the
requirements on its software from these sources:

- the card industry (PCI): the PIN Security Requirements, version 3.1 (March
  2021, "PCI PIN"; its wording also in the Template for Report on
  Compliance, v3.1), the Data Security Standard, version 4.0.1 (June 2024,
  "PCI DSS"), the PTS POI Modular Security Requirements, version 7.0 (May
  2025, "PTS POI"), and the ATM Security Guidelines (January 2013), which
  are guidance;
- Visa: the public edition of the Visa Core Rules and Visa Product and
  Service Rules (24 October 2026), by section and rule ID;
- Mastercard: the Transaction Processing Rules (9 June 2026, "TPR") and the
  Security Rules and Procedures, Merchant Edition (4 August 2026, "SPME");
- EMVCo: EMV Book 4, version 4.4 (October 2022), on the terminal;
- ISO: ISO 9564-1:2017, on PINs, and ISO 8583:2023, on the messages to the
  bank, with the code lists of its maintenance agency (Annexes D and J);
- CEN: CEN/XFS 3.40 (CWA 16926), on the devices of the machine;
- for the US: Regulation E (12 CFR 1005), on receipts;
- for Germany: the girocard terms of Triodos Bank (October 2025).

Each section collects the requirements on one subject. It restates each in
short, with its source and number, in our words (the wording is in the
sources), and then states what it asks of the program. What the program
cannot do, such as the encryption in the PIN pad, is assumed of the
procedures it calls. Most sources speak of the acquirer, the bank that runs
the machine; here they are read for its software.

`ATM` records the cash loaded in the journal; then the loop
`SERVE_CUSTOMERS` serves one customer in each iteration, by a call of
`SERVE_CUSTOMER`, and keeps only the cash. So each assertion on
`SERVE_CUSTOMER` holds for every customer, and nothing in it can be left over
from the one before.

```qda
program "atm.repeat";
options $QDA_PARALLEL;
```

## Vocabulary

`<any*>`: some call in this frame, at any depth, `[any*]`: every one (the
frame itself and its return are no calls). For a frame of `SERVE_CUSTOMER`:
the calls for this customer. `<inner.any*>` and `[inner.any*]` leave out the
later iterations (after `$`): for a frame of `AUTHORIZE_PIN`, the calls of
this attempt.

The request of the customer is a call of `AUTHORIZE_PIN`; each of its
iterations is an attempt, with one PIN entered and sent to the bank.

In Repeat, every variable is an array, and `x` is `x[0]`. Here only two are
used as arrays, and they are finite: the card number `pan`, with its digits
`pan[0]` to `pan[pan_length - 1]`, and `last_digits`, with `last_digits[0]`
to `last_digits[3]`. Every other variable is a number: the program and the
formulas use only `x[0]`, and leave out the other elements, which Repeat
has as well.

```qda
define \AtMostOnce(alpha, phi) := forall[alpha] s. (@s phi -> [alpha](phi -> &state == s));
define \Approved(response) := <any*>(&tar == AUTHORIZE && <#>!response);
define \Kept(response)     := <any*>(&tar == AUTHORIZE && <#>(response == 2));
define \SameCard(s, pan, pan_length) :=
  pan_length == @s pan_length && forall k. pan[k] == @s pan[k];
define \Paid(error)        := <any*>(&tar == DISPENSE && <#>!error);
define \Reversed           := <any*>(&tar == REVERSE);
```

The order: "if G is called, then F has returned" says that F comes before G.

## The PIN pad

PCI PIN Requirement 1 (in short): the PINs that cardholders enter are
processed only in secure cryptographic devices (SCDs), and outside of such a
device a PIN is never in the clear.

PCI PIN Requirement 2a (in short): a PIN sent online is encrypted by an
approved technique, at least as strong as TDEA with double-length keys.

PTS POI B13, B11, B4 and B14 (in short), for the PIN pad: it has no way to
output a PIN in the clear (B13). It encrypts the PIN by a technique of ISO
9564 (B11), right after the entry is complete; it keeps sensitive data no
longer than needed, and clears them when the transaction is done or the
cardholder did not respond in time (B4). Other data are entered apart from
the PIN (B14). TPR 7.5, item 6 (in short): an ATM encrypts the PIN where it
is entered, and sends it to the acquirer only encrypted. TPR 7.2.1 (in
short): the customer can cancel before the request is sent.

Assumed: `READ_PIN_BLOCK` is the PIN pad, an approved SCD that meets these
requirements. It returns the PIN entered, encrypted in a PIN block (see the
next section), or `timeout != 0`, also if the customer cancels. So the program
never has the PIN in the clear, only the PIN block. Only the bank can decrypt
it, in its own SCDs.

## The other procedures the machine calls

If the customer, the bank or the hardware does not react in time, this is
treated like a refusal:

- `READ_CARD` waits until a chip card is read, and returns its number, digit
  by digit, `pan[0]` to `pan[pan_length - 1]`, and the identifier of the chip
  application used (AID), `aid`. The other card data, such as the expiry date,
  are left out here; the machine checks none of them, so it declines no card
  for its expiry date (Visa 6.2.5.10, ID# 0006005).
- `READ_AMOUNT` shows the amount while it is entered and lets the customer
  correct it (EMV Book 4, 6.5.1; TPR 7.2); it returns the amount, or 0 if the
  customer cancels (TPR 7.2.1) or does not finish in time.
- `AUTHORIZE` is the bank. It decrypts the PIN block, verifies the PIN, and
  answers: 0 (approved: the card is debited, `auth_id` names the debit), 1
  (wrong PIN), 2 (keep the card), or another answer (declined). It approves
  only a positive amount, and only if the balance covers it. Its answer and
  `auth_id` reveal nothing of the card number. Once the request is sent, it
  clears the PIN block it was given: `pin_block` is 0 when it returns. If the
  bank does not answer in time (see below), it reverses the request itself and
  answers "declined"; Visa 6.2.5.5 (ID# 0030670) names such reversals of
  requests that timed out. (Visa 7.3.6.3, ID# 0030640, lists the reasons an
  issuer gives for a decline, among them "pick up the card" and too many PIN
  tries.) ISO 8583:2023, Annex D, Table D.16, lists among the reasons for a
  reversal a response received too late (4006) and a timeout waiting for the
  response (4021).
- `REVERSE` always reverses the debit, if need be later.
- `EJECT_CARD` returns no error only if the card was taken. Otherwise, it is
  drawn back and stays in the machine.
- `DISPENSE` pays out exactly the amount or nothing (`error != 0`), never more
  than there is, and counts the cash. Cash that was dispensed but not taken
  counts as paid out.
- `JOURNAL_LOAD`, `JOURNAL_AUTH`, `JOURNAL_PAYOUT` and `JOURNAL_REVERSAL` add
  a record with their arguments to the journal, the audit log of the machine.
- `SHOW_ANSWER` shows the answer on the screen, in words, or refers the
  customer to the bank.
- `PRINT_RECEIPT` offers the customer a receipt and prints it if wanted. The
  receipt shows the amount, the four digits `last_digits[0]` to
  `last_digits[3]` (the others as fill characters) and the AID, and the
  printer adds the date, the type of the transfer and where the machine is.

The issuer verifies the PIN (ISO 9564-1, 4.2 k) and 7.2). ISO 9564-1, 6.1.1
d) (in short): the system cannot be used to find a PIN by trial and error;
8.10 names the suspension of a PIN after the most failed tries in a row. TPR
3.6, item 3 (in short): the issuer may block the card when the cardholder
exceeds the PIN attempts it permits. The girocard terms, III 1.2 (in short):
after three wrong PINs in a row, the card cannot be used at machines. ISO
8583:2023, Annex J, Table J.3, the response codes of the 1987 version
(in short): 55 wrong PIN (decline), 38 allowed PIN tries exceeded (keep the
card), 75 the same (decline); Annex D, Table D.3, has the action codes 1006
(decline) and 2006 (keep the card) for it. EMV Book 4, 6.3.4.2 (in short):
for a PIN verified online, the terminal lets the PIN be entered even if the
PIN try limit of the card is exceeded.

So the number of tries is the issuer's, not the machine's. Assumed:
`AUTHORIZE` counts the wrong PINs of the card in a row, across all machines,
and after as many as the issuer allows, it answers "keep the card" or
"declined", not "wrong PIN".

```qda
assume authorizePositive:
  &tar == AUTHORIZE -> exists<0> entry.
    [#](!response -> 0 < @entry amount);

assume authorizeClears:
  &tar == AUTHORIZE -> [#]pin_block == 0;

assume dispenseCash:
  &tar == DISPENSE -> exists<0> entry.
    [#](!error -> @entry amount <= @entry cash && cash == @entry cash - @entry amount);

assume errorNoDispense:
  &tar == DISPENSE -> exists<0> entry.
    [#]( error -> cash == @entry cash);
```

The PIN pad, the bank, the hardware and the journal do only what they are
called for: none of them calls another one by itself.

```qda
define \ApiCall := &tar == READ_CARD || &tar == READ_AMOUNT || &tar == READ_PIN_BLOCK
               || &tar == AUTHORIZE || &tar == REVERSE || &tar == EJECT_CARD
               || &tar == DISPENSE || &tar == JOURNAL_AUTH || &tar == JOURNAL_PAYOUT
               || &tar == JOURNAL_REVERSAL || &tar == SHOW_ANSWER
               || &tar == PRINT_RECEIPT || &tar == JOURNAL_LOAD;

assume noCallback:
  \ApiCall -> [any.any*](!\ApiCall);
```

ATM Security Guidelines 4.4.2 e) and PTS POI B4 (above) name the timeout
waiting for the cardholder or the host. EMV Book 4, 12.2.3 (in short): if
the response to the authorization request comes too late or not at all, the
terminal goes on as unable to go online, after repeating the request if it
does so; by 12.1 (in short), a reversal is sent in real time, like an
authorization. ISO 8583:2023, 3.25 (in short): a repeat is a message sent
again when no response came within the expected time; Annex J, Table J.3,
has the response code 68, response received too late. CEN/XFS 3.40, CWA
16926-1, 4.9 (in short): every command to
a device, such as the card reader, the dispenser or a printer, gets a
timeout from the application, and ends with a timeout error when it runs
out. CWA 16926-3, section 3, lists the journal printer, which keeps a paper
audit trail of the transactions.

Assumed: the machine gives every command to its devices a time limit, and
its journal is a journal printer. The screen is drawn by the machine's own
computer, which every proof of the program presumes to work; no standard
covers it. So for a customer, every call but `READ_CARD` returns, at the
latest with its timeout. `READ_CARD` waits for a customer, without a limit.
`\CardRead`: in this frame, the card reader returns: a customer is there.

```qda
assume returnInTime:
  &tar == SERVE_CUSTOMER -> [any*]((\ApiCall) && &tar != READ_CARD -> <#>TRUE);

define \CardRead := [any*](&tar == READ_CARD -> <#>TRUE);
```

The request ends, too, as the bank does not answer "wrong PIN" without end
(see `AUTHORIZE` above). Assumed: in some attempt of the request, the bank
answers otherwise, or no request is sent.

The formula names the attempts of the request (`$*`) and the line of the
request to the bank in it: `[5.#]` is the return of the call of `AUTHORIZE`
in line 5 of `AUTHORIZE_PIN`; an attempt without a request has no such state.

```qda
define \TriesLimited(response) := <$*>[5.#]response != 1;

assume issuerLimitsTries:
  &tar == AUTHORIZE_PIN -> \TriesLimited(response);
```

A requirement that holds whenever a card is read is proved in two steps: a
helper (`...IfServed`) for a customer served to the end (`<#>TRUE`), and the
helper `sessionEnds` below: then the customer is served to the end.

## Helpers on the request and the withdrawal

These statements are not requirements; they describe the two parts of
the program that the requirements below look into.

The request withdraws nothing; it gives the PIN pad and the bank the card it
was given, and the bank the amount it was given; it reports an approval only
if the bank gave one, for that amount and with the bank's authorization; and
it hands on every answer of the bank that ends it.
`WITHDRAW_AUTHORIZED` is called only after an approval; it pays out only the
amount, and reverses only the authorization, it was given; it pays out only
what it does not reverse, and pays out or reverses unless it does not return
(`[#]FALSE`); it reads no card, amount or PIN and sends no request. The
request ends once the bank answers other than "wrong PIN" in some attempt,
and the PIN pad and the bank return; so it ends if the calls for this
customer return. If a card is read and the other calls return, a customer
is served to the end.

```qda
define \Withdrawal := &tar == READ_CARD || &tar == READ_AMOUNT || &tar == EJECT_CARD
                  || &tar == DISPENSE || &tar == REVERSE || &tar == JOURNAL_AUTH
                  || &tar == JOURNAL_PAYOUT || &tar == JOURNAL_REVERSAL
                  || &tar == SHOW_ANSWER || &tar == PRINT_RECEIPT;

assert_helper requestFrames by noCallback:
  &tar == AUTHORIZE_PIN
    -> [any](<0>TRUE -> &tar == AUTHORIZE_PIN || &tar == READ_PIN_BLOCK || &tar == AUTHORIZE)
      && [any](\ApiCall -> &tar == READ_PIN_BLOCK || &tar == AUTHORIZE)
      && [any](<0>TRUE || [any]FALSE);
assert_helper requestStarts:
  &tar == AUTHORIZE_PIN -> <0>TRUE;
assert_helper authNoWithdrawal by noCallback, requestFrames:
  &tar == AUTHORIZE_PIN -> [any*]!\Withdrawal;
assert_helper stepSameCard by noCallback:
  &tar == AUTHORIZE_PIN -> exists<0> entry. [any](&tar == AUTHORIZE_PIN
    || &tar == READ_PIN_BLOCK || &tar == AUTHORIZE -> <0>\SameCard(entry, pan, pan_length));
assert_helper requestSameCard by noCallback, requestFrames, stepSameCard:
  &tar == AUTHORIZE_PIN -> exists<0> entry. [any*](&tar == READ_PIN_BLOCK || &tar == AUTHORIZE
    -> <0>\SameCard(entry, pan, pan_length));
assert_helper stepSameAmount by noCallback:
  &tar == AUTHORIZE_PIN -> exists<0> entry.
    [any](&tar == AUTHORIZE_PIN || &tar == AUTHORIZE -> <0>amount == @entry amount);
assert_helper requestAmountValue by noCallback, requestFrames, stepSameAmount:
  &tar == AUTHORIZE_PIN
    -> forall v. (<0>amount == v -> [any*](&tar == AUTHORIZE -> <0>amount == v));
assert_helper approvedByBankIf by noCallback:
  &tar == AUTHORIZE_PIN
    -> (\TriesLimited(response) -> (<#>!response -> <any*>(&tar == AUTHORIZE && <#>!response)));
assert_helper approvedByBank by approvedByBankIf, issuerLimitsTries:
  &tar == AUTHORIZE_PIN
    -> (<#>!response -> <any*>(&tar == AUTHORIZE && <#>!response));
assert_helper requestApprovedAmountIf by requestStarts, approvedByBankIf, requestAmountValue:
  &tar == AUTHORIZE_PIN -> (\TriesLimited(response) -> exists<0> entry. (<#>!response
    -> <any*>(&tar == AUTHORIZE && <#>!response && <0>amount == @entry amount)));
assert_helper requestApprovedAmount by requestApprovedAmountIf, issuerLimitsTries:
  &tar == AUTHORIZE_PIN -> exists<0> entry. (<#>!response
    -> <any*>(&tar == AUTHORIZE && <#>!response && <0>amount == @entry amount));
assert_helper stepApproved by noCallback:
  &tar == AUTHORIZE_PIN
    -> ([#]response -> [any](&tar == AUTHORIZE_PIN || &tar == AUTHORIZE -> [#]response));
assert_helper approvedHandedOn by noCallback, requestFrames, stepApproved:
  &tar == AUTHORIZE_PIN -> ([#]response -> [any*](&tar == AUTHORIZE -> [#]response));
assert_helper approvedReturned by approvedHandedOn:
  &tar == AUTHORIZE_PIN -> (<any*>(&tar == AUTHORIZE && <#>!response) -> [#]!response);
assert_helper approvalNamedIf by noCallback:
  &tar == AUTHORIZE_PIN -> (\TriesLimited(response) -> forall a.
    (<#>(response == 0 && auth_id == a)
      -> <any*>(&tar == AUTHORIZE && <#>(response == 0 && auth_id == a))));
assert_helper approvalNamed by approvalNamedIf, issuerLimitsTries:
  &tar == AUTHORIZE_PIN -> forall a. (<#>(response == 0 && auth_id == a)
    -> <any*>(&tar == AUTHORIZE && <#>(response == 0 && auth_id == a)));
assert_helper withdrawPayoutApproved by noCallback:
  &tar == WITHDRAW_AUTHORIZED -> exists<0> entry.
    [any*](&tar == DISPENSE -> <0>amount == @entry amount);
assert_helper withdrawReversalApproved by noCallback:
  &tar == WITHDRAW_AUTHORIZED -> exists<0> entry.
    [any*](&tar == REVERSE -> <0>auth_id == @entry auth_id);
assert_helper withdrawPaidApproved by noCallback:
  &tar == WITHDRAW_AUTHORIZED -> (\Paid(error) -> !\Reversed);
assert_helper withdrawApprovedSettled by noCallback:
  &tar == WITHDRAW_AUTHORIZED -> (\Paid(error) || \Reversed || [#]FALSE);
assert_helper withdrawNoRequest by authorizePositive, dispenseCash, errorNoDispense,
    noCallback:
  &tar == WITHDRAW_AUTHORIZED
    -> [any*](&tar != READ_CARD && &tar != READ_AMOUNT && &tar != READ_PIN_BLOCK
      && &tar != AUTHORIZE);
assert_helper requestEndsIf by noCallback:
  &tar == AUTHORIZE_PIN
    -> (\TriesLimited(response)
      -> ([any*](&tar == READ_PIN_BLOCK || &tar == AUTHORIZE -> <#>TRUE) -> <#>TRUE));
assert_helper requestEnds by requestEndsIf, issuerLimitsTries:
  &tar == AUTHORIZE_PIN
    -> ([any*](&tar == READ_PIN_BLOCK || &tar == AUTHORIZE -> <#>TRUE) -> <#>TRUE);
assert_helper requestEndsInSession by requestEnds:
  &tar == SERVE_CUSTOMER -> ([any*]((\ApiCall) && &tar != READ_CARD -> <#>TRUE)
    -> [any](&tar == AUTHORIZE_PIN -> <#>TRUE));
assert_helper servedIfInTime by noCallback, authNoWithdrawal, withdrawNoRequest:
  &tar == SERVE_CUSTOMER
    -> ([any*]((\ApiCall) && &tar != READ_CARD -> <#>TRUE)
      && [any](&tar == AUTHORIZE_PIN -> <#>TRUE) && \CardRead -> <#>TRUE);
```

## Every customer served

The sources ask for no more than the requirements below, but a machine that
stops, by a deadlock or an endless loop, has a bug. If the bank and the
hardware answer every call, then the next customer comes, as the bank
limits the tries (`issuerLimitsTries`). Helpers: the session ends if its
calls return; it ends once a card is read, if the other calls return
(`returnInTime`).

```qda
assert_helper sessionEndsIf by servedIfInTime, requestEndsInSession:
  &tar == SERVE_CUSTOMER -> ([any*](\ApiCall -> <#>TRUE) -> <#>TRUE);
assert_helper sessionEnds by servedIfInTime, requestEndsInSession, returnInTime:
  &tar == SERVE_CUSTOMER -> (\CardRead -> <#>TRUE);
assert everyCustomerServed by noCallback, sessionEndsIf:
  &tar == SERVE_CUSTOMERS -> ([any*](\ApiCall -> <#>TRUE) -> <$>TRUE);
```

## The PIN block on its way to the bank

PCI PIN Requirement 3 and 3-1 (in short): online, a PIN is encrypted only in a
PIN block of ISO 9564-1 format 0, 1, 3 or 4, on the whole way from where it is
entered to the issuer of the card.

PCI PIN 3-3 (in short): a PIN block is not translated into a nonstandard
format, and a translation between two formats that contain the card number
(PAN) cannot change the card number.

Visa 6.2.5.7 (in short, ID# 0004792) and TPR 7.2, item 4: the card data read
are sent for the authorization, whole and unaltered.

Assumed: the PIN pad forms the PIN block in format 0, 3 or 4, the formats
that include the card number (PAN) it is given. For the program, this
means:

(3a) The PIN block is formed with the card number of the card read, and
every request to the bank names that card, unaltered.

```qda
assert pinBlockForCard by noCallback, authNoWithdrawal, requestSameCard,
    withdrawNoRequest:
  &tar == SERVE_CUSTOMER -> here session. (<any*>(&tar == READ_PIN_BLOCK)
    -> <any*>(&tar == READ_CARD && exists<#> afterReading.
         @session ([any*](&tar == READ_PIN_BLOCK
           -> <0>(\SameCard(afterReading, pan, pan_length))))));

assert requestCard by noCallback, authNoWithdrawal, requestSameCard, withdrawNoRequest:
  &tar == SERVE_CUSTOMER -> here session. (<any*>(&tar == AUTHORIZE)
    -> <any*>(&tar == READ_CARD && exists<#> afterReading.
         @session ([any*](&tar == AUTHORIZE
           -> <0>(\SameCard(afterReading, pan, pan_length))))));
```

(3b) The PIN block goes from the PIN pad to the bank unchanged, as the
program, outside an SCD, cannot work on it (PCI PIN Requirement 1): every
request carries the PIN block of the same attempt. A helper: by `noCallback`,
nothing below the calls of an attempt is a call of the PIN pad, the bank, the
hardware or the journal.

```qda
assert_helper attemptNoCallback by noCallback:
  &tar == AUTHORIZE_PIN -> [inner.any.any*]!\ApiCall;

assert pinBlockJustEntered by noCallback, attemptNoCallback:
  &tar == AUTHORIZE_PIN -> here attempt. (<inner.any*>(&tar == AUTHORIZE)
    -> <inner.any*>(&tar == READ_PIN_BLOCK && exists<#> afterReading.
         @attempt ([inner.any*](&tar == AUTHORIZE
           -> <0>pin_block == @afterReading pin_block))));
```

How the formulas read PCI PIN 3 and 3-3: 3-3 is about translations from one
format into another, which the machine does not do. (3a) takes its rule on
the card number for the whole way from the PIN pad to the bank; here the card
data are the card number (see `READ_CARD`).

## No PIN block kept

PCI PIN Requirement 4 (in short): a PIN is stored only in a store-and-forward
transaction, and only as briefly as needed; before a transaction is logged,
its PIN block is removed or masked.

PCI PIN 4-1 (in short): journals and logs keep no PIN block, not even an
encrypted one. PIN blocks go into the messages that ask for authorization, but
are not kept to check the transaction later. A PIN exists only from its entry
to its verification. The other data are left to the PCI Data Security
Standard.

PCI DSS 3.3.1 and 3.3.1.3 (in short): once the authorization is done, the PIN
and the PIN block are not stored, not even encrypted.

ISO 9564-1, 4.2 n) (in short): transaction PINs, in the clear or encrypted,
are never retained; they exist only from their entry to their verification.

ATM Security Guidelines 4.4.2 e) (in short): sensitive data are present no
longer, and used no more often, than strictly necessary.

The machine does not store and forward: it sends each PIN block to the bank
at once. For the program, this means:

(4a) Only the request handles PIN blocks: it alone reads them and sends them
to the bank.

The formula names the other procedures of this machine: `ATM`,
`SERVE_CUSTOMERS`, `SERVE_CUSTOMER`, `WITHDRAW_AUTHORIZED` and
`DISPENSE_CHECKED` call neither `READ_PIN_BLOCK` nor `AUTHORIZE`.

```qda
assert pinBlockOnlyInRequest by authorizePositive, dispenseCash, errorNoDispense, noCallback:
  &tar == ATM || &tar == SERVE_CUSTOMERS || &tar == SERVE_CUSTOMER
    || &tar == WITHDRAW_AUTHORIZED || &tar == DISPENSE_CHECKED
    -> [inner](<0>TRUE -> &tar != READ_PIN_BLOCK && &tar != AUTHORIZE);
```

(4b) The PIN block goes only to the bank, in the request: not to the journal,
and nowhere it could be stored.

The formula says it by the calls (only a call has an entry, `<0>TRUE`): the
request calls nothing but the PIN pad and the bank.

```qda
assert pinBlockOnlyToBank by noCallback:
  &tar == AUTHORIZE_PIN
    -> [inner](<0>TRUE -> &tar == READ_PIN_BLOCK || &tar == AUTHORIZE);
```

(4c) The PIN block exists only from its entry to the answer of the bank. The
PIN block is a local of the request, and is cleared once it is sent; the
request hands on only the answer of the bank, to its next attempt or, after
the last one, to the rest of the machine. If no
amount or no PIN was entered in time, it hands on only that: answer 3 and no
authorization.

The answer of the bank depends on the PIN: it says whether the PIN was right.
That it may be handed on is part of the requirement: the machine needs it.

```qda
define \AnswerHandedOn(afterRequest, entry, response, auth_id, pan, pan_length, amount) :=
  response == @afterRequest response && auth_id == @afterRequest auth_id
  && amount == @entry amount && \SameCard(entry, pan, pan_length);

assert onlyAnswerHandedOn by noCallback, authorizeClears:
  &tar == AUTHORIZE_PIN -> here attempt. exists<0> entry.
    [inner](&tar == AUTHORIZE -> forall[#] afterRequest.
      @attempt ([$](\AnswerHandedOn(afterRequest, entry, response, auth_id, pan, pan_length,
          amount) && pin_block == 0)
        && ([$]FALSE -> [#]\AnswerHandedOn(afterRequest, entry, response, auth_id, pan,
          pan_length, amount))));

assert onlyTimeoutHandedOn by noCallback:
  &tar == AUTHORIZE_PIN && [inner]&tar != AUTHORIZE && <#>TRUE
    -> exists<0> entry. (@entry (amount <= 0) || <inner>(&tar == READ_PIN_BLOCK && <#>timeout))
      && [#](response == 3 && auth_id == 0 && amount == @entry amount
        && \SameCard(entry, pan, pan_length));
```

(4d) Each PIN block is sent to the bank at most once, as 4.4.2 e) asks (no
more often than strictly necessary): an attempt asks the bank at most once,
and every request carries the PIN block entered in its own attempt (3b).

```qda
assert pinBlockSentOnce by noCallback:
  &tar == AUTHORIZE_PIN -> \AtMostOnce(inner.any*, &tar == AUTHORIZE);
```

## The journal

Visa ID# 0003510 (in short), for the US region: the operator of an ATM keeps
its electronic journal records, among them the withdrawals, the cash balance
and the loads.

PCI DSS 3.5.1 (in short): wherever the card number (PAN) is stored, it is
unreadable: hashed, truncated, replaced by a token, or encrypted. Its test
procedure names the logs of payment applications.

PCI PIN 4-1 (above) and TPR 7.2.3 (in short): logs keep no PIN and no PIN
block. TPR 7.2.3 also asks the acquirer for a log of every transaction, with
what the receipt shows and the full card number.

Here the cash is loaded only at the start. For the program, this means: the
journal records the cash loaded, and every payout, with the cash balance
after it: the cash before the payout, less the amount if it was paid out.
And the journal gets only the cash loaded, the amount entered, the answer
and the authorization that the request handed on, and the values of the
payouts and the reversals.

How the formulas read these: the journal gets no card number at all, which
PCI DSS 3.5.1 allows, as it would allow a truncated or encrypted one. The log
of TPR 7.2.3, with the full card number, is read as the log of the
acquirer's host, which gets the card number with the request.

```qda
assert journalOnlyAnswers by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER -> here session. [any*](&tar == JOURNAL_AUTH -> exists<0> record.
    @session (<any*>(&tar == READ_AMOUNT && exists<#> afterReading.
      @record (amount == @afterReading amount)))
    && @session (<inner>(&tar == AUTHORIZE_PIN && exists<#> afterRequest.
      @record (response == @afterRequest response && auth_id == @afterRequest auth_id))));

assert journalOnlyPayouts by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER -> here session. [any*](&tar == JOURNAL_PAYOUT
    -> exists<0> record.
      @session (<any*>(&tar == DISPENSE && exists<0> atPayout. exists<#> afterPayout.
        @record (amount == @atPayout amount && error == @afterPayout error
          && cash == @afterPayout cash)))
      && @session (<inner>(&tar == AUTHORIZE_PIN && exists<#> afterRequest.
        @record (auth_id == @afterRequest auth_id))));

assert journalOnlyReversals by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER -> here session. [any*](&tar == JOURNAL_REVERSAL
    -> exists<0> record.
      @session (<any*>(&tar == REVERSE && exists<0> atReversal.
        @record (auth_id == @atReversal auth_id))));

assert journalLoad by noCallback:
  &tar == ATM -> exists<0> start. <inner>(&tar == JOURNAL_LOAD && <0>cash == @start cash);

assert journalCashBalance by dispenseCash, errorNoDispense, noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER -> here session. [any*](&tar == JOURNAL_PAYOUT -> exists<0> record.
    @session (<any*>(&tar == DISPENSE && exists<0> atPayout. exists<#> afterPayout.
      (@afterPayout (error == 0) -> @record (cash == @atPayout cash - @atPayout amount))
      && (@afterPayout (error != 0) -> @record (cash == @atPayout cash)))));

assert_helper journalPayoutIfServed by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER && <#>TRUE
    -> (<any*>(&tar == DISPENSE) -> <any*>(&tar == JOURNAL_PAYOUT));
assert journalPayout by journalPayoutIfServed, sessionEnds:
  &tar == SERVE_CUSTOMER && \CardRead
    -> (<any*>(&tar == DISPENSE) -> <any*>(&tar == JOURNAL_PAYOUT));
```

The authorization of a reversal is that of the request (w4).

## The withdrawal

How the machine takes the request and pays out is set by the rules of Visa
and Mastercard and by EMV Book 4.

Visa 6.2.5.6 (in short, ID# 0004786) and TPR 7.2 (in short): an ATM accepts
all valid card numbers, of 11 to 19 digits. TPR 7.5.1 (in short): an ATM
lets the cardholder withdraw at least the equivalent of USD 100, if the
issuer approves.

TPR 2.12 (in short): a cash withdrawal is approved or declined for the
amount requested.

EMV Book 4, version 4.4, 6.5.1 (in short): the cardholder should be able to
confirm the amount before the authorization; a PIN entered right after the
amount counts as the confirmation.

(w1) For every card and every amount entered, a PIN entered is sent to the
bank, and every request names the amount entered. The PIN is entered right
after the amount, and only for an amount: without one, no PIN is asked for
and no request is sent.

The first formula has no condition on the card number or on the amount but
that it is positive. How the formulas read TPR 2.12: the rule is on the
issuer; for the machine, it means that the bank is asked for the amount the
customer entered, and confirmed by the PIN (EMV Book 4, 6.5.1). "Right after"
is read as: the request comes right after the amount, with only the card read
before it, and in the request the PIN is entered first (4b, 3b). Without an
amount, a PIN and a request would also use the card number and the PIN more
often than needed (ATM Security Guidelines 4.4.2 e)).

```qda
assert requestForEveryCard by noCallback:
  &tar == AUTHORIZE_PIN && <0>(0 < amount) -> here attempt.
    [inner](&tar == READ_PIN_BLOCK -> forall[#] entered. (@entered (timeout == 0)
      -> @attempt (<inner>(&tar == AUTHORIZE))));

assert requestAmount by noCallback, authNoWithdrawal, requestAmountValue, withdrawNoRequest:
  &tar == SERVE_CUSTOMER -> here session. (<any*>(&tar == AUTHORIZE)
    -> <any*>(&tar == READ_AMOUNT && exists<#> afterReading.
         @session ([any*](&tar == AUTHORIZE -> <0>amount == @afterReading amount))));

assert pinRightAfterAmount by noCallback:
  &tar == SERVE_CUSTOMER -> here session.
    [inner](&tar == AUTHORIZE_PIN -> @session (<inner>(&tar == READ_AMOUNT && <#>TRUE)))
    && [inner](<0>TRUE && &tar != READ_CARD && &tar != READ_AMOUNT && &tar != AUTHORIZE_PIN
      -> @session (<inner>(&tar == AUTHORIZE_PIN && <#>TRUE)));

assert_helper pinOnlyForAmount by noCallback:
  &tar == AUTHORIZE_PIN -> exists<0> entry. [any*](&tar == READ_PIN_BLOCK -> 0 < @entry amount);

assert noPinWithoutAmount by noCallback, authNoWithdrawal, withdrawNoRequest,
    pinOnlyForAmount:
  &tar == SERVE_CUSTOMER -> here session. [any*](&tar == READ_PIN_BLOCK
    -> @session (<inner>(&tar == READ_AMOUNT && <#>(0 < amount))));
```

Visa 6.2.5.12 (in short, ID# 0008063): an ATM need not be able to retain
cards; if it can, it retains a card only at the request of the issuer.

SPME 5.1.2 (in short): a card is retained only on the command of the
issuer, or after a malfunction of the ATM or an error of the cardholder. An
acquirer that sends capture commands as an issuer, and in Europe every
acquirer, honors the capture commands of the issuers at its ATMs that can
retain cards.

(w2) The card is kept only if the bank says so; otherwise it is given back
before the next customer (Visa 6.2.5.12, SPME 5.1.2). That the card is kept
whenever the bank says so is asked only of some acquirers (SPME 5.1.2), and
a machine need not be able to keep cards (Visa 6.2.5.12); it is not asked
here. Helper: the request reports "keep the card" only if the bank said so.

```qda
assert_helper keptByBankIf by noCallback:
  &tar == AUTHORIZE_PIN -> (\TriesLimited(response)
    -> (<#>(response == 2) -> <any*>(&tar == AUTHORIZE && <#>(response == 2))));
assert_helper keptByBank by keptByBankIf, issuerLimitsTries:
  &tar == AUTHORIZE_PIN
    -> (<#>(response == 2) -> <any*>(&tar == AUTHORIZE && <#>(response == 2)));

assert_helper keepOnlyWhenToldIfServed by noCallback, authNoWithdrawal, keptByBank:
  &tar == SERVE_CUSTOMER
    -> (<#>TRUE -> \Kept(response) || <any*>(&tar == EJECT_CARD));
assert keepOnlyWhenTold by keepOnlyWhenToldIfServed, sessionEnds:
  &tar == SERVE_CUSTOMER
    -> (\CardRead -> \Kept(response) || <any*>(&tar == EJECT_CARD));
```

How the formulas read Visa 6.2.5.12: giving the card back is a call of
`EJECT_CARD`. If the customer does not take the card, `EJECT_CARD` draws it
back, as many machines do; SPME 5.1.2 allows this as an error of the
cardholder, and Visa 6.2.5.12 does not speak of it.

TPR 3.6 (in short): at an ATM, the cardholder is verified by the PIN, for a
chip card as for a magnetic stripe; chip cards support online PIN, and the
issuer declines a wrong PIN.

Visa 6.2.5.8 (in short, ID# 0004795): the authorization and the clearing
record of an ATM transaction match, also in the amount.

Visa 6.2.5.3 (in short, ID# 0002406), on a misdispense: if the amount
dispensed differs from the amount authorized, a Custom Payment Services/ATM
acquirer reverses the authorization, fully or in part; a Full Service
acquirer processes an adjustment.

(w3) Money is paid out only after the bank approved, so only after it
verified the PIN (TPR 3.6), and only the amount it approved, the amount then
cleared (Visa 6.2.5.8). So the amount dispensed differs from the amount
approved only if nothing is paid out; then the approval is reversed (w6,
Visa 6.2.5.3).

```qda
assert payoutApproved by authorizePositive, dispenseCash, errorNoDispense, noCallback,
    authNoWithdrawal, approvedByBank:
  &tar == SERVE_CUSTOMER -> (<any*>(&tar == DISPENSE) -> \Approved(response));

assert payoutApprovedAmount by noCallback, authNoWithdrawal, requestApprovedAmount,
    withdrawPayoutApproved:
  &tar == SERVE_CUSTOMER -> here session. [any*](&tar == DISPENSE -> exists<0> atPayout.
    @session (<any*>(&tar == AUTHORIZE && <#>!response
      && <0>amount == @atPayout amount)));
```

Visa 6.2.5.4 (in short, ID# 0002404): a reversal at an ATM is for the
original amount.

TPR 7.5, item 4, and 2.11.1 (in short): an ATM does not reverse a
withdrawal by itself because the customer did not take the cash dispensed.

(w4) An approval is reversed only if nothing is paid out (TPR 7.5, item 4:
cash dispensed but not taken counts as paid out, see `DISPENSE`), and a
reversal names the approval of this customer. As `REVERSE` reverses the
whole debit it names (an assumption above), the reversal is for the original
amount (Visa 6.2.5.4); so it is sent at most once, as a second one would be
for more.

```qda
assert reverseWithoutPayout by noCallback, authNoWithdrawal, withdrawPaidApproved:
  &tar == SERVE_CUSTOMER -> (\Reversed -> !\Paid(error));

assert reverseOwnApproval by noCallback, authNoWithdrawal, approvalNamed,
    withdrawReversalApproved:
  &tar == SERVE_CUSTOMER -> here session. [any*](&tar == REVERSE -> exists<0> atReversal.
    @session (<any*>(&tar == AUTHORIZE
      && <#>(response == 0 && auth_id == @atReversal auth_id))));

assert reverseOnce by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER -> \AtMostOnce(any*, &tar == REVERSE);
```

TPR 6.8.1 (in short): an ATM that does not hold the card until all
transactions of the cardholder are done asks for the PIN again for every
further transaction.

(w5) For one customer, there is at most one payout. This machine gives the
card back before it pays out, so a second payout would be a further
transaction without the PIN. Helper: `WITHDRAW_AUTHORIZED` pays out at most
once (and the request not at all, see above).

```qda
assert_helper withdrawOnce by authorizePositive, dispenseCash, errorNoDispense, noCallback:
  &tar == WITHDRAW_AUTHORIZED -> \AtMostOnce(any*, &tar == DISPENSE);

assert onePayout by noCallback, authNoWithdrawal, withdrawOnce:
  &tar == SERVE_CUSTOMER -> \AtMostOnce(any*, &tar == DISPENSE);
```

ISO 8583:2023, Annex D, Table D.16 (in short): the reasons for a reversal
include a suspected malfunction with no cash dispensed (4017), and a card
not taken in time and kept, with no cash dispensed (4019).

(w6) At the end, the account is settled: the customer got the money if and
only if the bank approved and the approval was not reversed. If nothing was
paid out, the approval is reversed (Visa 6.2.5.3, as for a Custom Payment
Services/ATM acquirer); here `DISPENSE` pays out the whole amount or
nothing, so only a full reversal is needed. Helpers: for the
customer, a payout comes only with a standing approval, and an approval is
paid out or reversed.

```qda
assert_helper paidApproved by noCallback, authNoWithdrawal, approvedByBank,
    withdrawPaidApproved:
  &tar == SERVE_CUSTOMER -> (\Paid(error) -> \Approved(response) && !\Reversed);
assert_helper approvedInRequest by noCallback, authNoWithdrawal, withdrawNoRequest:
  &tar == SERVE_CUSTOMER
    -> (\Approved(response) -> <6.any*>(&tar == AUTHORIZE && <#>!response));
assert_helper approvedSettled by noCallback, authNoWithdrawal, approvedInRequest,
    approvedReturned, withdrawNoRequest, withdrawApprovedSettled:
  &tar == SERVE_CUSTOMER
    -> (<#>TRUE -> (\Approved(response) && !\Reversed -> \Paid(error)));

assert accountSettled by paidApproved, approvedSettled, sessionEnds:
  &tar == SERVE_CUSTOMER
    -> (\CardRead -> (\Paid(error) <-> \Approved(response) && !\Reversed));
```

## The screen and the receipt

PCI DSS 3.5.1, PCI PIN 4 and the ATM Security Guidelines 4.4.2 f) are about
where data are stored, shown or printed. For this machine, that is only the
journal, the screen and the receipt, if it calls nothing else:

(m1) The machine uses the PIN pad, the bank, the hardware, the screen and the
journal only through the procedures named here.

The formula also names the other procedures of this machine:
`SERVE_CUSTOMERS`, `SERVE_CUSTOMER`, `AUTHORIZE_PIN`, `WITHDRAW_AUTHORIZED`
and `DISPENSE_CHECKED` are the only others called.

```qda
define \Helper := &tar == SERVE_CUSTOMERS || &tar == SERVE_CUSTOMER
              || &tar == AUTHORIZE_PIN || &tar == WITHDRAW_AUTHORIZED
              || &tar == DISPENSE_CHECKED;
assert onlyKnownCalls by noCallback:
  &tar == ATM || \Helper -> [inner](<0>TRUE -> \Helper || \ApiCall);
```

So the machine shows only through `SHOW_ANSWER`, and prints only through
`PRINT_RECEIPT`.

TPR 3.13.2 (in short): an ATM tells the customer, on a receipt or the
screen, whether the issuer approved or rejected the request. TPR 7.2.2 (in
short): the customer gets a message whenever the transaction is rejected,
with the reason or a referral to the issuer. TPR 7.2, item 3 c) (in short):
the screen of an unattended terminal shows the answer to the request.

ATM Security Guidelines 4.4.2 f) (in short): the ATM does not show or
disclose account data: not on the screen, not in the audio for visually
impaired cardholders, and not on receipts.

(m2) The customer is shown the answer of the request, before the next
customer: the answer of the bank that ended it, or that no amount or PIN was
entered in time, which also rejects the transaction (TPR 7.2.2). The screen
shows nothing else, so neither the card number nor anything of the PIN.

```qda
assert_helper answerShownIfServed by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER && <#>TRUE -> here session. [inner](&tar == AUTHORIZE_PIN
    -> forall[#] afterRequest. @session (<any*>(&tar == SHOW_ANSWER
      && <0>response == @afterRequest response)));
assert answerShown by answerShownIfServed, sessionEnds:
  &tar == SERVE_CUSTOMER && \CardRead -> here session. [inner](&tar == AUTHORIZE_PIN
    -> forall[#] afterRequest. @session (<any*>(&tar == SHOW_ANSWER
      && <0>response == @afterRequest response)));

assert screenOnlyAnswer by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER -> here session. [any*](&tar == SHOW_ANSWER -> exists<0> shown.
    @session (<inner>(&tar == AUTHORIZE_PIN && exists<#> afterRequest.
      @shown (response == @afterRequest response))));
```

Regulation E, 12 CFR 1005.9(a) (in short), a US regulation: at an electronic
terminal, the customer is offered a receipt for each transfer, with the
amount, the date, the type of transfer, a number or code that identifies
the account or the card (four digits are enough), and where the terminal is.
For $15 or less, it is not required (1005.9(e)).

TPR 3.13.3 (in short): a receipt shows only the last four digits
of the card number, the others replaced by fill characters, and no expiry
date. TPR 3.13.4: no receipt shows the PIN or any part of it.

EMV Book 4, 11.3 and 11.4 (in short): a receipt names the chip application
used, by a part of the card number and by its identifier (AID).

(m3) For every payout, the customer is offered a receipt with the amount
before the next customer. Every receipt is for a payout and shows only the
amount, the last four digits of the card read and the AID, and the printer
is given nothing else; so nothing of the PIN. The machine offers it also
for $15 or less, which Regulation E allows.

```qda
assert_helper receiptForPayoutIfServed by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER && <#>TRUE -> here session. [any*](&tar == DISPENSE
    -> exists<0> atPayout. forall[#] afterPayout. (@afterPayout (error == 0)
      -> @session (<any*>(&tar == PRINT_RECEIPT
        && <0>amount == @atPayout amount))));
assert receiptForPayout by receiptForPayoutIfServed, sessionEnds:
  &tar == SERVE_CUSTOMER && \CardRead -> here session. [any*](&tar == DISPENSE
    -> exists<0> atPayout. forall[#] afterPayout. (@afterPayout (error == 0)
      -> @session (<any*>(&tar == PRINT_RECEIPT
        && <0>amount == @atPayout amount))));

assert receiptOnlyPayout by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER -> here session. [any*](&tar == PRINT_RECEIPT -> exists<0> receipt.
    @session (<any*>(&tar == DISPENSE && exists<0> atPayout. exists<#> afterPayout.
      @receipt (amount == @atPayout amount) && @afterPayout (error == 0)))
    && @session (<inner>(&tar == READ_CARD && exists<#> afterReading.
      @receipt (aid == @afterReading aid && forall k. (0 <= k && k < 4
        -> last_digits[k] == @afterReading pan[pan_length - 4 + k])))));
```

How the formulas read the ATM Security Guidelines 4.4.2 f): they allow the
last four digits on the receipt, as Regulation E, TPR 3.13.3 and EMV Book 4,
11.3 do; the guideline does not say how much of the card number a receipt
may show. This machine has no audio output.

## Nothing left for the next customer

ATM Security Guidelines 4.4.2 e) (in short): sensitive information is present
no longer, and used no more often, than strictly necessary. The ATM clears
its internal buffers by itself when the transaction is done, or when the
cardholder or the host has not answered in time.

By 2.3 of the guidelines, sensitive data are the PIN, account data and keys;
in the glossary of PCI DSS, account data include the card number.

The card number is a variable of the call of `SERVE_CUSTOMER`, and is gone
when the call returns. But its digits could be passed on: in the cash that
the loop `SERVE_CUSTOMERS` keeps, or to a procedure that keeps what it is
given, such as the dispenser. For the program, this means:

(c1) After a customer, the cash handed back is what it was before, or what
the dispenser returned.

(c2) The dispenser is given only the amount entered, the cash as it was, and
the answer of the card slot.

(c3) The amount is read, and the card is given back, with nothing of the
card number.

(c4) The card is read once for each customer, and the PIN is asked for
again only after the bank answered "wrong PIN", as 4.4.2 e) asks (no more
often than strictly necessary); each attempt asks the bank at most once
(4d).

Each formula of (c1) to (c3) fixes what is handed on, as in (4c). For (c3),
`READ_AMOUNT` and `EJECT_CARD` are given only variables that were not set, or
set to a constant; `READ_CARD` comes before the card is read. What the
journal, the screen and the receipt printer are given is fixed in the
sections above. The PIN pad, the bank and the receipt printer get the card
number by design; that they keep nothing of it is required of them, not of
this program. A timeout also ends the call, so the two cases of the
guideline are one here.

EMV Book 4, 11.2, has the standard messages "Enter PIN", for the first and
every further PIN try, and "Incorrect PIN". The model screen texts of TPR,
for ATMs (in short): after a wrong PIN, the customer is asked whether to try
again; once the PIN tries exceed the number permitted, the customer is told
to contact the bank. How the formula of (c4) on the attempts reads these: an
attempt is followed by another (`<$>TRUE`) only if the bank answered "wrong
PIN" in it. How many attempts there are is up to the bank (see `AUTHORIZE`).

```qda
assert cashOnlyFromPayout by noCallback, authNoWithdrawal, withdrawOnce:
  &tar == SERVE_CUSTOMER -> here session. exists<0> start.
    ([any*](&tar != DISPENSE) -> [#]cash == @start cash)
    && [any*](&tar == DISPENSE -> forall[#] afterPayout.
         @session ([#]cash == @afterPayout cash));

assert payoutWithoutCard by noCallback, authNoWithdrawal:
  &tar == SERVE_CUSTOMER -> here session. exists<0> start.
    [any*](&tar == DISPENSE -> exists<0> atPayout.
      @session (<inner>(&tar == READ_AMOUNT && exists<#> afterReading.
        @atPayout (amount == @afterReading amount && cash == @start cash)))
      && @session (<any*>(&tar == EJECT_CARD && exists<#> afterEject.
        @atPayout (error == @afterEject error))));

assert amountWithoutCard by noCallback:
  &tar == SERVE_CUSTOMER -> exists<0> start.
    [inner](&tar == READ_AMOUNT -> <0>amount == @start amount);

assert ejectWithoutCard by noCallback:
  &tar == SERVE_CUSTOMER -> [inner](&tar == EJECT_CARD -> <0>error == 1);

assert readCardOnce by noCallback, authNoWithdrawal, withdrawNoRequest:
  &tar == SERVE_CUSTOMER -> \AtMostOnce(any*, &tar == READ_CARD);

assert pinAgainOnlyAfterWrongPin by noCallback:
  &tar == AUTHORIZE_PIN -> (<$>TRUE -> <inner>(&tar == AUTHORIZE && <#>(response == 1)));
```
