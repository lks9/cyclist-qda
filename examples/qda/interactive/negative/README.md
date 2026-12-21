Negative tests. Each file differs from one of the examples in `..` (or uses a
program that differs from the example's program) in one place; exactly the
assertions affected by the change fail (see `benchmarks/qda/tests.txt` for the
expected results). A program of a negative test includes the program of the
example (`include`) and adds the changed procedure, and the procedures
that lead to it, under new names (`_BUG`); its input file has the
assertions that fail, with the contracts of the loops, also those that are still
proved. Where unknown
code calls the changed procedure back (`sum_wrongstep`,
`count_compositions_noprogress`), the program is a copy, as the callback
keeps its name.

| File | Change |
|---|---|
| `atm_fourtries.qda.md` / `atm_fourtries.repeat` | ATM allows four attempts at the PIN (`tries = 4`): `threeTries` fails |
| `atm_overdraft.qda.md` / `atm_overdraft.repeat` | PAY_CHECKED pays also if the bank refused the debit (`booking_id == 0`): `booked` fails |
| `atm_nocash.qda.md` / `../atm.repeat` | the contract assumed of DISPENSE does not say that the cash covers the amount: `cashStock`, `fillLimit` and the contracts they need for this fail |
| `atm_nopin.qda.md` / `atm_nopin.repeat` | WITHDRAW_CHECKED does not check the PIN: `noPinNoMoney`, `retainWithoutPin` and `nextCustomer` fail |
| `atm_wrongdebit.qda.md` / `atm_wrongdebit.repeat` | WITHDRAW_CHECKED debits the cash in the machine instead of the amount paid: `booked` fails |
| `atm_cashfirst.qda.md` / `atm_cashfirst.repeat` | the money before the card (lines 3 and 4 of WITHDRAW_CHECKED swapped): `cardFirst` fails, and the properties at the paths that moved |
| `atm_debitalways.qda.md` / `atm_debitalways.repeat` | PAY_CHECKED does not cancel the debit after a positive error of DISPENSE (`0 <= error`): `noCashNoDebit` fails |
| `atm_dispensetwice.qda.md` / `atm_dispensetwice.repeat` | PAY_CHECKED calls DISPENSE a second time instead of CANCEL_DEBIT: `oneDispense` and `noCashNoDebit` fail |
| `atm_once_twice.qda.md` / `atm_dispensetwice.repeat` | (8b) of `atm.qda.md` for the machine that pays out a second time: `payOnce` fails |
