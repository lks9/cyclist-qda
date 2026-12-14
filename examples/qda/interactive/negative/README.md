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
| `atm_fourtries.qda` / `atm_fourtries.repeat` | ATM allows four attempts at the PIN (`tries = 4`): `threeTries` fails |
| `atm_overdraft.qda` / `atm_overdraft.repeat` | PAY_CHECKED does not check the balance: `covered` fails |
| `atm_nocash.qda` / `atm_nocash.repeat` | PAY_CHECKED does not check the cash in the machine: `cashStock`, `fillLimit` and the contracts about the cash fail |
| `atm_nopin.qda` / `atm_nopin.repeat` | WITHDRAW_CHECKED does not check the PIN: `noPinNoMoney`, `retainWithoutPin` and `nextCustomer` fail |
| `atm_wrongdebit.qda` / `atm_wrongdebit.repeat` | PAY_CHECKED debits the balance instead of the amount paid: `booked` fails |
| `atm_cashfirst.qda` / `atm_cashfirst.repeat` | the money before the card (lines 3 and 4 of WITHDRAW_CHECKED swapped): `cardFirst` fails, and the properties at the paths that moved |
| `atm_debitalways.qda` / `atm_debitalways.repeat` | PAY_CHECKED returns only for a negative error of DISPENSE (`error < 0`), so it debits also after a positive one: `noCashNoDebit` fails |
| `atm_dispensetwice.qda` / `atm_dispensetwice.repeat` | PAY_CHECKED calls DISPENSE a second time instead of DEBIT: `oneDispense` and `booked` fail |
| `atm_once_twice.qda` / `atm_dispensetwice.repeat` | (8b) of `atm.qda` for the machine that pays out a second time: `payOnce` fails |
