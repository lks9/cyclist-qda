Negative tests. Each file differs from one of the examples in `..` (or uses a
program that differs from the example's program) in one place; exactly the
assertions affected by the change fail (see `benchmarks/qda/tests.txt` for the
expected results).

| File | Change |
|---|---|
| `min_wrong.qda` | `aRes` assumes `a >= b` instead of `a <= b`; `minPost` with the branches of `?:` swapped |
| `wrongcmp.qda` / `insert_wrongcmp.repeat` | INSERT returns if `a[prev] >= a[pos]` (line 2 is `d = val - a[prev]`) |
| `noswap.qda` / `insert_noswap.repeat` | INSERT line 5 is `a[prev] = a[pos]`: sorted, but no permutation |
| `noinc.qda` / `loop_noinc.repeat` | SORT_LOOP line 3 is `pos = pos + 0`: does not terminate |
| `pos0.qda` / `sort_pos0.repeat` | SORT line 1 is `pos = pos + 0`: SORT_LOOP starts with `pos = 0` |
| `wrong_post.qda` | `sortPost` claims sortedness up to `@old len + 1` |
| `sel_noswap.qda` / `sel_noswap.repeat` | the swap of SEL writes `a[i]` twice, so the array is not changed: the permutation still holds, sortedness fails |
| `sel_minbound.qda` / `sel_minbound.repeat` | MIN stops one element too early |
| `sel_weak_invariant.qda` | invariant `selSort` without `Part(a, i, len)`: not inductive |
| `twice_wrong.qda` | `twice.qda` with two wrong assertions: `old` instead of `mid` (sorting twice is not the identity) and `mid` bound to line 0 |
| `qsort_loop.qda` / `qsort_loop.repeat` | QSORT calls itself with the same bounds (non-terminating recursion) |
| `atm_fourtries.qda` / `atm_fourtries.repeat` | ATM allows four attempts at the PIN (`tries = 4`): `threeTries` fails |
| `atm_overdraft.qda` / `atm_overdraft.repeat` | PAY_CHECKED does not check the balance: `covered` fails |
| `atm_nocash.qda` / `atm_nocash.repeat` | PAY_CHECKED does not check the cash in the machine: `cashStock`, `fillLimit` and the contracts about the cash fail |
| `atm_nopin.qda` / `atm_nopin.repeat` | WITHDRAW_CHECKED does not check the PIN: `noPinNoMoney`, `retainWithoutPin` and `nextCustomer` fail |
| `atm_wrongdebit.qda` / `atm_wrongdebit.repeat` | PAY_CHECKED debits the balance instead of the amount paid: `booked` fails |
| `atm_cashfirst.qda` / `atm_cashfirst.repeat` | the money before the card (lines 3 and 4 of WITHDRAW_CHECKED swapped): `cardFirst` fails, and the properties at the paths that moved |
| `atm_debitalways.qda` / `atm_debitalways.repeat` | PAY_CHECKED returns only for a negative error of DISPENSE (`error < 0`), so it debits also after a positive one: `noCashNoDebit` fails |
| `atm_dispensetwice.qda` / `atm_dispensetwice.repeat` | PAY_CHECKED calls DISPENSE a second time instead of DEBIT: `oneDispense` and `booked` fail |
| `atm_once_twice.qda` / `atm_dispensetwice.repeat` | `atm_once.qda` for the machine that pays out a second time: `payOnce`, `withdrawOnce` and `onceEach` fail |
| `cmp_wrongcmp.qda` / `cmp_wrongcmp.repeat` | CMP compares the wrong way round (`a[i] <= a[i-1]`): its contract does not hold and the array is not sorted |
| `adt_wrongcmp.qda` (uses `../adt_sort_desc.repeat`, `../adt_sort.qda`) | a client of adt_sort with `Le` ascending but CMP descending: the obligation `cmpSpec` (an assumption of adt_sort about CMP) does not hold, so the hypothesis of `asortBody` is not known; only the axioms of `Le` are proved |
| `adt_wrongrely.qda` (uses `../adt_sort.repeat`) | the assumption `cmpSpec` the wrong way round (`c == 1` iff `Le(a[j], a[i])`): ASORT does not sort in `Le` |
| `merge_wrongcmp.qda` / `merge_wrongcmp.repeat` | TRYL takes the larger head (`a[i] < a[j]` instead of `a[j] < a[i]`): the merge is not sorted |
| `gcd_noterm.qda` / `gcd_noterm.repeat` | SUB does not subtract: GCD does not terminate if `a != b`; the variant assertion `gcdVar` and `gcdRet` are false |
| `gcd_noabs.qda` / `gcd_noabs.repeat` | gcd_mod without `abs`: a negative argument stays negative |
| `isqrt_hi.qda` / `isqrt_hi.repeat` | ISQRT starts with `hi = n` instead of `n + 1`: for `n` 0 or 1, `n < hi * hi` fails at the entry of the loop |
| `count_compositions_noprogress.qda` / `count_compositions_noprogress.repeat` | STEP counts the compositions of n instead of i: the recursion through FOLD_RANGE makes no progress, `stepPost` and `countPost` fail |
