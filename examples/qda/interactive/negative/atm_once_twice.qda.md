# Cash Machine: At Most One Payout, Violated

**Negative test:** (8b) of [`atm.qda.md`](../atm.qda.md) for a cash machine
that pays out a second time instead of debiting the account
([`atm_dispensetwice.repeat`](atm_dispensetwice.repeat)): with the rely of
[`atm.qda.md`](../atm.qda.md) for its calls of unknown code (no payout in the
frames below the two calls of `DISPENSE`: (1 | 3).`any.any*`),
`PAY_CHECKED_BUG` still calls `DISPENSE` at two lines, so `payOnce` fails.

```qda
program "atm_dispensetwice.repeat";

use_proved "../atm.qda.md";

assert_helper payOnce: &tar == PAY_CHECKED_BUG && [(1 | 3).any.any*]NoPay -> OnePay;
```
