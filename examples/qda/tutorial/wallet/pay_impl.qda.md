# An Implementation of PAY

The contract that `wallet.qda.md` assumes of the unknown code `PAY`,
proved of its implementation, so that `cyclist qda link` discharges it.

```qda
program "pay_impl.repeat";
```

`PAY` returns with the amount taken from the balance.

```qda
assert payContract:
  &tar == PAY -> exists<0> e. <#>(bal == @e bal - @e amt);
```
