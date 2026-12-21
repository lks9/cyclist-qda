# The Cash Machine Serves Forever

The cash machine of [`atm.qda.md`](atm.qda.md) serves for ever if the unknown
code returns (assumed here, unlike in [`atm.qda.md`](atm.qda.md)): then the
PIN loop and the service of a customer end, and every iteration of `ATM`
reaches its repeat (line `$`), so the next customer comes; as every iteration
is a frame of `ATM`, for every customer.

```qda
program "atm.repeat";

assume cardRet: &tar == READ_CARD -> <#>TRUE;
assume pinRet: &tar == READ_PIN -> <#>TRUE;
assume checkRet: &tar == CHECK_PIN -> <#>TRUE;
assume amountRet: &tar == READ_AMOUNT -> <#>TRUE;
assume balanceRet: &tar == READ_BALANCE -> <#>TRUE;
assume dispenseRet: &tar == DISPENSE -> <#>TRUE;
assume debitRet: &tar == DEBIT -> <#>TRUE;
assume retainRet: &tar == RETAIN_CARD -> <#>TRUE;
assume ejectRet: &tar == EJECT_CARD -> <#>TRUE;

assert_helper authEnds: &tar == AUTHENTICATE && <0>(0 <= tries && tries <= 3) -> <#>TRUE;
```

Every iteration reaches its repeat (line `$`): the next customer comes.

```qda
assert alive: &tar == ATM -> <$>TRUE;
```
