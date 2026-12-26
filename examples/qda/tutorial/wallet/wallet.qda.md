# Tutorial 3: Calls in a Loop

Calls inside an iteration (`<inner.any*>`) and the contract of a loop.

```qda
program "wallet.repeat";

define \PosBills(n, bills) := forall k. (0 <= k && k < n -> 0 < bills[k]);
define \canPayFirst(i, n, bills, bal) :=
    &tar == PAY_BILLS && <0>(0 <= i && i < n && bills[i] <= bal && \PosBills(n, bills));

assume payContract:
  &tar == PAY -> exists<0> e. <#>(bal == @e bal - @e amt);
```

`PAY` is called in every iteration whose bill is covered. Each iteration is a
frame of `PAY_BILLS`, so this holds for all of them. `inner` is a numbered
line, not the repeat at `$`: the call is in this iteration, not in a later
one; `any*` goes on into `CHECK_AND_PAY`.

```qda
assert payWhenCovered by payContract:
  &tar == PAY_BILLS && <0>(i < n && bills[i] <= bal)
    -> <inner.any*>(&tar == PAY);
```

The contract of the loop, for the start of any iteration: if the bills are
positive, the balance is not higher at the end.

```qda
assert_helper balPost by payContract, payWhenCovered:
  &tar == PAY_BILLS && <0>(0 <= i && \PosBills(n, bills))
    -> exists<0> old. <#>(bal <= @old bal);
```

The balance decreases if the first bill is covered.

```qda
assert balStrictlyDecreases by payContract, balPost:
  \canPayFirst(i, n, bills, bal)
    -> exists<0> old. <#>(bal < @old bal);
```
