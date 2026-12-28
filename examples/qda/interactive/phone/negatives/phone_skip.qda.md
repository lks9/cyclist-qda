# Phone Number: Every Second Number Is Skipped

**Negative test:** [`phone.qda.md`](../phone.qda.md) for a loop that skips
every second number ([`phone_skip.repeat`](phone_skip.repeat)): `n` need not
be found, so `loopConnect` and `dialConnect` are not proved.

```qda
program "phone_skip.repeat";
```

The unknown code returns.

```qda
assume inputRet:
  &tar == INPUT -> <#>TRUE;
assume connectRet:
  &tar == CONNECT -> <#>TRUE;
assume writeRet:
  &tar == WRITE -> <#>TRUE;
```

The loop: if `n` is among `nums[i..len-1]`, some iteration (`$*`) calls
`CONNECT` with `n` (in line `1.2` of the iteration).

```qda
assert loopConnect:
  &tar == DIAL_LOOP_BUG && <0>(exists k. (i <= k && k < len && nums[k] == n))
    -> exists<0> e. <$*.1.2>(&tar == CONNECT && <0>(x == @e n));
```

The property: if the number read (state `s`, line 2) is in `nums`, `CONNECT`
is called with it, in some iteration of the loop.

```qda
assert dialConnect:
  &tar == DIAL_BUG -> exists<2> s.
    (@s (exists k. (0 <= k && k < len && nums[k] == n))
      -> <2.$*.1.2>(&tar == CONNECT && <0>(x == @s n)));
```
