# Phone Number: The Wrong Number Is Called

**Negative test:** [`phone.qda.md`](../phone.qda.md) for a program that
connects the position `i` instead of the number `n`
([`phone_wrongnum.repeat`](phone_wrongnum.repeat)): `CONNECT` is called, but
not with `n`, so `ifConnect`, `loopConnect` and `dialConnect` are not proved.

```qda
program "phone_wrongnum.repeat";
```

The loop or recursion that no assertion summarizes is unrolled: without this
limit, the search does not end.

```qda
options --unroll 5;
```

The unknown code returns.

```qda
assume inputRet:
  &tar == INPUT -> <#>TRUE;
assume connectRet:
  &tar == CONNECT -> <#>TRUE;
assume writeRet:
  &tar == WRITE -> <#>TRUE;
assert ifConnect:
  &tar == DIAL_IF_BUG -> exists<0> e.
    (@e (n == nums[i]) -> <2>(&tar == CONNECT && <0>(x == @e n)));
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
