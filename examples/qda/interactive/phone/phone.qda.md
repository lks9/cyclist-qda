# Searching a Phone Number

The phone example: not a property of the return state, but that a call is
reached, in some iteration of a loop (`<2.$*.1.2>`, a diamond over the
iterations). It is a contract of the loop, proved by the recursion scheme with
the variant `len - i`; no variant is given. A box would only say: if `CONNECT`
is called, then with `n`; the diamond also says that it is called.

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "phone.repeat";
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

One iteration: found reports a hit, and on a hit `CONNECT` is called with `n`
in line 2.

```qda
assert_helper ifFound by connectRet:
  &tar == DIAL_IF -> exists<0> e. <#>(found == 1 <-> @e (n == nums[i]));
assert_helper ifConnect by connectRet:
  &tar == DIAL_IF -> exists<0> e.
    (@e (n == nums[i]) -> <2>(&tar == CONNECT && <0>(x == @e n)));
```

The loop: if `n` is among `nums[i..len-1]`, some iteration (`$*`) calls
`CONNECT` with `n` (in line `1.2` of the iteration).

```qda
assert_helper loopConnect by connectRet, ifFound, ifConnect:
  &tar == DIAL_LOOP && <0>(exists k. (i <= k && k < len && nums[k] == n))
    -> exists<0> e. <$*.1.2>(&tar == CONNECT && <0>(x == @e n));
```

The property: if the number read (state `s`, line 2) is in `nums`, `CONNECT`
is called with it, in some iteration of the loop.

```qda
assert dialConnect by inputRet, connectRet, writeRet, loopConnect:
  &tar == DIAL -> exists<2> s.
    (@s (exists k. (0 <= k && k < len && nums[k] == n))
      -> <2.$*.1.2>(&tar == CONNECT && <0>(x == @s n)));
```
