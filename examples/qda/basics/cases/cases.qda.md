# Case Distinctions

Which contracts cover all cases, and which part of a case distinction is
needed.

```qda
program "cases.repeat";
```

## Contracts that cover all cases only together

```qda
assume negative:
  &tar == SERVER && <0>(x < 0) -> <#>(y == 1);
assume zero:
  &tar == SERVER && <0>(x == 0) -> <#>(y == 2);
assume positive:
  &tar == SERVER && <0>(0 < x) -> <#>(y == 3);
```

This one is not needed.

```qda
assume large:
  &tar == SERVER && <0>(9 < x) -> <#>(x == 9);

assert range by negative, zero, positive, large:
  &tar == MAIN -> <1>(1 <= y && y <= 3);
assert notPositive by negative, zero, positive, large:
  &tar == MAIN && <0.0>(x <= 0) -> <1>(y <= 2);
```

## Many cases, but not more than one of each matters

One part of each `||` is known, ...

```qda
assert known by negative, zero, positive, large, range, notPositive:
  [1](p && q) &&
    ([1]a0 || [1]b0) && [1]a0 &&
    ([1]a1 || [1]b1) && [1]a1 &&
    ([1]a2 || [1]b2) && [1]a2 &&
    ([1]a3 || [1]b3) && [1]a3 &&
    ([1]a4 || [1]b4) && [1]a4 &&
    ([1]a5 || [1]b5) && [1]a5 &&
    ([1]a6 || [1]b6) && [1]a6 &&
    ([1]a7 || [1]b7) && [1]a7 &&
    ([1]a8 || [1]b8) && [1]a8 &&
    ([1]a9 || [1]b9) && [1]a9
    -> [1]p;
```

... or is known to be false. Only the last `||` is a case distinction.

```qda
assert decided by range, notPositive:
  &tar == MAIN &&
    (<0>(x < 50) || <0>(x != 60)) && !<0>(x < 50) &&
    (<0>(x < 51) || <0>(x != 61)) && !<0>(x < 51) &&
    (<0>(x < 52) || <0>(x != 62)) && !<0>(x < 52) &&
    (<0>(x < 53) || <0>(x != 63)) && !<0>(x < 53) &&
    (<0>(x < 54) || <0>(x != 64)) && !<0>(x < 54) &&
    (<0>(x < 55) || <0>(x != 65)) && !<0>(x < 55) &&
    (<0>(x < 56) || <0>(x != 66)) && !<0>(x < 56) &&
    (<0>(x < 57) || <0>(x != 67)) && !<0>(x < 57) &&
    (<0>(x < 58) || <0>(x != 68)) && !<0>(x < 58) &&
    (<0>(x < 59) || <0>(x != 69)) && !<0>(x < 59) &&
    (<0>(5 < y) || <0>(7 < y)) -> <0>(3 < y);
```
