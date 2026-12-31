# A Loop That Never Ends

Invariants of a loop that never ends, proved by induction over the
iterations, without a variant.

```qda
program "endless.repeat";
```

The stock never becomes negative, at the start of every iteration.

```qda
assert stockNotNegative:
  &tar == MACHINE && <0>(0 <= stock) -> [$*.0](0 <= stock);
```

The stock never grows. So no request gets more tickets than there were at
the start: a bound on a call in the frames of the iterations (`[$*]`), not
only on their entries. `1.1` is the call of `HAND_OUT` in `HAND`. Helpers:
in an iteration, a hand-out gets at most the stock at its entry, and every
iteration is a frame of `MACHINE`.

```qda
assert stockNotIncreasing:
  &tar == MACHINE -> exists<0> start. [$*.0](stock <= @start stock);
assert_helper iterationLimit:
  &tar == MACHINE -> exists<0> entry. [1.1](<0>(count <= @entry stock));
assert_helper iterationsMachine:
  &tar == MACHINE -> [$*]&tar == MACHINE;
assert handOutLimit by stockNotIncreasing, iterationLimit, iterationsMachine:
  &tar == MACHINE -> exists<0> start. [$*][1.1](<0>(count <= @start stock));
```
