# A Dice Game

A dice game ([`dice.repeat`](dice.repeat)), as in Graetz 2025: the winning
condition speaks about the values rolled in the iterations of a loop
(`<6.$*.2>(dice == 6)`), which a contract of `GAME` alone cannot mention
without a ghost array of the rolls. It is proved from two contracts of the
loop, `loopWin` and `loopOnly` (new here), with the variant count; the loop
invariant there (`loopInv`) gives only the direction "a 6 was rolled => won".
Unlike there, the die is code: no contract of an unknown `roll_dice` nor of a
bounds check is assumed.

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "dice.repeat";
```

A roll shows one of 1..6, whatever the values of rand.

```qda
assert_helper onceRange:
  &tar == ROLL_ONCE -> <#>(1 <= dice && dice <= 6);
```

The loop invariant of the paper: a set `seen[6]` stays set until the next
iteration or the return.

```qda
assert_helper loopInv by onceRange:
  &tar == ROLL_MULT && <0>(seen[6] == 1) -> <# | $.0>(seen[6] == 1);
```

An iteration rolls once: a frame of `ROLL_ONCE` below it is the call in its
line 1 (roll, a nominal).

```qda
assert_helper oneRoll by onceRange, loopInv:
  &tar == ROLL_MULT -> forall[1] roll. [any](&tar == ROLL_ONCE -> &state == roll);
```

The loop ends for every count (the variant count).

```qda
assert_helper loopEnd by onceRange, loopInv, oneRoll:
  &tar == ROLL_MULT -> <#>TRUE;
```

The contracts of the loop, both directions: `seen[6]` is set at the end iff it
was set at the entry or some iteration rolled a 6 (in line 2 of the iteration,
after the roll).

```qda
assert_helper loopWin by onceRange, loopInv, oneRoll, loopEnd:
  &tar == ROLL_MULT -> exists<0> e.
    ((@e (seen[6] == 1) || <$*.2>(dice == 6)) -> <#>(seen[6] == 1));
assert_helper loopOnly by onceRange, loopInv, oneRoll, loopEnd, loopWin:
  &tar == ROLL_MULT -> exists<0> e.
    (<#>(seen[6] == 1) -> (@e (seen[6] == 1) || <$*.2>(dice == 6)));
```

The winning condition of the paper: the prize is won iff it was won before or
a 6 was rolled.

```qda
assert gameWin by onceRange, loopInv, oneRoll, loopEnd, loopWin, loopOnly:
  &tar == GAME -> exists<0> e.
    ((@e (prize == 1) || <6.$*.2>(dice == 6)) <-> <#>(prize == 1));
```
