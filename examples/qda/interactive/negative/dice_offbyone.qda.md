# Dice Game: A Wrong Index in the Loop

**Negative test:** [`dice.qda.md`](../dice.qda.md) for a loop that marks a
roll dice at the index `dice - 1`
([`dice_offbyone.repeat`](dice_offbyone.repeat)): with rolls 1..6 the loop
never sets `seen[6]`, so `loopWin` and `gameWin` are not proved; `loopOnly`
and `loopInv` still hold.

```qda
program "dice_offbyone.repeat";
```

The loop or recursion that no assertion summarizes is unrolled: without this
limit, the search does not end.

```qda
options --unroll 5;
```

The contracts of the loop, both directions: `seen[6]` is set at the end iff it
was set at the entry or some iteration rolled a 6 (in line 2 of the iteration,
after the roll).

```qda
assert loopWin:
  &tar == ROLL_MULT_BUG -> exists<0> e.
    ((@e (seen[6] == 1) || <$*.2>(dice == 6)) -> <#>(seen[6] == 1));
```

The winning condition of Graetz 2025: the prize is won iff it was won before
or a 6 was rolled.

```qda
assert gameWin:
  &tar == GAME_BUG -> exists<0> e.
    ((@e (prize == 1) || <6.$*.2>(dice == 6)) <-> <#>(prize == 1));
```
