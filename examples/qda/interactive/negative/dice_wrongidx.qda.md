# Dice Game: A Wrong Winning Condition

**Negative test:** [`dice.qda.md`](../dice.qda.md) for a game that wins on
`seen[5]` ([`dice_wrongidx.repeat`](dice_wrongidx.repeat)): the loop is
unchanged, `gameWin` is not proved.

```qda
program "dice_wrongidx.repeat";
```

The loop or recursion that no assertion summarizes is unrolled: without this
limit, the search does not end.

```qda
options --unroll 5;
```

The winning condition of Graetz 2025: the prize is won iff it was won before
or a 6 was rolled.

```qda
assert gameWin:
  &tar == GAME_BUG -> exists<0> e.
    ((@e (prize == 1) || <6.$*.2>(dice == 6)) <-> <#>(prize == 1));
```
