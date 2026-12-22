# Formulas of Modal Logic That Are Not Valid

**Negative test:** formulas of modal logic and PDL that are not valid, each
with a countermodel (the formula is false at the state `s`).

`s` has no next state.

```qda
assert axiomD:
  [1]p -> <1>p;
```

`p` is false at `s`, and the step 1 leads nowhere.

```qda
assert axiomT:
  [1]p -> p;
```

`s -1-> t -1-> u`, `p` only at `t`.

```qda
assert axiom4:
  [1]p -> [1][1]p;
```

Loeb: the step 1 leads from `s` to `s`, and `p` is false.

```qda
assert loeb:
  [1]([1]p -> p) -> [1]p;
```

`s -1-> t`, `s -2-> u`; `p` only at `t`, `q` only at `u`.

```qda
assert boxOr:
  [1|2](p || q) -> [1|2]p || [1|2]q;
```

`s -1-> t -1-> u`, `p` at `s` and `t`: the step holds at `s` only.

```qda
assert ind:
  p && (p -> [1]p) -> [1*]p;
```

`p` at `s`, not at the next state by 2.

```qda
assert other:
  [1*]p -> [2]p;
```

`s -1-> t`, `p` only at `s`: nothing is said about odd steps.

```qda
assert even:
  [(1.1)*]p -> [1*]p;
```

`s -1-> t`, `p` only at `s`, `q` only at `t`.

```qda
assert diaAnd:
  <1*>p && <1*>q -> <1*>(p && q);
```

The step 1 leads from `s` to `s`, and `p` is true: it never ends.

```qda
assert ends:
  p && [1*](p -> <1>p) -> <1*>!p;
```

`s -2-> t -1-> u`, `p` only at `u`.

```qda
assert order:
  <(1|2)*>p -> <1*.2*>p;
```

McKinsey: `s -1-> t -1-> s`, `p` only at `s`.

```qda
assert mcKinsey:
  [1*]<1*>p -> <1*>[1*]p;
```
