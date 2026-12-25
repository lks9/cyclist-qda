# Formulas of Propositional Dynamic Logic

Standard formulas of propositional dynamic logic (PDL), without a program. The
assertions about `*` need induction. The works cited are listed in
[doc/qda/README.md](../../../../doc/qda/README.md).

## The axioms of PDL

```qda
assert comp:
  <1.2>p <-> <1><2>p;
assert choice:
  <1|2>p <-> <1>p || <2>p;
assert star:
  [1*]p <-> p && [1][1*]p;
assert dia:
  <1*>p <-> p || <1><1*>p;
```

The induction axiom of PDL (Segerberg 1977).

```qda
assert ind:
  p && [1*](p -> [1]p) -> [1*]p;
```

## Induction over other relations

```qda
assert ind2:
  p && [(1|2)*](p -> [1|2]p) -> [(1|2)*]p;
assert indAny:
  p && [any*](p -> [any]p) -> [any*]p;
```

Two steps at once.

```qda
assert two:
  p && [(1.1)*](p -> [1.1]p) -> [(1.1)*]p;
assert twoBase:
  p && [1]p && [1*](p -> [1][1]p) -> [1*]p;
assert twoMix:
  p && q && [(1.1)*](p && q -> [1]q && [1.1](p && q)) -> [1*]q;
```

## Consequences

```qda
assert kstar:
  [1*](p -> q) -> [1*]p -> [1*]q;
assert starstar:
  [1**]p <-> [1*]p;
```

The first state with `p` is the start, or comes after a state without `p`.

```qda
assert diaInd:
  <1*>p -> p || <1*>(!p && <1>p);
assert swap:
  [(1.2)*.1]p <-> [1.(2.1)*]p;
assert denest:
  <(1|2)*>p <-> <1*.(2.1*)*>p;
```

`<(aa|aba)+>p -> <a+((ba+)+|a)>p` for `a = 1`, `b = 2`: a valid formula
without a cut-free cyclic proof in the system TCG (Das and Girlando 2022).

```qda
assert dasGirlando:
  <(1.1|1.2.1).(1.1|1.2.1)*>p -> <1.1*.((2.1.1*).(2.1.1*)*|1)>p;
```
