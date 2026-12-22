# Formulas of Modal Logic

Classical formulas of modal logic, without a program. The numbers 1 and 2 are
the accessibility relations; `p` and `q` are propositions (variables that
count as true if they are not 0). In QDA each letter leads to at most one
state (a partial function), so `det` and `boxOr` hold, which do not in modal
logic K.

```qda
assert k:
  [1](p -> q) -> [1]p -> [1]q;
assert dual:
  <1>p <-> !([1]!p);
assert det:
  <1>p -> [1]p;
assert boxOr:
  [1](p || q) -> [1]p || [1]q;
```

Reflexive and transitive: the axioms T and 4 for `1*`.

```qda
assert axiomT:
  [1*]p -> p;
assert axiom4:
  [1*]p -> [1*][1*]p;
```
