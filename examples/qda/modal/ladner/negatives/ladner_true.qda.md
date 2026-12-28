# A True Quantified Boolean Formula

**Negative test:** [`ladner.qda.md`](../ladner.qda.md) without the last
conjunct `x3`. Then the formula

```text
forall x1. exists x2. forall x3. exists x4. (x2 <-> x1) && (x4 <-> x3)
```

is true (`x2 = x1`, `x4 = x3`), the tree exists, and its negation is not
valid.

```qda
define \Forall := <1>TRUE && <2>TRUE;
define \Exists := <1>TRUE || <2>TRUE;
define \Keep1(x1) := (x1 -> [1|2]x1) && (!x1 -> [1|2]!x1);
define \Keep2(x2) := (x2 -> [1|2]x2) && (!x2 -> [1|2]!x2);
define \Keep3(x3) := (x3 -> [1|2]x3) && (!x3 -> [1|2]!x3);

assert noTree:
  !(\Forall && [1]x1 && [2]!x1
    && [1|2](\Exists && [1]x2 && [2]!x2 && \Keep1(x1)
    && [1|2](\Forall && [1]x3 && [2]!x3 && \Keep1(x1) && \Keep2(x2)
    && [1|2](\Exists && [1]x4 && [2]!x4 && \Keep1(x1) && \Keep2(x2) && \Keep3(x3)
    && [1|2]((x2 <-> x1) && (x4 <-> x3))))));
```
