# A Quantified Boolean Formula in Modal Logic

A quantified Boolean formula as a modal formula: Ladner's reduction, by which
modal logic K is PSPACE-hard (Ladner 1977; references in
[doc/qda/README.md](../../../../doc/qda/README.md)). The formula

```text
forall x1. exists x2. forall x3. exists x4. (x2 <-> x1) && (x4 <-> x3) && x3
```

is false (for `x3 = 0`). A state at depth `i` of a tree gives values to `x1`,
..., `xi`: the step 1 makes the next variable true, the step 2 false. Forall
needs both steps, exists one of them. The tree exists iff the formula is true,
so its negation is valid.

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
    && [1|2]((x2 <-> x1) && (x4 <-> x3) && x3)))));
```
