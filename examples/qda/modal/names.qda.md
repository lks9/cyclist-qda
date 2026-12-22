# Named States

Named states without a program: `exists<r> e`, `forall[r] e` name a state, and
`@e x` is the value of `x` there.

```qda
assert rename:
  exists<1*> s. <2>(x == @s x) -> exists<1*> t. <2>(x == @t x);
```

Induction: `x` stays what it was at the state `e`.

```qda
assert nameInd:
  <0>TRUE -> exists<0> e.
    ([1*]([0](x == @e x) -> [1.0](x == @e x)) -> [1*.0](x == @e x));
```

With values: even and odd steps.

```qda
assert evenOdd:
  [(1.1)*](x == 0) && [1.(1.1)*](x == 1) -> [1*](x == 0 || x == 1);
```
