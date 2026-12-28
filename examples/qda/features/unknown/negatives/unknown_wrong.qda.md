# Wrong Assertions about Unknown Code

**Negative test:** wrong assertions about a call of unknown code.

```qda
program "../unknown.repeat";
```

`SERVER` may never return.

```qda
assert returns:
  &tar == CLIENT && <0>TRUE -> <0.#>TRUE;
```

`SERVER` may return without a repeat.

```qda
assert repeats:
  &tar == CLIENT && <1>TRUE -> <0.$>TRUE;
```

`SERVER` may change `x`.

```qda
assert unchanged:
  &tar == CLIENT -> exists<0> e. [1](x == @e x);
```

The first iteration is not among the later ones.

```qda
assert first:
  &tar == CLIENT && [0.$.$*.1](0 < x) -> [0.1](0 < x);
```
