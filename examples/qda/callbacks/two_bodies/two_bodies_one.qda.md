# One Body of `A`

The body of `A` in `two_bodies_one.repeat` sets `x` to 1.

```qda
program "two_bodies_one.repeat";

assert setOne:
  &tar == A -> <#>(x == 1);
```
