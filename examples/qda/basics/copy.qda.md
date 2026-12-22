# A Copied Variable in a Loop

What is known about the next iteration of a loop, together with its body.

```qda
program "copy.repeat";
```

`y = x` in the body: what is known about `x` also holds for `y`.

```qda
assume smaller:
  &tar == COPY -> exists<0> e. [$.0](x < @e x && y <= 9);
assert copySmaller by smaller:
  &tar == COPY && <0>(x == 3) -> [$.0](y < 3);

assume fromThree:
  &tar == COPY && <0>(x == 3) -> [$.0](1 <= x);
assert copyFromThree by smaller, copySmaller, fromThree:
  &tar == COPY && <0>(x == 3) -> [$.0](1 <= y);
```
