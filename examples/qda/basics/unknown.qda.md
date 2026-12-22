# A Call of Unknown Code

How many lines `SERVER` has is not known, but its return state `0.#` is the
one by which `CLIENT` gets to its next line, the end (1).

```qda
program "unknown.repeat";
```

If `CLIENT` gets past the call, `SERVER` has returned.

```qda
assert returned:
  &tar == CLIENT && <1>TRUE -> <0.#>TRUE;
```

Then, `x` has the value that it had there (a reference parameter).

```qda
assert sameValue:
  &tar == CLIENT && <1>TRUE -> exists<0.#> r. [1](x == @r x);
```

What holds at each return of `SERVER` holds after the call.

```qda
assert after by returned, sameValue:
  &tar == CLIENT && [0.#](0 < x) -> [1](0 < x);
```

True in every program, by logic alone: `0.$.1` is one of the paths `0.$*.1`.

```qda
assert second by returned, sameValue:
  &tar == CLIENT && [0.$*.1](0 < x) -> [0.$.1](0 < x);
```
