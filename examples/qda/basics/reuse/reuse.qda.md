# Assertions That Follow from Others

Assertions that follow from those before them. The code of `SERVER` is not
known, so the program alone does not prove them.

```qda
program "reuse.repeat";
```

A part of a contract.

```qda
assume serverPost:
  &tar == SERVER -> <#>(0 < x && 0 < y);
assert positive by serverPost:
  &tar == SERVER -> <#>(0 < x);
```

With arithmetic about the values at the return, or at the entry.

```qda
assert notNegative by serverPost:
  &tar == SERVER -> <#>(0 <= x);
assume ordered:
  &tar == SERVER -> [#](y < x);
assert both by serverPost, ordered:
  &tar == SERVER -> <#>(1 < x);
assume fromZero:
  &tar == SERVER && <0>(0 <= y) -> <#>(x == 3);
assert fromOne by serverPost, ordered, fromZero:
  &tar == SERVER && <0>(0 < y) -> <#>(x == 3);
```

The values contradict each other: such a call does not exist.

```qda
assert noCall by serverPost, ordered, fromZero:
  &tar == SERVER && <#>(y < 0) -> <1>(0 == 0);
```

Iterations, from an invariant.

```qda
assume loopInv:
  &tar == LOOP && <0>(0 <= x) -> [$*.0](0 <= x);
assert nextPositive by loopInv:
  &tar == LOOP && <0>(0 <= x) -> [$.0](0 <= x);
assert nextArith by loopInv:
  &tar == LOOP && <0>(0 < x) -> [$.0](0 - 1 < x);
assert fifth by loopInv:
  &tar == LOOP && <0>(0 <= x) -> [$.$.$.$.$.0](0 <= x);
```

The same for the returns of `SERVER`, and for some iteration.

```qda
assume loopReturn:
  &tar == LOOP -> [$*.0.#](y == 1);
assert lastReturn by loopInv, loopReturn:
  &tar == LOOP -> [$.$*.0.#](y == 1);
assert returnArith by loopInv, loopReturn:
  &tar == LOOP -> [$*.0.#](0 < y);
assume loopSome:
  &tar == LOOP -> <$*.0.#>(x == 3 && y == 1);
assert someReturn by loopInv, loopReturn, loopSome:
  &tar == LOOP -> <$*.0.#>(x == 3);
assert someArith by loopInv, loopReturn, loopSome:
  &tar == LOOP -> <$*.0.#>(y < x);
```

Nothing before is needed; `<1>` at the state 0 is opened only once.

```qda
assert boxOnce by serverPost, positive, notNegative, ordered, both, fromZero, fromOne, noCall:
  &tar == MAIN && [0]<1>(x <= 5) -> <0.1>(x <= 6);
```

Two contracts in one assertion; `USE` needs that of `EVEN`.

```qda
assert evenOdd:
  (&tar == EVEN || &tar == ODD) && <0>(0 <= n) -> exists<0> e. <#>(r == @e r);
assert useEven by evenOdd:
  &tar == USE && <0>(0 <= n) -> exists<0> e. <1>(r == @e r);
```

No procedure is named: at every frame.

```qda
assume small:
  [any*](&tar == SERVER -> <#>(x < 10));
assert callServer by serverPost, positive, notNegative, ordered, both, fromZero, fromOne, noCall,
    small:
  &tar == MAIN -> <1>(x < 10);
assert ownFrame by serverPost, ordered, fromZero, small:
  &tar == SERVER -> <#>(x <= 10);
```

What follows by logic is used like any other assertion, also as the
contract of a call.

```qda
assert smallEleven by small:
  [any*](&tar == SERVER -> <#>(x < 11));
assert callEleven by smallEleven:
  &tar == MAIN -> <1>(x < 11);
```

An assertion holds at every frame, so at every frame below one, too
(`[any*]`): for one about a procedure, at the frames of the procedure, and
for one that names none, at every state.

```qda
assert positiveBelow by positive:
  [any*](&tar == SERVER -> <#>(0 < x));
assume entryBound:
  <0>TRUE -> <0>(x < 100);
assert entryBelow by entryBound:
  [any*](<0>TRUE -> <0>(x < 100));
```
