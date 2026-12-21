# Assertions That Follow from Others

Assertions that follow from those before them. The code of `SERVER` is not
known, so the program alone does not prove them.

```qda
program "reuse.repeat";
```

A part of a contract.

```qda
assume serverPost: &tar == SERVER -> <#>(0 < x && 0 < y);
assert positive: &tar == SERVER -> <#>(0 < x);
```

With arithmetic about the values at the return, or at the entry.

```qda
assert notNegative: &tar == SERVER -> <#>(0 <= x);
assume ordered: &tar == SERVER -> [#](y < x);
assert both: &tar == SERVER -> <#>(1 < x);
assume fromZero: &tar == SERVER && <0>(0 <= y) -> <#>(x == 3);
assert fromOne: &tar == SERVER && <0>(0 < y) -> <#>(x == 3);
```

The values contradict each other: such a call does not exist.

```qda
assert noCall: &tar == SERVER && <#>(y < 0) -> <1>(0 == 0);
```

Iterations, from an invariant.

```qda
assume loopInv: &tar == LOOP && <0>(0 <= x) -> [$*.0](0 <= x);
assert nextPositive: &tar == LOOP && <0>(0 <= x) -> [$.0](0 <= x);
assert nextArith: &tar == LOOP && <0>(0 < x) -> [$.0](0 - 1 < x);
assert fifth: &tar == LOOP && <0>(0 <= x) -> [$.$.$.$.$.0](0 <= x);
```

The same for the returns of `SERVER`, and for some iteration.

```qda
assume loopReturn: &tar == LOOP -> [$*.0.#](y == 1);
assert lastReturn: &tar == LOOP -> [$.$*.0.#](y == 1);
assert returnArith: &tar == LOOP -> [$*.0.#](0 < y);
assume loopSome: &tar == LOOP -> <$*.0.#>(x == 3 && y == 1);
assert someReturn: &tar == LOOP -> <$*.0.#>(x == 3);
assert someArith: &tar == LOOP -> <$*.0.#>(y < x);
```

Nothing before is needed; `<1>` at the state 0 is opened only once.

```qda
assert boxOnce: &tar == MAIN && [0]<1>(x <= 5) -> <0.1>(x <= 6);
```

Two contracts in one assertion; `USE` needs that of `EVEN`.

```qda
assert evenOdd: (&tar == EVEN || &tar == ODD) && <0>(0 <= n) -> exists<0> e. <#>(r == @e r);
assert useEven: &tar == USE && <0>(0 <= n) -> exists<0> e. <1>(r == @e r);
```

No procedure is named: at every frame.

```qda
assume small: [any*](&tar == SERVER -> <#>(x < 10));
assert callServer: &tar == MAIN -> <1>(x < 10);
assert ownFrame: &tar == SERVER -> <#>(x <= 10);
```
