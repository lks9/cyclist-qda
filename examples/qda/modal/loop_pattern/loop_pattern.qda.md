# The Loop Invariant Pattern

The Basic Loop-Invariant Pattern of Graetz 2025, for `i = 1`, as a formula of
PDL without a program: `pre`, `inv` and `post` are any propositions. What the
program has to satisfy are its premises (4)-(7).

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

A corollary of the pattern: what holds at the return of the next iteration
holds at the return of this one.

```qda
define \Cor3(inv) := [any*](<$.#>inv -> <#>inv);
```

Premise (5): each iteration keeps the invariant or returns with it.

```qda
define \Keep(inv) := [any*](<0>inv -> <#>inv || <$.0>inv);
```

Premise (7): there is a last iteration.

```qda
define \Last(inv) := [any*](<0>inv -> <$*>!(<$>TRUE));
```

The return of any iteration is that of the loop.

```qda
assert anyReturn:
  <$*.#>inv && \Cor3(inv) -> <#>inv;
```

The loop ends with its invariant.

```qda
assert loopPart:
  \Keep(inv) && \Last(inv) && \Cor3(inv) -> <0>inv -> <#>inv;
```

The caller: premises (4) and (6).

```qda
assert callPart:
  (<0>pre -> <1.0>inv) && [1](<0>inv -> <#>inv)
    && (<0>pre && <1.#>inv -> <#>post) -> <0>pre -> <#>post;

assert pattern:
  (<0>pre -> <1.0>inv) && \Keep(inv) && (<0>pre && <1.#>inv -> <#>post)
    && \Last(inv) && \Cor3(inv) -> <0>pre -> <#>post;
```
