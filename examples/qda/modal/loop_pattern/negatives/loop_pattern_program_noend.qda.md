# A Loop That May Run Forever

**Negative test:** [`loop_pattern_program.qda.md`](../loop_pattern_program.qda.md)
without (7): `LOOP` may run forever, with `inv` at each iteration, and never
reach its return.

References are those of [doc/qda/README.md](../../../../../doc/qda/README.md).

```qda
program "../../../features/reuse/reuse.repeat";
```

A corollary of the pattern (Graetz 2025): what holds at the return of the next
iteration holds at the return of this one.

```qda
define \Cor3(inv) := [any*](<$.#>inv -> <#>inv);
```

Premise (5): each iteration keeps the invariant or returns with it.

```qda
define \Keep(inv) := [any*](<0>inv -> <#>inv || <$.0>inv);

assert pattern:
  &tar == LOOP -> ((<0>pre -> <$.0>inv) && \Keep(inv) && (<0>pre && <$.#>inv -> <#>post)
    && \Cor3(inv) -> <0>pre -> <#>post);
```
