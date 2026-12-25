# The Loop Invariant Pattern for a Program

[`loop_pattern.qda.md`](../loop_pattern/loop_pattern.qda.md) at a loop of a program. The
formula is valid without a program, too.

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "../../basics/reuse/reuse.repeat";
```

A corollary of the pattern (Graetz 2025): what holds at the return of the next
iteration holds at the return of this one.

```qda
define Cor3 := [any*](<$.#>inv -> <#>inv);
```

Premise (5): each iteration keeps the invariant or returns with it.

```qda
define Keep := [any*](<0>inv -> <#>inv || <$.0>inv);
```

Premise (7): there is a last iteration.

```qda
define Last := [any*](<0>inv -> <$*>!(<$>TRUE));

assert pattern:
  &tar == LOOP -> ((<0>pre -> <$.0>inv) && Keep && (<0>pre && <$.#>inv -> <#>post)
    && Last && Cor3 -> <0>pre -> <#>post);
```
