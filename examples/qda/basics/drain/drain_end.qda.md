# Using the Proofs of Another File

What is proved in [`drain.qda.md`](drain.qda.md) is used here like an
assertion of this file: the variant `drainLess`, and the invariant
`drainKeep`.

```qda
program "drain.repeat";

use_proved "drain.qda.md";
```

The loop ends, by `drainLess`.

```qda
assert drainEnds by drainKeep, drainLess:
  \drainPre(a, b) -> <#>(a == 0 && b == 0);
```

Another invariant, which needs `0 <= a` from `drainKeep`.

```qda
assert sumPos by drainKeep, drainLess, drainEnds:
  \drainPre(a, b) && <0>(0 <= s) -> [$*.0](0 <= s);
```
