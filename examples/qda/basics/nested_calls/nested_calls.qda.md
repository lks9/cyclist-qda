# Paths of Nested Calls

Paths with a star are not only about the iterations of a loop (`$*`), but also
about nested calls: `3*` is any number of calls at line 3, each in the frame
of the one before.

```qda
program "nested_calls.repeat";
```

Some nested call reaches line 1 with 1.

```qda
assert lastNote:
  &tar == DOWN && <0>(1 <= n) -> <3*.1>(&tar == NOTE && <0>(m == 1));
```

All nested calls: an invariant.

```qda
assert notBelowZero by lastNote:
  &tar == DOWN && <0>(0 <= n) -> [3*.0](0 <= n);
assert keepsX by lastNote:
  &tar == DOWN -> exists<0> e. [3*.0](x == @e x);
```

The same for a tree of calls.

```qda
assert someLeaf:
  &tar == TREE && <0>(0 <= n) -> <(2 | 3)*.0>(n == 0);
assert allBelow by someLeaf:
  &tar == TREE && <0>(0 <= n) -> [(2 | 3)*.0](0 <= n);
```
