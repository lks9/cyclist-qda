# Wrong Assertions about Nested Calls

**Negative test:** wrong assertions about nested calls.

```qda
program "../nested_calls.repeat";
```

`DOWN` returns at line 0 for 0.

```qda
assert zeroNote:
  &tar == DOWN && <0>(1 <= n) -> <3*.1>(&tar == NOTE && <0>(m == 0));
```

The last call has `n == 0`.

```qda
assert allPositive:
  &tar == DOWN && <0>(1 <= n) -> [3*.0](1 <= n);
```
