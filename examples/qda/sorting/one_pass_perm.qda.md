# One Pass of Bubble Sort: The Permutation

One pass permutes the array. `CSWAP` has a contract, so its calls are not
executed: the permutation of the pass follows from the 8 permutations of the
calls, a chain of 9 arrays (Trans and Ext of `Perm`).

```qda
program "one_pass.repeat";

assert swapPerm:
  &tar == CSWAP && <0>(1 <= j) -> exists<0> old.
    <#>(Perm(a, @old a, 0, @old j + 1) && forall k. (@old j < k -> a[k] == @old (a[k])));

assert passPerm by swapPerm:
  &tar == PASS8 -> exists<0> old. <#>Perm(a, @old a, 0, 9);
```
