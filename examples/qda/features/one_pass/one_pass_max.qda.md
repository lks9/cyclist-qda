# One Pass of Bubble Sort: The Maximum

After one pass, the last element `a[8]` is the maximum. There is no contract
of `CSWAP`: symbolic execution runs through all 8 calls, with two cases each
(swapped or not). A long execution in one basic dependent assertion.

```qda
program "one_pass.repeat";

define \MaxAt(A, m, h) := forall k. (0 <= k && k < h -> A[k] <= A[m]);

assert passMax:
  &tar == PASS8 -> <#>\MaxAt(a, 8, 9);
```
