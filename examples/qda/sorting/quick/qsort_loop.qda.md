# Quicksort with a Recursion That Does Not End

Quicksort (Lomuto partitioning) with dependent assertions.

A contract of the helper `PART` (four parts), whose loop `PLOOP` (called in
line 4) has an invariant anchored in `PART`. `STEP` and `SWAP` are loop-free
and executed. `QSORT` is recursive: its assertions are used at the recursive
calls, with a generated variant.

```qda
program "qsort_loop.repeat";
```

Loops and recursions that no hypothesis summarizes are unrolled, each up to
`--unroll` frames; the unrolled code branches at every if, so a small limit
keeps this failing search short.

```qda
options --unroll 5;

define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \Down(l, a, old) := forall k. (k < l -> a[k] == @old (a[k]));
define \Up(h, a, old)   := forall k. (h <= k -> a[k] == @old (a[k]));

define \LoKept(old, lo, hi, a) :=
    (forall k. (@old lo <= k && k < @old hi -> @old (a[lo - 1]) <= @old (a[k])))
                 -> (forall k. (@old lo <= k && k < @old hi -> a[@old lo - 1] <= a[k]));
define \HiKept(old, lo, hi, a) :=
    (forall k. (@old lo <= k && k < @old hi -> @old (a[k]) <= @old (a[hi])))
                 -> (forall k. (@old lo <= k && k < @old hi -> a[k] <= a[@old hi]));
define \qsPre(lo, hi) :=   &tar == QSORT_BUG && <0>(0 <= lo && lo <= hi);
```

Kept bounds and frames (recursive).

```qda
assert qsKept:
  \qsPre(lo, hi) -> exists<0> old.
    <#>(\Down(@old lo, a, old) && \Up(@old hi, a, old)
        && \LoKept(old, lo, hi, a) && \HiKept(old, lo, hi, a));
```

Sortedness and permutation (recursive; uses `qsKept` at the recursive calls).

```qda
assert qsSort:
  \qsPre(lo, hi) -> exists<0> old.
    <#>(\Sorted(a, @old lo, @old hi) && Perm(a, @old a, 0, @old hi)
        && \Down(@old lo, a, old) && \Up(@old hi, a, old) && Perm(a, @old a, @old lo, @old hi));
```
