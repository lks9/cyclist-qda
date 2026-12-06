# Examples for `cyclist qda prove`

Dependent assertions (QDA formulas) about sorting and selection programs,
and the examples of Chapter 10 of the thesis [3] (references as in
`src/qda/README.md`; for the use of generative AI, see
`src/qda/AI-DECLARATION.md`):

* `insertion_sort.qda` (`insertion_sort.repeat`, the program of Fig. 1 of
  [1]): `contr SORT` and the assertions of Table 2 of [1]; SORT_LOOP and
  INSERT are tail-recursive (their invariants at `[2.$*.0]` and `[$*.0]`)
* `selection_sort.qda` (`selection_sort.repeat`)
* `qsort.qda`, `qselect.qda` (`quick.repeat`): a contract of PART in four
  parts; QSORT is recursive
* `mergesort.qda` (`mergesort.repeat`): sortedness and frame of a
  recursive merge sort with a buffer; three loops (halving, merging,
  copying back) with invariants anchored in their callers, and a
  conditional with a conjunction in the merge step
* `bubble_sort.qda` (`bubble_sort.repeat`): sortedness and permutation of
  bubble sort; two nested loops (passes and bubbling) and a conditional
  swap in a third procedure; the binder `p` names the entry of the
  bubbling loop
* `cmp_sort.qda` (`cmp_sort.repeat`): insertion sort by a comparison
  procedure CMP; the sort uses the contract of CMP (`cmpSpec`) at its
  calls, not its body
* `adt_sort.qda` (`adt_sort.repeat`): insertion sort by a comparison
  `extern CMP(a, i, j, c)` of `a[i]` and `a[j]` (unknown code), for an
  uninterpreted order `Le` between integers (axioms: transitivity and
  totality); CMP is only known by an assumed contract (`cmpSpec`) about
  its parameters, so the elements may be of any type
* `mutual.qda` (`mutual.repeat`): mutual recursion; F and G call each
  other, and each assertion is proved with the other one at its call
* `ackermann.qda` (`ackermann.repeat`): Ackermann's function through two
  procedures that call each other; termination by the lexicographic order
  on `(m, n)`, found from the threads `m` and `n` without an order given
* `gcd.qda` (`gcd.repeat`): Euclid's algorithm by subtraction; no variant
  is given: per path through the loop body `a` or `b` decreases
* `gcd_helper.qda` (`gcd_helper.repeat`): the same as a recursion through
  a helper procedure without an assertion, which the search passes through
* `twice.qda` (`twice.repeat`): sorting twice; the second call does not
  change the array (the binder `mid` names the state between the calls)
* `min.qda` (`min.repeat`): Example 9 of [3], and an assertion about every
  state after the entry of MIN (`[any]`), by the branching rule `in-any-L`;
  a wrong variant of it is not proved
* `max.qda` (`max.repeat`), `max_fixed.qda` (`max_fixed.repeat`): Example
  10 of [3], the buggy and the corrected program
* `cinema.qda` (`cinema.repeat`): Example 11 of [3]; input and output are
  calls of extern procedures (unknown code)
* `negative/`: wrong assertions and buggy programs

```
cyclist qda prove insertion_sort.qda        # prove the assertions
cyclist qda prove insertion_sort.qda -p     # and print the derivations
```

The expected results are in `benchmarks/qda/tests.txt`; `make -C benchmarks/qda`
checks them.
