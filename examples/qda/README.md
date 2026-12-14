# Examples for `cyclist qda prove`

Dependent assertions (QDA formulas), in folders by topic, each with its
negative tests in `negative/`, and the examples of Chapter 10 of the thesis [3] (references as in
`src/qda/README.md`; for the use of generative AI, see
`src/qda/AI-DECLARATION.md`). The contracts of loops and
helper procedures are `assert_helper`: they are proved, but a file that
reads the example by `use_proved` gets only its other assertions. The
last line of a procedure is named by `$` or by its number, in the program as
in the assertions.

## Tutorial: start here (`tutorial/`)

Three small programs about a bank account, each with a new concept:

* `deposit.qda` (`deposit.repeat`): the entry (`<0>`) and the return (`<#>`)
* `withdraw.qda` (`withdraw.repeat`): values at the entry (`exists<0> old`),
  unknown code (`extern`), and a property of the whole execution (`[any*]`)
* `wallet.qda` (`wallet.repeat`): the contract of a loop, and
  a call inside each iteration (`<inner.any*>`); `pay_impl.repeat`
  implements the unknown code, to run the program

## Basics: small examples of the paper and the thesis (`basics/`)

* `mutual.qda` (`mutual.repeat`): mutual recursion; F and G call each
  other, and each assertion is proved with the other one at its call
* `pingpong.qda` (`pingpong.repeat`): two loops that call each other, with two
  contracts that need each other, as one assertion joined by `&&`
* `twice.qda` (`twice.repeat`): sorting twice; the second call does not
  change the array (the binder `mid` names the state between the calls)
* `min.qda` (`min.repeat`): Example 9 of [3], and an assertion about every
  state after the entry of MIN (`[any]`), by the branching rule `in-any-L`;
  a wrong variant of it is not proved; the contract of MIN by a
  conditional term (`c ? t : t'`)
* `max.qda` (`max.repeat`), `max_fixed.qda` (`max_fixed.repeat`): Example
  10 of [3], the buggy and the corrected program
* `foo.qda` (`foo.repeat`): foo of [2] (Listing 3, the assertions
  (1)-(3)): a loop with a break, two iterations, the contract of `print`
  inside it
* `unroll.qda` (`unroll.repeat`): a recursion with a loop without
  contract inside; `--unroll` limits the frames entered again per
  procedure (9 iterations of the loop, 2 recursive calls)
* `unknown.qda` (`unknown.repeat`): a call of unknown code (`extern`): after
  the call, it has returned, with the values at its return
* `nested_calls.qda` (`nested_calls.repeat`): what holds in all nested calls of
  a recursion, and what some of them reaches, for one and two recursive calls
* `reuse.qda` (`reuse.repeat`): what follows by logic and arithmetic from
  assertions before it, without the program; contracts that are joined in one
  assertion
* `cases.qda` (`cases.repeat`): contracts that cover all cases only together,
  and case distinctions that are not needed
* `copy.qda` (`copy.repeat`): what is known about the next iteration of a loop,
  together with the body of the loop
* `drain.qda`, `drain_end.qda` (`drain.repeat`): an invariant and a variant of
  a loop, and another file that reads and uses them
* `unroll_long.qda` (`unroll_long.repeat`): a loop without contract that
  is unrolled, 30 iterations

## Arithmetic and termination (`arith/`)

* `ackermann.qda` (`ackermann.repeat`): Ackermann's function through two
  procedures that call each other; termination by the lexicographic order
  on `(m, n)`, found from the variants `m` and `n` without an order given
* `lex_loops.qda` (`lex_loops.repeat`): two loops that call each other and end,
  with one assertion for both (`&tar == A || &tar == B -> ...`); different variants
  decrease on different paths
* `gcd.qda` (`gcd.repeat`): Euclid's algorithm by subtraction; the
  variant `a + b` is given (`gcdVar`), as the exit at `a == b` does not show it
* `gcd_helper.qda` (`gcd_helper.repeat`): the same as a recursion through
  a helper procedure without an assertion, which the recursion passes through
* `gcd_mod.qda` (`gcd_mod.repeat`): Euclid's algorithm by remainders
  (`a % b`) for integers of any sign (`abs`)
* `isqrt.qda` (`isqrt.repeat`): the integer square root by binary search,
  with `mid = (lo + hi) / 2` and products in the program

## Sorting and selection (`sorting/`)

* `insertion_sort.qda` (`insertion_sort.repeat`, the program of Fig. 1 of
  [1]): `contr SORT` and the assertions of Table 2 of [1]; SORT_LOOP and
  INSERT are tail-recursive and have contracts
* `selection_sort.qda` (`selection_sort.repeat`)
* `qsort.qda`, `qselect.qda` (`quick.repeat`): a contract of PART in four
  parts; QSORT is recursive
* `mergesort.qda` (`mergesort.repeat`): sortedness and frame of a
  recursive merge sort with a buffer; three loops (halving, merging,
  copying back) with a contract each, and a
  conditional with a conjunction in the merge step
* `bubble_sort.qda` (`bubble_sort.repeat`): sortedness and permutation of
  bubble sort; two nested loops (passes and bubbling) and a conditional
  swap in a third procedure; the contract of the bubbling loop names
  values of the loop of the passes (the binder `p`)
* `one_pass_max.qda` and `one_pass_perm.qda` (`one_pass.repeat`): one pass
  of bubble sort written out, 8 conditional swaps in a row: the maximum, by
  execution, and the permutation, from a contract of the swap
* `cmp_sort.qda` (`cmp_sort.repeat`): insertion sort by a comparison
  procedure CMP; the sort uses the contract of CMP (`cmpSpec`) at its
  calls, not its body

## Interactive programs: input and output by unknown code (`interactive/`)

* `cinema.qda` (`cinema.repeat`): Example 11 of [3]; input and output are
  calls of extern procedures (unknown code)
* `phone.qda` (`phone.repeat`): the phone example: if the number read is
  among the given ones, CONNECT is called with it, in some iteration of
  the loop (a diamond over the iterations, proved as a contract of the
  loop)
* `atm.qda` (`atm.repeat`): a cash machine that serves one customer per
  iteration without end: it reads the card, the bank (unknown code)
  checks the PIN with the card at most three times, the card is retained
  without a valid PIN or ejected before the money, the amount is paid
  out if the balance and the cash in the machine cover it and debited if
  paid out. Properties of the calls of unknown code and their order,
  with no contract of it assumed, for every customer (a frame of ATM):
  the bank checks the card, no money without a valid PIN for it, at most
  three attempts, no overdraft, the card first, the booking and no debit
  without money, the card out before the next customer; and over all
  customers, by induction over the iterations without a variant: the
  cash never becomes negative (an invariant at the entry of the
  iterations) and no customer gets more than the cash at the start (an
  invariant at their frames). One payout at most per customer, in rely
  form: if the unknown code never calls DISPENSE (in the antecedent, for
  each procedure of unknown code that the assertion reaches), then in an
  iteration of ATM and in all frames below it (`inner.any*`), every call
  of DISPENSE is the same; from contracts over all frames below a frame
  (`[any*]`, `forall[any*]`) of the procedures called, by the recursion
  scheme (the loop of the PIN too)
* `atm_live.qda` (`atm.repeat`): the machine serves the next customer if
  the unknown code returns (assumed): every iteration reaches its repeat
* `dice.qda` (`dice.repeat`): a dice game (as in [2], the assertions
  (8)-(10), and (6.8) of [3]): the prize is won iff some iteration of
  the loop rolled a 6, without a ghost array and without a loop
  invariant, with two contracts of the loop instead; the die reads
  arbitrary values (a local array never set), no contract is assumed

## Libraries: use_proved, callbacks, body specifications (`libraries/`)

* `adt_sort.qda` (`adt_sort.repeat`): a library procedure SORT,
  insertion sort by a comparison `extern CMP(a, i, j, c)` of the caller
  (unknown code), for an uninterpreted order `Ord` between integers
  (axioms: transitivity and totality), so the elements may be of any type.
  The contract `adtSortBody` is proved from the code of SORT under the
  hypothesis that its calls of CMP (the path `1.$*.1.$*.1`) satisfy
  `cmpSpec`, a comparison in `Ord`. The contracts of the loops are
  `assert_helper`. The contracts of a comparison and a sort are
  abbreviations (`CmpSpec`, `SortSpec`)
* `adt_sort_asc.qda`, `adt_sort_desc.qda` (`adt_sort_asc.repeat`,
  `adt_sort_desc.repeat`): clients of adt_sort with SORT unknown and an
  implementation of CMP each, for sorting in ascending and in descending
  order: they read `adtSortBody` by `use_proved "adt_sort.qda"`, define
  `Ord` (then the axioms are proof obligations), prove `cmpSpec` for their
  CMP (`cmpPost`), and from both the result of SORT
* `tree_count.qda` (`tree_count.repeat`): counting the nodes of a tree, a
  recursion through unknown code: the extern procedure CHILDREN may call
  COUNT back for the children of a node, as its body specification says
  (with a smaller height); the contract of CHILDREN then follows from it
  and the contract of COUNT
* `tree_count_impl.qda` (`tree_count_impl.repeat`): the body specification
  proved for an implementation of CHILDREN, and the recursion from it
  (`assert_helper`); `tree_count.qda` reads the body specification by
  `use_proved`, as `tree_count_siblings.qda` and `tree_count_visitors.qda`
  read theirs
* `tree_count_siblings.qda`, `tree_count_siblings_impl.qda`
  (`tree_count_siblings_impl.repeat`): the same where CHILDREN also calls
  itself back (for the remaining siblings)
* `tree_count_visitors.qda`, `tree_count_visitors_impl.qda`
  (`tree_count_visitors.repeat`, `tree_count_visitors_impl.repeat`): two
  procedures with body specifications in the recursion, CHILDREN and
  SIBLING
* `sum.qda` (`sum.repeat`): a program that uses a library procedure FOLD
  (unknown code), which calls its step function STEP back; FOLD is known
  by its body specification, which `fold.qda` (`fold.repeat`) proves for
  an implementation of FOLD with a loop (read by `use_proved`)
* `fold_range.qda` (`fold_range.repeat`): a library procedure FOLD_RANGE
  that calls the step function STEP of its caller for i = 0, ..., n-1 in
  a loop; its contracts have the hypothesis that its own calls of STEP
  (the path `1.$*.1`) increase the accumulator, and these calls have its
  bound n (`rangeBound`)
* `count_compositions.qda` (`count_compositions.repeat`): the number of
  compositions of n (ways to write n as an ordered sum of positive
  numbers) by FOLD_RANGE (unknown code, read by `use_proved`), whose
  STEP counts the compositions of i: a recursion through the library,
  which makes progress as i < n at the calls of STEP; no assumption but
  the library's proved assertions
* `sum_twice.qda` (`sum_twice.repeat`): a program that uses SUM as
  unknown code; it reads the contract of SUM from `sum.qda`, which reads
  the body specification of FOLD from `fold.qda` (`use_proved` in a file
  read by `use_proved`)

## Modal logic and PDL: formulas without a program (`modal/`)

Formulas about any states, proved by the cyclic prover alone, without symbolic
execution. Only `pattern_loop.qda` names a program.

* `modal.qda`: classical formulas of modal logic (K, duality, T and 4 for `1*`),
  and what holds as each letter leads to at most one state
* `pdl.qda`: the axioms of propositional dynamic logic, induction over
  several relations, laws of `*`, and the example of Das and Girlando
* `loop_pattern.qda`: the Basic Loop-Invariant Pattern, Theorem 1 of [2]
* `pattern_loop.qda`: the same at a loop of a program
* `ladner.qda`: a quantified Boolean formula as a modal formula (Ladner's
  reduction)
* `names.qda`: named states (`exists<1*> s.`) and values

## Negative tests

Each folder has its negative tests in `negative/` (wrong assertions and
buggy programs), described in its `negative/README.md`.

```
cyclist qda prove sorting/insertion_sort.qda            # prove the assertions
cyclist qda prove sorting/insertion_sort.qda --proofs   # and print the proofs
```
The expected results are in `benchmarks/qda/tests.txt`; `make -C benchmarks/qda`
checks them.
