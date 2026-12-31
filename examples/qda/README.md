# Examples for `cyclist qda prove`

Dependent assertions (QDA formulas), in folders by topic, one folder per
example with its negative tests in a subfolder `negatives/` (see [Negative
tests](#negative-tests)). References are as in `doc/qda/README.md`; for the
use of generative AI, see `doc/qda/AI-DECLARATION.md`. An assertion uses the
earlier assumptions and assertions it names after `by`, and a file that reads
an example by `use_proved` gets those it names. `assert_helper` marks an
assertion that is there only for the proof of the main ones. The input files
are Markdown texts with the formulas in code blocks
(`doc/qda/specification.md`). A `repeat` runs in the state `$` of its frame.

## Tutorial: start here (`tutorial/`)

Three small programs about a bank account, each with a new concept:

* `deposit/`: `deposit.qda.md` (`deposit.repeat`): the entry (`<0>`) and the
  return (`<#>`)
* `withdraw/`: `withdraw.qda.md` (`withdraw.repeat`): values at the entry
  (`exists<0> old`), unknown code (`extern`), and a property of the whole
  execution (`[any*]`)
* `wallet/`: `wallet.qda.md` (`wallet.repeat`): the contract of a loop, and a
  call inside each iteration (`<inner.any*>`); `pay_impl.qda.md`
  (`pay_impl.repeat`) implements the unknown code and proves the contract
  that `wallet.qda.md` assumes of it, to link and run the program

## Simple programs: mostly from the papers (`simple_programs/`)

* `min/`: `min.qda.md` (`min.repeat`): from Grätz, Hähnle and Bubel 2022, and
  an assertion about every state after the entry of MIN (`[any]`), by the
  branching rule `in-any-L`; a wrong variant of it is not proved; the contract
  of MIN by a conditional term (`c ? t : t'`)
* `max/`: `max_fixed.qda.md` (`max_fixed.repeat`): from Grätz, Hähnle and
  Bubel 2022, the corrected program; the buggy one is the negative test
  `negatives/max.qda.md` (`negatives/max.repeat`)
* `foo/`: `foo.qda.md` (`foo.repeat`): foo of Grätz 2025: a loop with a break,
  two iterations, the contract of `print` inside it
* `twice/`: `twice.qda.md` (`twice.repeat`): sorting twice; the second call
  does not change the array (the binder `mid` names the state between the
  calls)

## Features: one feature of the logic or the prover each (`features/`)

* `mutual/`: `mutual.qda.md` (`mutual.repeat`): mutual recursion; F and G call
  each other, and each assertion is proved with the other one at its call
* `pingpong/`: `pingpong.qda.md` (`pingpong.repeat`): two loops that call each
  other, with two contracts that need each other, as one assertion joined by
  `&&`
* `unknown/`: `unknown.qda.md` (`unknown.repeat`): a call of unknown code
  (`extern`): after the call, it has returned, with the values at its return
* `nested_calls/`: `nested_calls.qda.md` (`nested_calls.repeat`): what holds
  in all nested calls of a recursion, and what some of them reaches, for one
  and two recursive calls
* `reuse/`: `reuse.qda.md` (`reuse.repeat`): what follows by logic and
  arithmetic from assertions before it, without the program; contracts that
  are joined in one assertion; an assertion at every frame below (`[any*]`)
* `cases/`: `cases.qda.md` (`cases.repeat`): contracts that cover all cases
  only together, and case distinctions that are not needed
* `copy/`: `copy.qda.md` (`copy.repeat`): what is known about the next
  iteration of a loop, together with the body of the loop
* `endless/`: `endless.qda.md` (`endless.repeat`): invariants of a loop
  that never ends, by induction over the iterations without a variant, and
  a bound on a call in the frames of all iterations (`[$*]`)
* `unroll/`: `unroll.qda.md` (`unroll.repeat`): a recursion with a loop
  without contract inside; `--unroll` limits the frames entered again per
  procedure (9 iterations of the loop, 2 recursive calls); and
  `unroll_long.qda.md` (`unroll_long.repeat`): a loop without contract that
  is unrolled, 30 iterations
* `drain/`: `drain.qda.md`, `drain_end.qda.md` (`drain.repeat`): an invariant
  and a variant of a loop, and another file that reads and uses them by
  `use_proved`
* `one_pass/`: `one_pass_max.qda.md` and `one_pass_perm.qda.md`
  (`one_pass.repeat`): one pass of bubble sort written out, 8 conditional
  swaps in a row: the maximum, by execution, and the permutation, from a
  contract of the swap

## Arithmetic and termination (`arith/`)

* `ackermann/`: `ackermann.qda.md` (`ackermann.repeat`): Ackermann's function
  through two procedures that call each other; termination by the
  lexicographic order on `(m, n)`, found from the variants `m` and `n` without
  an order given
* `lex_loops/`: `lex_loops.qda.md` (`lex_loops.repeat`): two loops that call
  each other and end, with one assertion for both (`&tar == A || &tar == B ->
  ...`); different variants decrease on different paths
* `gcd/`: `gcd.qda.md` (`gcd.repeat`): Euclid's algorithm by subtraction; the
  variant `a + b` is given (`gcdVar`), as the exit at `a == b` does not show
  it. `gcd_helper.qda.md` (`gcd_helper.repeat`): the same as a recursion
  through a helper procedure without an assertion, which the recursion passes
  through. `gcd_mod.qda.md` (`gcd_mod.repeat`): Euclid's algorithm by
  remainders (`a % b`) for integers of any sign (`abs`)
* `isqrt/`: `isqrt.qda.md` (`isqrt.repeat`): the integer square root by binary
  search, with `mid = (lo + hi) / 2` and products in the program

## Sorting and selection (`sorting/`)

* `insertion_sort/`: `insertion_sort.qda.md` (`insertion_sort.repeat`): the
  contract of SORT, proved from the contracts of the loops LOOP and INSERT,
  as in Grätz 2027
* `selection_sort/`: `selection_sort.qda.md` (`selection_sort.repeat`)
* `quick/`: `qsort.qda.md` (`quick.repeat`): quicksort with Lomuto
  partitioning, by a recursive QSORT; `qselect.qda.md`: quickselect on the
  same program, a loop that ends with the `k`-th smallest element at position
  `k` (`qselPost`); both use a contract of the partitioning PART in four parts
* `mergesort/`: `mergesort.qda.md` (`mergesort.repeat`): sortedness and frame
  of a recursive merge sort with a buffer; three loops (halving, merging,
  copying back) with a contract each, and a conditional with a conjunction in
  the merge step
* `bubble_sort/`: `bubble_sort.qda.md` (`bubble_sort.repeat`): sortedness and
  permutation of bubble sort; two nested loops (passes and bubbling) and a
  conditional swap in a third procedure; the contract of the bubbling loop
  names values of the loop of the passes (the binder `p`)

## Interactive programs: input and output by unknown code (`interactive/`)

* `cinema/`: `cinema.qda.md` (`cinema.repeat`): from Grätz, Hähnle and Bubel
  2022; input and output are calls of extern procedures (unknown code)
* `phone/`: `phone.qda.md` (`phone.repeat`): the phone example: if the number
  read is among the given ones, CONNECT is called with it, in some iteration
  of the loop (a diamond over the iterations, proved as a contract of the
  loop)
* `atm/`: `atm.qda.md` (`atm.repeat`): the security requirements of a cash
  machine, from the sources of the card industry (PCI), Visa, Mastercard,
  EMV and others: the PIN block on its way to the bank, the journal, the
  withdrawal, the screen and the receipt, nothing left for the next
  customer, and every customer served if the calls return
* `dice/`: `dice.qda.md` (`dice.repeat`): a dice game (as in Grätz 2025): the
  prize is won iff some iteration of the loop rolled a 6, without a ghost
  array and without a loop invariant, with two contracts of the loop instead;
  the die reads arbitrary values (a local array never set), no contract is
  assumed

## Modularity: programs in several files (`modularity/`)

Programs in several files: proved specifications read by `use_proved`, body
specifications of library procedures that call back the program, and
assumptions discharged by `cyclist qda link`.

* `mutual_link/`: a mutual recursion as in `features/mutual/`, with F and G in
  files of their own, `f.qda.md` (`f.repeat`) and `g.qda.md` (`g.repeat`),
  each with the other one as unknown code: each proves that its procedure ends
  if the other one does, and `cyclist qda link` of both discharges these
  assumptions, which form a cycle, by a proof with the progress of `n` on the
  cycle F, G, F
* `sort_api/`: a sort for any order by a comparison of the caller, in parts
  that `cyclist qda link` puts together:
  - `sort_api.qda.md` (`sort_api.repeat`): the interface of a sort SORT by a
    comparison CMP of the caller (both extern), for an order `\Ord` between
    integers, a predicate without a definition (assumed: transitivity and
    totality), so the elements may be of any type. Nothing is proved: it
    assumes `cmpPost`, that every frame of CMP below is a comparison in `\Ord`
    (`\cmpSpec`), and `sortBody`, that SORT sorts if so
  - `insertion_sort.qda.md` (`insertion_sort.repeat`), `quicksort.qda.md`
    (`quicksort.repeat`): libraries that implement SORT for the interface,
    insertion sort and quicksort, with CMP unknown code; they prove `sortBody`
    from the code of SORT (`assert sortBody by ...;`), by contracts with the
    hypothesis that the calls of CMP on their paths (`1.$*.1.$*.1`,
    `(2 | 4)*.1.4.$*.1.0` through the recursion of QSORT) satisfy
    `\cmpSpec`. Insertion sort needs only the totality of `\Ord`
  - `ascending.qda.md`, `descending.qda.md` (`ascending.repeat`,
    `descending.repeat`): clients of the interface with SORT unknown and an
    implementation of CMP each, for sorting in ascending and in descending
    order: they define `\Ord`, prove the assumptions about it (`assert
    ordTrans;`) and that their CMP is a comparison (`assert cmpPost;`), and
    from them and `sortBody` the result of SORT
  - `main.qda.md` (`main.repeat`): the main program MAIN, without input, which
    sorts an array of six numbers by SORT; it reads only the interface, and
    returns normally by `sortBody` and `cmpPost`. `cyclist qda link
    main.qda.md ascending.qda.md quicksort.qda.md` links it with a client and
    a library (each of the two), and `cyclist qda run` runs the result
* `tree_count/`: `tree_count.qda.md` (`tree_count.repeat`): counting the nodes
  of a tree, a recursion through unknown code: the extern procedure CHILDREN
  may call COUNT back for the children of a node, as its body specification
  says (with a smaller height); the contract of CHILDREN then follows from it
  and the contract of COUNT. `tree_count_impl.qda.md`
  (`tree_count_impl.repeat`): the body specification proved for an
  implementation of CHILDREN; `tree_count.qda.md` reads it by `use_proved`, as
  `tree_count_siblings.qda.md` and `tree_count_visitors.qda.md` read theirs.
  COUNT is unknown code in the implementations; `cyclist qda link
  tree_count.qda.md` links each with the COUNT of its client.
  `tree_count_siblings.qda.md`, `tree_count_siblings_impl.qda.md`
  (`tree_count_siblings_impl.repeat`): the same where CHILDREN also calls
  itself back (for the remaining siblings). `tree_count_visitors.qda.md`,
  `tree_count_visitors_impl.qda.md` (`tree_count_visitors.repeat`,
  `tree_count_visitors_impl.repeat`): two procedures with body specifications
  in the recursion, CHILDREN and SIBLING
* `array_sum/`: `sum.qda.md` (`sum.repeat`): a program that uses a library
  procedure FOLD (unknown code), which calls its step function STEP back; FOLD
  is known by its body specification, which `fold.qda.md` (`fold.repeat`)
  proves for an implementation of FOLD with a loop (read by `use_proved`).
  `sum_twice.qda.md` (`sum_twice.repeat`): a program that uses SUM as unknown
  code; it reads the contract of SUM from `sum.qda.md`, which reads the body
  specification of FOLD from `fold.qda.md` (`use_proved` in a file read by
  `use_proved`)
* `count_compositions/`: `count_compositions.qda.md`
  (`count_compositions.repeat`): the number of compositions of n (ways to
  write n as an ordered sum of positive numbers) by a library procedure
  FOLD_RANGE (unknown code, read by `use_proved`), whose STEP counts the
  compositions of i: a recursion through the library, which makes progress as
  i < n at the calls of STEP; no assumption but the library's proved
  assertions. `fold_range.qda.md` (`fold_range.repeat`): the library;
  FOLD_RANGE calls the step function STEP of its caller for i = 0, ..., n-1
  in a loop; its contracts have the hypothesis that its own calls of STEP
  (the path `1.$*.1`) increase the accumulator, and these calls have its
  bound n (`rangeBound`)

## Modal logic and PDL: formulas without a program (`modal/`)

Formulas about any states, proved by the cyclic prover alone, without symbolic
execution. Only `loop_pattern_program.qda.md` names a program.

* `modal/`: `modal.qda.md`: classical formulas of modal logic (K, duality, T
  and 4 for `1*`), and what holds as each letter leads to at most one state
* `pdl/`: `pdl.qda.md`: the axioms of propositional dynamic logic, induction
  over several relations, laws of `*`, and the example of Das and Girlando
  2022
* `loop_pattern/`: `loop_pattern.qda.md`: the Basic Loop-Invariant Pattern of
  Grätz 2025; `loop_pattern_program.qda.md`: the same at a loop of a program
* `ladner/`: `ladner.qda.md`: a quantified Boolean formula as a modal formula
  (Ladner's reduction)
* `names/`: `names.qda.md`: named states (`exists<1*> s.`) and values

## Negative tests

Wrong assertions and buggy programs, in the subfolder `negatives/` of the
example they change. Each differs from its example (or uses a program that
differs from the example's program) in one place; exactly the assertions
affected by the change fail (see `benchmarks/qda/tests.txt` for the expected
results). A program of a negative test includes the program of the example
(`include`) and adds the changed procedure, and the procedures that lead to
it, under new names (`_BUG`); its input file has the assertions that fail,
with the contracts of the loops, also those that are still proved. Where
unknown code calls the changed procedure back (`g_noprogress`,
`sum_wrongstep`, `count_compositions_noprogress`), the program is a copy, as
the callback keeps its name. The negative tests of `modal/` are formulas that
are not valid; their text gives the countermodels.

| File | Change |
|---|---|
| `simple_programs/max/negatives/max.qda.md` / `.repeat` | the program of Grätz, Hähnle and Bubel 2022 with the bug: `max3res` is violated by the run on {56, 56, 69, 91} |
| `simple_programs/twice/negatives/twice_wrong.qda.md` | two wrong assertions: `old` instead of `mid` (sorting twice is not the identity) and `mid` bound to line 0 |
| `simple_programs/min/negatives/min_wrong.qda.md` | `aRes` assumes `a >= b` instead of `a <= b`; `minPost` with the branches of `?:` swapped |
| `simple_programs/foo/negatives/foo_nobreak.qda.md` / `.repeat` | the if sets `num = 5`: the else if never breaks, the loop does not end, so neither (1) nor (3) is proved |
| `simple_programs/foo/negatives/foo_noprint.qda.md` | without the contract (2) of `print`: `print` need not return, so (1) is not proved |
| `features/pingpong/negatives/pingpong_wrong.qda.md` | the contract of PING says that `r` does not increase, but `PING(1, r)` adds 1 |
| `features/unknown/negatives/unknown_wrong.qda.md` | wrong assertions about a call of unknown code |
| `features/nested_calls/negatives/nested_calls_wrong.qda.md` | wrong assertions about nested calls |
| `features/reuse/negatives/reuse_wrong.qda.md` | assertions that do not follow from those before them |
| `features/cases/negatives/cases_wrong.qda.md` | contracts that do not cover all cases, or not with this result |
| `features/copy/negatives/copy_wrong.qda.md` | assertions that do not follow from what is known about `x` |
| `arith/ackermann/negatives/ackermann_noend.qda.md` / `.repeat` | the inner call has `n + 1` instead of `n - 1`: it keeps `m` and increases `n`, so the recursion does not end for `0 < m`; `ackGt` and `acknGt` are false |
| `arith/lex_loops/negatives/lex_loops_nodec.qda.md` / `.repeat` | B does not decrease `m`: it repeats without end if `rand` gives 1 at every iteration; `later` and `ends` are false, `first` holds |
| `arith/gcd/negatives/gcd_noterm.qda.md` / `.repeat` | SUB does not subtract: GCD does not terminate if `a != b`; the variant assertion `gcdVar` and `gcdRet` are false |
| `arith/gcd/negatives/gcd_noabs.qda.md` / `.repeat` | gcd_mod without `abs`: a negative argument stays negative |
| `arith/isqrt/negatives/isqrt_hi.qda.md` / `.repeat` | ISQRT starts with `hi = n` instead of `n + 1`: for `n` 0 or 1, `n < hi * hi` fails at the entry of the loop |
| `sorting/insertion_sort/negatives/wrongcmp.qda.md` / `insert_wrongcmp.repeat` | INSERT returns if `a[prev] >= a[pos]` (line 2 is `d = val - a[prev]`) |
| `sorting/insertion_sort/negatives/noswap.qda.md` / `insert_noswap.repeat` | INSERT line 5 is `a[prev] = a[pos]`: sorted, but no permutation |
| `sorting/insertion_sort/negatives/noinc.qda.md` / `loop_noinc.repeat` | LOOP line 3 is `pos = pos + 0`: does not terminate |
| `sorting/insertion_sort/negatives/pos0.qda.md` / `sort_pos0.repeat` | SORT line 1 is `pos = pos + 0`: LOOP starts with `pos = 0` |
| `sorting/insertion_sort/negatives/wrong_post.qda.md` | `sortPost` claims sortedness up to `@old len + 1` |
| `sorting/selection_sort/negatives/sel_noswap.qda.md` / `.repeat` | the swap of SEL writes `a[i]` twice, so the array is not changed: the permutation still holds, sortedness fails |
| `sorting/selection_sort/negatives/sel_minbound.qda.md` / `.repeat` | MIN stops one element too early |
| `sorting/selection_sort/negatives/sel_weak_invariant.qda.md` | the contract `selSort` of SEL without `\Part(a, i, len)` in the precondition: it does not hold |
| `sorting/quick/negatives/qsort_noend.qda.md` / `.repeat` | QSORT calls itself with the same bounds (non-terminating recursion) |
| `sorting/mergesort/negatives/merge_wrongcmp.qda.md` / `.repeat` | TRYL takes the larger head (`a[i] < a[j]` instead of `a[j] < a[i]`): the merge is not sorted |
| `interactive/dice/negatives/dice_offbyone.qda.md` / `.repeat` | the loop marks a roll at the index `dice - 1`: `seen[6]` is never set, `loopWin` and `gameWin` are not proved |
| `interactive/dice/negatives/dice_wrongidx.qda.md` / `.repeat` | the game wins on `seen[5]`: `gameWin` is not proved |
| `interactive/phone/negatives/phone_skip.qda.md` / `.repeat` | the loop skips every second number: `loopConnect` and `dialConnect` are not proved |
| `interactive/phone/negatives/phone_wrongnum.qda.md` / `.repeat` | CONNECT is called with the position `i` instead of the number `n`: `ifConnect`, `loopConnect` and `dialConnect` are not proved |
| `modularity/mutual_link/negatives/g_noprogress.qda.md` / `.repeat` | G calls F with `n + 1`: `gCalls` does not hold, so `cyclist qda link` with `f.qda.md` does not discharge `gEnds` and `fEnds` |
| `modularity/sort_api/negatives/wrongcmp.qda.md` (uses `../descending.repeat`) | a client of the sort interface with `\Ord` ascending but CMP descending: `cmpPost` does not hold, so the hypothesis of `sortBody` is not known; only the assumptions about `\Ord` are proved |
| `modularity/sort_api/negatives/wrongcmp_spec.qda.md` (uses `../insertion_sort.repeat`) | `\cmpSpec` the wrong way round (`c == 1` iff `\Ord(a[j], a[i])`): SORT does not sort in `\Ord` |
| `modularity/tree_count/negatives/tree_count_nodec.qda.md` | the body specification admits calls of COUNT back with the same height: `countPost` (termination) is not proved |
| `modularity/tree_count/negatives/tree_count_impl_nodec.qda.md` / `.repeat` | CHILDREN calls COUNT back with the same height: `childrenBody`, `countPost` and `childrenPost` are not proved |
| `modularity/tree_count/negatives/tree_count_siblings_nobound.qda.md` | without the bound `0 <= height` for CHILDREN: it may call itself back without end, `countPost` is not proved |
| `modularity/tree_count/negatives/tree_count_visitors_nodec.qda.md` | the body specification of SIBLING admits calls of COUNT back with the same height: `countPost` is not proved |
| `modularity/array_sum/negatives/fold_nodec.qda.md` / `.repeat` | FOLD repeats with the same `n`: `foldBody` is not proved |
| `modularity/array_sum/negatives/sum_wrongstep.qda.md` / `.repeat` | the step function also adds negative elements: `stepMono` does not hold, nor `foldMono` and `sumPost` |
| `modularity/count_compositions/negatives/count_compositions_noprogress.qda.md` / `.repeat` | STEP counts the compositions of n instead of i: the recursion through FOLD_RANGE makes no progress, `stepPost` and `countPost` fail |
| `modal/modal/negatives/modal_wrong.qda.md` | axioms of other modal logics (D, T, 4, Löb, McKinsey), and formulas of PDL close to valid ones of `modal.qda.md` and `../../pdl/pdl.qda.md` |
| `modal/loop_pattern/negatives/loop_pattern_noend.qda.md` | `loopPart` without the premise that there is a last iteration |
| `modal/loop_pattern/negatives/loop_pattern_program_noend.qda.md` | without (7): `LOOP` may run forever and never reach its return |
| `modal/ladner/negatives/ladner_true.qda.md` | `ladner.qda.md` for a quantified Boolean formula that is true |
| `modal/names/negatives/names_wrong.qda.md` | formulas with named states |

```
cyclist qda prove sorting/insertion_sort/insertion_sort.qda.md          # prove the assertions
cyclist qda prove sorting/insertion_sort/insertion_sort.qda.md --proofs # and print the proofs
```
The expected results are in `benchmarks/qda/tests.txt`; `make -C benchmarks/qda`
checks them.
