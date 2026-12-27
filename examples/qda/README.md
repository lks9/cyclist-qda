# Examples for `cyclist qda prove`

Dependent assertions (QDA formulas), in folders by topic, one folder per
example with its negative tests (see [Negative tests](#negative-tests)), and
the examples of Grätz, Hähnle and Bubel 2022 (references as in
`doc/qda/README.md`; for the use of generative AI, see
`doc/qda/AI-DECLARATION.md`). An assertion uses the earlier assumptions and
assertions it names after `by`, and a file that reads an example by
`use_proved` gets those it names. `assert_helper` marks an assertion that
is there only for the proof of the main ones. The input files are Markdown
texts with the formulas in code blocks (`doc/qda/specification.md`). A
`repeat` runs in the state `$` of its frame.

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

## Basics: small examples of the papers (`basics/`)

* `mutual/`: `mutual.qda.md` (`mutual.repeat`): mutual recursion; F and G call
  each other, and each assertion is proved with the other one at its call
* `mutual_link/`: a mutual recursion as in `mutual/`, with F and G in files
  of their own, `mutual_link_f.qda.md` (`mutual_link_f.repeat`) and
  `mutual_link_g.qda.md` (`mutual_link_g.repeat`), each with the other one as
  unknown code: each proves that its procedure ends if the other one does,
  and `cyclist qda link` of both discharges these assumptions, which form a
  cycle, by a proof with the progress of `n` on the cycle F, G, F
* `pingpong/`: `pingpong.qda.md` (`pingpong.repeat`): two loops that call each
  other, with two contracts that need each other, as one assertion joined by
  `&&`
* `twice/`: `twice.qda.md` (`twice.repeat`): sorting twice; the second call
  does not change the array (the binder `mid` names the state between the
  calls)
* `min/`: `min.qda.md` (`min.repeat`): from Grätz, Hähnle and Bubel 2022, and
  an assertion about every state after the entry of MIN (`[any]`), by the
  branching rule `in-any-L`; a wrong variant of it is not proved; the contract
  of MIN by a conditional term (`c ? t : t'`)
* `max/`: `max.qda.md` (`max.repeat`), `max_fixed.qda.md`
  (`max_fixed.repeat`): from Grätz, Hähnle and Bubel 2022, the buggy and the
  corrected program
* `foo/`: `foo.qda.md` (`foo.repeat`): foo of Grätz 2025: a loop with a break,
  two iterations, the contract of `print` inside it
* `unroll/`: `unroll.qda.md` (`unroll.repeat`): a recursion with a loop
  without contract inside; `--unroll` limits the frames entered again per
  procedure (9 iterations of the loop, 2 recursive calls)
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
* `drain/`: `drain.qda.md`, `drain_end.qda.md` (`drain.repeat`): an invariant
  and a variant of a loop, and another file that reads and uses them
* `unroll_long/`: `unroll_long.qda.md` (`unroll_long.repeat`): a loop without
  contract that is unrolled, 30 iterations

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

* `insertion_sort/`: `insertion_sort.qda.md` (`insertion_sort.repeat`): `contr
  SORT` and the assertions of Grätz 2027; the loops LOOP and INSERT have
  contracts
* `selection_sort/`: `selection_sort.qda.md` (`selection_sort.repeat`)
* `quick/`: `qsort.qda.md`, `qselect.qda.md` (`quick.repeat`): a contract of
  PART in four parts; QSORT is recursive
* `mergesort/`: `mergesort.qda.md` (`mergesort.repeat`): sortedness and frame
  of a recursive merge sort with a buffer; three loops (halving, merging,
  copying back) with a contract each, and a conditional with a conjunction in
  the merge step
* `bubble_sort/`: `bubble_sort.qda.md` (`bubble_sort.repeat`): sortedness and
  permutation of bubble sort; two nested loops (passes and bubbling) and a
  conditional swap in a third procedure; the contract of the bubbling loop
  names values of the loop of the passes (the binder `p`)
* `one_pass/`: `one_pass_max.qda.md` and `one_pass_perm.qda.md`
  (`one_pass.repeat`): one pass of bubble sort written out, 8 conditional
  swaps in a row: the maximum, by execution, and the permutation, from a
  contract of the swap
* `cmp_sort/`: `cmp_sort.qda.md` (`cmp_sort.repeat`): insertion sort by a
  comparison procedure CMP; the sort uses the contract of CMP (`cmpSpec`) at
  its calls, not its body
* `adt_sort/`: a sort for any order by a comparison of the caller, in parts
  that `cyclist qda link` puts together:
  - `adt_sort_api.qda.md` (`adt_sort_api.repeat`): the interface of a sort
    SORT by a comparison CMP of the caller (both extern), for an order `\Ord`
    between integers, a predicate without a definition (assumed: transitivity
    and totality), so the elements may be of any type. Nothing is proved: it
    assumes `cmpPost`, that every frame of CMP below is a comparison in `\Ord`
    (`\cmpSpec`), and `adtSortBody`, that SORT sorts if so
  - `adt_sort.qda.md` (`adt_sort.repeat`), `adt_qsort.qda.md`
    (`adt_qsort.repeat`): libraries that implement SORT for the interface,
    insertion sort and quicksort, with CMP unknown code; they prove
    `adtSortBody` from the code of SORT (`assert adtSortBody by ...;`), by
    contracts with the hypothesis that the calls of CMP on their paths
    (`1.$*.1.$*.1`, `(2 | 4)*.1.4.$*.1.0` through the recursion of QSORT)
    satisfy `\cmpSpec`. Insertion sort needs only the totality of `\Ord`
  - `adt_sort_asc.qda.md`, `adt_sort_desc.qda.md` (`adt_sort_asc.repeat`,
    `adt_sort_desc.repeat`): clients of the interface with SORT unknown and an
    implementation of CMP each, for sorting in ascending and in descending
    order: they define `\Ord`, prove the assumptions about it (`assert
    ordTrans;`) and that their CMP is a comparison (`assert cmpPost;`), and
    from them and `adtSortBody` the result of SORT
  - `adt_sort_main.qda.md` (`adt_sort_main.repeat`): the main program MAIN,
    without input, which sorts an array of six numbers by SORT; it reads only
    the interface, and returns normally by `adtSortBody` and `cmpPost`.
    `cyclist qda link adt_sort_main.qda.md adt_sort_asc.qda.md
    adt_qsort.qda.md` links it with a client and a library (each of the two),
    and `cyclist qda run` runs the result

## Interactive programs: input and output by unknown code (`interactive/`)

* `cinema/`: `cinema.qda.md` (`cinema.repeat`): from Grätz, Hähnle and Bubel
  2022; input and output are calls of extern procedures (unknown code)
* `phone/`: `phone.qda.md` (`phone.repeat`): the phone example: if the number
  read is among the given ones, CONNECT is called with it, in some iteration
  of the loop (a diamond over the iterations, proved as a contract of the
  loop)
* `atm/`: `atm.qda.md` (`atm.repeat`): the security of a cash machine that
  serves one customer per iteration without end, with timeouts: the PIN, the
  card, the debit and the payout, the cash in the machine and the secrecy of
  the PIN
* `dice/`: `dice.qda.md` (`dice.repeat`): a dice game (as in Grätz 2025): the
  prize is won iff some iteration of the loop rolled a 6, without a ghost
  array and without a loop invariant, with two contracts of the loop instead;
  the die reads arbitrary values (a local array never set), no contract is
  assumed

## Callbacks: library procedures that call back the program (`callbacks/`)

Proved specifications read by `use_proved`, and body specifications of the
procedures that call back.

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
* `fold/`: `sum.qda.md` (`sum.repeat`): a program that uses a library
  procedure FOLD (unknown code), which calls its step function STEP back; FOLD
  is known by its body specification, which `fold.qda.md` (`fold.repeat`)
  proves for an implementation of FOLD with a loop (read by `use_proved`).
  `sum_twice.qda.md` (`sum_twice.repeat`): a program that uses SUM as unknown
  code; it reads the contract of SUM from `sum.qda.md`, which reads the body
  specification of FOLD from `fold.qda.md` (`use_proved` in a file read by
  `use_proved`)
* `fold_range/`: `fold_range.qda.md` (`fold_range.repeat`): a library
  procedure FOLD_RANGE that calls the step function STEP of its caller for i =
  0, ..., n-1 in a loop; its contracts have the hypothesis that its own calls
  of STEP (the path `1.$*.1`) increase the accumulator, and these calls have
  its bound n (`rangeBound`). `count_compositions.qda.md`
  (`count_compositions.repeat`): the number of compositions of n (ways to
  write n as an ordered sum of positive numbers) by FOLD_RANGE (unknown code,
  read by `use_proved`), whose STEP counts the compositions of i: a recursion
  through the library, which makes progress as i < n at the calls of STEP; no
  assumption but the library's proved assertions
* `two_bodies/`: `two_bodies_one.qda.md` and `two_bodies_two.qda.md` are
  about two bodies of `A` (with their programs): `cyclist qda link` of both
  fails, as `A` has a body in two files, and so does `cyclist qda prove` of
  a file that reads both by `use_proved`

## Modal logic and PDL: formulas without a program (`modal/`)

Formulas about any states, proved by the cyclic prover alone, without symbolic
execution. Only `pattern_loop.qda.md` names a program.

* `modal/`: `modal.qda.md`: classical formulas of modal logic (K, duality, T
  and 4 for `1*`), and what holds as each letter leads to at most one state
* `pdl/`: `pdl.qda.md`: the axioms of propositional dynamic logic, induction
  over several relations, laws of `*`, and the example of Das and Girlando
  2022
* `loop_pattern/`: `loop_pattern.qda.md`: the Basic Loop-Invariant Pattern of
  Grätz 2025
* `pattern_loop/`: `pattern_loop.qda.md`: the same at a loop of a program
* `ladner/`: `ladner.qda.md`: a quantified Boolean formula as a modal formula
  (Ladner's reduction)
* `names/`: `names.qda.md`: named states (`exists<1*> s.`) and values

## Negative tests

Wrong assertions and buggy programs, in the folders of the examples they
change. Each differs from its example (or uses a program that differs from
the example's program) in one place; exactly the assertions affected by the
change fail (see `benchmarks/qda/tests.txt` for the expected results). A
program of a negative test includes the program of the example (`include`)
and adds the changed procedure, and the procedures that lead to it, under
new names (`_BUG`); its input file has the assertions that fail, with the
contracts of the loops, also those that are still proved. Where unknown code
calls the changed procedure back (`mutual_link_g_noprogress`,
`sum_wrongstep`, `count_compositions_noprogress`), the program is a copy, as
the callback keeps its name. The negative tests of `modal/` are formulas that
are not valid; their text gives the countermodels.

| File | Change |
|---|---|
| `basics/mutual_link/mutual_link_g_noprogress.qda.md` / `.repeat` | G calls F with `n + 1`: `gCalls` does not hold, so `cyclist qda link` with `mutual_link_f.qda.md` does not discharge `gEnds` and `fEnds` |
| `basics/pingpong/pingpong_wrong.qda.md` | the contract of PING says that `r` does not increase, but `PING(1, r)` adds 1 |
| `basics/twice/twice_wrong.qda.md` | two wrong assertions: `old` instead of `mid` (sorting twice is not the identity) and `mid` bound to line 0 |
| `basics/min/min_wrong.qda.md` | `aRes` assumes `a >= b` instead of `a <= b`; `minPost` with the branches of `?:` swapped |
| `basics/foo/foo_nobreak.qda.md` / `.repeat` | the if sets `num = 5`: the else if never breaks, the loop does not end, so neither (1) nor (3) is proved |
| `basics/foo/foo_noprint.qda.md` | without the contract (2) of `print`: `print` need not return, so (1) is not proved |
| `basics/unknown/unknown_wrong.qda.md` | wrong assertions about a call of unknown code |
| `basics/nested_calls/nested_calls_wrong.qda.md` | wrong assertions about nested calls |
| `basics/reuse/reuse_wrong.qda.md` | assertions that do not follow from those before them |
| `basics/cases/cases_wrong.qda.md` | contracts that do not cover all cases, or not with this result |
| `basics/copy/copy_wrong.qda.md` | assertions that do not follow from what is known about `x` |
| `arith/gcd/gcd_noterm.qda.md` / `.repeat` | SUB does not subtract: GCD does not terminate if `a != b`; the variant assertion `gcdVar` and `gcdRet` are false |
| `arith/gcd/gcd_noabs.qda.md` / `.repeat` | gcd_mod without `abs`: a negative argument stays negative |
| `arith/isqrt/isqrt_hi.qda.md` / `.repeat` | ISQRT starts with `hi = n` instead of `n + 1`: for `n` 0 or 1, `n < hi * hi` fails at the entry of the loop |
| `sorting/insertion_sort/wrongcmp.qda.md` / `insert_wrongcmp.repeat` | INSERT returns if `a[prev] >= a[pos]` (line 2 is `d = val - a[prev]`) |
| `sorting/insertion_sort/noswap.qda.md` / `insert_noswap.repeat` | INSERT line 5 is `a[prev] = a[pos]`: sorted, but no permutation |
| `sorting/insertion_sort/noinc.qda.md` / `loop_noinc.repeat` | LOOP line 3 is `pos = pos + 0`: does not terminate |
| `sorting/insertion_sort/pos0.qda.md` / `sort_pos0.repeat` | SORT line 1 is `pos = pos + 0`: LOOP starts with `pos = 0` |
| `sorting/insertion_sort/wrong_post.qda.md` | `sortPost` claims sortedness up to `@old len + 1` |
| `sorting/selection_sort/sel_noswap.qda.md` / `.repeat` | the swap of SEL writes `a[i]` twice, so the array is not changed: the permutation still holds, sortedness fails |
| `sorting/selection_sort/sel_minbound.qda.md` / `.repeat` | MIN stops one element too early |
| `sorting/selection_sort/sel_weak_invariant.qda.md` | the contract `selSort` of SEL without `\Part(a, i, len)` in the precondition: it does not hold |
| `sorting/quick/qsort_loop.qda.md` / `.repeat` | QSORT calls itself with the same bounds (non-terminating recursion) |
| `sorting/mergesort/merge_wrongcmp.qda.md` / `.repeat` | TRYL takes the larger head (`a[i] < a[j]` instead of `a[j] < a[i]`): the merge is not sorted |
| `sorting/cmp_sort/cmp_wrongcmp.qda.md` / `.repeat` | CMP compares the wrong way round (`a[i] <= a[i-1]`): its contract does not hold and the array is not sorted |
| `sorting/adt_sort/adt_wrongcmp.qda.md` (uses `adt_sort_desc.repeat`) | a client of the sort interface with `\Ord` ascending but CMP descending: `cmpPost` does not hold, so the hypothesis of `adtSortBody` is not known; only the assumptions about `\Ord` are proved |
| `sorting/adt_sort/adt_wrongrely.qda.md` (uses `adt_sort.repeat`) | `\cmpSpec` the wrong way round (`c == 1` iff `\Ord(a[j], a[i])`): SORT does not sort in `\Ord` |
| `callbacks/tree_count/tree_count_nodec.qda.md` | the body specification admits calls of COUNT back with the same height: `countPost` (termination) is not proved |
| `callbacks/tree_count/tree_count_impl_nodec.qda.md` / `.repeat` | CHILDREN calls COUNT back with the same height: `childrenBody`, `countPost` and `childrenPost` are not proved |
| `callbacks/tree_count/tree_count_siblings_nobound.qda.md` | without the bound `0 <= height` for CHILDREN: it may call itself back without end, `countPost` is not proved |
| `callbacks/tree_count/tree_count_visitors_nodec.qda.md` | the body specification of SIBLING admits calls of COUNT back with the same height: `countPost` is not proved |
| `callbacks/fold/fold_nodec.qda.md` / `.repeat` | FOLD repeats with the same `n`: `foldBody` is not proved |
| `callbacks/fold/sum_wrongstep.qda.md` / `.repeat` | the step function also adds negative elements: `stepMono` does not hold, nor `foldMono` and `sumPost` |
| `callbacks/fold_range/count_compositions_noprogress.qda.md` / `.repeat` | STEP counts the compositions of n instead of i: the recursion through FOLD_RANGE makes no progress, `stepPost` and `countPost` fail |
| `interactive/dice/dice_offbyone.qda.md` / `.repeat` | the loop marks a roll at the index `dice - 1`: `seen[6]` is never set, `loopWin` and `gameWin` are not proved |
| `interactive/dice/dice_wrongidx.qda.md` / `.repeat` | the game wins on `seen[5]`: `gameWin` is not proved |
| `interactive/phone/phone_skip.qda.md` / `.repeat` | the loop skips every second number: `loopConnect` and `dialConnect` are not proved |
| `interactive/phone/phone_wrongnum.qda.md` / `.repeat` | CONNECT is called with the position `i` instead of the number `n`: `ifConnect`, `loopConnect` and `dialConnect` are not proved |
| `modal/modal/modal_wrong.qda.md` | axioms of other modal logics (D, T, 4, Löb, McKinsey), and formulas of PDL close to valid ones of `modal.qda.md` and `../pdl/pdl.qda.md` |
| `modal/loop_pattern/loop_noend.qda.md` | `loopPart` without the premise that there is a last iteration |
| `modal/pattern_loop/pattern_loop_noend.qda.md` | without (7): `LOOP` may run forever and never reach its return |
| `modal/ladner/ladner_true.qda.md` | `ladner.qda.md` for a quantified Boolean formula that is true |
| `modal/names/names_wrong.qda.md` | formulas with named states |

```
cyclist qda prove sorting/insertion_sort/insertion_sort.qda.md          # prove the assertions
cyclist qda prove sorting/insertion_sort/insertion_sort.qda.md --proofs # and print the proofs
```
The expected results are in `benchmarks/qda/tests.txt`; `make -C benchmarks/qda`
checks them.
