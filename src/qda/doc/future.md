# Future work

References [n] are those of [../README.md](../README.md#references).

## Decrease per path

The comparisons of the search for recursions
([strategy.md](strategy.md#recursion)) hold per call site: a term
decreases (`<`) or does not increase (`<=`) whenever the call is reached.
A loop such as `GCD` (`STEP` subtracts `b` from `a` if `a > b`, then `a`
from `b` if `b > a`, then repeat) decreases `a` on one path and `b` on
another, so at the call site neither does; it needs the variant assertion
`[$.0](a + b < @s (a + b))`. With comparisons per path (a case split on
the conditions of the body as a cut, one hypothesis per path and call),
the global thread condition would find the cycle with the threads `a`
and `b`, and the variant assertion could go. Candidate threads would
then include the parameters.

## Invariants by the search for recursions

Lemma 7.3 of [1] stays for assertions about every iteration
(`[$*.0] chi`). The search for recursions could prove them too, with the
goal `[$*.0] chi` and the membership `u in z.$*` as the thread (a variant
would require termination). The cycle would be the one of Lemma 7.3, so
this would move it rather than remove it.

## Cost of the contracts

A comparison at a call site executes the body up to the call; for
contracts of the same procedure whose preconditions have different
conjuncts about the variables of the term it is repeated (`qselect`:
about 10 s each). The records of one loop could share one search, with
the conjunction of their invariants and exit assertions.
