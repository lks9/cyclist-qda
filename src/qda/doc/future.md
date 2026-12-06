# Future work

References [n] are those of [../README.md](../README.md#references).

## Invariants by the search for recursions

Lemma 7.3 of [1] stays for assertions about every iteration
(`[$*.0] chi`). The search for recursions could prove them too, with the
goal `[$*.0] chi` and the membership `u in z.$*` as the thread (a variant
would require termination). The cycle would be the one of Lemma 7.3, so
this would move it rather than remove it.

## Variant assertions

No example needs a variant assertion any more (`gcd.qda` is proved with
the decrease per path of its parameters); only the negative test
`gcd_noterm.qda` has one. They stay as a hint for terms the search does
not find.

## Cost of the contracts

A comparison at a call site executes the body up to the call; for
contracts of the same procedure whose preconditions have different
conjuncts about the variables of the term it is repeated (`qselect`:
about 10 s each). The records of one loop could share one search, with
the conjunction of their invariants and exit assertions.
