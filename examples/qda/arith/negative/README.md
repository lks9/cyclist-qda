Negative tests. Each file differs from one of the examples in `..` (or uses a
program that differs from the example's program) in one place; exactly the
assertions affected by the change fail (see `benchmarks/qda/tests.txt` for the
expected results). A program of a negative test includes the program of the
example (`include`) and adds the changed procedure, and the procedures
that lead to it, under new names (`_BUG`); its input file has the
assertions that fail, with the contracts of the loops, also those that are still
proved. Where unknown
code calls the changed procedure back (`sum_wrongstep`,
`count_compositions_noprogress`), the program is a copy, as the callback
keeps its name.

| File | Change |
|---|---|
| `gcd_noterm.qda.md` / `gcd_noterm.repeat` | SUB does not subtract: GCD does not terminate if `a != b`; the variant assertion `gcdVar` and `gcdRet` are false |
| `gcd_noabs.qda.md` / `gcd_noabs.repeat` | gcd_mod without `abs`: a negative argument stays negative |
| `isqrt_hi.qda.md` / `isqrt_hi.repeat` | ISQRT starts with `hi = n` instead of `n + 1`: for `n` 0 or 1, `n < hi * hi` fails at the entry of the loop |
