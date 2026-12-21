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
| `min_wrong.qda.md` | `aRes` assumes `a >= b` instead of `a <= b`; `minPost` with the branches of `?:` swapped |
| `twice_wrong.qda.md` | `twice.qda.md` with two wrong assertions: `old` instead of `mid` (sorting twice is not the identity) and `mid` bound to line 0 |
| `pingpong_wrong.qda.md` (uses `../pingpong.repeat`) | the contract of PING says that `r` does not increase, but `PING(1, r)` adds 1 |
