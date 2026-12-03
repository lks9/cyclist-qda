# Use of generative AI

References [n] are those of [README.md](README.md#references).

The syntax and semantics of QDA are the author's contribution [1].
The implementation in `src/qda` (code, including the parser and the
executor, kernel tests and its documentation), the examples in
`examples/qda` and the regression suite in `benchmarks/qda` were
generated with Claude Opus 5.5, in December 2026. The author
specified the task and its sources: the calculus of [1], basic
dependent assertions as in [2], and assertions in the form of
Chapter 10 of [3]. The author also made the design decisions in the
course of the work, for example the LCF-style kernel, positional
arguments `&n` for contracts of unknown code, and Cyclist's search as
the only proof search. AI commits say so in their message.

A proof found is not trusted: every derivation consists of applications
of the kernel rules (`Kernel`), Cyclist checks the global thread
condition of every cyclic proof, and the regression suite includes
negative examples that must not be proved.
