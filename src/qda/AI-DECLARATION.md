# Use of generative AI

References [n] are those of [README.md](README.md#references).

The syntax and semantics of QDA are the author's contribution [1].
The implementation in `src/qda` (code, including the parser and the
executor, kernel tests and its documentation), the examples in
`examples/qda` and the regression suite in `benchmarks/qda` were
generated with Claude Opus 5.5, in December 2026. The author
specified the task and its sources: the calculus of [1], basic
dependent assertions as in [2], and assertions in the form of
Chapter 10 of [3]. Design decisions in the course of the work
did not come from the AI, for example the LCF-style kernel, `extern`
declarations for contracts of unknown code, and the clear
architecture separation of planning, cyclic proofs and symex.
AI commits say so in their message.
