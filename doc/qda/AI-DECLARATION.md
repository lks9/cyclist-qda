# Use of generative AI

References are those of [README.md](README.md#references).

The syntax and semantics of QDA are the author's contribution.
The implementation in `src/qda` (code, including the parser and the
executor, and kernel tests), its documentation in `doc/qda`, the examples
in `examples/qda` and the regression suite in `benchmarks/qda` were
generated with Claude Opus 5.5, in December 2026. The author
specified the task and its sources: the calculus of Grätz 2027 and the
architecture approach as in Grätz 2025. Design decisions in the course
of the work did not come from the AI, for example the LCF-style kernel,
`extern` declarations for contracts of unknown code, and the clear
architecture separation of planning, cyclic proofs and symex.
AI commits say so in their message.
