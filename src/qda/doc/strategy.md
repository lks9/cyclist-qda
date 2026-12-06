# How assertions are proved

References [n] are those of [../README.md](../README.md#references).

## Two layers

An assertion is derived by the *cyclic prover* (`Logic`) from lemmas. The
lemmas that depend on the program are *basic dependent assertions* [2],
each proved by the *symbolic execution prover* (`Symex`) on its own:

| Layer | Rules | Back-links |
|-------|-------|------------|
| cyclic prover | logical rules, lemma applications | yes (checked by Cyclist) |
| symbolic execution | logical rules, program rules | no |

So a cycle never depends on the program, and the program is never needed to
justify a cycle. Loops and recursion are handled by cycles in the first layer;
a basic dependent assertion may still unroll a loop whose number of
iterations is decided by its branches.

Every assertion is proved in two forms:

* `Q(w) => @w phi` for a free frame `w` (the general form);
* `=> @eps phi` (the assertion), from the general form with `Q(eps)`, which
  follows from the antecedent of `phi` (for example `<0>pre` gives `Q(0)` and
  `prefix` gives `Q(eps)`), or directly.

If `phi` is `A -> psi` with the conjunct `&tar == F` in `A`, then
`=> @w phi` follows from the general form in the same way, with `Q(w)` from
`@w &tar == F` (`tar-Q` is a program rule, so the cyclic prover gets
`Q(w)` from a basic dependent assertion). This is
the *contract* of `F` (lemma `call.NAME`): it needs no `Q`, so a basic
dependent assertion can take it as a hypothesis at the frame of any call of
`F` before that call is reached.

In assertions, abbreviations are expanded with fresh bound names. Records
are therefore matched on preconditions up to renaming of bound variables.

The work follows the call graph: the lemmas of a procedure and the
assertions about it come after those of the procedures it calls.

## The search of the cyclic prover

On a sequent, the cyclic prover tries in this order:

1. close by `id`, the membership axioms or `arith`;
2. an invertible logical rule (propositional rules, `->R`, `[alpha]R`,
   binders on the left, the membership rules `in-.-L`, `in-a-L`, `in-u-L`,
   `in-eps-L`); rigid formulas are left to `arith`;
3. `prefix`, to add `Q(tau)` for prefixes and sources of memberships;
4. for a membership `x in z.a*` (`a` the letter of the iterations of a
   record, below): the invariant lemma of the record, after a cut with
   `X(z)`, which is the basic dependent assertion *init*;
5. for `exists<w> s. phi` in the succedent: the witness `tau.w`; a missing
   `Q(tau.w)` is the basic dependent assertion *state*;
6. otherwise: the sequent is a basic dependent assertion.

A leaf that becomes a basic dependent assertion is first weakened to what is
relevant (rigid and labelled formulas, and `Q(x)` for states near the
targets of the succedent), and the loop contracts of the procedures called
in the frames it knows are added as hypotheses, by lemma applications. A
hypothesis `Q(x) => @x phi` whose `Q(x)` is not in the leaf (a frame that
only symbolic execution reaches, e.g. a call in the next iteration) gets it
by a cut, proved as the basic dependent assertion *state* without
hypotheses. Then `Symex` proves it, and the leaf is closed by a lemma
application.

Two caches avoid repeated work, both keyed by the text of the sequent:

* a proved basic dependent assertion is a lemma; an equal leaf is closed
  by that lemma;
* a sequent on which the search failed at some depth, with the same
  contracts and loop lemmas available, is not searched again at that
  depth or a smaller one.

So that equal sequents are equal as text, a fresh variable gets the
smallest number not used in the sequent, a next iteration `y in s.$` and
a return state `k in rho.#` become the state terms `s.$` and `rho.#`
(`in-o-L`, `in-eps-L`), and the equation left by `in-eps-L` is weakened
away.

## Loop records

A procedure `G` iterates if its last line is a `repeat` (a loop, see
[calculus.md](calculus.md#the-repeat-statement-extension)) or a call of
`G` itself (tail recursion, as `SORT_LOOP` in Fig. 1 of [1]). In both
cases the iterations of a frame `s` are the frames `s.$*`: `s.$` is the
frame of the last line (`$` is the relation `u.$ = {u.(n_G - 1)}`), and
`s` returns when its last iteration does (the iteration theorem,
Theorem 8.1 of [1]).

`Plan` reads every assertion `A -> B` whose `A` fixes the procedure of the
root (the conjunct `&tar == F`). It follows `B` through binders
`exists<0> e.` (the entry of the current frame), boxes and diamonds whose
relations are words with `a*` for the letter `a` of the procedure, along
the procedures of the call lines. It records

* an invariant `I` for an assertion `... [w.$*.0] I` where `w` leads to a
  frame of a procedure `G` that iterates, and
* an exit assertion `R` for an assertion `... [w.#] R` with the same `A`
  and `w`. Without one, `R` is, for a tail recursion, the exit assertion
  of the caller if `G` is called in the caller's last line and `R` is
  only about the variables passed by reference to the parameters of the
  same name (`post SORT` for `SORT_LOOP`, Sect. 8.2 of [1]); for a loop,
  `I` and the exit condition when the loop exits only in line 0.

In the record, the entry `e` of the frame is `_z.0` for a free frame `_z`.
The invariant and the exit assertion used are

    chi = I && y == @_z.0 y   (y a parameter that every iteration keeps)
    R && y == @_z.0 y         (for a loop; for a recursion: R)

and, for a state `x`, `X(x) := @x(&tar == G && @x.0 chi)` (a rigid
formula).

Other free state variables (such as an outer `old`) are parameters of the
lemmas. A parameter is instantiated with the variable of the same name if
that is free in the sequent. Otherwise, if a binder of the assertion bound
it, `Plan` records its shape: the procedure `F` of the frame the binder is
in and the letter `a` it names there (`0` for `exists<0> old.`, `1` for
`exists<1> mid.`). Its values are then the states `tau.a` of the frames
`tau` with `@tau.b &tar == F` in the antecedent. Other states could only
give useful instances by accident, and trying them costs a failed solver
query at every call. Without a shape, or if no frame of `F` is known, the
values are the entries the sequent refers to. Every instance of a proved
lemma is sound, so this only prunes the search.

## Loop lemmas

The cycles of the loop lemmas and of recursion are found by Cyclist's proof
search (`Prover.idfs`, iterative deepening) over kernel rules, with
candidate formulas to cut in (invariants, bounds and decreases of variants,
hypotheses at calls) and lemmas to apply; Cyclist checks the global thread
condition of every back-link. The proofs below are the ones it finds. The
cuts of rigid formulas that arithmetic proves are one step of the search, so
its depth counts choices. The depth bound is 24 for loops (they need at most
8 in the examples) and `12 + 4 k` for a recursion through `k` call sites
(the depth grows with them); `QDA_CYCBOUND` sets both.

For a record with procedure `G`, the cyclic prover proves (with `a := $`):

**Invariant** (induction over the iterations, Lemma 7.3 of [1]):

    Q(x), x in m.a*, X(m)  =>  X(x)

by `in-*-L` on `x in m.a*`. The case `x = m` closes by `id`; the other case
gets `X(m.a)` from the basic dependent assertion *step*

    Q(m), X(m), Q(m.a)  =>  X(m.a)

and is a back-link to the companion with `m.a` for `m`. The membership
`x in m.a*` is the thread, which progresses at `in-*-L`.

**Termination** (a variant `t` that needs to be non-negative only at the
entries of iterations that continue; Theorem 8.1 of [1]): the cycle of
Fig. 6 of [1]

    D(s) = Q(s.$), X(s.$), 0 <= @s.0 t, @s.$.0 t < @s.0 t, @s &tar == G  =>  @s<#>R

(the iteration `s` has continued) from the basic dependent assertions
*iter* and *exit*

    Q(s), X(s)  =>  @s<#>R,  @s exists<$> y. (@y &tar == G && @y.0(chi && 0 <= @s.0 t && t < @s.0 t))
    Q(s.$.#), @s.$.# R, @s &tar == G  =>  @s<#>R

(*exit* is the return condition: the frame returns with `R` if its next
iteration does). *iter* at `s.$`: either `s.$` ends (`@s.$<#>R`, then
*exit*), or it continues too, which is `D(s.$)`: a back-link with `s.$`
for `s`. The thread `@s.0 t` progresses to `@s.$.0 t`. An iteration that ends is not
bounded by `t`: the variant need not be non-negative at the entry of the
last one. The variants are generated from the exit conditions of `G`
(written with the values at the entry of the frame, by substituting the
assignments before the `if`) and tried in turn: `a - b` for `if a <= b
return` or `if a < b return`, `a - b` and `b - a` for `if a == b return`.

**Contract**:

    =>  @z(&tar == G && <0>chi -> <#>R)

from *iter* at `z`: `z` ends, or it continues, which is `D(z)`. Contracts
are the hypotheses of basic dependent assertions at the calls of `G`
(for a tail recursion, also at its own call in the last line).

With `--free-companions`, there is no termination lemma of the form
`D(s)`: one search from `Q(s), X(s) => @s<#>R` with the same lemmas and
cuts finds the cycle, whose companion is an inner node of the search
(see [future.md](future.md#option---free-companions)).

## Variant assertions

An assertion `&tar == G && ... -> ...` with a conjunct
`exists<0> s. [$.0](0 <= @s t && t < @s t)` (if there is a next
iteration, `t` was non-negative and decreases) is a variant assertion. `Plan` puts `t` first among the variant candidates of
`G`. The variant assertion is proved before the loop records and the other
assertions of `G`; it is about one iteration or call, so it is proved
without the recursion schema. Its contract `call.V` is instantiated not
only at the calls of `G` but also at the frames of `G` itself (the
iteration frames of the loop lemmas, the frame of the recursion
companion). Its consequent has no diamond, so it does not summarise the
frame: symbolic execution still executes the frame and gets the facts
`0 <= t` and `t' < t` from it where the next iteration or call exists.

A loop contract is also instantiated at a frame of its own procedure, but
only where the sequent is about how the frame ends (no goal state strictly
inside it but its return): there it summarises the frame. This handles
loops in the procedure of the assertion itself.

## Recursion

For an assertion `A -> psi` of a recursive procedure `F` with
`A = &tar == F && <0>pre`, possibly in a group of procedures that call each other
(each with an assertion of this form), the threads are all variant
candidates `t1, ..., tk` of the group (from variant assertions first, then
from the exit conditions). The search finds a cycle with the companion

    Q(u), @u &tar == F, @u.0 pre, 0 <= @u.0 t1, ..., 0 <= @u.0 tk  =>  @u psi

For every term and procedure of the group, the basic dependent assertion
*base*

    Q(u), @u &tar == F, @u.0 pre, @u.0 t < 0  =>  @u psi

(the procedure returns without recursion if `t` is negative) must hold; a
term for which it does not is dropped. For every call site and term, a basic
dependent assertion decides whether the term decreases (`t' < t`) or does
not increase (`t' <= t`) when the call is reached. At every call `x.i` into
the group, the hypothesis

    @x.i(&tar == G && <0>(pre' && c) -> psi')

with these comparisons as the condition `c` is cut in, and the leaf (the
body) is a basic dependent assertion with the hypotheses. A hypothesis is
derived by splitting on the sign of every term at the callee (a negative
one: *base*), cutting in the comparisons as thread pairs (Def. 6.8 of [1]) and a
back-link to the companion, or, for another procedure of the group, by the
same steps through its body. The global thread condition, checked by
Cyclist, decides whether every cycle makes progress: a single decreasing
variant, but also a lexicographic order such as Ackermann's `(m, n)`, which
needs no order of the terms, because on every infinite path either `m`
decreases infinitely often, or from some call on `m` stays and `n`
decreases. The general form of the assertion follows with the same sign
splits at `w`, from *base* and the companion.

## Symbolic execution

`Symex` proves a basic dependent assertion by a finite derivation:

* it decomposes formulas with invertible logical rules;
* it applies the hypotheses about callee frames (by `->L`) when their
  antecedent follows from what is known; the body of such a frame is not
  executed; if no hypothesis applies to a frame of a loop-free procedure,
  the call is executed instead;
* it gets `Q(tau)` from `@tau &tar == G` (`tar-Q`);
* it executes the program forwards from the known states (one row of Table 1
  of [1] at a time: `frame`, `tar`, `return`, `assign`; a repeat is a
  call), up to the target states of the succedent; at a recursive call it
  applies `tar` only, while a repeat is unrolled;
* it writes the state terms in normal form (`tar-norm`: `tau.n_F` as
  `tau.#`, `tau.$` as `tau.(n_F - 1)` once `tar(tau)` is known) and makes
  the return states and last lines explicit (`in-#-L`, `in-$-L`, then
  `in-eps-L`); a return state `tau.#` is a state term, not a fresh
  variable, so equal sequents arise on different branches and the caches
  below find them;
* it explains assumed states backwards (`pred-line`, `pred-frame`,
  `pred-call`) and adds the prefixes (`prefix`);
* at an `if`, it branches; a branch whose condition contradicts the
  antecedent closes by `re*, arith`;
* it closes the goals by `re*, arith`, `id` and the membership axioms,
  and decomposes `<w>` and `exists<w>` goals with their witnesses.

All these steps except the closing ones only add formulas, so they are
invertible: if a sequent is valid, so are the premises of such a step. The
search therefore commits to the first applicable step; if its premises
fail, only the closing steps are tried on the sequent itself. There is no
other backtracking, so a false basic dependent assertion fails after one
pass through the execution.

Execution does not go beyond 10 iterations (`$` letters in a state), and
does not enter a recursive call that no hypothesis is about. A basic
dependent assertion is given up after 2000 search nodes (an unrolled loop
branches at every `if`).

Everything is bounded (rule applications per branch, solver limits).
