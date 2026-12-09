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
frame of the last line (`$` is the relation `u.$ = {u.(n_G - 1)}`). A
repeat is a call of `G` itself, so a loop is a recursion through one call
site, the last line, and its contract is proved by the search for
recursions (below).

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
  same name (`post SORT` for `SORT_LOOP`, Sect. 8.3 of [1]); for a loop,
  `I` and the exit condition when the loop exits only in line 0.

An invariant may also be about the frames of the iterations instead of
their entries, `... [w.$*] psi`: Lemma 8.1 of [1] with `chi := tar = G /\
psi`. Then `X(x) := @x(&tar == G && psi)`. It is for a property of what
happens in the frame (below `x`, not below its entry `x.0`) that depends
on the iterations before, such as a bound by the cash at the start
(`fillLimit` in `examples/qda/interactive/atm.qda`); its step uses the contracts of
`G` at the next iteration, so such a record is prepared after the other
assertions about `G`, and its assertion after it. No variant is needed,
also for a loop without end.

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

The cycles are found by Cyclist's proof search (`Prover.idfs`, iterative
deepening) over kernel rules, with candidate formulas to cut in and lemmas
to apply; Cyclist checks the global thread condition of every back-link.
The proofs below are the ones it finds. The cuts of rigid formulas that
arithmetic proves are one step of the search, so its depth counts
choices. The depth bound is 24 for the invariants (they need at most 8 in
the examples; `--invariant-depth`) and `12 + 4 k` for a recursion through
`k` call sites (the depth grows with them; the hypotheses `R_j` of a body
specification count as call sites; `--recursion-depth`,
`--recursion-depth-per-call`).

For a record with procedure `G`, the cyclic prover proves (with `a := $`):

**Invariant** (induction over the iterations, Lemma 8.1 of [1]):

    Q(x), x in m.a*, X(m)  =>  X(x)

by `in-*-L` on `x in m.a*`. The case `x = m` closes by `id`; the other case
gets `X(m.a)` from the basic dependent assertion *step*

    Q(m), X(m), Q(m.a)  =>  X(m.a)

and is a back-link to the companion with `m.a` for `m`. The membership
`x in m.a*` is the thread, which progresses at `in-*-L`. The invariant
needs no variant: it holds also for a loop that does not terminate.

**Contract**:

    =>  @z(&tar == G && <0>chi -> <#>R)

by the search for recursions (below) with the precondition `chi` and the
postcondition `<#>R`: its companion is at any frame `u` of `G`, with the
frame `z` where the loop starts (and the other parameters) fixed, and the
contract is its instance at `z`. While it runs, the contracts of the other
records of `G` are not offered: they would summarise the frames of `G`
that the search executes. If the assertion that gave `R` is itself of the
form `&tar == G && <0>pre -> psi`, the search for recursions proves that
assertion directly instead. Contracts are the hypotheses of basic
dependent assertions at the calls of `G` (for a tail recursion or a loop,
also at its own call in the last line).

Inside a frame `x` of a loop or recursion without a contract (it is
executed, unrolled up to the bound below), the frames of the procedures it
calls are not known in advance. A contract `=> @z psi` of such a procedure
(without other parameters) is then the hypothesis `@x [any*] psi[r/z]`,
derived by `[alpha]R` with a fresh `r in x.(any*)` and the contract at
`r` (as `[•*]` before the contract of `print` in (3) of [2];
`examples/qda/basics/foo.qda`). Symbolic execution instantiates it at the frames
of the procedure that it reaches; an instance at a frame of another
procedure (its antecedent `&tar == G` is false there) does not summarise
that frame.

## Variant assertions

An assertion `&tar == G && ... -> ...` with a conjunct
`exists<0> s. [$.0](t < @s t)` (if there is a next iteration, `t`
decreases; `[i.0]` for a recursive call at line `i`) is a variant
assertion. `Plan` puts `t` first among the variant candidates of
`G`. The variant assertion is proved before the loop records and the other
assertions of `G`; it is about one iteration or call, so it is proved
without the recursion schema. Its contract `call.V` is instantiated not
only at the calls of `G` but also at the frames of `G` itself (the frame
of the recursion companion). Its consequent has no diamond, so it does not summarise the
frame: symbolic execution still executes the frame and gets the facts
`0 <= t` and `t' < t` from it where the next iteration or call exists.

A loop contract is also instantiated at a frame of its own procedure, but
only where the sequent is about how the frame ends (no goal state strictly
inside it but its return): there it summarises the frame. This handles
loops in the procedure of the assertion itself.

## Recursion

This is the recursion scheme of Sect. 8.2 of [1] (Thm. 8.2; Fig. 6 shows
its cycle for `INSERT`): *base*, the comparisons and *body* below are its
basic dependent assertions (B), (C) and (D).

For an assertion `A -> psi` of a recursive procedure `F` with
`A = &tar == F && <0>pre`, possibly in a group of procedures that call each other
(each with an assertion of this form, or none; a loop is the group of one
procedure with the call site of its last line), the threads are all
variant candidates `t1, ..., tk` of the group: from variant assertions
first, then from the exit conditions, written with the values at the
entry of the frame (by substituting the assignments before the `if`):
`a - b` for `if a <= b return` or `if a < b return`, `a - b` and `b - a`
for `if a == b return`. If these give no cycle, the search is repeated
with the parameters of the group as further candidates. The search finds a
cycle with the companion

    Q(u), @u &tar == F, @u.0 pre, 0 <= @u.0 t1, ..., 0 <= @u.0 tk  =>  @u psi

For every term and procedure of the group, the basic dependent assertion
*base*

    Q(u), @u &tar == F, @u.0 pre, @u.0 t < 0  =>  @u psi

(the procedure returns without recursion if `t` is negative) must hold; a
term for which it does not is dropped. For every call site and term, a basic
dependent assertion decides whether the term decreases (`t' < t`) or does
not increase (`t' <= t`) when the call is reached; its antecedent has only
the conjuncts of `pre` about the variables of the term (so that it is the
same for contracts of a procedure with different preconditions, and found
in the cache; the scalar conjuncts, without quantifiers, arrays, `Perm`
or relation symbols, are kept too). At a call site where no term
decreases but several do not increase, a basic dependent assertion
decides whether one of them decreases on every path to the call (the
disjunction of their decreases): for `GCD`, `a` or `b`. A term that
decreases at no call site, not even as part of such a disjunction, is
dropped: it cannot progress on a cycle. A procedure of the group without an
assertion is passed through: a call site is then a path `i.j...` of calls
through such procedures to one with an assertion (`examples/qda/arith/gcd_helper.qda`:
`GCD` calls `GCD_HELPER`, which calls `GCD`, so the call site is `2.0`), and
every cycle of calls must pass through a procedure with an assertion. With
the hypothesis at every call site `x.i` into the group

    @x.i(&tar == G && <0>(pre' && c) -> psi')

(the comparisons and the disjunction as the condition `c`), the basic
dependent assertion
*body* of every procedure of the group is proved once:

    Q(u), @u &tar == F, @u.0 pre, H_1, ..., H_r  =>  @u psi

(if the calls keep their contracts, the frame keeps its own). The search
for the cycle then needs no symbolic execution: at the companion it cuts
in the hypotheses at the calls and closes by *body*; a hypothesis is
decomposed (`Q(x.i)` follows from `Q(x.i.0)` by `prefix`, not by the
program rule `tar-Q`), the precondition and the comparisons of the callee
are cut in (the comparisons are the thread pairs, Def. 6.8 of [1]), the
disjunction is split (each case has a decreasing term), and the sign of
every term at the callee is split: a negative one closes by *base*, else
the branch reaches the companion of the callee: a back-link if it lies
below on the branch, otherwise that companion is derived in the same way
through the callee's *body* (one companion per procedure of the group,
Thm. 8.2 of [1]). The global thread condition, checked by
Cyclist, decides whether every cycle makes progress: a single decreasing
variant, but also a lexicographic order such as Ackermann's `(m, n)`, which
needs no order of the terms, because on every infinite path either `m`
decreases infinitely often, or from some call on `m` stays and `n`
decreases. The general form of the assertion follows with the same sign
splits at `w`, from *base* and the companion.

### Diamonds over iterations

A consequent with a box over iterations (`[$*.0] chi`) is an invariant
(Lemma 8.1 of [1], above); a diamond over iterations (`<$*.1.2> chi`:
some iteration reaches a state, `examples/qda/interactive/phone.qda`) is a contract,
proved by the recursion scheme like any other. In *body*, the hypothesis
at the call `u.$` gives `<$*.1.2> chi` at `u.$`, and the goal at `u` is
closed by the membership `x in u.$.$*.1.2` (the member matches compose
an atom `x in u.$.$*` with the words before and after it). In the
antecedent (`<$*.2> chi` as a precondition, `examples/qda/interactive/dice.qda`),
`x in u.$*` is split by `in-*-L` (`x = u` or `x` in a later iteration)
where the frame `u` is shown to stop before a line (*base*: `Q(u.j)` to
prove; the later iteration gives it by `prefix` and `pred-line`) or where
a hypothesis is about a later iteration (*body*).

### Body specifications (callbacks from unknown code)

An assertion or assumption

    &tar == F && <0>pre && R_1 && ... && R_k -> psi
    R_j = exists<0> e. [any*](&tar == G_j && <0>(pre_j && c_j) -> psi_j)

(src/qda/README.md) is the *body* of `F` in the recursion scheme, with the
hypotheses `R_j` at the frames inside a frame of `F` instead of at its
call sites: `pre_j` is the precondition of `G_j` (needed at its companion
and for its contract), and `c_j` is about the entry `e` of the frame of
`F`; both may be any conjuncts under `<0>`. Its
procedure calls the `G_j` in the call graph (for unknown code, the only
edges out of it). In a group, `F` has the contract `&tar == F && <0>pre ->
psi`, a companion and base cases like any other procedure, but no
symbolic execution of its code:

* *body*: `Q(u), Q(u.0), @u &tar == F, @u.0 pre, R_1..R_k at u => @u psi`
  follows from the specification by `->L` (the witness of `exists<0> e.`
  is `u.0`);
* *base*: with `t < 0` at `u.0`, a cut with each `R_j` gives a frame
  `sigma in u.(any*)` of `G_j` (`[alpha]R`), and `c_j` gives `t < 0` at
  `sigma.0` (the base case of `G_j`) or a contradiction;
* in the cycle, the companion of `F` at a frame `y` cuts in the `R_j` at
  `y`; the frame `sigma in y.(any*)` of `G_j` is then a call site: `c_j`
  gives the comparisons (`arith`), the signs are split, and the branch
  reaches the companion of `G_j` at `sigma`.

The companion of `F` at a frame `y.i` (a call of `F`) is generalised by
`wk` and `subst` to a fresh state variable, so that a frame of `F` inside
it can link back to it (`F` calling itself back). `Q(u.0)` is in the
companion: it is the witness of `e`.

A body specification is not itself proved by the search for recursions:
about a procedure with a body it is proved from the code, with the
hypotheses `R_j`, and is then registered before the other assertions about
the procedures on a cycle with it, which use it instead of the code; the
assertions about procedures with body specifications come last. In its
proof, symbolic execution instantiates the `[any*]` of the `R_j` at the
frames of known procedures below, for each procedure at the first one on
the way down (the frames below such a frame are its own, and executing
them would not end). The candidate terms do not come from the code of such
a procedure.

*Callbacks by a path.* For unknown code (an `extern` procedure `F`),
`R_j` may also be `[alpha](&tar == G_j && <0>pre_j -> psi_j)` for a
relation `alpha` other than `any*`: the calls of `G_j` by a library
procedure, through its own code (`[1.$*.1]` in
`examples/qda/libraries/fold_range.qda`: line 1, the iterations of the loop, its
line 1), as a client sees the library (`count_compositions.qda`). The
frame `sigma in y.alpha` of `G_j` is then the call site, and its
membership stays an atom (it is not decomposed). The comparisons at it
come from a contract of `F` of the form `exists<0> e. [alpha](&tar == G_j
-> <0>c)` (`rangeBound`: these calls have the bound `n` of `FOLD_RANGE`):
`c` at `sigma.0` about `y.0`, by a cut whose first premise is a basic
dependent assertion. Such a contract, about frames of another procedure,
does not summarise the frame and is offered also at the frames of its own
procedure.

*Hypotheses about the frames below.* A conjunct `[alpha] phi` of the
antecedent of an assertion `&tar == F && <0>pre && ... -> psi` about a
procedure with a body (as `[$*.1](StepPre -> StepPost)` of `loopPost` in
`examples/qda/libraries/fold_range.qda`) is part of its precondition, at the frame
itself: in the recursion scheme it is in the companion and in the
antecedent of the hypotheses at the call sites. Where such a hypothesis
is applied at a frame `y` below a frame `w` with the same box, `@y [beta]
phi` follows from `@w [alpha] phi` if `y` is a word below `w` (as `w.1`
or the next iteration `w.$`): `[alpha]R` with a fresh `r in y.beta`, its
membership decomposed, and `[alpha]L` at the state the goal is about,
where `r in w.alpha` is derivable by matching a member. That state is
the label of the goal, or a state of a rigid goal: `phi` rigid at `r`
(as `&tar != DISPENSE` of a rely by a path, `[$*.(1 | 2).any*](&tar !=
DISPENSE)`) is normalised to a formula about `@r`, as `11 != @r &tar`,
with no label. In the cyclic
prover, such a goal stays whole for symbolic execution. A loop record
(`Plan`, an invariant or exit assertion by a path) carries the
hypotheses to the frame of its loop: their relations are derived by the
path to it (Brzozowski derivatives), as `[1.$*.1.$*.1]` at `ASORT` gives
`[$*.1.$*.1]` at `ASORT_LOOP` and `[$*.1]` at `AINSERT`
(`examples/qda/libraries/adt_sort.qda`); they are part of `X(x)` and of the
precondition of the loop contract.

If `F` is on no cycle through procedures without a proved contract (e.g.
unknown code that calls back procedures with proved contracts, or all
others on its cycles proved already), its contract needs no recursion: by
`->R`, the specification and `->L`, each `R_j` at `w` follows by
`exists-alpha-R` with the witness `w.0` (`Q(w.0)` by a basic dependent
assertion, rule `frame`), `[alpha]R` with a fresh frame `sigma` in
`w.(any*)`, and the contract of `G_j` at `sigma` (`childrenPost` in
`examples/qda/libraries/tree_count.qda`). In the order of the assertions, a
procedure with a body specification comes after those it may call back.
In a recursion, the same steps give the hypotheses `R_j` about
procedures outside the group (with proved contracts) in the body (D) of
`F`; only those about the group are at the companions
(`examples/qda/libraries/sum.qda`).

### Frames below a frame

A contract may be about all frames below its frame: `&tar == G -> [any*]
psi`, or with a binder `forall[any*] s.` (`examples/qda/interactive/atm.qda`, (8b):
no frame below calls DISPENSE, or every one that does is `s`). It is
proved like any other contract, by the recursion scheme if `G` is on a
cycle of the call graph (a loop: the hypothesis at the call `u.$`). Two
steps make this work, both one level deep:

* *Splitting.* Symbolic execution splits a state `x in t.(any*)` that the
  sequent is about (from `[any*]R` or `forall-any*-R` of a goal) once the
  program is executed up to it: `x = t`, or `x in t.a.(any*)` for each
  letter `a` of the frame `t` (`in-*-L`, `prefix`, `in-any-L`, `in-a-L`,
  `in-eps-L`). A line that is not a call has no frame below (`no-call`),
  the return state neither (`no-child`); a goal `tar(x) != G` is
  decomposed by `!R`, so that `frame` and `no-call` refute `tar(x) = G`
  at a line that is not a call. The split is not repeated at a frame
  whose frames below a hypothesis summarises (`[any*]` or `forall[any*]`
  at it), at a recursive call without a hypothesis, nor beyond the
  bound on the iterations.
* *Summaries.* At a call frame `t.i`, the contract of the callee (a proved
  one, an assumption for unknown code, or the hypothesis of the
  recursion) gives `[any*] psi` at `t.i`; `[alpha]L` instantiates it at
  the states below `t.i` (`x in t.i.(any*)`, also below a state of such
  an atom: matching the member derives the atom). A hypothesis with
  `[any*]` summarises its frame, as one with a diamond (the body is not
  executed), only where the sequent is about how the frame ends, as a
  loop contract: no formula but the hypotheses is about a state strictly
  inside the frame (other than its return), by its states or by the
  words of its modalities. Elsewhere it only adds facts and the body is
  executed: a contract about all frames below (as "no payout") says
  nothing about the calls that other assertions are about. A hypothesis
  whose `&tar == G` cannot hold at a frame (`tar` known to be another
  procedure, or nothing known of it) is not tried there, neither for the
  summary nor for the split below the frame.

In the cyclic prover, a goal `[any*] psi` of the recursion's own contract
stays whole (it is what the body *body* and the hypotheses at the calls
are about). Other goals `[any*] psi` are decomposed by `[alpha]R`, and the membership
`x in t.(any*)` is kept in the leaf for the split; goals over
`alpha.any*` are left to symbolic execution whole.

## Symbolic execution

`Symex` proves a basic dependent assertion by a finite derivation:

* it decomposes formulas with invertible logical rules;
* it instantiates a box `[alpha]` in the antecedent at the known states
  that `alpha` leads to (for a relation with a star: at the frames below,
  see "Body specifications");
* it applies the hypotheses about callee frames (by `->L`) when their
  antecedent follows from what is known; the body of such a frame is not
  executed; if no hypothesis applies to a frame of a loop-free procedure,
  the call is executed instead;
* it gets `Q(tau)` from `@tau &tar == G` (`tar-Q`);
* it shows a membership `tau' in tau.alpha` (a witness, or a goal of the
  succedent) by matching the member: a path in the product of the states
  with the automaton of `alpha` (an entry and an exit for every
  subexpression), from `tau` at the entry of `alpha` to `tau'` at its
  exit. A step reads a letter (`x` to `x.a`, only towards `tau'` or the
  source of an atom, as only there the states are known) or passes a
  subexpression `beta` by an atom `mu in x.beta` of the antecedent (the
  word between `x` and `mu` is not known, so `beta` is passed as a
  whole). The path, read along `alpha`, gives the right membership rules
  (`in-.-R`, `in-*-R`, ...); the search is breadth first and ends, as the
  states and positions are finite;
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
  `pred-call`, and `pred-return` with one premise at a call whose frame a
  hypothesis summarises: if the caller returned, the call returned) and
  adds the prefixes (`prefix`);
* a goal state of a frame whose return state the antecedent is about
  (`<#> chi` in the antecedent) is executed, to reach the return;
* at an `if`, it branches; a branch whose condition contradicts the
  antecedent closes by `re*, arith` (with the hypotheses that are
  quantifier-free below leading existentials, which Z3 skolemizes);
* it closes the goals by `re*, arith`, `id` and the membership axioms,
  and decomposes `<w>` and `exists<w>` goals with their witnesses (for
  `<0>` at a frame of unknown code, after `frame`).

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
