# Proof Search Strategy

References refer to [README.md](README.md#references).

---

## Table of Contents

* [Two-Layer Architecture](#two-layer-architecture)
* [A Worked Example: `isqrt.qda.md`](#a-worked-example-isqrtqdamd)
* [The Order of the Attempts (`Prove`)](#the-order-of-the-attempts-prove)
* [Reading Program & Assertions (`Plan`)](#reading-program--assertions-plan)
* [The Cyclic Tableau (`Modal_prover`)](#the-cyclic-tableau-modal_prover)
  * [The Program as a Theory](#the-program-as-a-theory)
  * [Invariants](#invariants)
* [Contracts](#contracts)
  * [Variants](#variants)
  * [Contracts of Nested Loops](#contracts-of-nested-loops)
  * [Diamonds Over Iterations](#diamonds-over-iterations)
  * [Body Specifications & Callbacks](#body-specifications--callbacks)
  * [Frames Below a Frame (`[any*]`)](#frames-below-a-frame-any)
* [Symbolic Execution (`Symex_prover`)](#symbolic-execution-symex_prover)

---

## Two-Layer Architecture

Assertions are proved by the **cyclic prover** from lemmas. The
lemmas that depend on the program are **basic dependent assertions**
Grätz 2025, each proved independently by the **symbolic execution prover**
(`Symex_prover`):

| Layer | Allowed Rules | Back-Links (Cycles) |
| :--- | :--- | :--- |
| **Cyclic prover** | Logical rules, lemma applications | Yes (checked by Cyclist) |
| **Symbolic execution (`Symex_prover`)** | Logical rules, program rules | No (finite trees) |

Because the cyclic prover uses no program rules, cycles never depend on program
code, and program code is never needed to justify induction. Loops and
recursion are resolved by its cycles; `Symex_prover` may still unroll a loop
or a recursion whose number of iterations is decided by its branches.

The cyclic prover consists of these modules, each using only those above it:

| Module | Job |
| :--- | :--- |
| `Proof_helpers` | Small steps of derivations, without a search. |
| `Lemmas` | Keeps what is proved or assumed, and what each assertion is used for. |
| `Modal_prover` | The [cyclic tableau](#the-cyclic-tableau-modal_prover) for the modal part; makes all cycles; `Iteration_prover`, `Contract_prover` and `Assertion_prover` are built on it. |
| `Basic_assertions` | Asks `Symex_prover`: proves a [basic dependent assertion](#preparing-a-leaf-for-symex_prover) as a lemma. |
| `Iteration_prover` | The program as the theory of the tableau, for assertions about iterations, such as [invariants](#invariants). |
| `Contract_prover` | The program as the theory of the tableau, for [contracts](#contracts). |
| `Assertion_prover` | Proof steps for an assertion; the [order of the attempts](#the-order-of-the-attempts-prove) is the planning's (`Prove`). |

### General Form & Procedure Contracts

Every assertion `phi` is proved in two forms:

1. **General frame form:** `Q(w) => @w phi` for a free frame `w`.
2. **Root form:** `=> @eps phi`, derived from the general form using `Q(eps)`
   (which follows from the antecedent of `phi`—e.g., `<0>pre` yields `Q(0)`
   and `prefix` yields `Q(eps)`—or directly).

When `phi` has the shape `A -> psi` with `&tar == F` in `A`, `=> @w phi`
follows from the general form in the same way, because `@w &tar == F` yields
`Q(w)` via the program rule `tar-Q` (discharged as a basic dependent
assertion). This produces the **contract** of `F` (lemma `call.NAME`), which
requires no `Q` hypothesis and can therefore be taken by a basic dependent
assertion as a hypothesis at the frame of any call of `F` before that call is
reached.

* **File order:** The file is read from top to bottom. Each assertion may use
  the assumptions and assertions before it that it names after `by`, so the
  assertions about a procedure come after those of the procedures it calls.

---

## A Worked Example: `isqrt.qda.md`

This section traces a complete proof across both layers, with the lemmas
that `--proofs` prints. To reproduce it:

```bash
cyclist qda prove examples/qda/arith/isqrt/isqrt.qda.md --proofs --stats
```

**Program and assertions.** `BISECT` is a `repeat` loop that halves the
interval `[lo, hi)` until `hi = lo + 1`:

```repeat
fn ISQRT(n, lo)
  0 lo = 0
  1 hi = n + 1
  2 call BISECT(n, ref lo, ref hi)

fn BISECT(n, lo, hi)
  0 if hi <= lo + 1 return
  1 mid = (lo + hi) / 2
  2 lo = mid * mid <= n ? mid : lo
  3 hi = mid * mid <= n ? hi : mid
  $ repeat
```

```qda
assert bisectRet:
  &tar == BISECT && <0>(lo < hi && lo * lo <= n && n < hi * hi)
    -> exists<0> e. <#>(n == @e n && lo * lo <= n && n < (lo + 1) * (lo + 1));

assert isqrtRet by bisectRet:
  &tar == ISQRT && <0>(0 <= n) -> <#>(lo * lo <= n && n < (lo + 1) * (lo + 1));
```

Below, `pre` and `psi` denote the precondition and consequent of
`bisectRet`, and `u` is a free frame.

### 1. Variant

`bisectRet` is a contract of a procedure that repeats, so it is proved as in
[Contracts](#contracts). There is no variant assertion. From
the exit condition `if hi <= lo + 1 return`, `Plan` takes the term
`t := hi - (lo + 1)` (`a - b` for `if a <= b return`). Below, `t` at a frame
`x` means its value at the entry, `@x.0 hi - (@x.0 lo + 1)`.

If `t < 0` at `u`, the goal must hold without another iteration. Here `pre`
(`lo < hi`) contradicts `t < 0`, so `arith` closes it, and the proof goes on
with `0 <= t`.

### 2. Basic Dependent Assertions (`Symex_prover`)

* **`basic.bisectRet.2`**, the comparison: `t` is smaller in the next iteration.

  ```text
  Q(u), @u &tar == BISECT, @u.0 pre, 0 <= t(u), Q(u.$.0)  =>  t(u.$) < t(u)
  ```

  `Symex_prover` executes the lines 0–3 and closes by `re*, arith`.
* **`basic.bisectRet.3`**, the goal at `u` with the contract assumed at the next
  iteration:

  ```text
  Q(u), @u &tar == BISECT, @u.0 pre, 0 <= t(u), @u.$(&tar == BISECT && <0>pre -> psi)  =>  @u psi
  ```

  `Symex_prover` executes the lines 0–3. Where the loop returns at line 0,
  `psi` closes by `re*, arith`. Where it goes on, the hypothesis is applied at
  `u.4` by `->L`: its antecedent holds by `re*, arith`, and its consequent at
  the return `u.4.#` gives `psi` at `u.#`.

### 3. The Cycle (`Contract_prover`)

The lemma `node.5` is a cyclic proof of its first sequent:

```text
Q(u), @u &tar == BISECT, @u.0 pre, 0 <= t(u)  =>  @u psi              [n]
  (cut)                  the contract at u.$:
    (->R) ...              @u.$ &tar == BISECT, @u.$.0 pre
      (cut)                t(u.$) < t(u)             (lemma basic.bisectRet.2)
        (cut)              0 <= t(u.$)               (arith, from pre)
          (wk) (subst)
            (back-link to n)
    (lemma basic.bisectRet.3)
```

The thread `0 <= t(u)` gets smaller on the cycle, which Cyclist checks. From
`node.5`, `bisectRet` follows with the case `t < 0` above.

### 4. Verifying the Caller (`ISQRT`)

`ISQRT` is not recursive, so `isqrtRet` is one question to `Symex_prover`,
with the contract proved for `BISECT`:

* **`call.bisectRet`**: the contract `@z(&tar == BISECT && <0>pre -> psi)`,
  which needs no `Q(z)`;
* **`call.bisectRet@any*`**: the contract at all frames below a frame, as the
  hypothesis `@w forall[any*] r. ...`;
* **`basic.isqrtRet.4`** (`Symex_prover`): executes lines 0–1, instantiates
  the hypothesis at `w.2` and applies the contract by `->L` instead of
  executing `BISECT`: its precondition at `w.2.0` by `re*, arith`, its
  consequent at the return `w.2.#`. The goal closes by `re*, arith`.

---

## The Order of the Attempts (`Prove`)

The planning (`Prove`) hands each assertion to the provers, with the
assumptions and assertions it names; with `--jobs`, several at a time, each in
a process of its own. An assertion is proved by the first of these that
applies:

1. **Logic:** by the [tableau](#the-cyclic-tableau-modal_prover) without the
   program, from what was proved or assumed before for the same procedure, or
   without a procedure (`examples/qda/features/reuse/reuse.qda.md`). An assertion that
   is true in every program needs none of it (`second` in
   `examples/qda/features/unknown/unknown.qda.md`). In a file without a program, this is
   all. What is proved in this step is used later like any other assertion
   (also where `by` names it, but not those it was proved from).

   These assertions hold at every frame, so the tableau uses them at every
   state it reaches, as a modal tableau uses global assumptions: those
   without a procedure at each new node, those about `F` once the state is
   known to be a frame of `F` (from `&tar == F` in the sequent; elsewhere
   their antecedent decides nothing, and they would only cost case
   distinctions). This gives `[any*] P` from `P`, and the cycle of a
   recursion through unknown code from facts about one call each
   (`examples/qda/modularity/mutual_link/`, by `cyclist qda link`).

   If no step of the tableau proves a sequent, the values at the states known
   may be enough: `0 <= x` follows from `0 < x` after the same call, and
   everything follows if they contradict each other. `Symex_prover` asks Z3 for
   this (`at_known_states`): the tableau itself uses arithmetic only to keep
   the values of states it forgets (step 3 of the tableau), and no
   line of the program is executed.
2. **A contract of a procedure that can reach itself** (by calls or `repeat`),
   or of one with a [body specification](#body-specifications--callbacks): as
   in [Contracts](#contracts).
3. **An assertion about iterations** of a loop or nested calls (a path with
   `*`): by the [tableau](#the-cyclic-tableau-modal_prover) with the program as its
   [theory](#the-program-as-a-theory).
4. **Any other assertion**: by one question to `Symex_prover`.

If one fails, the next one is tried; 3 and 4 exclude each other. What holds in
all iterations or nested calls (`[$*.0] I`, `[3*.0] I`) is not a contract for
2, but that some of them reaches a state (`<3*.1> p`) is: this needs a value
that gets smaller (`examples/qda/features/nested_calls/nested_calls.qda.md`). A variant
assertion is about one iteration or call, so it goes from 1 to 3 directly.

A proved assertion `&tar == F && ... -> ...` is then assumed at the frames of `F`,
and so is one that is assumed or read from another file
(`examples/qda/features/drain/drain_end.qda.md`):

* A **contract** is a hypothesis of the basic dependent assertions at the calls
  of `F`.
* An **invariant** (an assertion about the iterations of `F`) is assumed by the
  tableau where it enters `F`. It is no contract: it says nothing about how
  `F` ends.
* A **variant assertion** gives terms that get smaller, for the proof of a
  contract.

If an assertion joins several contracts (by `&&`, or `||` in the antecedent),
each of them is used like an assertion of its own. An assertion that names no
procedure, such as `[any*](&tar == SERVER -> psi)`, is a hypothesis at every
frame.

### Preparing a Leaf for `Symex_prover`

Before handing a sequent to `Symex_prover`:

1. **Weakening:** The sequent is weakened to relevant rigid and labeled
   formulas, plus `Q(x)` for the states with the same base variables.
2. **Contracts:** At each frame `x` with a known procedure (`@x &tar == F`),
   the contract `=> @z psi` of every procedure called inside `F`
   (transitively; for a loop or recursion also `F` itself, for its next
   iteration or recursive call) is added as one hypothesis
   `@x forall[any*] r. @r psi[r/z]`. It is derived by `forall-R` with a fresh
   `r in x.(any*)` and the contract at `r` (as `[•*]` before the contract of
   `print` in (3) of Grätz 2025; `examples/qda/simple_programs/foo/foo.qda.md`).
   `Symex_prover` instantiates it at the frames of the callee that it reaches
   (see [Frames Below a Frame](#frames-below-a-frame-any)), so the call sites
   need not be known in advance. At `x` itself, only what does not say how the
   frame ends is added, such as `[$.0] p`, variant assertions, and contracts
   about the frames below. It only adds facts, but a contract with `<#>` would
   be used instead of the body. Assertions about iterations are for the
   tableau.
3. **Discharge:** `Symex_prover` proves the leaf, and it is closed with a
   lemma application.

A question is asked with the contracts first and, if this fails, without them:
a contract hides the body, where the goal may be.

### Caching & Canonicalization

Two caches avoid redundant proof search, both keyed by the text of the
sequent:

* **Lemma cache:** Every proved basic dependent assertion is registered as a
  lemma; identical leaves close immediately.
* **Failure cache:** Any sequent that fails under a given set of available contracts
  is skipped if encountered again.

So that equal sequents are equal as text:

* Fresh variables receive the smallest unused numeric index.
* Next-iteration states (`y in s.$`) and return states (`k in rho.#`) are
  canonicalized to the state terms `s.$` and `rho.#` (`in-a-L`,
  `in-eps-L`),
  and the resulting equality from `in-eps-L` is weakened away.

---

## Reading Program & Assertions (`Plan`)

`Plan` reads off what the other modules need. Nothing here is trusted: a wrong
plan only makes a proof fail.

* **The program:** the calls of a procedure, in the order of its lines, and the
  call graph. A `repeat` is a call of the procedure itself. The iterations of a
  frame `s` are the frames `s.$*`, where `s.$` is the frame of the `repeat`,
  if the last line is one ([calculus.md](calculus.md#the-repeat-statement))
  or a call of the procedure itself. For unknown code, the edges of the call
  graph come from the body specifications.
* **The assertions:** the procedure `F` of an antecedent (`&tar == F`), the
  terms of variant assertions, and body specifications.
* **Exit conditions:** the terms that may decrease, see [Variants](#variants).

---

## The Cyclic Tableau (`Modal_prover`)

A tableau for the modal part of QDA, the modalities over paths and named
states: formulas are decomposed at the current state `m`, the tableau steps
from a state to the next one, until a node is reached again. It knows nothing
about programs. Without a program, it proves the formulas in
`examples/qda/modal/`. The comment at the top of `modal_prover.ml` explains
each step.

A branch only grows: nothing is forgotten, and states are not renamed. The
part of a node about `m` and the states below it is its active part; the rest
is the history.

1. **Rules at `m`:** A formula about `m` is decomposed by the rules of the
   calculus. What says that there is a state (`<a>p`, `exists<r> z` in the
   antecedent, `[a]p`, `forall[r] z` in the succedent) gives a new state `z`
   with `z in m.a` (or `m.w` for a word `w`), and that membership is
   decomposed by the left membership rules (`in-*-L` and `in-u-L` branch, and
   each case is a node). What speaks of all states is used at every known
   state at or below `m` (`exists-alpha-R`), wherever it is said, and stays;
   at another known state only if the instance is rigid, as a formula about
   such a state is not decomposed, and the branch does not come back there.
   If `A` or `B` is known to be true or false, `A -> B` and `A || B` are no
   case distinction. The branch keeps the formulas it has decomposed: one
   that comes again is not decomposed again.
2. **Step:** `m` becomes a state `u` next to it, `m.a` or a `z in m.a` for a
   letter `a`. What speaks of all states is used at `u` first, as far as it
   goes: `[r]p` at `m` gives `[r']p` at `u`, `r'` the derivative of `r` by the
   step; then the instances at `u`.
3. **Link:** A node whose active part repeats that of a node above, moved to
   its state, is proved by a link to it, if every endless path gets closer to
   some state again and again, or has a value that gets smaller again and
   again (`t' < t`, both not negative), as in the thread pairs of the kernel.
   If the state of the node above is a variable and all of it is in the new
   node, the link is a substitution instance. Otherwise the node above is
   generalized: its state becomes a new variable `x`, the states above it in
   its active part become variables too where they stand for another state
   in the new node (one that stands for itself stays, with its relation to
   the states above), and of its history only what holds in the new node
   stays. The node above follows from the generalization by
   `subst`, and the tableau goes on from the generalization, where the new
   node is an instance. A node whose active part repeats without a link
   fails, so the search ends.

### The Program as a Theory

As in an SMT solver, what is not modal logic is left to a theory. The theory
of a program is in `Iteration_prover` and `Contract_prover`; each of its
answers is a basic dependent assertion, proved by `Symex_prover`:

| SMT solver | Here |
| :--- | :--- |
| Theory atoms | The tableau leaves formulas without iterations to the theory, also those about all frames below (`[any*] p`). |
| Theory propagation | Before a step, the theory adds facts: the goal at the next iteration, the procedure called there, the invariants proved for it. Before the step from `m` to a frame `u` below it (a call; a `repeat` is one), what is said of the return of `m` (`[#] p`, `<#> p`) is asked at `u`, a goal `g` as `@u g -> @m g`; what the theory proves goes along, so a goal about `m.#` becomes one about `u.#` (at a `repeat`, the return is that of `m`: `return`, `re-rep-ret`). What is said of all frames below `m` (`[any*] p`) the tableau carries to `u` itself. |
| New lemmas and case splits by the theory | For a [contract](#contracts), the theory asks the tableau to prove it at a call, by a link or at a new node, and then assumes it there. |
| Theory check | When no goal about iterations is left (no star goal, and no position with a star from `m` on), the theory proves the rest. Its questions contain the active part and the values (rigid formulas), but not the facts about which procedure runs at a state above (`n == @t &tar`). |

Without the program (step 1 of the [order of the
attempts](#the-order-of-the-attempts-prove)), the theory is only about values.
It opens no modalities, so the tableau does all its steps first, and the theory
is asked where none of them proves the sequent.

### Invariants

For an invariant `... -> [$*.0] I`, the cycle is that of the induction axiom
of PDL, `p && [r*](p -> [r]p) -> [r*]p` (Segerberg 1977): the link goes from
the next iteration `m.$` to `m`, the thread is the membership `x in m.$*`, and
the theory adds `I` at `m.$`. No variant is needed, also not for a loop that
never ends (`stockNotNegative` in
`examples/qda/features/endless/endless.qda.md`).

`[$*] psi` says something about the frames of the iterations instead of their
entries, such as a bound by the stock at the start (`handOutLimit` in
`examples/qda/features/endless/endless.qda.md`).

The same holds for nested calls: for `[(2 | 3)*.0] I`, the links go from the
frames of both recursive calls to `m`.

An invariant does not give a contract of the loop. To use a loop in a caller,
state what holds at its return:
`&tar == G && <0>I -> exists<0> old. <#>R`.

---

## Contracts

A contract of a loop or a recursive procedure is proved by the
[tableau](#the-cyclic-tableau-modal_prover), too, with the same nodes and links. A
`repeat` is a call. The theory (`Contract_prover`) chooses the calls, and says
which values get smaller on the way to them: a link is allowed if a value gets
smaller, as for an invariant if a way gets shorter.

For a contract `A -> psi` with `A = &tar == F && <0>pre && ...`, a **node** is
a frame `m` of `F` with `A`, and with `0 <= t` for the [variants](#variants)
`t` of `F`. Its goal is `psi`:

```text
Q(m), @m &tar == F, @m.0 pre, 0 <= @m.0 t1, ..., 0 <= @m.0 tk  =>  @m psi
```

1. **Calls:** The calls of `m` are tried in the order of the lines. `y` is the next
   frame of a procedure with a contract in this assertion. Procedures without
   one are passed through: `y` is then `m.i.j...`
   (`examples/qda/arith/gcd/gcd_helper.qda.md`).
2. **Compare:** Is `t` smaller at `y` than at `m`, or at least not larger?
   `Symex_prover` is asked for each `t`, with the contracts assumed so far at
   the calls before.
3. **Link:** The contract at `y` is proved by a link to a node above, if every
   endless path, with this link, has a term that gets smaller again and again and
   is never larger (the global condition of Cyclist). Otherwise `y` is a new
   node. If this succeeds, the contract is assumed at `y`. If not, nothing
   is assumed, and `Symex_prover` executes the body of the call, but does
   not enter the procedure of `y` again (unless it has a body
   specification): unrolling it would end only if the branches decide the
   number of iterations, and that is left to the next steps of the [order of
   the attempts](#the-order-of-the-attempts-prove). So a goal that needs no
   later iteration is still proved here, and one that needs them fails at
   once, also for a loop that has no variant (`requestEndsIf` in
   `examples/qda/interactive/atm_pci/atm_pci.qda.md`).
4. **Ask:** The goal at `m`, with the contracts assumed, is one question to
   `Symex_prover`.

Different paths may have different variants: lexicographic orders such as
`(m, n)` of Ackermann's function (`examples/qda/arith/ackermann/ackermann.qda.md`) need
no order of the terms. On every endless path either `m` decreases again and
again, or from some call on `m` stays and `n` decreases.

**Contracts that need each other** are written as one assertion, joined by `&&`, or
with `||` in the antecedent if they have the same consequent:

```qda
assert both:
  (&tar == PING && <0>pre -> psi) && (&tar == PONG && <0>pre' -> psi');
```

(`examples/qda/features/pingpong/pingpong.qda.md`; with `||`:
`examples/qda/arith/lex_loops/lex_loops.qda.md`).

Such a group is not needed if one contract is enough, as the other procedures are
passed through.

### Variants

The terms `t` of a procedure `F` are

* those of the [variant assertions](specification.md#termination-variants)
  about `F`;
* those of the exit conditions of `F` and of the procedures passed through, in
  terms of the values at the entry (the assignments before the `if` are
  substituted): `a - b` for `if a <= b return` or `if a < b return`; `a - b` and
  `b - a` for `if a == b return`; both sides of `||`;
* those of the conditions `t < @e t` in a body specification of `F`.

A term is used only if the goal holds directly where `t < 0`, without another
iteration or recursive call (`Symex_prover` does not enter the procedure again
here).

A **variant assertion** `&tar == F && ... -> exists<0> e. [r](t < @e t)` is about a
later frame on the path `r` from `F` (`[$.0]`: the next iteration, `[i.0]`: the
call at line `i`, `[$.$.0]`: through another procedure). It is proved
before it is used, like any assertion. For contracts of several procedures,
the paths that lead from `F` back to `F` through the others are read off the
program, and such assertions are proved for them.

### Contracts of Nested Loops

The contract of an inner loop `G` may name values of the procedure `F` that
calls it, if it is stated from there:

```qda
assert bubPost:
  &tar == PASS -> exists<0> p.
    [2](&tar == BUB && <0>(... @p n ...) -> <#>(... @p n ...));
```

It is proved for any frame of `G` and any state `p`, and
used at the call in line 2 of `PASS`. A contract can name the values of
the direct caller; what is known further up is passed on by the contracts in
between. `exists<0> e.` after the arrow names the entry of `G` itself.

### Diamonds Over Iterations

* **Box consequent** (`[$*.0] chi`): an invariant, proved by the
  [tableau](#the-cyclic-tableau-modal_prover).
* **Diamond consequent** (`<$*.1.2> chi`: some iteration reaches a state,
  `examples/qda/interactive/phone/phone.qda.md`): a contract like any other. The
  contract assumed at the call `u.$` provides `<$*.1.2> chi` at `u.$`, and the
  goal at `u` is closed by the membership `x in u.$.$*.1.2` (member matching
  composes an atom `x in u.$.$*` with the words before and after it).
* **Diamond antecedent** (`<$*.2> chi` as a precondition,
  `examples/qda/interactive/dice/dice.qda.md`): `x in u.$*` is split via `in-*-L`
  (`x = u` or `x` in a later iteration) where the frame `u` is shown to stop
  before a line or where a hypothesis is about a later iteration. Such a
  precondition can also make a loop end without a variant, as the
  membership is the thread of the cycle: `<$*>[inner](&tar == AUTHORIZE ->
  [#]response != 1) -> ... -> <#>TRUE` (`requestEndsIf` in
  `examples/qda/interactive/atm_pci/atm_pci.qda.md`): in the last iteration
  the loop returns, in an earlier one the goal `<#>TRUE` goes on to the next
  iteration (see the theory propagation in [The Program as a
  Theory](#the-program-as-a-theory)).

### Body Specifications & Callbacks

An assertion or assumption of the form

```text
&tar == F && <0>pre && R_1 && ... && R_k -> psi
R_j = exists<0> e. [any*](&tar == G_j && <0>(pre_j && c_j) -> psi_j)
```

(see [specification.md](specification.md#callbacks--body-specifications)) takes the
place of the code of `F`: `F` calls the `G_j` in the call graph (for unknown
code, these are the only edges out of it).

A node of `F` has the goal `psi`, which follows from the specification by `->L` if
the `R_j` hold. So for each `R_j`, the next frame `y` is *any* frame in
`m.(any*)` that is a frame of `G_j` with `pre_j` and `c_j`. What `c_j` says about
`t < @e t` answers the question whether `t` is smaller at `y`. The contract of
`G_j` at `y` is proved by a link or a new node as above, or it is a contract
proved before (`examples/qda/modularity/array_sum/sum.qda.md`).

* A procedure with a body specification that is on a cycle with the contract to
  be proved gets the contract `&tar == F && <0>pre -> psi`, if none is proved yet.
* For a procedure with a body, the specification is proved from its code, with
  the hypotheses `R_j`. `Symex_prover` instantiates the `[any*]` of the `R_j`
  at the frames of known procedures below, for each procedure at the first one
  on the way down (the frames below such a frame are its own, and executing
  them would not end). It must come before the assertions that use it.

If `F` is on no cycle (e.g., unknown code that calls back procedures with
proved contracts), there is only the first node, without links: by `->R`, the
specification and `->L`, each `R_j` at `w` follows by `exists-alpha-R` with
the witness `w.0` (`Q(w.0)` by a basic dependent assertion, rule `frame`),
`[alpha]R` with a fresh frame `sigma` in `w.(any*)`, and the contract of `G_j`
at `sigma` (`childrenPost` in `examples/qda/modularity/tree_count/tree_count.qda.md`).

#### Callbacks by a Path

For unknown code (`extern F`), `R_j` may use a relation `alpha` other than
`any*`, such as `[1.$*.1](&tar == G_j && <0>pre_j -> psi_j)`: the calls of
`G_j` by a library procedure through its loop
(`examples/qda/modularity/count_compositions/fold_range.qda.md`: line 1,
the iterations of the loop, its line 1), as a client sees the library
(`count_compositions.qda.md`).

* The next frame is then any `sigma in y.alpha` of `G_j`, and this membership
  stays an atom (it is not decomposed).
* The comparisons come from a library contract of the form
  `exists<0> e. [alpha](&tar == G_j -> <0>c)` (`rangeBound`): `c` at
  `sigma.0` about `y.0`, by a cut whose first premise is a basic dependent
  assertion.
* Such a contract, about frames of another procedure, does not summarize the
  frame and is offered also at the frames of its own procedure.

#### Hypotheses About the Frames Below

A box conjunct `[alpha] phi` in the antecedent of an assertion
`&tar == F && <0>pre && ... -> psi` about a procedure with a body (e.g.,
`[$*.1](\StepPre(i, n) -> \StepPost(acc))` of `loopPost` in
`examples/qda/modularity/count_compositions/fold_range.qda.md`) is part of
`F`'s precondition: it is in each node and in the contracts assumed at the
calls.

Where such a hypothesis is applied at a frame `y` below a frame `w` with the
same box, `@y [beta] phi` follows from `@w [alpha] phi` if `y` is a word below
`w` (as `w.1` or the next iteration `w.$`):

1. `[alpha]R` with a fresh `r in y.beta`, its membership decomposed;
2. `[alpha]L` at the state the goal is about, where `r in w.alpha` is
   derivable by member matching. That state is the label of the goal, or a
   state of a rigid goal: `phi` rigid at `r` (as `&tar != DISPENSE` of a rely
   by a path, `[$*.(1 | 2).any*](&tar != DISPENSE)`) is normalized to a
   formula about `@r`, as `11 != @r &tar`, with no label.

In the cyclic prover, such a goal stays whole for `Symex_prover`.

A contract of a loop that needs such a hypothesis states it itself, with the path
from its own frame: `[1.$*.1.$*.1]` at `SORT` is `[$*.1.$*.1]` at `LOOP` and
`[$*.1]` at `INSERT` (`examples/qda/modularity/sort_api/insertion_sort.qda.md`).

### Frames Below a Frame (`[any*]`)

Contracts quantifying over all frames below their frame (`&tar == G ->
[any*] psi`, or with a binder `forall[any*] s.`, as in
`examples/qda/interactive/atm/atm.qda.md`, (3g): every frame below that calls
`DISPENSE` is `s`) are proved like any other contract (a loop:
with the hypothesis at the call `u.$`). Two one-level-deep mechanisms make
this work:

1. **Splitting:** Once `Symex_prover` has executed up to a state
   `x in t.(any*)` that the sequent is about (from `[any*]R` or
   `forall-any*-R` of a goal), it splits `x = t` vs. `x in t.a.(any*)` for
   each letter `a` of the frame `t` (`in-*-L`, `prefix`, `in-any-L`, `in-a-L`,
   `in-eps-L`).
   * A line that is not a call has no frame below (`no-call`), the return
     state neither (`no-child`).
   * A goal `tar(x) != G` is decomposed by `!R`, so that `frame` and `no-call`
     refute `tar(x) = G` at a line that is not a call.
   * The split is made also where a hypothesis is a box over the frames
     below `t` (`[any*]` or `forall[any*]` at it): `[alpha]L` instantiates
     it at `x` as well, and the split tells where `x` is. Not beyond
     `--unroll`.
2. **Summaries:** At a call frame `t.i`, the contract of the callee (a proved
   one, an assumption for unknown code, or the hypothesis of the recursion)
   gives `[any*] psi` at `t.i`; `[alpha]L` instantiates it at the states
   below `t.i` (`x in t.i.(any*)`, also below a state of such an atom: member
   matching derives the atom).
   * Like diamond contracts, `[any*]` contracts summarize a frame (skipping
     body execution) only where the sequent is about how the frame ends: no
     formula but the hypotheses is about a state strictly inside the frame
     (other than its return), by its states or by the words of its
     modalities.
   * Elsewhere they only add facts and `Symex_prover` executes the body: a
     contract about all frames below (as "no payout") says nothing about the
     calls that other assertions are about.
   * A hypothesis whose `&tar == G` cannot hold at a frame (`tar` known to be
     another procedure, or nothing known of it) is not tried there, neither
     for the summary nor for the split below the frame.
3. **Instances:** A hypothesis `@x [any*] psi` or `@x forall[any*] r. psi`
   whose states below `x` are not known otherwise is instantiated at a
   frame `t` below `x` with a known procedure G, if
   * its antecedent allows G (`&tar == G`, as above);
   * `t` is the first frame of G on the way from `x` (the frames below it
     are its own; always so if G does not reach itself);
   * and, for an antecedent about the entry (`<0>P`), `t.0` is not a goal
     at a state named by a membership or in a frame entered again (a next
     iteration or recursive call): the instance would need that goal.

**In the cyclic prover**, goals `[any*] psi` decompose via `[alpha]R`, and the
membership `x in t.(any*)` is kept in the leaf for splitting in
`Symex_prover`; goals over `alpha.any*` are left to `Symex_prover` whole.

---

## Symbolic Execution (`Symex_prover`)

`Symex_prover` first asks Z3 whether the values at the states known are enough
(`at_known_states`). If not, it proves the basic dependent assertion via a
finite derivation using a single-pass search that goes back only in its last
step:

1. **Invertible decomposition:** Applies invertible logical rules. The
   one-point rule and quantifiers over values moved inward
   ([calculus.md](calculus.md#list-of-derived-rules)) give an equivalent
   form, which replaces the old one (weakening), so that it is not derived
   again.
2. **Box instantiation:** Instantiates antecedent boxes `[alpha]` at the known
   states that `alpha` leads to (for a relation with a star: at the frames
   below, see [Body Specifications & Callbacks](#body-specifications--callbacks);
   for another relation that is not a word, as `inner`: at the known states
   below).
3. **Contract application:** Applies callee hypotheses via `->L` when their
   antecedents follow from what is known; the body of such a frame is not
   executed (a proof that needs the body does not name the contract after
   `by`: [specification.md](specification.md#contracts--invariants)).
   If no hypothesis applies to a frame of a loop-free procedure, the call is
   executed instead. If no antecedent follows, but one of them must
   hold (`x < 0` in one contract, `0 <= x` in another one), these are the cases,
   as few as possible (any such choice). This is one question to Z3, and it
   comes last (`examples/qda/features/cases/cases.qda.md`).
4. **Frame well-formedness:** Derives `Q(tau)` from `@tau &tar == G` via
   `tar-Q`. A known state without a child (a return state or a line that is
   not a call) is no frame: `@tau &tar != G` for each `G` it is compared
   with, as `@tau &tar == G` gives `Q(tau.0)` (`frame`), which `no-child` or
   `no-call` closes.
5. **Member matching:** Proves `tau' in tau.alpha` (a witness, or a goal of
   the succedent) by breadth-first search over the product of known states
   and the automaton of `alpha` (an entry and an exit for every
   subexpression). A step reads a letter (`x` to `x.a`, only toward `tau'`
   or the source of an atom, as only there the states are known) or passes a
   subexpression `beta` by an atom `mu in x.beta` of the antecedent. The path
   gives the corresponding membership rules (`in-.-R`, `in-*-R`, etc.); the
   search ends, as the states and positions are finite.
6. **Forward execution:** Steps through program lines one row of Table 1 of
   Grätz 2027 at a time (`frame`, `tar`, `return`, `step`, also at the end;
   `repeat` as a call) up to the succedent's target
   states. A loop or recursion whose frame no hypothesis summarizes is
   unrolled: its next iteration or recursive call is entered (with
   `--unroll N`, at most `N` frames of a procedure entered again; none in a
   base case).
7. **State normalization:** Makes the states of letters explicit
   (`in-a-L`, `in-eps-L`). A
   return state `tau.#` is a state term, not a fresh variable, so different
   branches produce identical sequents for caching.
8. **Backward state explanation & prefixes:** Explains assumed states via
   `pred-line`, `pred-frame`, `pred-call`, and `pred-return` (with one premise
   at a call whose frame a hypothesis summarizes: if the caller returned, the
   call returned), and adds the prefixes (`prefix`).
9. **Returns in the antecedent:** A goal state of a frame whose return state
   the antecedent is about (`<#> chi` in the antecedent) is executed, to reach
   the return.
10. **Branching & closure:** Forks at `if` statements, pruning infeasible
    branches with `re*, arith` (with the hypotheses that are quantifier-free
    below leading existentials, which Z3 skolemizes). Closes goals via
    `re*, arith`, `id`, and membership axioms, and decomposes `<w>` and
    `exists<w>` goals with their witnesses (for `<0>` at a frame of unknown
    code, after `frame`). A goal `phi && psi` or `phi <-> psi` that is still
    open is split (`/\R`, `<->R`), and each part is executed on its own.
11. **A known state as witness:** A goal `<alpha> phi` (or `exists<alpha>`)
    whose path is not a word takes each known state below as its witness in
    turn, if the membership follows from the atoms of the antecedent (as in
    step 5); its conjuncts are executed one by one. In the premise of a
    witness only the goals of the instance are searched: the other goals were
    searched in the sequent above, and one that closes the premise alone
    closes that sequent as well (instances of two goals that close only
    together by arithmetic are not found).

Because all non-closing steps except the last one only add formulas, they are
invertible: `Symex_prover` commits to the first applicable step without
backtracking; if its premises fail, it tries closing rules on the sequent
itself before failing. So a false basic dependent assertion fails after one
pass through the execution. The last step chooses, so it comes when nothing
else applies, and the known states are finite.

**Order:** Where several formulas fit a step, it takes the first in the order
of the sequent's sets: formulas about older states first, otherwise in an
arbitrary but fixed order. Fresh state variables are numbered in the order
they are made (`Ast.fresh_state`), so their names sort by age, after the
states of the assertion (as `_w`). The order changes the time, not what is
proved: a step that only adds formulas is repeated until none applies, and
the closing steps try every goal.

**Limits:** If the branches do not decide the number of iterations, the
unrolling does not end. Without `--unroll`, a warning is printed after
`--unroll-warn` (10) frames of a procedure entered again. With `--unroll N`,
execution enters at
most `N` frames of a procedure again (next iterations and recursive calls,
counted per procedure; so a recursion with several calls does not branch beyond
it either). Solver queries are limited by `--rlimit`.

> **Note:** `--unroll` limits the proof search, not the executions: this is
> not bounded model checking, which ignores longer executions (unsound for
> them). A branch beyond `--unroll` is not proved, so the attempt fails; a
> proof covers every execution, loops and recursion by induction. The
> prover is sound but not complete: a failure does not mean that the
> assertion is false.
