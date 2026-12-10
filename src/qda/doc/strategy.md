# Proof Search Strategy

References `[n]` refer to [../README.md](../README.md#references).

---

## Table of Contents

* [Two-Layer Architecture](#two-layer-architecture)
* [A Worked Example: `isqrt.qda`](#a-worked-example-isqrtqda)
* [Cyclic Prover Search (`Logic`)](#cyclic-prover-search-logic)
* [Loop & Recursion Records (`Plan`)](#loop--recursion-records-plan)
* [Loop Lemmas & Variant Assertions](#loop-lemmas--variant-assertions)
* [Recursion Scheme](#recursion-scheme)
  * [Diamonds Over Iterations](#diamonds-over-iterations)
  * [Body Specifications & Callbacks](#body-specifications--callbacks)
  * [Frames Below a Frame (`[any*]`)](#frames-below-a-frame-any)
* [Symbolic Execution (`Symex`)](#symbolic-execution-symex)

---

## Two-Layer Architecture

Assertions are proved by the **cyclic prover** (`Logic`) from lemmas. The
lemmas that depend on the program are **basic dependent assertions** [2], each
proved independently by the **symbolic execution prover** (`Symex`):

| Layer | Allowed Rules | Back-Links (Cycles) |
| :--- | :--- | :--- |
| **Cyclic prover (`Logic`)** | Logical rules, lemma applications | Yes (checked by Cyclist) |
| **Symbolic execution (`Symex`)** | Logical rules, program rules | No (finite trees) |

Because program rules never appear in `Logic`, cycles never depend on program
code, and program code is never needed to justify induction. Loops and
recursion are resolved by cycles in `Logic`; `Symex` may still unroll a loop
or a recursion whose number of iterations is decided by its branches.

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

* **Alpha-Equivalence:** Abbreviations in assertions are expanded with fresh
  bound names, so records match preconditions up to bound-variable renaming.
* **Call-Graph Ordering:** Verification proceeds bottom-up along the call
  graph: lemmas and assertions for a procedure are proved after those of the
  procedures it calls. `Plan` computes this order (`Plan.schedule`), and the
  call structure that `Logic` needs (the callees of each line, the call
  sites into a recursion), so that `Logic` does not read the program.

---

## A Worked Example: `isqrt.qda`

This section traces a complete proof across both layers, with the lemmas
that `--proofs` prints. To reproduce it:

```bash
cyclist qda prove examples/qda/arith/isqrt.qda --proofs --stats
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
  4 repeat
```

```qda
assert_helper bisectRet: &tar == BISECT && <0>(lo < hi && lo * lo <= n && n < hi * hi)
  -> exists<0> e. <#>(n == @e n && lo * lo <= n && n < (lo + 1) * (lo + 1));

assert isqrtRet: &tar == ISQRT && <0>(0 <= n) -> <#>(lo * lo <= n && n < (lo + 1) * (lo + 1));
```

Below, `pre` and `psi` denote the precondition and consequent of
`bisectRet`, and `u` is a free frame.

### 1. Ordering & Loop Records (`Logic`, `Plan`)

`ISQRT` calls `BISECT`, so `bisectRet` is proved first. Because `bisectRet`
already has the form `&tar == BISECT && <0>pre -> psi`, no loop record is
needed (nothing is printed under `--records`): the recursion search proves
`bisectRet` directly (see [Loop Contract Lemma](#loop-contract-lemma)), with
the `repeat` at line `4` as its only call site.

### 2. Variant Discovery

There is no variant assertion. From the exit condition
`if hi <= lo + 1 return`, `Plan` extracts the candidate `t := hi - (lo + 1)`
(using `a - b` for `if a <= b return`; see
[Recursion Scheme](#recursion-scheme)).

### 3. Basic Dependent Assertions (`Symex`)

* **`basic.bisectRet.base.BISECT…`** (*base*):
  `Q(u), @u &tar == BISECT, @u.0 pre, @u.0 t < 0 => @u psi`. `Symex` applies
  `frame`, takes the witness `u.0` for `exists<0> e.`, and branches at the
  `if` of line 0; both branches close by `re*, arith`.
* **`basic.bisectRet.body…`** (*body*): proves the same frame assuming the
  contract at the call site `u.4`, with the decrease of `t` as the progress
  condition `c`:

  ```text
  @u.4(&tar == BISECT && <0>(pre && t < @u.0 t) -> psi)
  ```

  `Symex` executes lines 0–3 (`if`, `assign`), applies `tar` and `frame` at `u.4`,
  proves the antecedent of the hypothesis by `re*, arith`, and uses its
  consequent at the return `u.4.#` (`<alpha>L`, `in-#-L`, `return`). The goal
  at `u.#` then closes by `re*, arith`: the rewrite rules replace the values
  at `u.#` by those at `u.4.#`.

### 4. The Cycle (`Logic`)

**`recursion.bisectRet`** builds a cycle around the companion

```text
Q(u), @u &tar == BISECT, @u.0 pre, 0 <= @u.0 t  =>  @u psi       [n0]
```

```text
(cut)                       cut in the hypothesis at u.4
  (->R) ... (prefix)        decompose it
    (cut) (arith)           pre at u.4.0
    (cut) (arith)           t' < t   (progress)
    (cut) (arith)           t' <= t
    (cut) (arith)           0 <= t'  (follows from pre at u.4.0)
    (wk)
      (subst _u.4/_u)
        (back-link to n0)
  (lemma basic.bisectRet.body.BISECT)
```

Arithmetic proves `0 <= t'` from `lo < hi` at `u.4.0`, so the cycle needs no
*base* branch. The thread `0 <= @u.0 t` progresses via `t' < t`, which
Cyclist checks.

**`bisectRet`** (the general form) splits the sign of `t`: a cut with
`0 <= t \/ t < 0` (`arith`), then `\/L` into *base* and the recursion lemma.
The assertion itself follows from it with `Q(eps)` (`prefix`).

### 5. Verifying the Caller (`ISQRT`)

For `isqrtRet`, `Logic` uses the contract proved for `BISECT`:

* **`call.bisectRet`**: the contract `@z(&tar == BISECT && <0>pre -> psi)`,
  which needs no `Q(z)`;
* **`call.bisectRet@2`**: by `[alpha]R`, the hypothesis `@w [2](...)` at the
  call in line 2 of an `ISQRT` frame `w`;
* **`basic.isqrtRet.4`** (`Symex`): executes lines 0–1, instantiates the box
  at `w.2` (`[alpha]L`), applies `tar` and `frame` at `w.2`, and applies the
  contract by `->L` instead of executing `BISECT`: its precondition at
  `w.2.0` by `re*, arith`, its consequent at the return `w.2.#`. The goal
  closes by `re*, arith`.

### 6. Statistics

`--stats` reports 4 basic dependent assertions, 18 solver calls, a recursion
search depth of 5 (within the `12 + 4 * 1` bound), and 20 search nodes for the
largest symbolic execution, with no bounds hit.

---

## Cyclic Prover Search (`Logic`)

On a given sequent, `Logic` applies the first matching step in priority order:

1. **Axiomatic closure:** Close via `id`, membership axioms, or `arith`.
2. **Invertible logical rules:** Apply propositional rules, `->R`,
   `[alpha]R`, left binders, and membership rules (`in-.-L`, `in-a-L`,
   `in-u-L`, `in-eps-L`). Rigid formulas are left for `arith`.
3. **Prefix closure (`prefix`):** Add `Q(tau)` for prefixes and sources of
   memberships.
4. **Loop invariant cut:** For a membership `x in z.a*` (where `a` is the
   iteration letter of a loop record), cut with `X(z)` (proved as the basic
   dependent assertion *init*) and apply the record's invariant lemma.
5. **State witness instantiation:** For `exists<w> s. phi` in the succedent,
   instantiate `s` with `tau.w`; if `Q(tau.w)` is missing, emit it as the
   basic dependent assertion *state*.
6. **Leaf emission (`Symex`):** Otherwise, treat the sequent as a basic
   dependent assertion.

### Preparing a Leaf for `Symex`

Before handing a leaf sequent to `Symex`:

1. **Weakening:** The sequent is weakened to relevant rigid and labeled
   formulas, plus `Q(x)` for states near the succedent's targets.
2. **Hypotheses:** The loop contracts of procedures called in known
   frames are added as hypotheses via lemma applications. If a hypothesis
   `Q(x) => @x phi` refers to a frame `x` that only `Symex` reaches (such as a
   call in the next iteration), `Q(x)` is introduced via a cut and proved as a
   standalone *state* basic dependent assertion without hypotheses.
3. **Discharge:** `Symex` proves the leaf, and `Logic` closes it with a lemma
   application.

### Caching & Canonicalization

Two caches avoid redundant proof search, both keyed by the text of the
sequent:

* **Lemma cache:** Every proved basic dependent assertion is registered as a
  lemma; identical leaves close immediately.
* **Failure cache:** Any sequent that fails at search depth `d` under a given
  set of available contracts and loop lemmas is skipped if encountered again at
  depth `<= d`.

So that equal sequents are equal as text:

* Fresh variables receive the smallest unused numeric index.
* Next-iteration states (`y in s.$`) and return states (`k in rho.#`) are
  canonicalized to the state terms `s.$` and `rho.#` (`in-o-L`, `in-eps-L`),
  and the resulting equality from `in-eps-L` is weakened away.

---

## Loop & Recursion Records (`Plan`)

A procedure `G` **iterates** if its final line is either a `repeat` statement
([calculus.md](calculus.md#the-repeat-statement-extension)) or a tail-recursive
call to `G` itself (such as `SORT_LOOP` in Fig. 1 of [1]). In both cases,
the iterations of a frame `s` are the frames `s.$*`, where `s.$` denotes the
frame at the final line (`u.$ = {u.(n_G - 1)}`). Because `repeat` behaves
like a tail self-call, a loop is treated as a recursion with a single call
site on its last line, and its contract is proved by the recursion search.

### Extracting Invariants & Exit Assertions

`Plan` scans every assertion `A -> B` whose antecedent `A` fixes the root
procedure (`&tar == F`). It traverses `B` through entry binders
(`exists<0> e.`) and boxes and diamonds whose relations are words with `a*`
for the letter `a` of the procedure, along the procedures of the call lines,
recording:

* **Invariant (`I`):** Extracted from assertions of the form `... [w.$*.0] I`
  where `w` reaches a frame of an iterating procedure `G`.
* **Exit assertion (`R`):** Extracted from assertions `... [w.#] R` sharing
  the same `A` and `w`. If none is explicitly stated:
  * For **tail recursion**, `Plan` inherits the caller's exit assertion if `G`
    is called on the caller's final line and `R` only mentions variables
    passed by reference to the parameters of the same name (e.g., `post SORT`
    for `SORT_LOOP`, Sect. 8.3 of [1]).
  * For a **loop**, `Plan` uses `I` and the exit condition (the condition of
    its `if ... return`) when the loop exits only at line `0`.

#### Frame-Level Invariants (`[w.$*] psi`)

An invariant may also describe the iteration frames themselves rather than
their entry states (`... [w.$*] psi`; Lemma 8.1 of [1] with
`chi := tar = G /\ psi`, giving `X(x) := @x(&tar == G && psi)`). This captures
properties of execution *within* a frame (below `x`, not below `x.0`) that
depend on prior iterations—such as a bound by the cash at the start
(`fillLimit` in `examples/qda/interactive/atm.qda`). Because its inductive
step uses contracts of `G` at the next iteration, such a record is prepared
after the other assertions about `G`, and its assertion after it. No
termination variant is required, even for non-terminating loops.

### Lemma Parameterization & Instantiation

In a loop record for frame `_z` (with entry `_z.0`), `Plan` constructs:

```text
chi  =  I && y == @_z.0 y        (for every parameter y preserved across iterations)
exit =  R && y == @_z.0 y        (for loops; R alone for recursion)
X(x) =  @x(&tar == G && @x.0 chi)
```

Any remaining free state variables (such as an outer `old`) become lemma
parameters:

* If a variable with the same name is free in the target sequent, it is
  instantiated directly with that variable.
* Otherwise, if the variable was bound in the original assertion, `Plan`
  records its **shape**: the enclosing procedure `F` and transition letter `a`
  (e.g., `0` for `exists<0> old.`, `1` for `exists<1> mid.`). At proof time,
  the parameter is instantiated only with states `tau.a` of known frames `tau`
  satisfying `@tau.b &tar == F`. Other states could only give useful
  instances by accident, and trying them costs a failed SMT query at every
  call.
* Without a shape, or if no frame of `F` is known, the values are the entry
  states the sequent refers to.

Every instance of a proved lemma is sound, so this only prunes the search.

---

## Loop Lemmas & Variant Assertions

Cyclic lemmas are proved via Cyclist's iterative-deepening search
(`Prover.idfs`) over kernel rules, candidate cuts, and lemma applications,
subject to Cyclist's global thread soundness condition. Cuts of rigid formulas
discharged by arithmetic count as a single search step, so depth bounds measure
proof choices:

* **Invariant search depth:** Default `24` (`--invariant-depth`; examples
  require at most `8`).
* **Recursion search depth:** Default `12 + 4 * k` (`--recursion-depth` +
  `k * --recursion-depth-per-call`), scaling with the number `k` of call sites
  (each hypothesis `R_j` of a body specification counts as a call site).

For a record with procedure `G` (and `a := $`):

### Invariant Lemma (Lemma 8.1 of [1])

```text
Q(x), x in m.a*, X(m)  =>  X(x)
```

Proved by `in-*-L` on `x in m.a*`:

* **Base case (`x = m`):** Closes immediately by `id`.
* **Inductive step:** Obtains `X(m.a)` from `X(m)` via the basic dependent
  assertion *step*:

  ```text
  Q(m), X(m), Q(m.a)  =>  X(m.a)
  ```

  and closes the cycle with a back-link to the companion (substituting `m.a`
  for `m`).

The membership `x in m.a*` serves as the progressing thread at `in-*-L`.
Invariant lemmas require no variant and hold even for non-terminating loops.

### Loop Contract Lemma

```text
=>  @z(&tar == G && <0>chi -> <#>R)
```

Proved by the recursion search (see [Recursion Scheme](#recursion-scheme))
with precondition `chi` and postcondition `<#>R`. Its companion sits at any
frame `u` of `G` with starting frame `z` (and other parameters) fixed, and the
contract is its instance at `z`.

* **Withholding other records:** While this search runs, contracts of other records of
  `G` are withheld so they do not summarize frames of `G` that the search
  executes.
* **Direct proof:** If the assertion that supplied `R` already has the form
  `&tar == G && <0>pre -> psi`, the recursion search proves that assertion
  directly instead.
* **Use:** At each frame `x` that a basic dependent assertion knows
  (`@x &tar == F`), the contracts of `F` are supplied at `x` itself (where
  the sequent is about how `x` ends), and the contract `=> @z psi` of every
  procedure called inside `F` (transitively; for a loop or recursion, `F`
  itself, for its next iteration or recursive call) as one hypothesis
  `@x forall[any*] r. @r psi[r/z]`. It is derived by `forall-R` with a fresh
  `r in x.(any*)` and the contract at `r` (as `[•*]` before the contract of
  `print` in (3) of [2]; `examples/qda/basics/foo.qda`). `Symex` instantiates
  it at the frames of the callee that it reaches (see
  [Frames Below a Frame](#frames-below-a-frame-any)), so the call sites need
  not be known in advance.

### Variant Assertions

An assertion `&tar == G && ... -> ...` with a conjunct
`exists<0> s. [$.0](t < @s t)` (if there is a next iteration, `t` decreases;
`[i.0]` for a recursive call at line `i`) is a **variant assertion**:

* `Plan` places `t` first among `G`'s variant candidates.
* Variant assertions are proved before loop records and other assertions of
  `G`, without using the recursion scheme (since they concern a single
  iteration or call).
* Its contract `call.V` is instantiated both at calls to `G` and at frames of
  `G` itself (the frame of the recursion companion). Because its consequent
  has no diamond, it does not summarize the frame—`Symex` still executes the
  frame and gets `0 <= t` and `t' < t` from it where a next iteration or call
  exists.

A loop contract is also instantiated at a frame of its own procedure, but only
where the sequent is about how the frame ends (no goal state strictly inside
the frame other than its return): there it summarizes the frame. This handles
loops in the procedure of the assertion itself.

---

## Recursion Scheme

This implements the recursion scheme of Sect. 8.2 of [1] (Thm. 8.2; Fig. 6
shows the cycle for `INSERT`), where *base*, the comparisons, and *body*
correspond to its basic dependent assertions (B), (C), and (D).

For an assertion `A -> psi` of a recursive procedure `F` with
`A = &tar == F && <0>pre`, possibly within a group of procedures that call
each other (each with an assertion of this form, or none; a loop is the group
of one procedure with the call site of its last line), the candidate threads
`t1, ..., tk` are collected:

1. from variant assertions first,
2. then from exit conditions rewritten in terms of frame-entry values (by
   substituting the assignments before the `if`): `a - b` for
   `if a <= b return` or `if a < b return`; `a - b` and `b - a` for
   `if a == b return`;
3. if these fail to yield a cycle, the search retries with the group's
   parameters added as candidates.

The search constructs a cycle around the companion:

```text
Q(u), @u &tar == F, @u.0 pre, 0 <= @u.0 t1, ..., 0 <= @u.0 tk  =>  @u psi
```

### Basic Dependent Obligations

1. **Base cases (*base*):** For every candidate term `t` and procedure in the
   group, `Symex` checks that the procedure returns without recursion when `t`
   is negative:

   ```text
   Q(u), @u &tar == F, @u.0 pre, @u.0 t < 0  =>  @u psi
   ```

   There is no hypothesis about a next iteration or a recursive call here,
   so `Symex` does not enter the procedures of the group again (it does not
   unroll them). Any term failing *base* is discarded.
2. **Progress comparisons:** At each call site, a basic dependent assertion
   determines whether each term strictly decreases (`t' < t`) or does not
   increase (`t' <= t`). Its antecedent retains only the conjuncts of `pre`
   about the variables of `t` and the scalar conjuncts (no quantifiers,
   arrays, `Perm`, or relation symbols), so that it is the same for contracts
   with different preconditions and found in the lemma cache.
   * Where no single term decreases but multiple do not increase, another
     query checks whether their disjunction decreases on all paths to the
     call (e.g., `a` or `b` in `GCD`).
   * Terms that never decrease (even disjunctively) are dropped: they cannot
     progress on a cycle.
   * Procedures in the group without assertions are passed through, turning
     multi-hop call chains into path call sites `i.j...`
     (`examples/qda/arith/gcd_helper.qda`, where `GCD -> GCD_HELPER -> GCD`
     yields call site `2.0`). Every cycle of calls must pass through a
     procedure with an assertion.
3. **Step / Body obligation (*body*):** Assuming the contract with progress
   condition `c` (the comparisons and the disjunction) at every call site
   `x.i` into the group, `@x.i(&tar == G && <0>(pre' && c) -> psi')`, `Symex`
   proves once per procedure:

   ```text
   Q(u), @u &tar == F, @u.0 pre, H_1, ..., H_r  =>  @u psi
   ```

   (If the calls keep their contracts, the frame keeps its own.)

### Closing the Cycle

Without further symbolic execution, `Logic` cuts in the call-site hypotheses
at the companion, closes with *body*, decomposes each hypothesis (`Q(x.i)`
from `Q(x.i.0)` via `prefix`, not via the program rule `tar-Q`), cuts in the
callee's precondition and the comparisons (the thread pairs, Def. 6.8 of
[1]), splits any decrease disjunction, and case-splits on the sign of every
term at the callee:

* **Negative term (`t' < 0`):** Closes via *base*.
* **Non-negative terms:** Reaches the callee's companion—closing via a
  back-link if that companion already appears below on the branch, or
  deriving it the same way through the callee's *body* otherwise (one
  companion per procedure in the group, Thm. 8.2 of [1]).

Cyclist's global thread condition verifies that every cycle makes progress—
supporting both single decreasing variants and lexicographic orders like
Ackermann's `(m, n)` without requiring an order of the terms: on every
infinite path either `m` decreases infinitely often, or from some call on `m`
stays and `n` decreases. The general form `Q(w) => @w phi` follows from *base*
and the companion via the same sign splits at `w`.

### Diamonds Over Iterations

* **Box consequent** (`[$*.0] chi`): an invariant (Lemma 8.1 of [1], see
  [Invariant Lemma](#invariant-lemma-lemma-81-of-1)).
* **Diamond consequent** (`<$*.1.2> chi`: some iteration reaches a state,
  `examples/qda/interactive/phone.qda`): a contract proved by the recursion
  scheme like any other. In *body*, the hypothesis at the call `u.$` provides
  `<$*.1.2> chi` at `u.$`, and the goal at `u` is closed by the membership
  `x in u.$.$*.1.2` (member matching composes an atom `x in u.$.$*` with the
  words before and after it).
* **Diamond antecedent** (`<$*.2> chi` as a precondition,
  `examples/qda/interactive/dice.qda`): `x in u.$*` is split via `in-*-L`
  (`x = u` or `x` in a later iteration) where the frame `u` is shown to stop
  before a line (*base*: `Q(u.j)` to prove; the later iteration gives it by
  `prefix` and `pred-line`) or where a hypothesis is about a later iteration
  (*body*).

### Body Specifications & Callbacks

An assertion or assumption of the form

```text
&tar == F && <0>pre && R_1 && ... && R_k -> psi
R_j = exists<0> e. [any*](&tar == G_j && <0>(pre_j && c_j) -> psi_j)
```

(see [specification.md](specification.md#callbacks--body-specifications)) acts as the *body* of
`F` in the recursion scheme, placing hypotheses `R_j` at the frames inside a
frame of `F` rather than at its call sites. `pre_j` is `G_j`'s precondition
(needed at its companion and for its contract), and `c_j` is about the entry
`e` of the frame of `F`; both may be any conjuncts under `<0>`. `F` calls the
`G_j` in the call graph (for unknown code, these are the only edges out of
it).

When `F` is in a recursive group, `F` gets the contract
`&tar == F && <0>pre -> psi`, a companion and base cases like any other
procedure—without symbolically executing `F`'s code:

* ***body*:** `Q(u), Q(u.0), @u &tar == F, @u.0 pre, R_1..R_k at u => @u psi`
  follows directly from the specification via `->L` (the witness of
  `exists<0> e.` is `u.0`).
* ***base*:** With `t < 0` at `u.0`, cutting with each `R_j` yields a frame
  `sigma in u.(any*)` of `G_j` (`[alpha]R`), and `c_j` yields `t < 0` at
  `sigma.0` (closing by `G_j`'s base case) or a contradiction.
* **Cycle step:** At `F`'s companion at a frame `y`, cutting in `R_j` at `y`
  produces the call site `sigma in y.(any*)` of `G_j`, where `c_j` supplies
  the comparisons (`arith`) before splitting signs to reach `G_j`'s companion
  at `sigma`.

The companion of `F` at a frame `y.i` (a call of `F`) is generalized by `wk`
and `subst` to a fresh state variable, so that a frame of `F` inside it can
link back to it (`F` calling itself back). `Q(u.0)` is in the companion: it
is the witness of `e`.

#### Proving & Scheduling Body Specifications

A body specification is not itself proved by the recursion search:

* For a procedure with a body, it is proved from its code, with the
  hypotheses `R_j`. `Symex` instantiates the `[any*]` of the `R_j` at the
  frames of known procedures below, for each procedure at the first one on
  the way down (the frames below such a frame are its own, and executing them
  would not end).
* It is then registered before the other assertions about the procedures on
  a cycle with it, which use it instead of the code; the assertions about
  procedures with body specifications come last.
* The candidate terms do not come from the code of such a procedure.

**Without recursion:** If `F` is on no cycle through procedures without a
proved contract (e.g., unknown code that calls back procedures with proved
contracts), its contract needs no recursion: by `->R`, the specification and
`->L`, each `R_j` at `w` follows by `exists-alpha-R` with the witness `w.0`
(`Q(w.0)` by a basic dependent assertion, rule `frame`), `[alpha]R` with a
fresh frame `sigma` in `w.(any*)`, and the contract of `G_j` at `sigma`
(`childrenPost` in `examples/qda/libraries/tree_count.qda`).

* In the order of the assertions, a procedure with a body specification
  comes after those it may call back.
* In a recursion, the same steps give the hypotheses `R_j` about procedures
  outside the group (with proved contracts) in the *body* (D) of `F`; only
  those about the group are at the companions
  (`examples/qda/libraries/sum.qda`).

#### Callbacks by a Path

For unknown code (`extern F`), `R_j` may use a relation `alpha` other than
`any*`, such as `[1.$*.1](&tar == G_j && <0>pre_j -> psi_j)`: the calls of
`G_j` by a library procedure through its loop
(`examples/qda/libraries/fold_range.qda`: line 1, the iterations of the
loop, its line 1), as a client sees the library (`count_compositions.qda`).

* The frame `sigma in y.alpha` of `G_j` is then the call site, and its
  membership stays an atom (it is not decomposed).
* The comparisons come from a library contract of the form
  `exists<0> e. [alpha](&tar == G_j -> <0>c)` (`rangeBound`): `c` at
  `sigma.0` about `y.0`, by a cut whose first premise is a basic dependent
  assertion.
* Such a contract, about frames of another procedure, does not summarize the
  frame and is offered also at the frames of its own procedure.

#### Hypotheses About the Frames Below

A box conjunct `[alpha] phi` in the antecedent of an assertion
`&tar == F && <0>pre && ... -> psi` about a procedure with a body (e.g.,
`[$*.1](StepPre -> StepPost)` of `loopPost` in
`examples/qda/libraries/fold_range.qda`) is part of `F`'s precondition: it is
in the companion and in the call-site hypotheses.

Where such a hypothesis is applied at a frame `y` below a frame `w` with the
same box, `@y [beta] phi` follows from `@w [alpha] phi` if `y` is a word below
`w` (as `w.1` or the next iteration `w.$`):

1. `[alpha]R` with a fresh `r in y.beta`, its membership decomposed;
2. `[alpha]L` at the state the goal is about, where `r in w.alpha` is
   derivable by member matching. That state is the label of the goal, or a
   state of a rigid goal: `phi` rigid at `r` (as `&tar != DISPENSE` of a rely
   by a path, `[$*.(1 | 2).any*](&tar != DISPENSE)`) is normalized to a
   formula about `@r`, as `11 != @r &tar`, with no label.

In `Logic`, such a goal stays whole for `Symex`.

Loop records propagate these hypotheses to the frames of their loops: their
relations are derived by the path to it (Brzozowski derivatives), e.g.,
`[1.$*.1.$*.1]` at `SORT` becomes `[$*.1.$*.1]` at `SORT_LOOP` and
`[$*.1]` at `INSERT` (`examples/qda/libraries/adt_sort.qda`). They are part
of `X(x)` and of the precondition of the loop contract.

### Frames Below a Frame (`[any*]`)

Contracts quantifying over all frames below their frame (`&tar == G ->
[any*] psi`, or with a binder `forall[any*] s.`, as in
`examples/qda/interactive/atm.qda`, (8b): no frame below calls `DISPENSE`, or
every one that does is `s`) are proved like any other contract, by the
recursion scheme if `G` is on a cycle of the call graph (a loop: the
hypothesis at the call `u.$`). Two one-level-deep mechanisms make this work:

1. **Splitting:** Once `Symex` has executed up to a state `x in t.(any*)`
   that the sequent is about (from `[any*]R` or `forall-any*-R` of a goal), it
   splits `x = t` vs. `x in t.a.(any*)` for each letter `a` of the frame `t`
   (`in-*-L`, `prefix`, `in-any-L`, `in-a-L`, `in-eps-L`).
   * A line that is not a call has no frame below (`no-call`), the return
     state neither (`no-child`).
   * A goal `tar(x) != G` is decomposed by `!R`, so that `frame` and `no-call`
     refute `tar(x) = G` at a line that is not a call.
   * Splits are not repeated where a hypothesis already summarizes the frames
     below `t` (`[any*]` or `forall[any*]` at it), or beyond `--unroll`.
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
   * Elsewhere they only add facts and `Symex` executes the body: a contract
     about all frames below (as "no payout") says nothing about the calls
     that other assertions are about.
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

**In `Logic`**, goals `[any*] psi` of a recursion's own contract stay whole
(they are what *body* and the call-site hypotheses are about). Other goals
`[any*] psi` decompose via `[alpha]R`, and the membership `x in t.(any*)` is
kept in the leaf for splitting in `Symex`; goals over `alpha.any*` are left to
`Symex` whole.

---

## Symbolic Execution (`Symex`)

`Symex` proves each basic dependent assertion via a finite derivation using a
single-pass, non-backtracking search:

1. **Invertible decomposition:** Applies invertible logical rules.
2. **Box instantiation:** Instantiates antecedent boxes `[alpha]` at the known
   states that `alpha` leads to (for a relation with a star: at the frames
   below, see [Body Specifications & Callbacks](#body-specifications--callbacks)).
3. **Contract application:** Applies callee hypotheses via `->L` when their
   antecedents follow from what is known; the body of such a frame is not
   executed. If no hypothesis applies to a frame of a loop-free procedure, the
   call is executed instead.
4. **Frame well-formedness:** Derives `Q(tau)` from `@tau &tar == G` via
   `tar-Q`.
5. **Member matching:** Proves `tau' in tau.alpha` (a witness, or a goal of
   the succedent) by breadth-first search over the product of known states
   and the automaton of `alpha` (an entry and an exit for every
   subexpression). A step reads a letter (`x` to `x.a`, only toward `tau'`
   or the source of an atom, as only there the states are known) or passes a
   subexpression `beta` by an atom `mu in x.beta` of the antecedent. The path
   gives the corresponding membership rules (`in-.-R`, `in-*-R`, etc.); the
   search ends, as the states and positions are finite.
6. **Forward execution:** Steps through program lines one row of Table 1 of
   [1] at a time (`frame`, `tar`, `return`, `assign`; `repeat` acts as a
   call) up to the succedent's target states. A loop or recursion whose
   frame no hypothesis summarizes is unrolled: its next iteration or
   recursive call is entered (up to `--unroll`, default 10, frames of a
   procedure entered again; none in a base case).
7. **State normalization:** Normalizes `tau.n_F` to `tau.#` and `tau.$` to
   `tau.(n_F - 1)` once `tar(tau)` is known (`tar-norm`), and makes
   return/last-line states explicit (`in-#-L`, `in-$-L`, `in-eps-L`). A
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
    code, after `frame`).

Because all non-closing steps only add formulas, they are invertible: `Symex`
commits to the first applicable step without backtracking; if its premises
fail, it tries closing rules on the sequent itself before failing. So a false
basic dependent assertion fails after one pass through the execution.

**Bounds:** Execution enters at most `--unroll` (10) frames of a procedure
again (next iterations and recursive calls, counted per procedure; so a
recursion with several calls does not branch beyond it either), and none in
a base case. A basic dependent
assertion is given up after `--symex-nodes` (2500)
search nodes (an unrolled loop branches at every `if`); rule applications per
branch are bounded by `--symex-fuel`, and solver queries by `--rlimit`.

> **Note:** The bounds limit the proof search, not the executions: this is
> not bounded model checking, which ignores longer executions (unsound for
> them). A branch beyond `--unroll` is not proved, so the attempt fails; a
> proof covers every execution, loops and recursion by induction. The
> prover is sound but not complete: a failure does not mean that the
> assertion is false.
