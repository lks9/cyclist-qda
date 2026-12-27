# QDA Specifications (`.qda.md` Files)

References refer to [README.md](README.md#references).

A `.qda.md` file links to a [`Repeat_arr` program](repeat.md) and states
specifications in **Quantified Dependent Assertion Logic (QDA)**. An
assertion holds if it is satisfied at the root state (`eps`) of every
execution of the program (see `examples/qda/`).

---

## Table of Contents

* [Input File Structure](#input-file-structure)
* [States & Paths](#states--paths)
* [Formulas & Path Relations](#formulas--path-relations)
* [Contracts & Invariants](#contracts--invariants)
* [Termination Variants](#termination-variants)
* [Predicates & Assumptions](#predicates--assumptions)
* [File-Level Search Options](#file-level-search-options)
* [Modular Verification (`use_proved`)](#modular-verification-use_proved)
* [Callbacks & Body Specifications](#callbacks--body-specifications)

---

## Input File Structure

An input file is a Markdown text that explains the specification (*literate
programming*). Its formulas are the code blocks marked `qda`, read in the
order of the file:

````markdown
# Insertion Sort

`SORT` sorts the array and permutes it.

```qda
program "insertion_sort.repeat";
...
```
````

The text around the blocks, inline code (`` `assert a: TRUE;` ``) and all
other code blocks are ignored, also a block of `qda` inside another code
block, as in the example above. A block of formulas starts with
a line ```` ```qda ```` alone, at the start of the line; one that would
not be read, as one indented (in a list item), one with `~~~qda` or one
with more words after `qda`, is an error. The blocks have no comments:
the text explains them. The checksum of a proved file is that of its `qda`
blocks, so a proof stays valid if only the text changes. An example with
much explanation is
[`atm.qda.md`](../../examples/qda/interactive/atm/atm.qda.md).

The examples below show only the content of such a block:

```qda
program "insertion_sort.repeat";
define \Sorted(A, l, h) := forall k. (l < k && k < h -> A[k-1] <= A[k]);
define \sortPre := &tar == SORT;
assert sortPost:
  \sortPre -> exists<0> old.
    <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len));
```

* **`program "file.repeat";`:** Names the target `Repeat_arr` program (path
  relative to the `.qda.md` file). Several `program` statements name the
  files of one program, as `include` does: a procedure has its body in
  one file (an `extern` gets the body of the `fn` in another file), and
  the same parameters in all. Without one, the formulas are about any
  states, as in modal logic (`examples/qda/modal/`).
* **`define`:** Introduces an abbreviation `\Name` for a formula or a term,
  expanded with fresh bound names wherever used, below its definition. The
  backslash tells an abbreviation from a program variable, which is a plain
  name. The body uses only the parameters: a program variable, logic
  variable or state that it names is one (`define \Pos(y) := y > 0;`, used
  as `\Pos(y)`; `define \Pos := y > 0;` is a syntax error). So a binder
  around a use binds only what the arguments name, and a formula means the
  same in every file that reads it. A parameter may also stand for a path
  relation: with `define \AtMostOnce(alpha, phi) := forall[alpha] s. (@s phi
  -> [alpha](phi -> &state == s));`, `\AtMostOnce(any*, &tar == PAY)` says
  that `PAY` is called at most once.
* **`predicate`:** Declares a predicate over its arguments, without a
  definition (see
  [Predicates & Assumptions](#predicates--assumptions)).
* **`assert`:** States a QDA formula to verify. Without a formula,
  `assert NAME;` proves the assumption `NAME` of a file read (see
  [Defining Predicates](#defining-predicates--extern-procedures)).
* **`assert_helper`:** The same, for an assertion that is there only for
  the proof of others, as the contract of a loop. It is proved and used as
  an assertion; it keeps the main assertions of a file apart, and if it is
  not proved, its result names the main assertions that need it (through
  `by`, also indirectly), as `FAIL  authNoWithdrawal: not proved (…; helper
  of pinBeforeWithdrawal, oneCard)`. A helper that no main assertion names
  after `by`, directly or through other helpers, gives a warning: it is a
  result of its own, an `assert`.

---

## States & Paths

A QDA formula talks about the **states** of one execution. Each state is a
word of letters (numbers, `$` and `#`), which says where the state is in the
call tree.
This is the trace of `cyclist qda run examples/qda/arith/isqrt/isqrt.qda.md ISQRT
n=5 --run-trace` (program in [strategy.md](strategy.md#a-worked-example-isqrtqdamd)),
shortened. `$` is the state of a `repeat`, `#` the return state of a frame.

```text
eps
0                        ISQRT[0]  lo = 0
1                        ISQRT[1]  hi = n + 1
2                        ISQRT[2]  call BISECT(n, ref lo, ref hi)
2.0                      BISECT[0]  if hi <= lo + 1 return
2.1                      BISECT[1]  mid = (lo + hi) / 2
...
2.$                      BISECT[$]  repeat
2.$.0                    BISECT[0]  if hi <= lo + 1 return
...
2.$.$.$.0                BISECT[0]  if hi <= lo + 1 return
2.$.$.$.#
2.$.$.#
2.$.#
2.#
3                        ISQRT[3]  end
#
```

* **Frames:** The root `eps` is the frame of the procedure the execution
  starts with (here `ISQRT`). A call at line `i` of a frame `u` makes
  `u.i` the frame of the callee: `2` is the frame of `BISECT`. `&tar == F`
  holds at the frames of `F`.
* **Lines:** For a frame `u`, the state `u.i` is reached when line `i` is
  about to run; `u.0` is the **entry** of `u`. The values at `u.i` are those
  before line `i` runs. At the entry of a callee, its parameters have the
  values of the arguments; its other variables have arbitrary values.
* **Return (`#`):** `u.#` is the return state of the frame `u`, a letter of
  its own, not a line: `#` for `ISQRT`, `2.#` for `BISECT`. The end and an
  `if … return` go there (`2.$.$.$.#`). After a call at line
  `i`, the caller continues at `u.(i+1)` with the values that the callee
  returned for its `ref` arguments.
* **The end:** The last line is a `repeat` or the end, an implicit line of
  its own after the last statement: `fn SUB(x, y)` with the only line
  `0 x = x - y` has the end as line `1`. The states `u.1` (before the end)
  and `u.#` (after it) are different; every variable has the same value in
  both. A frame that returns at an `if` does not reach its end.
* **Iterations (`$*`):** A `repeat` runs in the state `u.$`, not in a state
  of its line number, and acts like a call of `F` itself: for the frame `u`
  of `BISECT` (`2` above), `u.$` is the second iteration of the loop,
  and the iterations are `u.$*` (`2`, `2.$`, `2.$.$`, …). A frame returns with
  the values of the return of its last iteration.
* **Only reached states exist:** A state that the execution does not reach
  (e.g., `2.$.$.$.1`) is not a state of this execution.

In this run, `<2.0>(lo == 0 && hi == 6)` holds at the root (`BISECT` is
entered with these values) and so does `<2.#>(lo == 2 && hi == 3)` (it
returns with these).

A formula holds or fails at a state. Paths lead from it to states below:

| Formula at a frame `u` | Meaning | `isqrt` example |
| :--- | :--- | :--- |
| `<0>pre` | `u` reaches its entry and `pre` holds there | `<0>(0 <= n)` at `ISQRT` |
| `<#>post` | `u` returns, and `post` holds at the return | the consequent of `isqrtRet` |
| `[#]post` | if `u` returns, `post` holds there (partial correctness) | — |
| `exists<0> e. phi` | `e` names the entry `u.0`; `@e x` is the value of `x` there | `n == @e n` in `bisectRet` |
| `[2.$*.0] I` | `I` holds at the entry of every iteration of the frame at line 2 | how a loop invariant of `BISECT` is stated at `ISQRT` |
| `[any*] phi` | `phi` holds at `u` and at every state below it (for `phi = (&tar == G -> psi)`: `psi` at every frame of `G` there) | body specifications |

The diamond `<alpha>` requires a reached state (so `<#>` includes
termination), the box `[alpha]` speaks only about reached ones. An
assertion holds if it holds at `eps` of every execution; an assertion
`&tar == F && … -> …` thus constrains the executions that start with `F`,
and the prover proves it at every frame of `F` (as a contract, see
[strategy.md](strategy.md#general-form--procedure-contracts)).

---

## Formulas & Path Relations

### ASCII Formula Syntax

Listed from **weakest** to **strongest** precedence:

| QDA Notation (Grätz 2027) | ASCII Syntax | Notes |
| :--- | :--- | :--- |
| `φ ↔ ψ`, `φ → ψ` | `phi <-> psi`, `phi -> psi` | Logical equivalence and implication (right-associative) |
| | `phi ? t : t'` | Conditional term (right-associative, as in C) |
| `φ ∨ ψ`, `φ ∧ ψ` | `phi \|\| psi`, `phi && psi` | Disjunction, conjunction (`&&` binds stronger) |
| `¬φ` | `!phi` | Negation |
| `∃k. φ`, `∀k. φ` | `exists k. phi`, `forall k. phi` | First-order integer quantification |
| `∃⟨α⟩σ. φ`, `∀[α]σ. φ` | `exists<alpha> s. phi`, `forall[alpha] s. phi` | State-binding modalities |
| `↓σ φ` | `here s. phi` | Nominal binder (binds current state to `s`) |
| `⟨α⟩φ`, `[α]φ` | `<alpha>phi`, `[alpha]phi` | Diamond and box modalities |
| `t ≤ t'`, `<`, `=`, ... | `t <= t'`, `<`, `==`, `!=`, `>=`, `>` | Arithmetic comparisons (not associative) |
| `tar = F`, `tar ≠ F` | `&tar == F`, `&tar != F` | Procedure of the current frame (`F` a procedure) |
| `@σ tar = F` | `@s &tar == F`, `@s &tar != F` | Procedure of the frame `s` |
| `t + t'`, `-` | `t + t'`, `t - t'`, `t * t'`, `-t` | Standard arithmetic (`*` binds stronger, unary `-` strongest) |
| | `t / t'`, `t % t'`, `abs(t)` | SMT-LIB integer ops ([calculus.md](calculus.md#integer-operations-extension)) |
| `x[t]`, `x` | `x[t]`, `x` (`= x[0]`) | Array element access |
| `@σ φ`, `@σ t` | `@s phi`, `@s t` | Evaluate formula or term at state `s` |
| `σ` (nominal) | `&state == s`, `&state != s` | The current state is (not) `s` (`s` a bound state) |
| `Perm(A, B, l, h)` | `Perm(a, @s a, l, h)` | Array permutation over `[l, h)` |
| `TRUE`, `FALSE` | `TRUE`, `FALSE` | Boolean constants |
| | `t` (as formula), `phi` (as term) | Implicit C-style bool/int coercion |

* **Prefix operators:** `!`, `<alpha>` and `[alpha]` apply to what follows up
  to the next `&&`, `||`, `->`, `<->` or `?`: `<0>x == 1 && y` is
  `(<0>(x == 1)) && y`. The body of a binder (`exists`, `forall`, `here`)
  after its `.` extends as far right as possible: `forall k. A -> B` is
  `forall k. (A -> B)`.
* **`@s`** applies to an atom: `@s x + 1` is `(@s x) + 1`, and
  `@s &tar == F` is `(@s &tar) == F`. A compound formula or term needs
  parentheses: `@s (x < y)`, `@s (x + 1)` (`@s a[i]` is `@s (a[i])`).
* **States:** The name of a state stands only after `@`, `&state ==` and
  `&state !=`, and a binder (`exists<alpha> s.`, `forall[alpha] s.`,
  `here s.`) must introduce it. Inside the binder, it hides a program
  variable of the same name.
* **Keywords** are not names, neither of variables, procedures, states and
  numbers nor of abbreviations, predicates and assertions: `here`, `exists`,
  `forall`, `TRUE`, `FALSE`, `abs`, `Perm`, `any`, `inner`, `eps`, `empty`,
  and those of programs: `fn`, `extern`, `include`, `if`, `call`, `return`,
  `repeat`, `ref`.
* **Names** in formulas start with a letter: a leading `_` is reserved for
  the bound names that the expansion of an abbreviation renames (`k` to
  `_k_1`). A program may use such names (as the `_result` of
  `foo.repeat`), but no formula names them.

### Path Relations

Listed from **strongest** to **weakest** precedence of the operators:

| QDA Notation (Grätz 2027) | ASCII Syntax | Meaning |
| :--- | :--- | :--- |
| `0`, `1`, ... | `0`, `1`, ... | Program line numbers |
| `$` | `$` | The state of the `repeat`: the next iteration |
| `#` | `#` | Return state |
| `•` | `any` | Any letter: a line, `$` or `#` |
| `∘` | `inner` | Any line: a number, neither `$` nor `#` |
| `ε` | `eps` | Empty word, identity relation; as a state, the root |
| `∅` | `empty` | Empty relation |
| `α*` | `alpha*` | Kleene star (all iterations/recursions) |
| `α.β` | `alpha.beta` | Composition (iteration/recursion) |
| `α ∪ β` | `alpha \| beta` | Choice / union |

Relations may be grouped with parentheses.

---

## Contracts & Invariants

Any QDA formula may be asserted, but the prover is built for these shapes:

| Shape | Form | Meaning |
| :--- | :--- | :--- |
| **Contract** of `F` | `&tar == F && <0>pre -> exists<0> old. <#>post` | Every frame of `F` entered with `pre` returns, with `post` at its return; `@old x` is the value of `x` at the entry. |
| **Contract** of a loop `G` | `&tar == G && <0>I -> exists<0> old. <#>post` | The same for a loop: an iteration is a frame of `G`, so `I` is what holds at the start of any iteration, and `post` what then holds at the end of the loop. `old` is the start of this iteration. |
| **Invariant** of a loop `G` | `&tar == G && <0>pre -> [$*.0] I` | `I` holds at the entry of every iteration. |

For the program `isqrt.repeat` of [States & Paths](#states--paths), where
`ISQRT` calls the loop `BISECT` at line 2 (`examples/qda/arith/isqrt/isqrt.qda.md`):

```qda
assert_helper bisectRet:
  &tar == BISECT && <0>(lo < hi && lo * lo <= n && n < hi * hi)
    -> exists<0> e. <#>(n == @e n && lo * lo <= n && n < (lo + 1) * (lo + 1));
assert isqrtRet by bisectRet:
  &tar == ISQRT && <0>(0 <= n) -> <#>(lo * lo <= n && n < (lo + 1) * (lo + 1));
```

The precondition of `bisectRet` is what is usually called the loop invariant: it
must hold at the start of the loop and, if it holds at the start of an iteration,
at the start of the next one. The prover uses `bisectRet` at the next iteration
to prove it for this one (see [strategy.md](strategy.md#contracts)).

* **`<#>` and `[#]`:** `<#>post` includes termination; `[#]post` only says
  that `post` holds if the frame returns.
* **Use and order:** Once proved, a contract is used at every call of `F`
  instead of executing `F`. The file is read from top to bottom: each
  assertion may use what is proved, assumed or read before it. Put those about
  a procedure after those of the procedures it calls.
* **Contract or invariant:** An invariant (`[$*.0] I`, or `[3*.0] I` for
  nested calls at line 3) is proved by induction over the iterations (the
  induction axiom of PDL), also for a loop that never ends
  (`examples/qda/interactive/atm/atm.qda.md`), but it says nothing about the end
  of the loop. To use a loop in its caller, state its contract.
* **What the loop does not change** must be said in `post` if the caller needs it,
  e.g. `forall k. (@old pos < k -> a[k] == @old (a[k]))`.
* **Nested loops:** The contract of an inner loop can name values of the
  procedure that calls it, if it is stated from there: `&tar == F ->
  exists<0> p. [i](&tar == G && <0>(... @p n ...) -> <#>(... @p n ...))`
  (`examples/qda/sorting/bubble_sort/bubble_sort.qda.md`,
  [strategy.md](strategy.md#contracts-of-nested-loops)). This is possible for
  the direct caller; what is known further up is passed on by the contracts
  in between.
* **Mutual recursion:** Contracts that need each other are one assertion,
  joined by `&&`.
* **Dependencies:** An assertion is proved with the assumptions and
  assertions before it that it names after `by`, as `isqrtRet` above, and
  no others, by their statement. An assumption is used like an assertion,
  only not proved. An assertion counts as proved if its proof is found and
  the assertions it names count as proved. So an added assumption or
  assertion changes no other proof, and the names show what each one is
  needed for. A contract that applies to a frame
  stands for its body, which is then not executed: a proof that needs the
  body does not name it (`examples/qda/interactive/atm/atm.qda.md`).

A contract of a loop or recursion also needs a termination variant: found
automatically or stated as below.

---

## Termination Variants

Termination usually requires no manual variant:

* **Automatic inference:** The prover takes the variants from the exit conditions
  (`a - b` for `if a <= b return`; see
  [strategy.md](strategy.md#variants)). Several variants may decrease on
  different paths.
* **Manual variant assertions:** Where the exit conditions do not give a
  variant, as for `if a == b return` in `examples/qda/arith/gcd/gcd.qda.md`,
  supply one by an ordinary assertion. For a loop, `t` decreases from the
  entry of this iteration to that of the next:

  ```qda
  assert V: &tar == G && <0>I -> exists<0> s. [$.0](t < @s t);
  ```

  For a recursive call, `t` decreases at the call on line `i` (or on a path
  through other procedures, as `[$.$.0]`):

  ```qda
  assert V: &tar == G && <0>I -> exists<0> s. [i.0](t < @s t);
  ```

* **No lower bound required:** You do not need to write `0 <= t`; the
  termination proof establishes non-negativity where needed (excluding the
  final exiting iteration).
* **How it works:** `V` describes a single iteration or call and is proved
  like any other assertion. State it before the contract that needs it. If
  it is not proved, it is not used.

---

## Predicates & Assumptions

An input file may declare predicates, abbreviations without a definition, and
trusted assumptions about them and about unknown code (`extern` procedures;
see [repeat.md](repeat.md#unknown-code-extern)). The interface
`examples/qda/sorting/adt_sort/adt_sort_api.qda.md` of a sort `SORT(a, len)`
by an order `\Ord` of which only two assumptions are known, and by a
comparison `CMP(a, i, j, c)` of the caller (both `extern` in its program):

```qda
predicate \Ord(x, y);
assume ordTrans: forall x. forall y. forall z. (\Ord(x, y) && \Ord(y, z) -> \Ord(x, z));
assume ordTotal: forall x. forall y. (\Ord(x, y) || \Ord(y, x));
define \cmpSpec(c, a, i, j) := &tar == CMP -> exists<0> old.
  <#>(c == 1 <-> \Ord(@old (a[i]), @old (a[j])));
assume adtSortBody:
  &tar == SORT && [any*] \cmpSpec(c, a, i, j) -> \SortSpec(a, len);
```

`\cmpSpec` is not assumed: it is a hypothesis of the assumption about
`SORT`, about the frames of `CMP` below. So an implementation of `SORT`
proves it for every `CMP` that satisfies `\cmpSpec`, and a client proves
`\cmpSpec` for its own `CMP` (see the
[walk-through](#walk-through-adt_sort_apiqdamd-a-library-a-client-and-a-main-program)).

An `assume` also trusts a fact about unknown code that holds whatever the
program does, as for the procedures of the environment in
`examples/qda/interactive/phone/phone.qda.md`:

```qda
assume inputRet:
  &tar == INPUT -> <#>TRUE;
```

* **Predicates:** `predicate \Ord(x, y);` declares a predicate over its
  arguments without a definition, here of two arguments (the names give
  only their number; `predicate \P;` has none). It is the same in every
  state and is applied to integer terms in formulas only (not allowed in
  `.repeat` programs). A file that reads it may define it by a formula about
  its arguments alone (see
  [Defining Predicates](#defining-predicates--extern-procedures)); a proof
  holds for every predicate that satisfies the assumptions it names.
* **Assumptions:** Unproved QDA formulas treated as hypotheses, used where
  an assertion names them after `by`, as assertions (see Dependencies in
  [Contracts & Invariants](#contracts--invariants)). An assumption of the
  form `&tar == F && ... -> ...` acts as a procedure contract at all frames
  of `F`. A closed one (over
  numbers and predicates only, no states or program variables), as
  `ordTrans`, is given to the solver in every query of the proof of an
  assertion that names it.
* **Trust boundary:** Assumptions are trusted—a proved assertion holds for
  every meaning of the predicates and every implementation of the
  `extern` procedures that satisfy the assumptions it names. The assumptions
  are listed in the prover output (`trust NAME: assumed`; see
  `examples/qda/interactive/phone/phone.qda.md`), and with them the verdict is
  `CONDITIONALLY VERIFIED (… | assuming: …)`.

---

## File-Level Search Options

Limits of the proof search can be specified inside the `.qda.md` file using
the same flags as the command line (see [cli.md](cli.md#limits); command-line
flags take precedence):

```qda
options --proof-steps 220000 --unroll 5;
```

File-level options are included in the file's verification checksum and are
printed in the output (`options: ...`). See
`examples/qda/sorting/adt_sort/adt_wrongrely.qda.md`. A file may also give
`--jobs`. A word `$NAME` is the value of the environment variable `NAME`
(nothing if it is not set; no shell is run): `options $QDA_PARALLEL;`
in `examples/qda/interactive/atm/atm.qda.md` proves its assertions in parallel
when the test suite sets `QDA_PARALLEL="--jobs N"`, and one by one
otherwise.

---

## Modular Verification (`use_proved`)

Specifications proved in another `.qda.md` file can be imported and
instantiated (`examples/qda/sorting/adt_sort/adt_sort_asc.qda.md` reads the
interface `adt_sort_api.qda.md`, `examples/qda/callbacks/fold/sum.qda.md` reads
the library `fold.qda.md`):

```qda
program "adt_sort_asc.repeat";

use_proved "adt_sort_api.qda.md";

define \Ord(x, y) := x <= y;
assert ordTrans;
assert ordTotal;
assert cmpPost;
assert adtSortPost by adtSortBody, cmpPost:
  \adtSortSpec(a, len);
```

These are all the formulas of `adt_sort_asc.qda.md`: it orders by `<=`,
proves the assumptions of the interface about `\Ord` for it (`assert
ordTrans;`) and that its `CMP` is a comparison (`assert cmpPost;`), and
with them the contract of
`SORT` (`adtSortPost`), from the assumption `adtSortBody`, which a library
proves (see the
[walk-through](#walk-through-adt_sort_apiqdamd-a-library-a-client-and-a-main-program)).

### Import & Scoping Rules

* **Exported declarations:** The `assert` and `assume` statements of
  `adt_sort_api.qda.md` (path relative to the importing file) that a `by` here
  names are read: the assertions without being proved again (they are
  proved there), the assumptions as assumptions. The others are not read,
  so the assertions of a library about its own procedures (as the
  contracts of its loops) do not reach a client. Its `define`
  abbreviations are available here.
* **One name, one declaration:** A name of an assertion or assumption is
  declared once among this file and all files that it reads, directly or
  not, also if no `by` names it: one of them would be hidden here. The
  exception is `assert NAME;`, which proves the assumption `NAME` of a file
  read (see below). Likewise, an abbreviation is defined once among them,
  and a predicate is declared once.
* **Transitive imports:** An imported file may itself contain `use_proved`; its
  dependencies are loaded with it, and a predicate of such a dependency that
  the imported file defines is replaced there (it proves the assumptions
  about it by `assert NAME;`).
* **Single-load restriction:** Each file is read at most once per input
  file. Reaching the same file twice—via a cycle or by two ways—is an error
  (`examples/qda/callbacks/fold/sum_twice.qda.md` reads `sum.qda.md`, which reads
  `fold.qda.md`).
* **Checksum verification:** Every imported file must be verified (tracked by
  its `.verified` record of the trust version and the checksum; see
  [cli.md](cli.md#when-a-proof-fails)). The final verdict lists any
  assumptions from imported files that are not proved here.

### Defining Predicates & `extern` Procedures

When a client file reads a library by `use_proved`, abstract symbols of the
library can be instantiated with concrete definitions:

* **Program compatibility:** The assertions of the imported file are about
  its own program. The programs of a file and of all files that it reads,
  directly or not, must be one program together, as the files of several
  `program` statements: a procedure has its body in one file only (a file
  that two programs include counts once) and the same parameters in all.
  A procedure declared `extern` in the library may be anything here, e.g.
  implemented with a concrete body.
* **Defining predicates:** A `define` with the same name and arity as a
  `predicate` of the imported file (before or after `use_proved`) defines
  that predicate, by a formula about its arguments alone: no program
  variable, state, `&tar` or modality (`define \Ord(x, y) := x <= y;`).
  Otherwise, the predicates are imported as they are.
* **Proving assumptions of a file read:** `assert NAME;` (or `assert NAME
  by a, b;`), without a formula, proves the assumption `NAME` of a file
  read, with its formula, here: an assumption about a predicate that is
  defined here (as `ordTrans` in `adt_sort_asc.qda.md`) or about a
  procedure `G` (`&tar == G && ... -> ...`) that is `extern` there and has
  a body here (proved from the code of `G`). Nothing is proved this way
  unless it is asked for. At the same time, each assertion read from that
  file gains `A` as a hypothesis: for an assumption about a procedure, about
  the frames below its own, the conjunct `exists<0> e. [any*](...)` (a body
  specification, see
  [Callbacks & Body Specifications](#callbacks--body-specifications)); for a
  closed one, the conjunct `<0>(...)`, so an assertion that uses the one
  read names the assertion `NAME` too. Why this is sound:
  [calculus.md](calculus.md#modular-composition-use_proved).
  (`adt_sort_api.qda.md` states its hypothesis about `CMP` in `adtSortBody`
  instead of assuming it, see the walk-through.) `cyclist qda link`
  discharges an assumption by such an assertion
  ([repeat.md](repeat.md#linking-programs-cyclist-qda-link)); a predicate is
  defined there in one file only.

### Walk-Through: `adt_sort_api.qda.md`, a Library, a Client and a Main Program

1. **The interface** (`adt_sort_api.qda.md`, program `adt_sort_api.repeat`,
   in which `SORT` and `CMP` are `extern`) proves nothing:
   * `\Ord` is a `predicate` of two arguments with the assumptions
     `ordTrans` and `ordTotal`.
   * `\cmpSpec(c, a, i, j) := &tar == CMP -> ...` (a `define`) says that
     `CMP` compares two elements by `\Ord`;
     `assume cmpPost: [any*] \cmpSpec(c, a, i, j);` that every frame of
     `CMP` below does.
   * `assume adtSortBody: &tar == SORT && [any*] \cmpSpec(c, a, i, j) ->
     \SortSpec(a, len);`, where `\SortSpec(a, len) := exists<0> old.
     <#>(\Sorted(a, 0, @old len) && Perm(a, @old a, 0, @old len))`, is the
     body specification of `SORT`: if every frame of `CMP` below satisfies
     `\cmpSpec`, `SORT` returns a sorted permutation.
2. **A library** (`adt_sort.qda.md`, insertion sort, program
   `adt_sort.repeat`, in which `CMP` is `extern` and `SORT` has a body;
   `adt_qsort.qda.md`, quicksort, the same way):
   * The contracts of the loops have the hypothesis about the frames of
     `CMP` that they reach, by their paths (a callback by a path), and so
     does `insertionBody`: `[1.$*.1.$*.1] \cmpSpec(c, a, i, j)` at `SORT`.
     The contract of `INSERT` (`insertSort`) names `ordTotal`, the only
     assumption that insertion sort needs (quicksort needs both).
   * `assert adtSortBody by insertionBody;` proves the assumption of the
     interface from the code of `SORT`; the clients do not name the
     contracts of the loops, so they are not read there.
3. **A client** (`adt_sort_asc.qda.md`, program `adt_sort_asc.repeat`, in
   which `SORT` is `extern` and `CMP` has a body):
   * `define \Ord(x, y) := x <= y;` defines the predicate, and `assert
     ordTrans;` and `assert ordTotal;` prove the assumptions of the
     interface about it for `<=`.
   * `assert cmpPost;` proves the assumption `cmpPost` of the interface
     from the code of `CMP`: every frame of `CMP` below is a comparison.
   * `assert adtSortPost by adtSortBody, cmpPost: \adtSortSpec(a, len);`,
     with `\adtSortSpec(a, len) := &tar == SORT -> \SortSpec(a, len)` (the
     contract of `SORT`), follows from the assumption `adtSortBody`, whose
     hypothesis is `cmpPost`—without executing `SORT`.
   * The output is `CONDITIONALLY VERIFIED (4 proved | assuming:
     adtSortBody | link to verify)`.
4. **A main program** (`adt_sort_main.qda.md`, program
   `adt_sort_main.repeat`, in which `SORT` and `CMP` are `extern` and
   `MAIN` sorts an array of six numbers) reads only the interface:
   `assert mainReturns by adtSortBody, cmpPost: &tar == MAIN -> <#>TRUE;`.
5. **The link:** `cyclist qda link adt_sort_main.qda.md
   adt_sort_asc.qda.md adt_qsort.qda.md` (or with `adt_sort_desc.qda.md`,
   `adt_sort.qda.md`; without the main program for the client alone) links
   the programs and discharges each assumption of the interface by the
   assertion of the same name: `ordTrans`, `ordTotal` and `cmpPost` by
   those of the client, `adtSortBody` by that of the library. It gives
   `VERIFIED (15 proved, 4 discharged)` for the linked program
   ([repeat.md](repeat.md#linking-programs-cyclist-qda-link)), which
   `cyclist qda run` runs.

---

## Callbacks & Body Specifications

Unknown code (or a library procedure) may call back procedures of your
program. A *body specification* states what a procedure does, given what
the procedures it calls back do:

```qda
assume childrenBody:
  &tar == CHILDREN
      && (exists<0> entry. [any*](&tar == COUNT && <0>(height < @entry height)
                                  -> <#>(0 <= count && (0 < height -> 1 <= count))))
    -> <#>(0 <= count);
```

* **How to read it:**
  * `exists<0> entry.` binds `entry` to the entry state of `CHILDREN`.
  * `[any*](...)` ranges over every frame below the frame of `CHILDREN`
    (and that frame itself).
  * `&tar == COUNT && <0>(height < @entry height)` selects the frames of
    `COUNT` there whose entry `height` is smaller than that of `CHILDREN`
    (the condition).
  * So the specification says: if each of these frames returns with
    `0 <= count && (0 < height -> 1 <= count)`, then `CHILDREN` itself
    returns with `0 <= count`.
* **Multiple callbacks:** A body specification may contain one
  `exists<0> entry. [any*](...)` conjunct for each procedure `CHILDREN` may
  call back (including `CHILDREN` itself).
* **Contract vs. body specification:** Removing these conjuncts yields the
  contract of `CHILDREN`, while termination follows from the conditions
  inside them. In the recursion of the procedures that call each other
  through `CHILDREN`, the body specification acts as the body of `CHILDREN`
  ([strategy.md](strategy.md#body-specifications--callbacks)).
* **Procedures with a body:** When stated for a procedure with a concrete
  body, the body specification is proved from its code and then used
  in place of the code; it comes first in the file. See
  `examples/qda/callbacks/tree_count/`, and
  `examples/qda/callbacks/fold/sum.qda.md` and
  `examples/qda/callbacks/fold/fold.qda.md` for a library procedure that
  calls back a procedure of the program.
* **Path-specific callbacks:** A hypothesis may restrict callbacks to a
  specific path, `[alpha](&tar == G && <0>pre -> psi)`—for example,
  `[1.$*.1]` for calls to `STEP` across the loop of the library procedure
  `FOLD_RANGE` (`examples/qda/callbacks/fold_range/fold_range.qda.md`), or
  `[1.$*.1.$*.1]` for the calls of `CMP` in `adt_sort.qda.md` (see the
  walk-through above), or `[(2 | 4)*.1.4.$*.1.0]` for those of the
  recursive `QSORT` in `adt_qsort.qda.md`. For unknown code (`FOLD_RANGE` in
  `examples/qda/callbacks/fold_range/count_compositions.qda.md`, which reads the
  library), this serves as a body specification for those calls, and `STEP`
  may call `FOLD_RANGE` back: a recursion through the library, with progress
  established by a contract of the library about the same calls (`rangeBound`;
  see [strategy.md](strategy.md#callbacks-by-a-path)).
