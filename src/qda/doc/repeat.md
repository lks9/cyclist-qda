# The `Repeat_arr` Language

References `[n]` refer to [../README.md](../README.md#references).

---

## Table of Contents

* [Programs & Control Flow](#programs--control-flow)
* [Expressions & Parameter Passing](#expressions--parameter-passing)
* [Including Other Programs (`include`)](#including-other-programs-include)
* [Unknown Code (`extern`)](#unknown-code-extern)
* [Running Programs (`cyclist qda run`)](#running-programs-cyclist-qda-run)

---

## Programs & Control Flow

Programs are stored in `.repeat` files. A file contains `include`
directives, `extern` declarations and procedures (`fn`) with explicitly
numbered lines (`0`, `1`, ..., `n - 1`), in any order:

```repeat
extern CMP(a, i, j, c)

fn SORT(a, len)
  0 pos = 1
  1 call SORT_LOOP(ref a, len, pos)

fn SORT_LOOP(a, len, pos)
  0 if len <= pos return
  1 call INSERT(ref a, pos)
  2 pos = pos + 1
  3 repeat
```

(from `examples/qda/libraries/adt_sort.repeat`: the comparison `CMP` is
unknown code, `SORT_LOOP` a loop; `INSERT` is defined further down.)

* **Implicit `end`:** After the last line `n - 1` of a procedure body comes an
  implicit `end` at line `n` (as in [1]), which returns the frame to its
  caller.
* **Structured `repeat` loops:** A procedure body may end with `repeat`
  (an extension to [1]; see
  [calculus.md](calculus.md#the-repeat-statement-extension)): it starts the
  next iteration of the procedure with all current variable values and
  returns those values when the iteration returns.
* **Syntax constraints:** The last line of a procedure body may not be an `if`
  statement.

---

## Expressions & Parameter Passing

* **Expressions:** Program expressions use the same syntax as QDA terms (see
  [specification.md](specification.md#ascii-formula-syntax)), **excluding**
  specification-only operators (`@` and `&tar`), and supporting `*`, `/`,
  `%`, `abs`, and `?:`.
* **Procedure calls:** The target of a `call` must be a procedure declared by
  `fn` or `extern`, with one argument per parameter.
* **By-value vs. `ref` arguments:** Arguments are passed by value unless
  written `ref x` (where `x` is a variable). When a call returns, each
  `ref x` argument receives the final value of the corresponding parameter in
  the callee (Table 1 of [1]).

---

## Including Other Programs (`include`)

A program can import all procedures from another `.repeat` file using:

```repeat
include "file.repeat";
```

* **Relative paths & naming:** The path is resolved relative to the current
  `.repeat` file, and procedures defined in the importing file must have
  distinct names from included procedures.
* **Program variants:** This allows a variant program to define only what it
  adds—for example, negative tests such as
  `examples/qda/interactive/negative/atm_fourtries.repeat` define only
  `ATM_BUG` (`ATM` of `atm.repeat` with four attempts).
* **Checksum tracking:** The verification checksum of a proved `.qda` input
  file covers all included `.repeat` files.

---

## Unknown Code (`extern`)

Unknown or unimplemented procedures are declared with:

```repeat
extern F(p1, ..., pm)
```

* **Semantics:** The parameter list is known, but the body is not
  (App. K of [1]: a procedure without description). A call to an `extern`
  procedure is not guaranteed to return; if it does return, its parameters
  are arbitrary, so any argument passed as `ref x` to `pk` receives
  `@tau.# pk` of the callee. Only a contract or an assumption says more.
* **Specifying contracts:** See
  [specification.md](specification.md#relations-axioms--assumptions) for how
  to state assumptions about `extern` procedures.

---

## Running Programs (`cyclist qda run`)

```bash
cyclist qda run FILE... PROC [INPUT...] [--steps N] [--trace] [--seed N]
```

`cyclist qda run` executes procedure `PROC` on concrete inputs under the
operational semantics of `Exec` (Table 1 of [1]) and prints the memory of its
frame upon return:

* **Linking multiple `.repeat` files:** Pass several `.repeat` files to link
  programs together—an `extern` procedure in one file resolves to a matching
  `fn` body in another (such as linking a library with an implementation).
* **Concrete inputs:** Pass scalar values (`x=5`), single array elements
  (`a[3]=7`), or full arrays starting at index `0` (`'a=[3,1,2]'`). Every
  unspecified entry value of `PROC` defaults to `0`.
* **Nondeterminism & seeds:** Local variables at the entry of a called frame
  and the parameters of `extern` procedures at their return receive arbitrary
  values drawn from a seed printed at startup. Pass `--seed N` to replay a
  run deterministically.
* **Tracing & step bounds:** Pass `--trace` to print every execution state
  along with its line number, or `--steps N` (default 100000) to limit
  execution steps.

### Examples

```bash
# Run standalone quicksort with array a = [3,1,2], lo = 0, hi = 3
cyclist qda run examples/qda/sorting/quick.repeat \
  QSORT 'a=[3,1,2]' lo=0 hi=3

# Run the library sort SORT linked with a descending comparison CMP
cyclist qda run examples/qda/libraries/adt_sort_desc.repeat \
  examples/qda/libraries/adt_sort.repeat SORT 'a=[3,1,2]' len=3
```
