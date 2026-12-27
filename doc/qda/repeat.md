# The `Repeat_arr` Language

References refer to [README.md](README.md#references).

`Repeat_arr` is a minimal imperative programming language for programs verified by `cyclist qda prove` and executed by `cyclist qda run`. Programs are stored in `.repeat` files and consist of `include` directives, `extern` declarations, and procedure definitions (`fn`) in any order.

---

## Table of Contents

* [Programs & Control Flow](#programs--control-flow)
* [Variables, Expressions & Statements](#variables-expressions--statements)
* [Procedure Calls & Parameter Passing](#procedure-calls--parameter-passing)
* [Unknown Code (`extern`)](#unknown-code-extern)
* [Including Other Programs (`include`)](#including-other-programs-include)
* [Running Programs (`cyclist qda run`)](#running-programs-cyclist-qda-run)
* [Linking Programs (`cyclist qda link`)](#linking-programs-cyclist-qda-link)

---

## Programs & Control Flow

A `.repeat` file is composed of top-level declarations (`fn`, `extern`, and `include`) in any order, with optional `//` line comments and `/* ... */` block comments. Every procedure (`fn`) defines a name, a comma-separated parameter list, and a body of statements numbered `0` through `n - 1`.

* **The last line:** The last line is a `repeat` (after at least one statement) or the end, an implicit line of its own after the last statement (also after a call, and in an empty body).
* **Labels:** A line may have a label: its number, counted from `0`, or `$` for a `repeat`. Labels only help the reader, but a wrong one is an error.
* **Names:** The keywords of programs and formulas are not names (see [specification.md](specification.md#ascii-formula-syntax)).

* **Normal return:** A procedure finishes and returns control to its caller at the end, the implicit last line after its last statement; the return state is written `#` (both shown by `cyclist qda run --trace`).
* **Conditionals (`if ... return`):** The only branching statement is `if c return`. When `c` evaluates to true (non-zero), the procedure exits immediately and returns control to its caller; otherwise, execution continues to line `i + 1`. So a frame that returns early does not reach its last line.
* **Structured `repeat` loops:** The last line of a procedure may be `repeat` (see [calculus.md](calculus.md#the-repeat-statement)). It runs in the state `$` (not in a state of its line number) and jumps back to line `0` of the same procedure with all current variable values preserved, and returns those updated values when a subsequent iteration exits via `return`.

The following complete program ([wallet.repeat](../../examples/qda/tutorial/wallet/wallet.repeat)) illustrates a `repeat` loop (`PAY_BILLS`), a conditional helper (`CHECK_AND_PAY`), and an external procedure (`PAY`):

```repeat
extern PAY(amt, bal)

fn PAY_BILLS(bills, n, i, bal)
  0 if n <= i return
  1 amt = bills[i]
  2 call CHECK_AND_PAY(amt, ref bal)
  3 i = i + 1
  $ repeat

fn CHECK_AND_PAY(amt, bal)
  0 if bal < amt return
  1 call PAY(amt, ref bal)
```

---

## Variables, Expressions & Statements

### Uniform Array Memory

Every variable in `Repeat_arr` represents an unbounded integer array, indexed by all integers (also negative ones). Writing a variable name `x` without an index is shorthand for `x[0]`, allowing scalars and arrays to share the same memory model.

* **Parameters:** Upon procedure entry, each parameter holds a copy of the argument array passed by the caller.
* **Local variables:** Any variable used in a procedure that is not listed in its parameter list is a local variable. Local variables start with arbitrary integer values at every index when the procedure is entered (except in a `repeat` iteration, which preserves all variables from the previous iteration).

### Statements

A procedure body is built from five statement forms (an optional trailing `;` is allowed):

* **Assignment (`x = expr` or `a[idx] = expr`):** Evaluates the index (if present) and right-hand expression in the current state, then updates that array slot before advancing to line `i + 1`.
* **Procedure Call (`call G(arg1, ..., argm)`):** Invokes procedure `G` and waits for it to return before advancing to line `i + 1` (see [Procedure Calls & Parameter Passing](#procedure-calls--parameter-passing)).
* **Conditional Return (`if cond return`):** Evaluates `cond`; if non-zero, returns immediately from the current procedure, otherwise advances to line `i + 1`.
* **Loop (`repeat`):** Allowed only as the last line of a procedure, after at least one statement; re-enters line `0` of the current procedure with all variables preserved.

### Expressions & Operators

Program expressions are self-contained integer expressions (specification-only operators `@` and `&tar` from QDA are not allowed). Comparisons and logical operators evaluate to `1` (true) or `0` (false), and any non-zero integer is treated as true in conditions.

Listed from **weakest** to **strongest** precedence:

| Operators | Meaning | Notes |
| :--- | :--- | :--- |
| `a <-> b`, `a -> b` | Logical equivalence, implication | Right-associative; `->` binds stronger. |
| `c ? t1 : t2` | Conditional expression | Right-associative (`t1` if `c != 0`, else `t2`). |
| `a \|\| b` | Logical OR | Evaluates to `1` or `0`. |
| `a && b` | Logical AND | Evaluates to `1` or `0`. |
| `!a` | Logical NOT | `1` if `a == 0`, else `0`; `!a == b` is `!(a == b)`. |
| `a == b`, `!=`, `<`, `<=`, `>`, `>=` | Integer comparisons | Non-associative; evaluate to `1` or `0`. |
| `a + b`, `a - b` | Addition, subtraction | Left-associative mathematical integers. |
| `a * b`, `a / b`, `a % b` | Multiplication, division, remainder | Euclidean division: `a = b * (a / b) + a % b` with `0 <= a % b < \|b\|` for `b != 0` (`0` when `b == 0` in concrete runs). |
| `-a` | Unary negation | Highest operator precedence. |
| `n`, `TRUE`, `FALSE`, `x`, `a[i]`, `abs(e)`, `(e)` | Atoms | `TRUE` is `1`, `FALSE` is `0`, `abs(e)` is absolute value. |

---

## Procedure Calls & Parameter Passing

A procedure invokes another procedure (or itself recursively) using the `call` statement:

```repeat
call CHECK_AND_PAY(amt, ref bal)
```

* **Target & arity:** The target `G` must be a procedure declared by `fn` or `extern` anywhere in the program (including included files). The call must supply exactly one argument per formal parameter of `G`.
* **Arguments are variables:** Each argument is the name of a variable, `x` or `ref x`. Expressions (`x + 1`, `5`) and array elements (`a[i]`) are syntax errors; assign them to a variable first, as `amt = bills[i]` above.
* **Pass by value (`x`):** By default, arguments are passed by value. The callee receives a copy of the caller's entire array `x` in its corresponding parameter; any modifications the callee makes to that parameter are discarded when the callee returns.
* **Pass by reference (`ref x`):** Prefixing an argument with `ref` passes the variable by reference (Table 1 of Grätz 2027). The callee still starts with a copy of `x`, and when the callee returns, the final state of the callee's parameter array is copied back into the caller's variable `x`.
* **Distinct `ref` arguments:** Every `ref` argument in a single `call` statement must be a distinct variable (for example, `call F(ref x, ref x)` is a syntax error) so that return copy-back is unambiguous.

---

## Unknown Code (`extern`)

Procedures whose implementation is unknown, external, or supplied by a caller are declared with `extern`:

```repeat
extern PAY(amt, bal)
```

* **Semantics:** The parameter list is known, but the body is not (App. F of Grätz 2027: a procedure without description).
* **Call behavior:** A call to an `extern` procedure is not guaranteed to return. If it does return, its parameters hold arbitrary integer values, so any argument passed as `ref x` receives arbitrary values at every index.

---

## Including Other Programs (`include`)

A `.repeat` file can import all declarations from another `.repeat` file using `include`:

```repeat
include "wallet.repeat";
```

* Paths are relative to the including file.
* Procedure names must be unique. A procedure declared `extern` in one file gets the body of its `fn` in another file of the program, and every declaration has the same parameters.
* Cyclic includes are an error. A file included twice, as when two included files include the same third one, counts once.

---

## Running Programs (`cyclist qda run`)

```bash
cyclist qda run FILE... PROC [INPUT...] [--steps N] [--run-trace] [--seed N] [--unsafe] [OPTION]...
```

`cyclist qda run` links the files and verifies the program as [`cyclist qda link`](#linking-programs-cyclist-qda-link) does, then executes procedure `PROC` on concrete inputs under the operational semantics of `Exec` (Table 1 of Grätz 2027) and prints the memory of its frame upon return:

* **Files:** `.repeat` files, and `.qda.md` files for the programs they name. Only a program that is `VERIFIED` runs; otherwise the run ends after the report of the linking, with its exit status (1, or 2 after an error). The line of dashes below the verdict separates the report from the run. The other options are those of `cyclist qda link` (see `cyclist qda link --help`), passed to its linking; with `--unsafe`, one given is a usage error. With `--quiet` or `--silent`, the report shows only the problems and the verdict, or nothing (then a program that is not verified is not run, without a message).
* **Without verification (`--unsafe`):** The files are only linked, without the report of the linking and without verification, and the program runs. An error of the linking (as a body in two files) is reported as `error: …`, with exit status 2.
* **Concrete inputs:** Pass scalar values (`bal=30`), single array elements (`bills[0]=10`), or full arrays starting at index `0` (`'bills=[10,25,5]'`). Every unspecified entry value at the entry of `PROC` defaults to `0`.
* **Nondeterminism & seeds:** Uninitialized local variables at the entry of a called frame—and `ref` parameters of `extern` procedures upon return—receive arbitrary values (between `-100` and `100`) drawn from a seed printed at startup. Pass `--seed N` to replay a run deterministically.
* **Integers:** The proofs are about unbounded integers, the interpreter computes with the 63-bit integers of OCaml: a value outside them ends the run with `cyclist: integer overflow at state …` and exit status 2, instead of going on with a value that no execution has.
* **Tracing & step bounds:** Pass `--run-trace` to print every execution state word (`eps`, `0`, `2.0`, etc.) along with its line, or `--steps N` (default `100000`) to limit execution steps.

### Examples

```bash
# Verify count_compositions with the library fold_range that it reads, then
# run it: count = 8
cyclist qda run examples/qda/callbacks/fold_range/count_compositions.qda.md \
  COUNT_COMPOSITIONS n=4

# Run PAY_BILLS on an array of 3 bills with initial balance 30 and trace every
# step (not verified: wallet.qda.md assumes a contract of PAY, extern there)
cyclist qda run examples/qda/tutorial/wallet/wallet.repeat \
  PAY_BILLS 'bills=[10,25,5]' n=3 i=0 bal=30 --run-trace --unsafe

# Link wallet.repeat with an implementation of PAY(amt, bal) that
# pay_impl.qda.md specifies, verify, then run: returns with bal = 15
cyclist qda run examples/qda/tutorial/wallet/wallet.qda.md \
  examples/qda/tutorial/wallet/pay_impl.qda.md \
  PAY_BILLS 'bills=[10,25,5]' n=3 i=0 bal=30
```

---

## Linking Programs (`cyclist qda link`)

```bash
cyclist qda link FILE... [--prove-recursive] [OPTION]...
```

`cyclist qda link` links the programs of the files: `.repeat` files, and `.qda.md` files for the programs they name and the programs of the files they read by `use_proved`, directly or not. An `extern` procedure in one program resolves to the `fn` body of another. A file that reads a file about another program by `use_proved` is verified by `cyclist qda prove` only conditionally (`link to verify`); the linker completes it. It checks:

1. **Signatures:** Every declaration of a procedure has the same parameters.
2. **Bodies:** Every procedure has a body (an `extern` procedure implemented nowhere is reported as `no code`), and in one file only, the file where its `fn` is written: a file included, linked or given twice counts once, but the same body written in two files is an error. Likewise a predicate of a file read is defined (by `define`) in one file only, so that its assumptions are about one meaning in every file: two files that define `\Ord` of `adt_sort_api.qda.md` give `error: \Ord is defined in two files: …`.
3. **Proofs:** Every code file is the program of a `.qda.md` file given or read: a `.repeat` file given that no such file names lacks specs. The `.qda.md` files given and the files they read by `use_proved` are proved, with the trust version of the prover and the checksum of their present contents (their `.verified` files), and their programs are part of the linked program (by 2, a body there is the body of the linked program).
4. **Assumptions:** Every assumption of these files is discharged, only by main assertions (a helper counts only through the main assertions that name it). First by an assertion of the same name in a proved file that reads it, which proves it by `assert NAME;` (as `ordTrans` and `ordTotal` of `adt_sort_api.qda.md` in `adt_sort_asc.qda.md`, where `\Ord` is defined, and `adtSortBody` in `adt_qsort.qda.md`, which implements `SORT`), once the assumptions that this assertion rests on are discharged. Otherwise it is proved from the main assertions of these files by a proof that does not depend on the program (every procedure is unknown code there). Such a proof can close the cycle of a recursion through several files: in `examples/qda/basics/mutual_link/`, `mutual_link_f.qda.md` proves that F ends if G does and `mutual_link_g.qda.md` the converse, and the linker discharges both assumptions from the facts about the calls of F and G, with `n` getting smaller on the cycle F, G, F. An assumption is discharged only by assertions that do not rest on it, directly or through others, so the discharges cannot go in a circle; an assertion of a file that reads an assumption by `use_proved` rests on it too.

Each line of the report starts with `ok` or `FAIL`, as in `cyclist qda prove`, then the subject, what holds of it, and the details in brackets. The report lists the code files first, each `specified by` its `.qda.md` file or with `no specs (provide .qda.md file)`, then the procedures without a body (`FAIL  DISPENSE: no code (declared in withdraw.repeat)`), then the `.qda.md` files with their proofs, `proof up to date (used checksum)`, `no proof (checksum missing)`, `outdated proof (checksum wrong)`, `outdated proof (trust version 0, now 1)` or `obsolete prover (trust version 1, file claims 2)` (a file read is marked `read by` the first file that reads it), then the assumptions. Each is `discharged`, with the assertions used, by name and file (`ok    fPost of api.qda.md: discharged (by fPost of lib_ok.qda.md)`; `valid` if none), or `not discharged`. A violation of 1 or 2 ends the linking: it is reported as an error, for example `error: A has a body in two files: two_bodies_one.repeat and two_bodies_two.repeat` for `two_bodies_one.qda.md` and `two_bodies_two.qda.md` of `examples/qda/callbacks/two_bodies/`, and the verdict is `FAILURE (1 error)`; every report ends with a verdict, which sums up what is reported above it.

The verdict has the words and the form of `cyclist qda prove`: the counts (the assertions proved, the assumptions discharged), then the reasons, each after ` | `. Files are named without their directories. It is `VERIFIED` when no source lacks specs, no implementation is missing, every `.qda.md` file is proved and every assumption is discharged, as every assertion of these files then holds for the linked program. Otherwise it is `FAILURE`, for example `FAILURE (2 without specs)`, or `FAILURE (2 proved | 1 without code | not discharged: dispenseRet)` for a procedure that stays unknown in the linked program (an environment, as the bank in `examples/qda/interactive/atm/atm.qda.md`, until its implementation is linked); `cyclist qda run --unsafe` runs such a program without verification. The exit status is 0 with `VERIFIED`, 1 with `FAILURE`, and 2 after an error. With `--quiet`, the report shows only the problems (the `FAIL` lines and an error) and the verdict; with `--silent`, nothing (only the exit status). With `--prove-recursive`, the `.qda.md` files given and the files they read whose proof is missing or outdated are proved first, the files read first, each by a run of `cyclist qda prove` of its own with the options given, after a line `...proving FILE`; the line `...linking` starts the report of the linking. All options are those of `cyclist qda prove` (see `cyclist qda prove --help`): the proofs that discharge the assumptions are made with them, as those of assertions (without a program).

```text
$ cyclist qda link examples/qda/callbacks/fold_range/count_compositions.qda.md
ok    count_compositions.repeat: specified by count_compositions.qda.md
ok    fold_range.repeat: specified by fold_range.qda.md
ok    count_compositions.qda.md: proof up to date (used checksum)
ok    fold_range.qda.md: proof up to date (used checksum; read by count_compositions.qda.md)
--------------------
VERIFIED (7 proved)
--------------------

$ cyclist qda link examples/qda/tutorial/wallet/wallet.qda.md \
    examples/qda/tutorial/wallet/pay_impl.repeat
ok    wallet.repeat: specified by wallet.qda.md
FAIL  pay_impl.repeat: no specs (provide .qda.md file)
ok    wallet.qda.md: proof up to date (used checksum)
FAIL  payContract of wallet.qda.md: not discharged
--------------------
FAILURE (3 proved | 1 without specs | not discharged: payContract)
--------------------

$ cyclist qda link examples/qda/tutorial/wallet/wallet.qda.md \
    examples/qda/tutorial/wallet/pay_impl.qda.md
ok    wallet.repeat: specified by wallet.qda.md
ok    pay_impl.repeat: specified by pay_impl.qda.md
ok    wallet.qda.md: proof up to date (used checksum)
ok    pay_impl.qda.md: proof up to date (used checksum)
ok    payContract of wallet.qda.md: discharged (by payContract of pay_impl.qda.md)
--------------------
VERIFIED (4 proved, 1 discharged)
--------------------
```
