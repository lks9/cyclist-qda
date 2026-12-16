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

---

## Programs & Control Flow

A `.repeat` file is composed of top-level declarations (`fn`, `extern`, and `include`) in any order, with optional `//` line comments and `/* ... */` block comments. Every procedure (`fn`) defines a name, a comma-separated parameter list, and a body of statements numbered `0` through `n - 1`.

* **The last line (`$`):** The last line is a `call`, a `repeat` or a `pass`. After an assignment or an `if`, and in an empty body, it is an implicit `$ pass`.
* **Labels:** A line may have a label: its number, counted from `0`, or `$` for the last line. Labels only help the reader, but a wrong one is an error. The examples write `$` only for a `repeat`, a tail call of the procedure itself (the next iteration) or a `pass`, and the number for other lines, such as a tail call of another procedure.

* **Normal return:** A procedure finishes and returns control to its caller when execution passes the last line `$` and reaches the implicit `end` at line `n`, written `#` (both shown by `cyclist qda run --trace`).
* **Conditionals (`if ... return`):** The only branching statement is `if c return`. When `c` evaluates to true (non-zero), the procedure exits immediately and returns control to its caller; otherwise, execution continues to line `i + 1`. So a frame that returns early does not reach its last line `$`.
* **Structured `repeat` loops:** The last line of a procedure may be `repeat` (see [calculus.md](calculus.md#the-repeat-statement-extension)). It jumps back to line `0` of the same procedure with all current variable values preserved, and returns those updated values when a subsequent iteration exits via `return`.

The following complete program ([wallet.repeat](../../examples/qda/tutorial/wallet.repeat)) illustrates a `repeat` loop (`PAY_BILLS`), a conditional helper (`CHECK_AND_PAY`), and an external procedure (`PAY`):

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
* **No effect (`pass`):** Advances to line `i + 1` with the same values. Allowed at any line.
* **Loop (`repeat`):** Allowed only as the last line of a procedure; re-enters line `0` of the current procedure with all variables preserved.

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

* **Semantics:** The parameter list is known, but the body is not (App. K of Grätz 2027: a procedure without description).
* **Call behavior:** A call to an `extern` procedure is not guaranteed to return. If it does return, its parameters hold arbitrary integer values, so any argument passed as `ref x` receives arbitrary values at every index.

---

## Including Other Programs (`include`)

A `.repeat` file can import all declarations from another `.repeat` file using `include`:

```repeat
include "wallet.repeat";
```

* Paths are relative to the including file.
* Procedure names must be unique.
* Cyclic includes are an error.

---

## Running Programs (`cyclist qda run`)

```bash
cyclist qda run FILE... PROC [INPUT...] [--steps N] [--trace] [--seed N]
```

`cyclist qda run` executes procedure `PROC` on concrete inputs under the operational semantics of `Exec` (Table 1 of Grätz 2027) and prints the memory of its frame upon return:

* **Linking multiple `.repeat` files:** Pass several `.repeat` files before `PROC` to link programs together. An `extern` procedure in one file resolves to a matching `fn` body in another (such as linking a library or main program with an implementation file).
* **Concrete inputs:** Pass scalar values (`bal=30`), single array elements (`bills[0]=10`), or full arrays starting at index `0` (`'bills=[10,25,5]'`). Every unspecified entry value at the entry of `PROC` defaults to `0`.
* **Nondeterminism & seeds:** Uninitialized local variables at the entry of a called frame—and `ref` parameters of `extern` procedures upon return—receive arbitrary values (between `-100` and `100`) drawn from a seed printed at startup. Pass `--seed N` to replay a run deterministically.
* **Tracing & step bounds:** Pass `--trace` to print every execution state word (`eps`, `0`, `2.0`, etc.) along with its line, or `--steps N` (default `100000`) to limit execution steps.

### Examples

```bash
# Run PAY_BILLS on an array of 3 bills with initial balance 30 and trace every step
cyclist qda run examples/qda/tutorial/wallet.repeat \
  PAY_BILLS 'bills=[10,25,5]' n=3 i=0 bal=30 --trace

# Link wallet.repeat with an implementation of PAY(amt, bal): returns with bal = 15
cyclist qda run examples/qda/tutorial/wallet.repeat \
  examples/qda/tutorial/pay_impl.repeat \
  PAY_BILLS 'bills=[10,25,5]' n=3 i=0 bal=30
```
