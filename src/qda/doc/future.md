# Future Work

References `[n]` refer to [../README.md](../README.md#references).

---

## Finding Loop Contracts

The contract of a loop must be stated. It could be derived from an invariant
and the exit condition in simple cases, but not what the loop leaves unchanged.

---

## Names from Further Up

The contract of an inner loop can name values of the procedure that
calls it, but not of the caller of this one: the proof is about any frame of
the procedure and does not know where it was called from. Keeping the position
of the frame in the goal (as `m in x.1.$*`) would allow it. So far, the contracts
in between can always pass on what is needed.

---

## Reducing Contract & Comparison Overhead

The comparisons at a call symbolically execute the procedure body up to that
call. With several contracts for the same procedure, this is repeated for each
of them, if their preconditions differ.
