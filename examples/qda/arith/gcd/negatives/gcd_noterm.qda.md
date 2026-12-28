# A Loop of GCD That Does Not End

**Negative test:** [`gcd.qda.md`](../gcd.qda.md) with the program of
[`gcd_noterm.repeat`](gcd_noterm.repeat); `gcdVar` and `gcdRet` are false,
`gcdInv` still holds.

`gcdVar` is a variant assertion: if there is a next iteration, `a + b` is
smaller there than at this entry (`exists<0> s.` names the entry, `[$.0]` is
the entry of the next iteration). Proved, it would give the variant `a + b`
for the termination proof of `gcdRet`.

```qda
program "gcd_noterm.repeat";
```

The loop or recursion that no assertion summarizes is unrolled: without this
limit, the search does not end.

```qda
options --unroll 5;

define \gcdPre(a, b) := &tar == GCD_BUG && <0>(0 < a && 0 < b);

assert gcdVar:
  \gcdPre(a, b) -> exists<0> s. [$.0](a + b < @s (a + b));
assert gcdRet:
  \gcdPre(a, b) -> <#>(0 < a && a == b);
```
