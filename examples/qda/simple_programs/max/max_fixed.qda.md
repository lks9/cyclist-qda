# The Maximum of an Array, Corrected

The specification of [`max.qda.md`](negatives/max.qda.md) for the corrected
program [`max_fixed.repeat`](max_fixed.repeat): the specification found by the
validation of `int max(int[])` (Graetz, Haehnle and Bubel 2022), as QDA
formulas. The assumptions are those of the expert; the located propositions at
the return state are the assertions; all are proved for the corrected program.
No loop invariant is given: the loop is executed (unrolled), since the
assumptions fix the length.

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "max_fixed.repeat";

define \max0of1(len) := &tar == MAX && <0>(len == 1);
define \max0of4(len, a) :=
    &tar == MAX && <0>(len == 4 && a[1] <= a[0] && a[2] <= a[0] && a[3] <= a[0]);
define \max3of4(len, a) :=
    &tar == MAX && <0>(len == 4 && a[0] <= a[3] && a[1] <= a[3] && a[2] <= a[3]);

assert max3res:
  \max3of4(len, a) -> (&tar == MAX && <#>(m == a[3]));
assert max0res:
  \max0of1(len) || \max0of4(len, a) -> (&tar == MAX && <#>(m == a[0]));
```

The implicit assertion with its PDNF assumption.

```qda
assert implicit by max3res, max0res:
  (&tar == MAX && <#>(m == a[3])) || (&tar == MAX && <#>(m == a[0])) -> (&tar == MAX && <#>TRUE);
```
