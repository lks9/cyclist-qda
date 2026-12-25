# Two Bodies of `A`

A client reads the assertions about two bodies of `A`, `setOne` of
`two_bodies_one.qda.md` and `setTwo` of `two_bodies_two.qda.md`. Each holds
for its own program; together they contradict each other at a return of
`A`, so anything follows there, also `setThree`.

`cyclist qda prove` proves `setThree`, but only conditionally: the files
read are about other programs (`link to verify`). Linking
fails, as `A` has a body in two files:

```text
$ cyclist qda link two_bodies.qda.md
ok    two_bodies.repeat: specified by two_bodies.qda.md
ok    two_bodies_one.repeat: specified by two_bodies_one.qda.md
ok    two_bodies_two.repeat: specified by two_bodies_two.qda.md
error: A has a body in two files: two_bodies_one.repeat and two_bodies_two.repeat
--------------------
FAILURE (1 error)
--------------------
```

```qda
program "two_bodies.repeat";
use_proved "two_bodies_one.qda.md";
use_proved "two_bodies_two.qda.md";

assert setThree by setOne, setTwo:
  &tar == A -> <#>(x == 3);
```
