# Cinema Tickets

The specification of the cinema example of Graetz, Haehnle and Bubel 2022, as
QDA formulas: assumptions at lines 2 and 4 of `nextTicket` (after an input),
and assertions with their PDNF assumptions. `\result` of a callee is its
output parameter `res`.

An assertion about a state that need not be reached is a box: the discount and
the price are only computed if the customer is not too young, so `<7.1.#>` and
`<7.0.#>` would be false then (`[7.1.#]`, `[7.0.#]`). `tooYoung` is located at
line 5: movie is assigned in line 4. As in the paper, `minPr` is about the
data of the movies and cannot be proved from the code (`tooYoung` neither),
and `pricePlausible` is violated under senior for a movie with price 5.70 EUR
(the bug).

References are those of [doc/qda/README.md](../../../../doc/qda/README.md).

```qda
program "cinema.repeat";

define \junior(age) :=  &tar == NEXT && <2>(age < 16);
define \regular(age) := &tar == NEXT && <2>(16 <= age && age < 65);
define \senior(age) :=  &tar == NEXT && <2>(65 <= age);
define \mv1(mv) :=     &tar == NEXT && <4>(mv == 1);
define \mv2(mv) :=     &tar == NEXT && <4>(mv == 2);
```

The discount `d` and a price above 5.60 EUR, as computed, and a plausible
discounted price.

```qda
define \disc(d, res) := <7.1>&tar == GETDISC && <7.1.#>(res == d);
define \pricy(res) :=   <7.0>&tar == GETPRICE && <7.0.#>(res > 560);
define \plausible(dscdPrice) := &tar == NEXT && <8>(dscdPrice >= 50000);

assert tooYoung:
  \junior(age) && \mv1(mv) -> (&tar == NEXT && <5>(age < minAge[movie]));
assert minPr:
  TRUE -> ([7.0]&tar == GETPRICE && [7.0.#](res > 560));
assert dscdReg:
  \regular(age) -> ([7.1]&tar == GETDISC && [7.1.#](res == 0));
assert dscdJun by dscdReg:
  \junior(age) -> ([7.1]&tar == GETDISC && [7.1.#](res == 10));
assert dscdSen by dscdJun:
  \senior(age) -> ([7.1]&tar == GETDISC && [7.1.#](res == 15));

assert pricePlausible:
     (\disc(0, res) && \pricy(res))
    || (\disc(10, res) && \pricy(res))
    || (\disc(15, res) && \pricy(res))
    -> \plausible(dscdPrice);
```

`pricePlausible` split by its disjuncts, as in the paper: the first two are
proved, the third one fails because of the bug.

```qda
assert ppRegular:
  \disc(0, res) && \pricy(res)
    -> \plausible(dscdPrice);
assert ppJunior:
  \disc(10, res) && \pricy(res)
    -> \plausible(dscdPrice);
assert ppSenior:
  \disc(15, res) && \pricy(res)
    -> \plausible(dscdPrice);
```

`PRINT` is extern, hence unknown code whose call need not return: `implicit`
assumes that the output in line 8 returns. `ppRegular`, `ppJunior` and
`ppSenior` do not fix the procedure of the root: only `NEXT` calls `CALC` in
line 7 among the procedures with a body, but the procedure of the root may be
extern, which may call `CALC` in line 7 and continue arbitrarily. They are not
proved. With the procedure of the root fixed (at line 1, after the first
output), they hold:

```qda
define \next := &tar == NEXT && <1>TRUE;
assert ppRegularNext by dscdSen:
  \next && \disc(0, res) && \pricy(res)
    -> \plausible(dscdPrice);
assert ppJuniorNext by dscdSen:
  \next && \disc(10, res) && \pricy(res)
    -> \plausible(dscdPrice);

assert implicit:
     ((&tar == NEXT && <8>(dscdPrice >= 50000)) && (<8>&tar == PRINT && <8.#>TRUE))
    || (&tar == NEXT && <5>(age < minAge[movie]))
    -> (&tar == NEXT && <#>TRUE);
```
