# Future work

References [n] are those of [../README.md](../README.md#references).

## Free companions, two layers kept

### Default

For every loop record (procedure `G` that iterates with `$`; see
[strategy.md](strategy.md#loop-records)) `Logic` starts one search of
Cyclist (`cyc_search`) per lemma, each from a fixed root sequent:

* invariant (`prove_invariant`): `Q(x), x in m.$*, X(m) => X(x)`, the
  statement of Lemma 7.3 of [1];
* termination (`prove_contract`): `D(s) = Q(s.$), X(s.$),
  0 <= @s.0 t, @s.$.0 t < @s.0 t, @s &tar == G => @s<#>R`, the companion
  of the cycle of Fig. 6 of [1] (Theorem 8.1), with the basic dependent
  assertions *iter* and *exit* proved before the search and offered as
  lemmas;
* contract: `=> @z(&tar == G && <0>chi -> <#>R)`, built by hand from
  *iter* and the termination lemma, without a search.

The termination search does not choose its companion: `Plan` fixes the
form `D(s)`, so the code knows the proof of Theorem 8.1. What the search
does choose: the cuts from a given list, lemma applications, and
back-links to any ancestor (`c_backlink`: `wk` and `subst` with the `Q`
condition, then a bud on an equal sequent).

### Option `--free-companions`

With `cyclist qda prove --free-companions`, the termination lemma of the
form `D(s)` is not prepared. One search starts from the loop contract
for a frame `s` of `G`, `Q(s), X(s) => @s<#>R` (the invariant and `R`
may refer to the frame `z` where the loop starts, which stays fixed; at
`s := z` this is the contract with the implication, `<0>` and `Q-var`
applied, which the contract proof does by hand, as in the default). It
has the same lemmas (*iter* at a frame that has no next iteration and no
return yet, *exit*) and cut candidates (at every next iteration `s.$`:
`X(s.$)`, `0 <= @s.0 t`, `@s.$.0 t < @s.0 t`, `@s &tar == G`, and
`@s.$<#>R` while `s.$` has no return in the antecedent). The planned
cuts come before any other choice: they only add formulas, so their
order does not matter, and leaving it open made the search too wide. The
companion of the cycle of Fig. 6 is then an ordinary inner node that the
search reaches: the first premise of the cut with `@s.$<#>R`, after
*iter* at `s`. Its bud, at the next iteration `s.$.$`, is a back-link
with `s.$` for `s`; Cyclist's check of the global
thread condition is the only justification of the cycle. The proof is
registered as `free.<record>`, and the contract is built from it.

The invariant lemmas stay as they are: their root is already the
statement of Lemma 7.3 and the search finds the cycle. The assertion
`... [w.$*.0] I` cannot be proved directly by a search from its own
sequent: the frame `w` of the assertion is a fixed state term, and a
back-link (`wk` and `subst`) cannot generalise it to the variable that
the induction over the iterations needs (a cut of a formula with a fresh
state variable would be needed; the search invents no such formula).

On the examples, the option proves the same assertions as the default
(`benchmarks/qda/tests.txt` has both runs for some of them).

### Further steps

1. **Roots.** One search per assertion, from its general form
   `Q(w) => @w phi`; this needs the generalisation above as a cut
   candidate, `Q(m), X(m) => ...` with a fresh `m`.

2. **Cut candidates instead of companions.** `Plan` would still read the
   records, but only supply formulas to cut, at states the sequent knows:
   * `X(x)` for every `x` with `x in z.$*` in the antecedent or
     `@x &tar == G` known (the invariant at the entry of an iteration);
   * for every variant candidate `t` of `G` and every next iteration
     `s.$`: `0 <= @s.0 t` and `@s.$.0 t < @s.0 t` (the thread
     values of termination, Def. 6.8 of [1]), and `@s.$.0 t <= @s.0 t`,
     so that a variant that decreases only in some iterations gives a
     cycle over several iterations.
   Rigid candidates are cut with their first premise closed by `arith`
   (`cut_arith`), as now; the others have a first premise that becomes a
   basic dependent assertion (*init*, *step*, *iter*).

3. **Contracts at calls.** The hypotheses at the calls of `G` are the
   contracts of `G`. They are proved first, each by its own search, in
   the order of the call graph (as now). A contract could also be a cut
   candidate inside the search of the caller; that nests the cycles and
   makes the search deeper.

4. **Basic dependent assertions.** Leaves are weakened and proved by
   `Symex` as now, with the cache of results. To limit the number of
   leaves sent to `Symex`, a leaf is a candidate only if its succedent is
   about one frame of `G` and the states that follow it within one
   iteration; a false one fails after one pass through the execution (no
   backtracking in `Symex`).

### What it costs

* The search must place the cuts itself: its depth grows by the cuts
  that the fixed roots make unnecessary, and its branching by the
  candidates. This part is cheap, since each step at most calls `arith`
  on a rigid formula.
* More leaves become basic dependent assertions, and many of them are
  false (a cut at the wrong state, a wrong variant). Each costs a
  symbolic execution with solver calls; this, not the size of the search,
  decides the cost (`QDA_STATS=1` shows both). A first attempt that
  proved `[w.$*.0] I` by a search with the invariant at every iteration as
  a cut (each a basic dependent assertion) spent its time in these
  leaves.
* The variants are no longer tried one after another outside the search
  but are alternatives inside it.

### How to evaluate it

Run the suite with both modes: `TESTS=<list> benchmarks/qda/run.sh`
with a list whose lines have `--free-companions` after the file name.
Compare with `QDA_STATS=1` the nodes and depth of every search and the
number of basic dependent assertions tried, proved and not proved; the
expected results, including the negative tests, must not change.

### Beyond

Without the two layers, symbolic execution would run inside the cyclic
search (back-links from a recursive call to the entry of the frame, as in
cyclic proofs for while programs). This needs no cut candidates for the
program steps but loses the invertible, non-backtracking execution of
`Symex` and the cache of basic dependent assertions, and the cycles would
depend on the program.
