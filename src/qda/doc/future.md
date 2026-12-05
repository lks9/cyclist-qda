# Future work

References [n] are those of [../README.md](../README.md#references).

## Free companions, two layers kept

### Now

For every loop record (procedure `G`, letter `a`: `$`, or the line `c` of
a recursive call; see [strategy.md](strategy.md#loop-records)) `Logic`
starts one search of Cyclist (`cyc_search`) per lemma, each from a fixed
root sequent that is the companion:

* invariant (`prove_invariant`): `Q(x), x in m.a*, X(m) => X(x)`, the
  shape of Lemma 7.3 of [1];
* termination (`prove_contract`): `D(s) = Q(s.a), X(s.a), 0 <= @s.0 t,
  @s.a.0 t < @s.0 t => @s<#>R`, the shape of the cycle of Fig. 6 of [1]
  (Theorem 8.1), with the basic dependent assertions *iter* and *exit*
  proved before the search and offered as lemmas;
* contract: `=> @z(&tar == G && <0>chi -> <#>R)`, built by hand from
  *iter* and the termination lemma, without a search.

The search does not choose these companions: `Plan` fixes their form, so
the code knows the proofs of Lemma 7.3 and Theorem 8.1. What the search
does choose already: the cuts from a given list, lemma applications, and
back-links to any ancestor (`c_backlink`: `wk` and `subst` with the `Q`
condition, then a bud on an equal sequent).

### The approach

Keep the two layers (cycles only with logical rules and lemmas; program
rules only in basic dependent assertions, proved by `Symex` without
back-links), but let the search find the companions:

1. **Roots.** One search per assertion, from its general form
   `Q(w) => @w phi`, and one per contract of a called procedure (needed as
   hypotheses at calls, see 4), from `=> @z(&tar == G && <0>chi -> <#>R)`.
   No lemma `loop.*` or `term.*` is prepared.

2. **Cut candidates instead of companions.** `Plan` still reads the
   records, but only supplies formulas to cut, at states the sequent
   knows:
   * `X(x)` for every `x` with `x in z.a*` in the antecedent or
     `@x &tar == G` known (the invariant at the entry of an iteration);
   * for every variant candidate `t` of `G` and every frame `s` of `G`
     with `Q(s.a)`: `0 <= @s.0 t` and `@s.a.0 t < @s.0 t` (the thread
     values of termination, Def. 6.8 of [1]);
   * for a recursion: `@s &tar == G` at the frames of the recursive
     calls.
   Rigid candidates are cut with their first premise closed by `arith`
   (`cut_arith`), as now; the others have a first premise that becomes a
   basic dependent assertion (*init*, *step*, *iter*).

3. **Companions by back-links.** A back-link may go to every ancestor
   whose sequent matches after `wk` and `subst` (`c_backlink`, unchanged).
   The companions of Lemma 7.3 and Fig. 6 are then ordinary inner nodes
   that the search reaches after `in-*-L` and the cuts of 2; Cyclist's
   check of the global thread condition stays the only justification of a
   cycle.

4. **Contracts at calls.** The hypotheses at the calls of `G` are the
   contracts of `G`. They are proved first, each by its own search as in
   1, in the order of the call graph (as now). A contract could also be a
   cut candidate inside the search of the caller; that nests the cycles
   and makes the search deeper, so it is a second step.

5. **Basic dependent assertions.** Leaves are weakened and proved by
   `Symex` as now, with the cache of results. To limit the number of
   leaves sent to `Symex`, a leaf is a candidate only if its succedent is
   about one frame of `G` and the states that follow it within one
   iteration (`s.a`, `s.a.#`, `s.#`); a false one fails after one pass
   through the execution (no backtracking in `Symex`).

### What it gives

The code no longer contains the shapes of Lemma 7.3 and Theorem 8.1: the
cycles are found, and Sect. 8.3 of [1] can say that the implementation
finds the cycles of their instances by proof search. Loops (`$`) and
recursion (`c`) are treated alike, as now.

### What it costs

* The search must place the cuts itself: its depth grows by the cuts
  that the fixed roots make unnecessary (the invariant at the companion,
  the bounds of the variant), and its branching by the candidates of 2.
  This part is cheap, since each step at most calls `arith` on a rigid
  formula.
* More leaves become basic dependent assertions, and many of them are
  false (a cut at the wrong state, a wrong variant). Each costs a
  symbolic execution with solver calls; this, not the size of the search,
  decides the cost (`QDA_STATS=1` shows both).
* The variants are no longer tried one after another outside the search
  but are alternatives inside it.

### How to evaluate it

On `insertion_sort.qda` first, then the suite: compare with `QDA_STATS=1`
the nodes and depth of every search and the number of basic dependent
assertions tried, proved and not proved; the expected results
(`benchmarks/qda/tests.txt`), including the negative tests, must not
change. Timings go into the result archives (`make -C benchmarks/qda
archive`).

### Beyond

Without the two layers, symbolic execution would run inside the cyclic
search (back-links from a recursive call to the entry of the frame, as in
cyclic proofs for while programs). This needs no cut candidates for the
program steps but loses the invertible, non-backtracking execution of
`Symex` and the cache of basic dependent assertions, and the cycles would
depend on the program.
