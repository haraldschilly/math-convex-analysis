# M19-B. Filter methods

Sources: [NW, Section 15.4] (Definition 15.2, (15.31)-(15.33), Algorithm 15.1), and a published convergence proof.
Publicly readable candidates (read the paper you use, cite it by its own numbering, and take nothing from memory):
- Fletcher, Gould, Leyffer, Toint, Wächter, *Global convergence of a trust-region SQP-filter algorithm for general
  nonlinear programming*, SIAM J. Optim. 13 (2002), 635-659 (open copy in the repository of the University of Namur).
- Gonzaga, Karas, Vanti, *A globally convergent filter method for nonlinear programming*, SIAM J. Optim. 14 (2004)
  (preprint at Optimization Online).
- Fletcher, Leyffer, Toint, *On the global convergence of a filter-SQP algorithm*, SIAM J. Optim. 13 (2002).

The notes below are the lead's sketch, not checked; verify each claim.

Existing API: `PenaltyMethods.lean` (`l1Infeasibility`), `LineSearchSQP.lean` (`IsSQPStep`,
`l1Infeasibility_le_of_linearized`, bridges to `IsQPKKTPoint` and `IsKKTPoint`), `MeritFunctions.lean` (Maratos
example), `NonlinearProgramming.lean` (constraint qualifications), `TrustRegion.lean`, `SQP.lean`.

Suggested file: `FilterMethods.lean`; a second one for the algorithm if it gets long.

1. **Filters.** Dominance, a filter as a set of pairs, acceptability, the envelope conditions (15.33) in both forms
   (`f+ <= f_j - beta h_j` and `f+ <= f_j - beta h+`), adding a pair and removing the dominated ones: the result is a
   filter again and the acceptable region only shrinks. Note that (a) of Definition 15.2 makes a pair dominate itself.
2. **The Maratos step is rejected by the filter** as well (NW's remark after Example 15.4), from `maratos_lt`.
3. **The key lemma**: for a sequence of pairs with `h >= 0`, `f` bounded below, each acceptable with envelope to all
   earlier ones, `h_k -> 0`. Check for which form of the envelope the whole sequence converges and for which only a
   subsequence, or only with extra assumptions, and give counterexamples where it fails.
4. **A global convergence theorem** for an algorithm of the literature, as a predicate on runs. Pick the one whose
   statement stays faithful and whose proof is complete in reach; the framework of Gonzaga, Karas and Vanti
   (independent feasibility and optimality phases, coupled only by the filter) is probably the cleanest, the
   trust-region SQP filter algorithm the best known. The restoration phase may be a hypothesis (it returns an
   acceptable point), but say so in the docstring. State the constraint qualification and the conclusion (some or all
   accumulation points are stationary or KKT) exactly as proved in the source, or stronger.
5. Check NW's Algorithm 15.1 as printed: it is a framework without convergence claim, so a statement that it can
   fail (no envelope, no sufficient decrease) is an illustration, not a finding.

Non-vacuity: a concrete run of the algorithm of part 4 on a small problem with a constraint, not constant.

Not in this package: local superlinear convergence of filter methods, interior-point filters (Wächter-Biegler).
