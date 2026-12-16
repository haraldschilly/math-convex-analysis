# Review of M18-F1 (commit a792762) by an independent Claude subagent, 2026-12-16

Intermediate research notes; findings to be checked before acting on them.

No Lean statement is false or vacuous (definitions match their docstrings; the rate constant
`C(2‖b−a‖)^α (k+1)^(−α/n)` checks out; the counterexample works with both strict and non-strict cut-off).

1. Module doc "Best-first versus breadth-first": a never-selected box that survives the cut-off has bound exactly
   `f*` (consistency gives `β(sel k) → f*`, cut-off gives `β q ≤ lim incumbent = f*`); the prose "lower bound below
   the minimum" is wrong. Optionally prove that fact as a lemma.
2. Convergence theorems need only a modulus `ω → 0`, not `C w^α`: add `HasInclusionModulus`, derive
   `HasInclusionOrder` as `ω t = C t^α`; the natural-extension cut-off theorem becomes an instance (removes the
   parallel `intervalCutoff*` path); keep `C, α` only for rates and iteration bounds.
3. State cut-off theorems for any list `L` with (i) listed children have `β q ≤ U (k+1)`, (ii) children containing a
   minimizer that pass the test are kept (`IsCutoffList`); `cutoffList` an instance. Covers MKC's box-by-box UF*
   update, feasibility test 1(b), and the deletion tests of item 5. Note in ROADMAP that `bound_le` survives
   deletion of minimizer-free boxes when `f` attains its minimum.
4. Two box representations (`(ι→ℝ)×(ι→ℝ)` vs `ι → NonemptyInterval ℝ`): add a bridge before F2/item 5; unify
   structure/def style of the predicates.
5. `sub_inclusionBound_le` only for `D = Icc a b` (correct; say why). No order-2 iteration bound is claimed
   (width form only); record it.
6. Citations checkable in MKC: interval extension Def. 5.3, inclusion isotonic Def. 5.4, Lipschitz interval
   extension Def. 6.1 (= `HasWidthOrder … 1`), excess width Def. 6.4, distance (6.3). "MKC Section 6.4" for
   `IsInclusionFunction` is wrong (6.4 is "More efficient refinements"; "inclusion function" is RR's term).
   Endpoint form with attained extrema = `d(f(B), F(B)) ≤ C w^α` in (6.3).
7. Ratschek–Rokne hedging: say the order is measured by excess width (MKC Def. 6.4) or by the distance (6.3), equal
   up to a factor 2; cite RR for the topic only.
8. Smaller: `exists_isMinOn_and_tendsto_inclusionCutoffList` docstring should say "feasible parts"; make the
   `cutoffList`/`cutoffState` docstrings consistent about FIFO; NonVacuity witness for
   `hasInclusionOrder_meanValueInclusion`.
9. `tendsto_mul_rpow_nhds_zero` is `(tendsto_id.rpow_const_nhds_zero hα).const_mul C`; inline or make private.
