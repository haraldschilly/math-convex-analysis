# Review of M18-F2 (commit a547312) by an independent Claude subagent, 2026-12-17

Intermediate research notes; findings to be checked before acting on them. The reviewer checked the statements
against rendered page images of Neumaier (1990), Sections 4.3–4.5.

No Lean statement is false or vacuous. The counterexample to Theorem 4.5.12 is confirmed against the printed text
(pp. 162–163): C = I, A = ([2,3], 1; 1, 2), b = (1, 2) satisfy all hypotheses (β = 1/2), A^H b = (0, 1) is thin,
A^G b = ([−1/18, 1/20], [9/10, 10/9]); no reading of norm, pivoting or A^H b saves the statement. The gap is "Now (23)
follows from Theorem 4.4.9" applied to B ⊇ CA, which bounds B^F(Cb) by the hull of Σ(B, Cb), not by A^H b.
`not_forall_rad_gaussInv_le` is a valid negation; the corrected `rad_gaussInv_le_of_mid_eq_zero` is correct
(componentwise lower bound; explicit IsHMatrix needed because of division junk).

1. Add the corollary for C = Ǎ⁻¹ under (24) (mid hypothesis from `map_mid_matMul_inv`, (24) ⇒ (22) from existing
   lemmas); drop "in exact arithmetic".
2. NonVacuity for the corrected theorem uses b = 0 (trivial); apply it to the counterexample preconditioned with
   Ǎ⁻¹ = (1/2, −1/4; −1/4, 5/8): CA = ([3/4, 5/4], 0; [−1/8, 1/8], 1), Cb = (0, 1), β = 1/8, (CA)^G(Cb) = (0, 1).
3. FINDINGS: say the "(24)" clause is correct as printed; say Theorem 4.5.13 uses the same B-argument but survives
   (Theorem 4.4.11 uses only rad(Cb) and ‖CA − I‖).
4. Corollary 4.4.7 (i) and (ii) are false as printed (A where CA is meant; (ii): thin A = (1, 2; 2, 1), C = A⁻¹);
   mention (ii) too, and add a "gaps and slips" FINDINGS entry marked as not formalized.
5. About fifteen generic helpers (symmInterval algebra, abs_mag, pure_le_iff_mem, intervalHull, …) belong in
   IntervalArithmetic / IntervalLinearSystems / MMatrices; rename `mul_swap` to `mul_comm`.
6. Factor out a nested-box limit (`boxLimit`) shared with `krawczykLimit`; lemma that `gaussSeidelIter` stays `some`
   when Σ(A, b) ∩ x ≠ ∅ — needed for 4.3.8–4.3.10, 4.4.6, 4.4.5 (ii).
7. 4.5.11 is not proved "as Neumaier does" (his induction uses 4.4.10's formulas); fix the wording in the docstring
   and ROADMAP ("4.4.10 used in Neumaier's proof of 4.5.11, not needed here").
8. NonVacuity Example 4.3.6 docstring claims the unchecked Krawczyk half.
