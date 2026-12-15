# Review of M18-E (commit defc3d8, `ConvexAnalysis/AlphaBB.lean`), Claude

Scope: `ConvexAnalysis/AlphaBB.lean`, the AlphaBB part of `verify/NonVacuity.lean`, ROADMAP M18-E, README row,
`docs/references.bib`; read against AGENTS.md, DESIGN.md, M18-D/E/F and `BranchAndBound.lean` (`IsBoxRelaxation`).
No Lean test was run: four Lean processes of other projects were running the whole time. The claims below are
checked by hand, and the Mathlib claims by grep in the pinned Mathlib (`07be4bec1`).

**Verdict: no Lean statement is false or vacuous.** Everything is kernel-checked. The hypotheses of every main
theorem can obviously hold together, and the NonVacuity witnesses apply them (but see 8). The findings are about
generality and API shape (1–3, 5, 6), duplication (4, 11), tests (8), and documentation and citations (7, 9, 10, 12).

## Findings

1. **`isBoxRelaxation_alphaBB` and the B&B wrappers: the uniform bound `α B ≤ A` is stronger than needed and
   leaves out ADFN's standard scaling `d = u - l`.** Severity: missing generality/API (the most important finding).
   The implementation notes and ROADMAP say a bound for `d = B.2 - B.1` is "not covered". It does not need to be
   left out. The parameters themselves are unbounded on thin boxes (`d j / d i → ∞`), but the separation
   `α i d i²` stays bounded. With `G₁ B, G₂ B ∈ matrixIcc H₁ H₂`, `M i j = max |H₁ i j| |H₂ i j|` and
   `t = ‖d‖ = max d`:
   for `d i > 0`, `α i d i² = max 0 ((-G₁ i i d i² + ∑ j≠i, m i j d j d i) / 2)
   ≤ (max 0 (-H₁ i i) + ∑ j≠i, M i j) t² / 2`; for `d i = 0` it is `0` (whatever the junk division gives).
   So the scaled Gerschgorin parameters with `d = B.2 - B.1` form a box relaxation with the gap `c t²`,
   `c = ∑ i (max 0 (-H₁ i i) + ∑ j≠i, M i j) / 8`.
   Fix: (a) generalize `isBoxRelaxation_alphaBB` to the hypothesis that is actually used,
   `∀ B, B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B ∧ ∑ i, α B i * (B.2 i - B.1 i) ^ 2 / 4 ≤ ω ‖B.2 - B.1‖`.
   Keep the `A` version as a corollary. (b) Add
   `isBoxRelaxation_alphaBB_gerschgorinAlpha_sub` (parameters `gerschgorinAlpha (G₁ B) (G₂ B) (B.2 - B.1)`, gap
   above). (c) Let the B&B wrappers take an `IsBoxRelaxation` hypothesis, or add `_of_sep` variants. Convexity on a
   tree box needs `d > 0`, which holds on the bisection tree of a root with `a < b`. `alphaBBBound_le_cons` stays
   tied to monotone parameters, which this scaling need not give. Then update the implementation note (lines
   101–107) and the "Left out" list in ROADMAP.

2. **The symmetry hypothesis `hsymm : ∀ x ∈ s, ∀ v w, f'' x v w = f'' x w v` in
   `convexOn_alphaBB_of_mem_matrixIcc(_of_le)` can be replaced by symmetric bound matrices.** Severity: missing
   API. `hsymm` is a hypothesis on `f''` at every point, including boundary points of the box, where only
   within-derivatives exist. Discharging it needs `ContDiffWithinAt.isSymmSndFDerivWithinAt` with `UniqueDiffOn s`
   and `x ∈ closure (interior s)`, and it is awkward for the user. Interval arithmetic produces symmetric `[H₁, H₂]`
   anyway. If `H₁.IsSymm` and `H₂.IsSymm` and `H ∈ matrixIcc H₁ H₂`, then `Hᵀ ∈ matrixIcc H₁ H₂`, so
   `S = (H + Hᵀ)/2 ∈ matrixIcc H₁ H₂` by convexity. `S` is symmetric, and `∑∑ H i j v i v j = ∑∑ S i j v i v j`.
   So `sum_mul_sq_le_of_mem_matrixIcc` holds for every (not necessarily symmetric) `H` in a symmetric interval
   matrix. The convexity theorems then need no symmetry of `f''` (`apply_apply_eq_sum_sum` needs none).
   This variant implies the current one: for symmetric `M ∈ [H₁, H₂]` we have
   `M ∈ [max H₁ H₁ᵀ, min H₂ H₂ᵀ] ⊆ [H₁, H₂]`, so the max-abs entries do not increase.
   Fix: add `sum_mul_sq_le_of_mem_matrixIcc_of_isSymm` and `convexOn_alphaBB_of_mem_matrixIcc'` with
   `(h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm)` instead of `hH`/`hsymm`. Possibly also a `C²` convenience version:
   `ContDiffOn ℝ 2 f (Icc l u)`, `∀ i, l i < u i`, `f' = fderivWithin ℝ f (Icc l u)`,
   `f'' = fderivWithin ℝ f' (Icc l u)`, Hessian matrices in a symmetric `[H₁, H₂]` ⇒ convex. With the symmetric-bound
   form it needs only differentiability (`UniqueDiffOn` of the pi box), not `isSymmSndFDerivWithinAt`.

3. **`convexOn_of_hasFDerivWithinAt2_nonneg` is true as stated, but narrower than Mathlib's 1D form.**
   Severity: missing generality. Why it is true for a segment `s`, and at box boundary points where
   `HasFDerivWithinAt` is weak: the proof only composes with `t ↦ x + t (y - x)`, which maps `[0, 1]` into `s`.
   The chain rule within sets needs no uniqueness of derivatives. Where `f''` is not unique (thin `s`), the
   hypothesis just asserts that some admissible choice is PSD. Two ways to make it more general:
   (a) It asks for `f'` to be differentiable within `s` at *boundary* points. Mathlib's
   `convexOn_of_hasDerivWithinAt2_nonneg` asks only for continuity on `D` and derivatives on `interior D`.
   Example: `x^{3/2}` on `[0, 1]` is convex, but `f' = (3/2)√x` has no derivative at `0` within `[0, 1]`, so
   the new theorem does not apply. Add an interior form: `ContinuousOn f s`, `HasFDerivAt f (f' x) x` and
   `HasFDerivAt f' (f'' x) x` and PSD on `interior s`, plus `s ⊆ closure (interior s)`. The proof is: convex on
   `interior s` by the present lemma, then extend by continuity. The extension step is needed because a segment
   between boundary points can lie in the boundary, for example a box edge. I did not find a Mathlib lemma for
   that step (grep `ConvexOn.closure` etc. found nothing).
   (b) PSD is used only in directions `y - x` with `x, y ∈ s`. On the open segment
   `f'' (g t) (y-x) (y-x) = (1-t)⁻² f'' (g t) (y - g t) (y - g t)`, so
   `∀ x ∈ s, ∀ y ∈ s, 0 ≤ f'' x (y - x) (y - x)` suffices. This makes a difference only for sets with empty
   interior, so it is optional.

4. **Mathlib and the library: no duplication, but there are relations to record.** Severity: duplication/API
   (low). Mathlib at the pin has only the 1D criteria (`convexOn_of_deriv2_nonneg`,
   `convexOn_of_hasDerivWithinAt2_nonneg`, `Analysis/Convex/Deriv.lean`). No file of Mathlib uses both `ConvexOn`
   and `fderiv`/`HasFDerivWithinAt`/`HasGradient`, so the docstring's claim is correct. For Gershgorin, Mathlib has
   only `eigenvalue_mem_ball` (and `det_ne_zero_of_sum_row_lt_diag`), which is used.
   In the library, `DampedNewton.strongConvexOn_of_hessian` (Hilbert space, `HasGradientAt`, `HasFDerivAt` on `s`,
   `A : H → H →L H`) contains the `m = 0` case of the new criterion in the gradient convention. The new lemma is
   more general there (normed space, within-derivatives), and DampedNewton's is more general in `m`.
   Fix: cross-reference the two in their docstrings. A later docking pass could prove strong convexity once
   (`f - m/2 ‖·‖²` convex) from the new criterion. Also optional: `DCFunctions.lean`. αBB gives an explicit d.c.
   decomposition `f = L - ∑ α i (l i - x i)(u i - x i)` on the box, a corollary `isDC_of_convexOn_alphaBB`
   (finite dimensions, sup norm, no Hilbert structure), next to `isDC_of_convexOn_add_mul_norm_sq`.
   **DESIGN.md** says "Hessians are maps `A : E → E →L[ℝ] E` with `HasFDerivAt f' (A x) x`". AlphaBB introduces a
   second convention, `f'' : E → E →L E →L ℝ` (the derivative of the derivative, within `s`). It is justified,
   since `ι → ℝ` with the sup norm is not an inner product space. Add one sentence to DESIGN.md so later packages
   (F, H, L) choose deliberately.

5. **The λ_min condition is not connected to eigenvalues.** Severity: missing API / documentation.
   The docstring of `convexOn_alphaBB_of_le_hessian` and the ROADMAP call it "the condition
   `α ≥ max (0, -λ_min / 2)`", but the hypothesis is the Rayleigh form `m ∑ v i² ≤ f'' x v v`. The eigenvalue lemma
   `le_of_hasEigenvalue_of_mem_matrixIcc` is stand-alone: no convexity theorem uses it. Fix: add the bridge for
   symmetric real matrices, `(∀ eigenvalues ≥ m) → m ∑ v i² ≤ vᵀ H v`. Mathlib has
   `Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg`, applied to `H - m • 1`. Then convexity follows from an
   eigenvalue bound. Otherwise, reword the docstring to "the quadratic-form version of λ_min ≥ m".

6. **There is no combined rigorous-αBB theorem.** Severity: missing API (small). Convexity of the node relaxations
   (`convexOn_alphaBB_of_mem_matrixIcc`) and convergence (`exists_isMinOn_and_tendsto_alphaBB` with
   `gerschgorinAlpha_le_gerschgorinAlpha`) are only put together in NonVacuity, for `Fin 1`. Suggest one statement
   for F and later users. Given interval Hessians `G₁ B, G₂ B` that enclose the Hessians on each box of the
   tree, lie in the root's `[H₁, H₂]` and are symmetric, with `d > 0` (fixed, or `B.2 - B.1` after 1): every node
   relaxation is convex on its box, the bounds and incumbents converge, and the stopping test fires.

7. **`alphaBB_mul_le_convexEnvelope` is a special case of a general one-liner.** Severity: proof simplification
   plus generality. Every convex minorant lies below the convex envelope, so for any `f`:
   `alphaBB_le_convexEnvelope (hα : 0 ≤ α) (hc : ConvexOn ℝ (Icc l u) (alphaBB f α l u)) (hx : x ∈ Icc l u) :
   alphaBB f α l u x ≤ convexEnvelope (Icc l u) f x := le_convexEnvelope ⟨hc, fun _ hy ↦ alphaBB_le hα hy⟩ hx`.
   This is the analogue of `mcCormickRelaxation_le_convexEnvelope`. The bilinear case then follows from
   `convexOn_alphaBB_mul` (restricted to the box via `.subset`), so `min_mul_le_add` and the 20-line proof can go.
   The general form also covers nonuniform valid parameters (any `α i α j ≥ 1/4` for `x i x j`). The docstring
   claim "α = 1/2 is the least uniform parameter" is correct but not formalized; that is fine as prose.

8. **The NonVacuity witnesses never exercise the off-diagonal part of the Gerschgorin formula.** Severity: test
   coverage (not a vacuity defect). All interval-Hessian witnesses are `1 × 1` (`Fin 1`). There the sums over
   `univ.erase i` are empty and `d` plays no role. So the scaled formula `max |H₁ i j| |H₂ i j| d j / d i` is never
   instantiated. Add a `Fin 2` witness: `x₀ x₁` with the interval Hessian `!![0, 1; 1, 0]`, where
   `gerschgorinAlpha … 1 = (1/2, 1/2)`, matching `convexOn_alphaBB_mul`. Better, one with `d = ![1, 2]` on a
   non-square box through `convexOn_alphaBB_of_mem_matrixIcc`.

9. **Docstring imprecision about the "extended Gerschgorin" method.** Severity: documentation. The docstring of
   `sum_mul_sq_le_of_mem_matrixIcc` says "`d = 1` is the extended Gerschgorin method". In ADFN the extended
   Gerschgorin method is the *uniform* α from the minimum over `i` of the `d = 1` row bounds; `d = 1` row-wise
   gives the nonuniform unscaled parameters. Reword it, for example: "for `d = 1` the rows give the extended
   Gerschgorin bound, whose minimum over `i` is the uniform parameter
   (`ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc_of_le`)".

10. **Citations.** Severity: citation (minor). I checked the three bib entries at Crossref. Authors, title,
    journal, volume, issue, pages, year and DOI match:
    MaranasFloudas1994 (JOGO 4(2) 135–170, 10.1007/BF01096720),
    AndroulakisMaranasFloudas1995 (JOGO 7(4) 337–363, 10.1007/BF01099647),
    AdjimanDallwigFloudasNeumaier1998 (Comput. Chem. Eng. 22(9) 1137–1158, 10.1016/S0098-1354(98)00027-1).
    No theorem, section or equation number appears anywhere, so no unverified number slipped in. The attributions
    (maximal separation to MF1994, the uniform λ_min condition to AMF1995, nonuniform and scaled Gerschgorin
    parameters to ADFN1998) agree with the standard account.
    One wording issue: `exists_isMinOn_and_tendsto_alphaBB` cites AMF1995 "for the box-constrained problem". It
    implies a comparison of generality that cannot be checked while the paper is inaccessible. AGENTS.md also asks
    to state when the library is more general or a special case. Suggest: "Convergence of αBB is proved in [AMF];
    here `f` need only be continuous, convexity of the relaxations is not used, and the bound minimizes over the
    exact feasible part of each box (relaxed nonconvex constraints are not covered)." Minor: the `## References`
    list is in neither alphabetical nor chronological order.

11. **`apply_apply_eq_sum_sum` can come from Mathlib.** Severity: proof simplification. It can be obtained from
    `LinearMap.sum_repr_mul_repr_mul` with `Pi.basisFun`, or from `Matrix.toLinearMap₂'_toMatrix'` +
    `Matrix.toLinearMap₂'_apply` + `LinearMap.toMatrix₂'_apply`, applied to the underlying bilinear map. Keep the
    statement (useful shape), shorten the proof or cite. Also check whether McCormick's
    `sum_sum_mul_mul_eq_dotProduct_mulVec` and this lemma should sit next to each other.

12. **Documentation checks.** Severity: documentation (passes). All lines are ≤ 100 characters (checked
    `AlphaBB.lean` and `NonVacuity.lean`). The module docstring has the sections in Mathlib order (Main definitions,
    Main statements, Implementation notes, References, Tags); main results are in bold with fully qualified names;
    every public declaration has a docstring. After 1 and 2, update the implementation notes on `d = u - l`
    (lines 101–107) and on symmetry (lines 97–100), and ROADMAP's "Left out" list.

## Other checks (no finding)
- `sum_mul_sq_le_sum_sum_mul_mul`: the sign (`H i i - …`), the weights `d j / d i` (AM–GM with `t = d j / d i`,
  summed over ordered pairs using `H i j = H j i`) and the need for symmetry in this form are all right. Without
  symmetry the row and column sums would have to be averaged.
- `le_of_hasEigenvalue_of_mem_matrixIcc`: correct, and it needs no symmetry (real eigenvalues of `mulVecLin`).
- `gerschgorinAlpha_le_gerschgorinAlpha`: correct for `d ≥ 0`. The junk `d i = 0` is harmless. `G₁ ≤ G₂` is not
  needed.
- `alphaBB_le_alphaBB` and `alphaBBBound_le_cons`: hypotheses are minimal and the parameter monotonicity is the
  natural condition.
- B&B wrappers: one-line instances of the generic theorems. The hypotheses are satisfiable (NonVacuity run).
- Implementation note on `x i * x j`: the separations `∑ k (u k - l k)² / 8 ≥ (u i - l i)(u j - l j) / 4` follow
  from `(a - b)² ≥ 0`. "Strictly below at edge points" is right (NonVacuity at `(0, 1/2)`).
