### Overall verdict

**No Lean statement in commits `52780d8` and `29b9a39` is false or vacuous.**

The abstract normal-decomposition architecture (`NormalDecomposition.lean`) is mathematically sound, cleanly instantiated for both symmetric eigenvalues (`SpectralFunction.lean`) and rectangular singular values (`SingularValueFunction.lean`), handles repeated/zero eigenvalues and singular values as well as empty index types and unordered/signed factorizations, and has concrete non-vacuity witnesses in [verify/NonVacuity.lean](verify/NonVacuity.lean#L18437-L18672). All example formulas (`-log det`, negative entropy, largest eigenvalue, trace norm, PSD and spectahedron projections, nuclear norm / SVT, spectral norm ball and prox, Eckart–Young) were recomputed and match. No copyright issues or overly close paraphrases were found, and all lines in the five new Lean files are within the 100-character limit.

Below are the findings, ordered by importance.

---

### Findings

1. **Overclaim in `FINDINGS.md` and missing full nonconvex proximal-point characterization for matrices (`isProxAt_comp_iff` unused)**
   - **Location**: [FINDINGS.md](FINDINGS.md#L1283-L1296), [NormalDecomposition.lean](ConvexAnalysis/NormalDecomposition.lean#L395-L444) (`IsNormalDecomposition.isProxAt_comp_apply_iff`, `IsNormalDecomposition.isProxAt_comp_iff`), [SpectralFunction.lean](ConvexAnalysis/SpectralFunction.lean#L528-L539) (`IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff`), [SingularValueFunction.lean](ConvexAnalysis/SingularValueFunction.lean#L642-L651) (`IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff`)
   - **Severity**: missing generality or API / documentation
   - **What is wrong**:
     - `IsNormalDecomposition.isProxAt_comp_iff` characterizes *all* proximal points `P` (with finite `f (γ P)`) of `f ∘ γ` at `X`, but is never instantiated in `SpectralFunction.lean` or `SingularValueFunction.lean` (nor exercised in `verify/NonVacuity.lean`).
     - `IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff` and `IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff` only wrap `isProxAt_comp_apply_iff`: they assume `P` is already simultaneously diagonalized with `X` by the same `U` (and `V`).
     - `FINDINGS.md` claims: *"The formula for proximal points holds for every proximal point of a nonconvex `f` and for every diagonalization, with the eigenvalues in any order"*, linking only those two theorems. This overclaims what the linked theorems prove, and is imprecise as worded: for a *fixed* diagonalization `X = U diag(v) Uᵀ` when `X` has repeated eigenvalues (e.g., `X = I` and `f = ι_{x₀ = 0 ∨ x₁ = 0}`), not every proximal point `P` has the form `U diag(p) Uᵀ` for that same `U`—rather, every proximal point `P` with finite `f (λ P)` has the form `U' diag(p) U'ᵀ` for *some* diagonalization `X = U' diag(v) U'ᵀ` (and finiteness of `f (λ P)` is necessary, since `f ≡ ⊤` or `f ≡ ⊥` makes every `P` proximal).
     - Similarly, `isProxAt_comp_apply_iff` and `isProxAt_comp_eigenvalueVector_iff` cite `[DrusvyatskiyPaquette2018, Theorem 4.1][DrusvyatskiyPaquette2018]` (unverified theorem number), whereas the full characterization in Drusvyatskiy–Paquette requires `isProxAt_comp_iff`, which carries no citation.
   - **Concrete fix**:
     - Add existential characterizations of all proximal points `P` (with `f (eigenvalueVector P) = r`, or `IsProper f`) to `SpectralFunction.lean` and `SingularValueFunction.lean` by instantiating `isProxAt_comp_iff` + `inner_eq_iff`, mirroring `hasSubgradientAt_comp_eigenvalueVector_iff` and `hasSubgradientAt_comp_singularValueVector_iff`.
     - Cite `DrusvyatskiyPaquette2018` on `isProxAt_comp_iff` (and mark `isProxAt_comp_apply_iff` as part of it, once checked against the paper).
     - Update the sentence in `FINDINGS.md` to distinguish fixed-diagonalization points (`U diag(p) Uᵀ`) from the existential characterization of all proximal points (under finiteness of `f (λ P)` / `f (σ P)`), and link the new theorems.

2. **Existence of the threshold level `μ ≥ 0` is not proved for the maximum norm / spectral norm proximal operator**
   - **Location**: [SingularValueFunctionExamples.lean](ConvexAnalysis/SingularValueFunctionExamples.lean#L406-L511) (`prox_const_mul_iSup_abs`, `prox_const_mul_iSup_singularValueVector`)
   - **Severity**: missing generality or API
   - **What is wrong**: Both theorems take `hμ : 0 ≤ μ` and `h : ∑ i, max (|x i| - μ) 0 = α ∨ μ = 0 ∧ ∑ i, |x i| ≤ α` as hypotheses. Unlike [SpectralFunctionExamples.lean](ConvexAnalysis/SpectralFunctionExamples.lean#L404) (which proves `exists_sum_max_sub_eq` for the simplex / largest eigenvalue), `SingularValueFunctionExamples.lean` never proves that such a `μ ≥ 0` exists for every `x` and `α ≥ 0`. (`exists_sum_max_sub_eq` does not directly supply it, as it requires `[Nonempty ι]` and does not assert `0 ≤ μ`.)
   - **Concrete fix**: Add a short lemma `exists_nonneg_sum_max_abs_sub_eq (x : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) : ∃ μ, 0 ≤ μ ∧ (∑ i, max (|x i| - μ) 0 = α ∨ μ = 0 ∧ ∑ i, |x i| ≤ α)` (take `μ = 0` when `∑ |x i| ≤ α`; otherwise `ι` is nonempty and IVT on `[0, max_j |x j|]` yields `μ ≥ 0` with `∑ max (|x i| - μ) 0 = α`), and reference it in the docstrings of `prox_const_mul_iSup_abs` and `prox_const_mul_iSup_singularValueVector`.

3. **Redundant `LowerSemicontinuous f` and `[CompleteSpace E]` hypotheses in `prox_comp_apply` and its matrix specializations**
   - **Location**: [NormalDecomposition.lean](ConvexAnalysis/NormalDecomposition.lean#L449-L454) (`IsNormalDecomposition.prox_comp_apply`), [SpectralFunction.lean](ConvexAnalysis/SpectralFunction.lean#L545-L566) (`IsPermSymmetric.prox_comp_eigenvalueVector`, `prox_convexIndicator_setOf_eigenvalueVector_mem`), [SingularValueFunction.lean](ConvexAnalysis/SingularValueFunction.lean#L656-L664) (`IsAbsPermSymmetric.prox_comp_singularValueVector`)
   - **Severity**: missing generality or API
   - **What is wrong**: In `ConvexAnalysis`, `prox g z` defaults to `z` when no proximal point exists. For proper convex `G`-invariant `f`, `∃ P, IsProxAt (f ∘ γ) P (D x) ↔ ∃ p, IsProxAt f p x` (the `→` direction follows from `isProper_comp_iff`, `IsProxAt.lt_top`, `isProxAt_comp_iff`, and `exists_apply_eq_symm`). When a proximal point exists, `IsProxAt.hasSubgradientAt` + `hasSubgradientAt_comp_apply_iff` + `HasSubgradientAt.prox_eq` gives `prox (f ∘ γ) (D x) = D (prox f x)`; when none exists, both sides equal `D x` by `prox_of_not_exists`. Hence `[CompleteSpace E]` and `hl : LowerSemicontinuous f` are unnecessary—just as `ConvexAnalysis/ProxCalculus.lean` omits them for `prox_comp_linearIsometryEquiv` and `prox_comp_sub_right`. (Similarly, `hcl : IsClosed C` is unnecessary in `prox_convexIndicator_setOf_eigenvalueVector_mem`.)
   - **Concrete fix**: Prove `IsNormalDecomposition.prox_comp_apply` by `by_cases hex : ∃ p, IsProxAt f p x` without `[CompleteSpace E]` and `hl`, and drop `hl` from `prox_comp_eigenvalueVector`, `prox_comp_singularValueVector` (and `hcl` from `prox_convexIndicator_setOf_eigenvalueVector_mem`).

4. **Missing `ProperSpace (Matrix m n ℝ)` scoped instance in `Matrix.Norms.Frobenius` (and future Mathlib-scope collision note)**
   - **Location**: [SpectralFunction.lean](ConvexAnalysis/SpectralFunction.lean#L120-L148) (`frobeniusInnerProductSpace`, `properSpace_symmetricMatrices`), [SingularValueFunction.lean](ConvexAnalysis/SingularValueFunction.lean#L666)
   - **Severity**: missing generality or API
   - **What is wrong**:
     - Today there is no norm/inner-product diamond: `frobeniusInnerProductSpace` extends Mathlib's `Matrix.frobeniusNormedSpace`, and `symmetricMatrices n` inherits `Submodule.innerProductSpace`.
     - However, `SpectralFunction.lean` adds `properSpace_symmetricMatrices` as a scoped instance in `Matrix.Norms.Frobenius`, while `Matrix m n ℝ` itself has no `ProperSpace` instance in that scope. Consequently, `SingularValueFunction.lean` line 666 has to insert `haveI : CompleteSpace (Matrix m n ℝ) := FiniteDimensional.completeSpace ℝ _`, and users cannot directly apply `[ProperSpace E]` theorems of `ConvexAnalysis` to `Matrix m n ℝ`.
     - Note for future Mathlib docking: placing `frobeniusInnerProductSpace` directly in Mathlib's own scope `Matrix.Norms.Frobenius` means that if Mathlib later adds an `InnerProductSpace 𝕜 (Matrix m n 𝕜)` instance to `Matrix.Norms.Frobenius` (PR #41477 or a follow-up), two non-defeq `InnerProductSpace` instances will collide in that scope until docked (already noted in `DESIGN.md` section 7).
   - **Concrete fix**: Add `theorem properSpace_matrix : ProperSpace (Matrix m n ℝ) := FiniteDimensional.proper_real _` as a scoped instance in `Matrix.Norms.Frobenius` in `SpectralFunction.lean`, and remove the local `haveI` on line 666 of `SingularValueFunction.lean`.

5. **Missing absolute-value form of von Neumann's trace inequality and `singularValueVector_neg`**
   - **Location**: [SingularValueFunction.lean](ConvexAnalysis/SingularValueFunction.lean#L465-L471) (`trace_transpose_mul_le_sum_singularValues`)
   - **Severity**: missing generality or API
   - **What is wrong**: Von Neumann's trace inequality (Mirsky 1975; Beck Theorem 7.25, unverified) is standardly stated with an absolute value, `|tr (Xᵀ Y)| ≤ ∑ i, σ i (X) σ i (Y)`. Only the one-sided bound `trace (Xᵀ * Y) ≤ ∑ i, singularValueVector X i * singularValueVector Y i` is provided (note that the one-sided form *is* the right one for the equality `iff`). Also, `singularValueVector (-X) = singularValueVector X` is not exposed as a lemma.
   - **Concrete fix**: Add `singularValueVector_neg (X : Matrix m n ℝ) : singularValueVector (-X) = singularValueVector X` and `abs_trace_transpose_mul_le_sum_singularValues (X Y : Matrix m n ℝ) : |trace (Xᵀ * Y)| ≤ ∑ i, singularValueVector X i * singularValueVector Y i` (a 4-line corollary via `abs_le` applying `trace_transpose_mul_le_sum_singularValues` to `X` and `-X`).

6. **Redundant `[Nonempty]` and strict `0 < α` hypotheses in `prox_const_mul_iSup_*`**
   - **Location**: [SpectralFunctionExamples.lean](ConvexAnalysis/SpectralFunctionExamples.lean#L432-L435) (`prox_const_mul_iSup_euclideanSpace`), [L517-L523](ConvexAnalysis/SpectralFunctionExamples.lean#L517-L523) (`prox_const_mul_iSup_eigenvalueVector`)
   - **Severity**: missing generality or API
   - **What is wrong**: Both theorems assume `[Nonempty ι]` / `[Nonempty n]` and `hα : 0 < α` together with `hμ : ∑ i, max (x i - μ) 0 = α`. Whenever `0 < α`, `hμ` already implies nonemptiness (as `prox_convexIndicator_spectahedron` on line 486 already exploits). Moreover, unlike `prox_const_mul_iSup_abs` (which allows `0 ≤ α`), `α = 0` is excluded even though for `α = 0`, `hμ` forces `∀ i, x i ≤ μ`, making `min (x i) μ = x i = prox 0 x`.
   - **Concrete fix**: Weaken `hα : 0 < α` to `hα : 0 ≤ α` (handling `α = 0` directly in a few lines, and deriving `Nonempty` from `0 < α` and `hμ` in the positive branch) and drop `[Nonempty ι]` / `[Nonempty n]`.

7. **Small API asymmetries and reusable facts hidden in proofs**
   - **Location**: [SpectralFunction.lean](ConvexAnalysis/SpectralFunction.lean#L355-L363), [SpectralFunctionExamples.lean](ConvexAnalysis/SpectralFunctionExamples.lean#L220-L253), [SingularValueFunction.lean](ConvexAnalysis/SingularValueFunction.lean#L346-L350), [SingularValueFunctionExamples.lean](ConvexAnalysis/SingularValueFunctionExamples.lean#L148-L260)
   - **Severity**: missing generality or API / proof simplification
   - **What is wrong**:
     - `SpectralFunctionExamples.lean` proves `exists_perm_eigenvalueVector_eq (X := -Y) ...` twice verbatim inside `fenchelConjugate_logDetBarrier_of_posDef` (lines 220–228) and `fenchelConjugate_logDetBarrier_of_not_posDef` (lines 245–252).
     - `SingularValueFunction.lean` proves `hlarge : ∀ j, min |m| |n| ≤ j → (toEuclideanLin X).singularValues j = 0` only inside `exists_eq_mul_diagonal_singularValueVector` (line 346), although the docstring of `singularValueVector` (line 277) states *"the later ones are `0`"*.
     - Minor API asymmetries between the symmetric and rectangular files: `SingularValueFunctionExamples.lean` lacks `nuclearNorm_nonneg` and `lowerSemicontinuous_sum_singularValueVector` (parallel to `lowerSemicontinuous_sum_eigenvalueVector`); `SingularValueFunction.lean` lacks `isAbsPermSymmetric_convexIndicator` and `prox_convexIndicator_setOf_singularValueVector_mem` (parallel to `SpectralFunction.lean`); and `SpectralFunction.lean` does not expose `exists_seminorm_eigenvalueVector` (even though `IsNormalDecomposition.exists_seminorm` applies to any permutation-invariant seminorm on `ℝⁿ`, e.g., `|tr X|`).
   - **Concrete fix**: Extract `exists_perm_eigenvalueVector_neg` in `SpectralFunction.lean` (or `SpectralFunctionExamples.lean`) to remove the duplicated block; expose `singularValues_eq_zero_of_min_card_le`, `nuclearNorm_nonneg`, `lowerSemicontinuous_sum_singularValueVector`, and optionally `prox_convexIndicator_setOf_singularValueVector_mem` / `exists_seminorm_eigenvalueVector`.

8. **Minor documentation inaccuracies in `DESIGN.md` and `SingularValueFunctionExamples.lean`**
   - **Location**: [DESIGN.md](DESIGN.md#L273), [SingularValueFunctionExamples.lean](ConvexAnalysis/SingularValueFunctionExamples.lean#L48) and [L85](ConvexAnalysis/SingularValueFunctionExamples.lean#L85)
   - **Severity**: documentation
   - **What is wrong**:
     - `DESIGN.md` line 273 describes `G` in `IsNormalDecomposition γ 𝒟 G K` as *"a group `G` of symmetries of `E`"*, whereas `G : Set (E ≃ₗᵢ[ℝ] E)` is only a set (no group axioms; `NormalDecomposition.lean` line 15 states this accurately).
     - `SingularValueFunctionExamples.lean` line 48 says *"an even convex `φ` has `prox_φ 0 = 0`"*, omitting *"proper"* (for `φ ≡ ⊤`, `prox ⊤ 0` is unspecified; `ConvexFun.prox_zero_of_even` rightly assumes `IsProper φ`).
     - Conversely, `SingularValueFunctionExamples.lean` line 85 (`ConvexFun.apply_zero_le_of_even`) says *"An even proper convex function on `ℝ` has the minimizer `0`"*, whereas the theorem does not assume `IsProper φ`.
   - **Concrete fix**: Replace *"group"* with *"set"* in `DESIGN.md` line 273; add *"proper"* on line 48 and remove *"proper"* on line 85 of `SingularValueFunctionExamples.lean`.

9. **Missing `pages` field in `HoffmanWielandt1953` (and optional primary reference for von Neumann 1937)**
   - **Location**: [docs/references.bib](docs/references.bib#L2584-L2592), [SingularValueFunction.lean](ConvexAnalysis/SingularValueFunction.lean#L78-L87)
   - **Severity**: citation
   - **What is wrong**: `HoffmanWielandt1953` in `docs/references.bib` omits `pages` (all other new `@Article` entries include `pages`; classically `37--39`, unverified against Crossref here). Also, `SingularValueFunction.lean` names von Neumann for both the trace inequality and unitarily invariant norms while citing only `Mirsky1975` and `Mirsky1960` in `## References` (acceptable since Mirsky is the standard accessible reference, though citing von Neumann 1937 would be more complete).
   - **Concrete fix**: Check Crossref and add `pages` to `HoffmanWielandt1953`; optionally add von Neumann (1937) to `docs/references.bib` and `SingularValueFunction.lean`.

---

### Unverified items (require checking the reference texts)

The following exact book/paper citations and text claims could not be checked without access to the reference PDFs and should be verified against the sources:
- Exact Beck (2017) theorem, example, formula, and page numbers: Examples 6.9, 6.48, 6.49, Corollary 6.29; Examples 7.7, 7.8, 7.16, 7.19, 7.20, 7.23, 7.24, 7.27, 7.30, 7.31; Theorems 7.9, 7.14, 7.15, 7.17, 7.18, 7.25, 7.26, 7.28, 7.29; formula (7.6); the wording of the remark before Theorem 7.14 on p. 183 (`FINDINGS.md`); and the typos noted in `ROADMAP.md` (Definition 7.12 and proof of Theorem 7.26).
- Rockafellar (1970) Corollary 12.3.1 (`NormalDecomposition.lean` line 95).
- Drusvyatskiy–Paquette (2018) Appendix A and Theorem 4.1 (`NormalDecomposition.lean` lines 57, 397; `SpectralFunction.lean` lines 74, 530).
- Cai–Candès–Shen (2010) Theorem 2.1 (`SingularValueFunctionExamples.lean` line 269).
- Exact Crossref metadata (DOIs, issue numbers, page ranges) for the 11 new entries in `docs/references.bib`.
