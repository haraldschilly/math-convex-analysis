# Review of M27-E

I found no false Lean statement. The main points are one theorem that is weaker than it should be, one FINDINGS entry in the wrong section, and several prose claims that sources contradict.

## Findings

**1. `iterativeHardThresholding_exists_forall_le_pow` gives too little about the limit** (`ConvexAnalysis/SparseLeastSquares.lean`)

- **Now:** the theorem gives a local minimizer only if `w` has exactly `s` nonzero entries. The docstring adds "With fewer the theorem does not say this."
- **Fact:** the limit is always a local minimizer. If `|supp w| < s`, then `A† (A w - b) = 0`, so `w` even minimizes `‖A x - b‖²` over the whole space.
- **Evidence:** I proved this in Lean from the package's own theorem, with standard axioms only. The code is below.
- **Why it matters:** `Examples/SparseLeastSquares.lean` proves `w ≠ 0` by a hand-made limit argument of about 15 lines. With the stronger theorem, `w = 0` would force `A† b = 0`, which `gradient_eq` refutes.
- **Proposal:**
  - Drop the condition `card = s →`, and add the statement for `card < s`.
  - Change the module docstring, the main theorem's docstring and the example.
  - Consider stating the fixed-point property of the limit for monotone `p`. For the penalty `λ|supp x|` it would also give a lower bound for the nonzero entries.

**2. The entry on Bolte, Sabach and Teboulle, Remark 3.4 (i) is in the wrong section** (`FINDINGS.md:516`)

- **Contradiction:** the entry is under "Statements that need their context". `ROADMAP.md:5289` calls the remark "false as stated".
- **The section does not fit:** its introduction says "Five statements", but there are now six. It promises "the statement under the contextual one", and no context in the paper makes this remark true.
- **Wording of the remark:** "The boundedness assumption on the generated sequence … holds in several scenarios such as when the functions f and g have bounded level sets." It is an informal list, but this scenario is a complete sufficient condition, and the counterexample refutes it.
- **Proposal:** move the entry to "Statements that are false as stated", say that it is an explanatory remark, and restore the section's list.

**3. The same entry says the remark's "uses for matrix factorization" are right**

- The paper does not use the remark there. Its Theorem 4.1 again assumes bounded iterates, and its constraint sets are unbounded. `BilinearLeastSquares.lean` describes this correctly.
- **Proposal:** write "the remark is right if `H` is bounded below, as for the matrix factorization coupling".
- **Worth adding:** the remark refers to Attouch, Bolte, Redont and Soubeyran (arXiv:0801.1780). Their Remark 5 (a) claims boundedness only for `Q = ‖x - y‖²/2` with `f` or `g` having compact sublevel sets, and for a convex case. Both have a nonnegative coupling, which may explain the slip.

**4. A linear rate for iterative hard thresholding is older than the docstring suggests** (`SparseLeastSquares.lean`, `FINDINGS.md`)

- **Now:** "we do not know whether it has the linear rate", about Blumensath and Davies 2008.
- **Evidence:** Vu and Raich (arXiv:2112.11760, Section IV-B) prove a local asymptotic linear rate without the restricted isometry property. They assume that `A` restricted to the support of the limit has full rank and that the limit has exactly `s` nonzero entries. They say that for `η = 1`, `‖A‖ < 1` their rate agrees with Eqn. (3.9) of Blumensath and Davies 2008.
- **Lu, Theorem 3.3:** no rate is stated. The proof shows that the support is fixed after finitely many steps. From there the method is gradient descent on a coordinate subspace, so for least squares the linear rate follows easily.
- **What seems to remain:** no rank condition, limits with fewer than `s` entries, any function of the support, variable steps. I found no source with a linear rate for every matrix, but my search was short.
- **Proposal:** cite Vu and Raich, report (3.9) as second-hand, and say that the penalty case follows from Lu's proof.

**5. The claims about PaperLib (a83cc06) are incomplete** (`SemialgebraicDescent.lean`, `SparseLeastSquares.lean`)

- `Optimization/FirstOrder/NonconvexProximalGradient.lean` is not mentioned. It covers the proximal gradient method with nonconvex `f` and `ψ`: sufficient decrease, the subgradient bound, square-summable steps and an `O(ε⁻²)` stationarity bound. It has no convergence of the iterates, so "no convergence theorems" is literally true but misleading.
- `Optimization/Nonconvex/TailedL0.lean` shows that the sparse set is closed and semialgebraic, and identifies hard thresholding with the projection. The abstract descent theorem also has variants in `BlockSurrogate/KLDescent.lean` and `BlockCoordinateDescentExt.lean`.
- **Proposal:** name these files in the two docstrings.

**6. Usability: rank constraints cannot be used directly**

- The library has `isSemialgebraic_setOf_rank_le` for `Matrix`, but the algorithms need an inner product space such as `EuclideanSpace ℝ (m × n)`.
- The transfer needed a `change` to a curried function, because `fun_prop` has no rule for `Matrix.of`.
- I found no lemma in the library or in Mathlib that the set of matrices of rank at most `r` is closed. Mathlib has only `isOpen_setOfPred_nat_le_rank`, for linear maps. My test had to assume closedness.
- The docstring of `projectedGradient_exists_tendsto_of_isSemialgebraic` advertises exactly this case.
- **Proposal:** add closedness, the version on `EuclideanSpace`, a `fun_prop` rule for `Matrix.of`, and one example.

**7. Smaller points on `fun_prop`**

- `((nonzeroIndices x).card : ℝ)` fails unless `isSemialgebraicFun_card_support` is in the context. Tagging it, or a version for `nonzeroIndices`, with `@[fun_prop]` may help.
- `hf.isKLFunction` with `hf` given inline as `by fun_prop (disch := semialg)` failed for a function defined by cases. It worked after a separate `have`. A line in the implementation notes would do.

**8. Check the number "Corollary 16" of Bolte, Daniilidis, Lewis and Shiota** (`SemialgebraicKL.lean`, two places)

- In the public version (arXiv:math/0601530) the result is **Corollary 12**. The content matches the docstring: lower semicontinuous, globally subanalytic, Clarke subgradients, values on both sides.
- I could not see the journal version. If 16 is its number, say so in `docs/references.bib`, as is done for Lu. Otherwise cite Corollary 12 of the preprint.

**9. The counterexample and Assumption B (iii)**

- The assumption needs a positive lower bound for both Lipschitz moduli, but `Φ` does not depend on `y`, so its smallest modulus in `y` is `0`. The assumption holds with the constant `L₂ = 1`, which is a valid modulus. One clause in the docstring would answer the objection.

## Lean code for finding 1

```lean
import ConvexAnalysis
open ConvexAnalysis Set Filter Topology
variable {ι : Type*} [Fintype ι] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] {A : EuclideanSpace ℝ ι →L[ℝ] K} {b : K}
  {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ} {x : ℕ → EuclideanSpace ℝ ι}

theorem iht_grad_zero {s : ℕ} {w : EuclideanSpace ℝ ι}
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, (nonzeroIndices (x (k + 1))).card ≤ s ∧ ∀ y, (nonzeroIndices y).card ≤ s →
      ‖x (k + 1) - (x k - γ k • A.adjoint (A (x k) - b))‖ ≤
        ‖y - (x k - γ k • A.adjoint (A (x k) - b))‖)
    (hlim : Tendsto x atTop (𝓝 w)) (hw : (nonzeroIndices w).card < s) :
    A.adjoint (A w - b) = 0 := by
  classical
  obtain ⟨g, -, φ, hφ, hg⟩ := isCompact_Icc.tendsto_subseq hγ
  have hg0 : 0 < g := hγ₀.trans_le (ge_of_tendsto' hg fun k ↦ (hγ (φ k)).1)
  set G := A.adjoint (A w - b) with hG
  have hstep : Tendsto (fun k ↦ x (φ k) - γ (φ k) • A.adjoint (A (x (φ k)) - b)) atTop
      (𝓝 (w - g • G)) := by
    have h1 := hlim.comp hφ.tendsto_atTop
    refine h1.sub (hg.smul ?_)
    exact ((by fun_prop : Continuous fun z ↦ A.adjoint (A z - b)).tendsto w).comp h1
  have hfix (y : EuclideanSpace ℝ ι) (hy : (nonzeroIndices y).card ≤ s) :
      ‖w - (w - g • G)‖ ≤ ‖y - (w - g • G)‖ :=
    le_of_tendsto_of_tendsto'
      ((((tendsto_add_atTop_iff_nat 1).2 hlim).comp hφ.tendsto_atTop).sub hstep).norm
      (hstep.const_sub y).norm fun k ↦ (hx (φ k)).2 y hy
  ext i
  have h := hfix (w + EuclideanSpace.single i (-(g * G i))) (by
    refine (Finset.card_le_card (t := insert i (nonzeroIndices w)) fun j hj ↦ ?_).trans
      ((Finset.card_insert_le _ _).trans hw)
    by_cases hij : j = i
    · simp [hij]
    · simpa [hij] using hj)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [show w - (w - g • G) = g • G by abel, show w + EuclideanSpace.single i (-(g * G i)) -
    (w - g • G) = g • G + EuclideanSpace.single i (-(g * G i)) by abel, norm_add_sq_real] at h2
  simp [EuclideanSpace.inner_single_right] at h2
  rw [mul_pow |g|, sq_abs, sq_abs] at h2
  have h3 : (g * G i) ^ 2 ≤ 0 := by nlinarith
  have h4 : g * G i = 0 := by nlinarith [sq_nonneg (g * G i)]
  simpa [hg0.ne'] using h4

theorem iht_local_min {s : ℕ}
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγA : γ₁ * ‖A‖ ^ 2 < 1)
    (hx : ∀ k, (nonzeroIndices (x (k + 1))).card ≤ s ∧ ∀ y, (nonzeroIndices y).card ≤ s →
      ‖x (k + 1) - (x k - γ k • A.adjoint (A (x k) - b))‖ ≤
        ‖y - (x k - γ k • A.adjoint (A (x k) - b))‖) :
    ∃ w, (nonzeroIndices w).card ≤ s ∧
      IsLocalMinOn (fun y ↦ ‖A y - b‖ ^ 2 / 2) {y | (nonzeroIndices y).card ≤ s} w ∧
      ((nonzeroIndices w).card < s → ∀ y, ‖A w - b‖ ^ 2 / 2 ≤ ‖A y - b‖ ^ 2 / 2) ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k := by
  obtain ⟨w, h1, h2, h3, C, q, hq, h4⟩ :=
    iterativeHardThresholding_exists_forall_le_pow hγ₀ hγ hγA hx
  have hlim : Tendsto x atTop (𝓝 w) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) h4
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C))
  have key (hlt : (nonzeroIndices w).card < s) (y) : ‖A w - b‖ ^ 2 / 2 ≤ ‖A y - b‖ ^ 2 / 2 := by
    have h5 := iht_grad_zero hγ₀ hγ hx hlim hlt
    have e : A y - b = (A w - b) + A (y - w) := by rw [map_sub]; abel
    rw [e, norm_add_sq_real, ← A.adjoint_inner_left, h5, inner_zero_left]
    nlinarith [sq_nonneg ‖A (y - w)‖]
  refine ⟨w, h1, ?_, key, C, q, hq, h4⟩
  rcases h1.lt_or_eq with hlt | heq
  · exact Eventually.of_forall (key hlt)
  · exact h3 heq
```

## Checked and found correct

- **Counterexample to Remark 3.4 (i).**
  - It satisfies Assumptions A and B: proper lower semicontinuous `f`, `g`; `inf f`, `inf g`, `inf Ψ` finite; a globally Lipschitz gradient.
  - The steps `τ < 1` are the paper's `1/(γL)` with `L = 1`, `γ > 1`, and `Ψ` is semialgebraic.
  - A numerical run agrees: `x` grows slowly without bound and `y → 0`.
  - The corrected form with `Φ` bounded below is right. A short search found no erratum and no earlier note of the error.
- **Attouch, Bolte and Svaiter, Example 5.4 (a).** The source assumes bounded sequences, bounds the steps by `1/‖AᵀA‖_F`, and concludes the normal equations on the support. The credit to Lu, Theorem 3.3 (constant step, convex function, local minimizer) is accurate, and so is the description of Theorem 3.4.
- **Definition by the epigraph.** It is the right choice, and it handles the value `⊥` where the graph does not. These tests passed:
  - least squares plus counting norm (with the helper fact in context);
  - a rank constraint on `Matrix`;
  - a piecewise polynomial with value `⊤`;
  - a function with value `⊥`;
  - a polynomial plus the indicator of a sphere.
- **Convergence theorems on two new problems.**
  - `∑ (xᵢ - aᵢ)²/(1 + (xᵢ - aᵢ)²) + μ‖x‖₁`: boundedness and convergence were easy. I assumed the gradient and its Lipschitz constant, which are the laborious part for a user.
  - Rank-constrained projected gradient for `‖x - a‖²/2`: works, given closedness (finding 6) and bounded iterates.
- **Proof of the KL theorem.** I read the curve lemma, the contradiction on `[t/2, t]`, the exponent `1 - 1/N` and the passage to limiting subgradients, and found no gap.
- **Linear rate for iterative hard thresholding.** The case split over index sets is sound, and so is `q = √((1 + a/D²)⁻¹)` with `a = (1 - γ₁‖A‖²)/(2γ₁)`. Ties do no harm, since any nearest point is allowed. The proof does not need the support to settle.
- **PaperLib's KL theorem.** The descriptions of `SemialgebraicKL.lean` and `DefinableKL.lean` are accurate.
- **ROADMAP, what M27 leaves open.** The list is fair. I would add the closedness of rank sets.

## Not checked

- The full text of Blumensath and Davies 2008 was not accessible. The statement on its Eqn. (3.9) comes from Vu and Raich.
- The journal versions of the cited papers, and Bolte, Daniilidis and Lewis 2007 (including the number "Theorem 3.1"), were not checked.
- I did not run the full build, the axiom check, the vacuity scan, `NonVacuity.lean`, the site checks or con-leche. My tests used the existing build.
- I read the proofs in `Extended.lean` and `BilinearLeastSquares.lean` only quickly, and did not search systematically for duplicates in the library or Mathlib.
- PaperLib was searched by name and text, not built. I did not recheck the claims about optlib and ReasBook.
- A review of this package by Gemini was committed (e3c1af7) while I was working. I did not read it.
