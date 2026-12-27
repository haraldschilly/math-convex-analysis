/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.PolyhedralLinearRate
public import ConvexAnalysis.PALM

/-!
# Sparse least squares: iterative hard thresholding converges linearly

For `‖A x - b‖² / 2 + p (supp x)` on `ℝⁿ`, where `p` is any function of the set `supp x` of the
indices with `x i ≠ 0`, the proximal gradient method with steps `γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`,
`γ₁ ‖A‖² < 1`, converges linearly from every start, for every `A` and `b`. The iterates are not
assumed to be bounded. The cases `p S = λ |S|` and `p S = 0` for `|S| ≤ s`, `⊤` otherwise, are least
squares with the number of nonzero entries as penalty and as constraint; for the constraint the
method is **iterative hard thresholding**.

## Main definitions

* `ConvexAnalysis.nonzeroIndices x`: the finite set of the indices `i` with `x i ≠ 0`.

## Main statements

* `ConvexAnalysis.proxGrad_leastSquares_add_nonzeroIndices_exists_forall_le_pow`: **linear
  convergence** `‖x k - w‖ ≤ C q ^ k`, `q < 1`, to a point with `(A† (A w - b)) i = 0` where
  `w i ≠ 0`.
* `ConvexAnalysis.proxGrad_leastSquares_add_card_exists_forall_le_pow`: the penalty `λ |supp x|`;
  the limit is a local minimizer.
* `ConvexAnalysis.iterativeHardThresholding_exists_forall_le_pow`: the constraint `|supp x| ≤ s`;
  the limit is a local minimizer on the constraint set if it has exactly `s` nonzero entries.
* `ConvexAnalysis.isLocalMin_leastSquares_add_nonzeroIndices`: when a point that solves the normal
  equations on its support is a local minimizer.
* `ConvexAnalysis.exists_forall_leastSquares_sub_le`: a global Polyak–Łojasiewicz inequality for
  least squares, for every `A`.

## Implementation notes

**Proof.** The values decrease to a limit `ℓ`. There are finitely many index sets `S`; let `c S` be
the minimum of the least squares function over the vectors supported in `S`, plus `p S`. If
`c S > ℓ`, the support is `S` only finitely often. If `c S ≤ ℓ`, the inequality of Polyak and
Łojasiewicz on this coordinate subspace bounds the value minus `c S`, and so the value minus `ℓ`,
by a constant times the square of the gradient on the coordinates in `S`. There the gradient agrees
with every subgradient of the objective. So from some index on the inequality with the
exponent `1 / 2` holds along the sequence, and `KLRates.lean` gives the linear rate and the
convergence. A cluster point is not needed. The constants `C` and `q` depend on the run.

**Relation to the sources.** [ABS, Example 5.4 (a)][AttouchBolteSvaiter2013] has the convergence of
bounded iterates for the penalty, by the KL property of semialgebraic functions, with the Frobenius
norm of `A† A` in the bound for the steps, where the smaller `‖A‖²` suffices here. That boundedness
is not needed for the penalty is known: [Lu, Theorem 3.3][Lu2014] has convergence to a local
minimizer for a constant step, every convex function with Lipschitz gradient that is bounded below
in place of the least squares function, and bounds on the variables; its complexity bound of
linear type, [Lu, Theorem 3.4][Lu2014], assumes strong convexity. The convergence of iterative hard
thresholding with `γ = 1` and `‖A‖ < 1` is due to Blumensath and Davies [BlumensathDavies2008], as
they report in [BD, Section III.A][BlumensathDavies2009]; the text of the first paper was not
available to us, and we do not know whether it has the linear rate. PaperLib (commit a83cc06) has
the hard thresholding operator and its error bounds, without the iteration. Mathlib has neither.
Nothing is adapted.

## References

* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 5.3.
* [T. Blumensath, M. E. Davies, *Iterative thresholding for sparse
  approximations*][BlumensathDavies2008], J. Fourier Anal. Appl. 14 (2008), 629–654.
* [T. Blumensath, M. E. Davies, *Iterative hard thresholding for compressed
  sensing*][BlumensathDavies2009], Appl. Comput. Harmon. Anal. 27 (2009), 265–274.
* [Z. Lu, *Iterative hard thresholding methods for `l₀` regularized convex cone
  programming*][Lu2014], Math. Program. 147 (2014), 125–154.

## Tags

iterative hard thresholding, sparse least squares, counting norm, compressed sensing, linear
convergence, proximal gradient method
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section Global

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- **The Polyak–Łojasiewicz inequality for least squares**, for every bounded linear `B` on a
finite-dimensional space: `‖B x - b‖² / 2 - m ≤ C ‖B† (B x - b)‖²` for all `x`, where `m` is a lower
bound of the least squares function. By the inequality `m` is its minimum. -/
theorem exists_forall_leastSquares_sub_le (B : H →L[ℝ] K) (b : K) :
    ∃ C m : ℝ, 0 ≤ C ∧ (∀ x, m ≤ ‖B x - b‖ ^ 2 / 2) ∧
      ∀ x, ‖B x - b‖ ^ 2 / 2 - m ≤ C * ‖B.adjoint (B x - b)‖ ^ 2 := by
  let T : H →L[ℝ] H := B.adjoint ∘L B
  have hT (d e : H) : ⟪d, T e⟫_ℝ = ⟪B d, B e⟫_ℝ := by
    simp [T, B.adjoint_inner_right]
  -- a solution of the normal equation
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, B.adjoint (B x₀ - b) = 0 := by
    let R : Submodule ℝ K := (B : H →ₗ[ℝ] K).range
    obtain ⟨x₀, hx₀⟩ : R.starProjection b ∈ R := R.starProjection_apply_mem b
    refine ⟨x₀, ext_inner_left ℝ fun d ↦ ?_⟩
    have h := R.starProjection_inner_eq_zero b (B d) ⟨d, rfl⟩
    have e : B x₀ = R.starProjection b := hx₀
    rw [B.adjoint_inner_right, e, inner_zero_right, real_inner_comm, ← neg_sub, inner_neg_left, h,
      neg_zero]
  -- `T` is bounded below on the orthogonal complement of its kernel
  let N : Submodule ℝ H := (T : H →ₗ[ℝ] H).ker
  obtain ⟨c, -, hc⟩ := (T ∘L Nᗮ.subtypeL).exists_antilipschitzWith (by
    refine LinearMap.ker_eq_bot'.2 fun w hw ↦ ?_
    have h1 : (w : H) ∈ N := hw
    exact Subtype.ext (inner_self_eq_zero (𝕜 := ℝ).1 (w.2 w h1)))
  have hsq (x : H) : ‖B x - b‖ ^ 2 = ‖B (x - x₀)‖ ^ 2 + ‖B x₀ - b‖ ^ 2 := by
    have e : B x - b = B (x - x₀) + (B x₀ - b) := by rw [map_sub]; abel
    rw [e, norm_add_sq_real, ← B.adjoint_inner_right, hx₀, inner_zero_right]
    ring
  refine ⟨c / 2, ‖B x₀ - b‖ ^ 2 / 2, by positivity, fun x ↦ ?_, fun x ↦ ?_⟩
  · have := hsq x
    linarith [sq_nonneg ‖B (x - x₀)‖]
  have e : B.adjoint (B x - b) = T (x - x₀) := by
    have : B x - b = B (x - x₀) + (B x₀ - b) := by rw [map_sub]; abel
    rw [this, map_add, hx₀, add_zero]
    rfl
  rw [e]
  set d := x - x₀
  obtain ⟨n, hn, w, hw, hd⟩ := N.exists_add_mem_mem_orthogonal d
  have hTn : T n = 0 := hn
  have hTd : T d = T w := by rw [hd, map_add, hTn, zero_add]
  have h1 : ‖B d‖ ^ 2 = ⟪w, T d⟫_ℝ := by
    have h2 : ⟪n, T d⟫_ℝ = 0 := by
      rw [hT, real_inner_comm, ← hT, hTn, inner_zero_right]
    rw [← real_inner_self_eq_norm_sq, ← hT]
    nth_rw 1 [hd]
    rw [inner_add_left, h2, zero_add]
  have h2 : ‖w‖ ≤ c * ‖T d‖ := by
    have := hc.le_mul_dist (⟨w, hw⟩ : Nᗮ) 0
    rw [hTd]
    simpa [dist_eq_norm] using this
  have h3 : ‖B d‖ ^ 2 ≤ c * ‖T d‖ ^ 2 := by
    rw [h1]
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖w‖ * ‖T d‖ ≤ c * ‖T d‖ * ‖T d‖ := by gcongr
      _ = _ := by ring
  rw [hsq]
  linarith

end Global

section Support

variable {ι : Type*} [Fintype ι]

/-- The set of the indices of the nonzero entries of `x`. -/
noncomputable abbrev nonzeroIndices (x : EuclideanSpace ℝ ι) : Finset ι :=
  Finset.univ.filter fun i ↦ x i ≠ 0

/-- Entries that are not zero stay so nearby. -/
theorem eventually_nonzeroIndices_subset (w : EuclideanSpace ℝ ι) :
    ∀ᶠ x : EuclideanSpace ℝ ι in 𝓝 w,
      nonzeroIndices w ⊆ nonzeroIndices x := by
  have h : ∀ᶠ x : EuclideanSpace ℝ ι in 𝓝 w, ∀ i, w i ≠ 0 → x i ≠ 0 :=
    eventually_all.2 fun i ↦ by
      by_cases hi : w i = 0
      · simp [hi]
      · have hc : ContinuousAt (fun x : EuclideanSpace ℝ ι ↦ x i) w := by fun_prop
        exact (hc.eventually_ne hi).mono fun x hx _ ↦ hx
  filter_upwards [h] with x hx i hi
  simpa using hx i (by simpa using hi)

/-- A function of the set of nonzero entries is lower semicontinuous if it is monotone. -/
theorem lowerSemicontinuous_comp_nonzeroIndices {p : Finset ι → EReal} (hp : Monotone p) :
    LowerSemicontinuous fun x : EuclideanSpace ℝ ι ↦ p (nonzeroIndices x) :=
  fun w _ hc ↦ (eventually_nonzeroIndices_subset w).mono fun _ hx ↦ hc.trans_le (hp hx)

/-- A Fréchet subgradient of `h x + p (nonzeroIndices x)` agrees with the gradient of `h` in the
coordinates where `x` is not zero, for every function `p` of index sets. -/
theorem HasFrechetSubgradientAt.apply_eq_of_ne_zero {p : Finset ι → EReal}
    {h : EuclideanSpace ℝ ι → ℝ} {h' u x : EuclideanSpace ℝ ι} (hh : HasGradientAt h h' x)
    (hu : HasFrechetSubgradientAt (fun y ↦ (h y : EReal) +
      p (nonzeroIndices y)) u x) {i : ι} (hi : x i ≠ 0) : u i = h' i := by
  classical
  -- remove the smooth part
  obtain ⟨v, hv, rfl⟩ : ∃ v, HasFrechetSubgradientAt
      (fun y : EuclideanSpace ℝ ι ↦ p (nonzeroIndices y)) v x ∧ v + h' = u := by
    have h1 := frechetSubdifferential_add_coe_of_hasGradientAt
      (fun y : EuclideanSpace ℝ ι ↦ p (nonzeroIndices y)) hh
    simp only [add_comm _ ((h _ : ℝ) : EReal)] at h1
    have h2 : u ∈ frechetSubdifferential (fun y : EuclideanSpace ℝ ι ↦ (h y : EReal) +
      p (nonzeroIndices y)) x := hu
    rw [h1, Set.add_singleton] at h2
    exact h2
  suffices v i = 0 by simp [this]
  obtain ⟨r, hr⟩ := hv.exists_coe
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  have h1 := (hasFrechetSubgradientAt_iff_of_eq_coe
    (f := fun y : EuclideanSpace ℝ ι ↦ p (nonzeroIndices y)) hr).1 hv ε hε
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (v i)
  have hc : Continuous fun t : ℝ ↦ x + t • e := by fun_prop
  have h2 : Tendsto (fun t : ℝ ↦ x + t • e) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (x + t • e) i ≠ 0 := by
    have : ContinuousAt (fun y : EuclideanSpace ℝ ι ↦ y i) x := by fun_prop
    exact h2.eventually (this.eventually_ne hi)
  obtain ⟨t, h4, h5, ht⟩ := ((h2.eventually h1).and (h3.and self_mem_nhdsWithin)).exists
  have ht : 0 < t := ht
  have h6 : nonzeroIndices (x + t • e) = nonzeroIndices x := by
    ext j
    by_cases hj : j = i
    · subst hj
      simpa [hi] using h5
    · simp [e, hj]
  rw [h6, hr, EReal.coe_le_coe_iff, add_sub_cancel_left, norm_smul, inner_smul_left] at h4
  have h7 : ⟪e, v⟫_ℝ = v i * v i := by simp [e, EuclideanSpace.inner_single_left]
  have h8 : ‖e‖ = |v i| := by simp [e]
  rw [h7, h8, Real.norm_eq_abs, abs_of_pos ht] at h4
  simp only [conj_trivial] at h4
  have h9 : v i * v i = |v i| * |v i| := (abs_mul_abs_self _).symm
  rw [h9] at h4
  by_contra hlt
  push Not at hlt
  have : 0 < |v i| := hε.trans hlt
  nlinarith [mul_pos ht this]

/-- **The Polyak–Łojasiewicz inequality on the vectors with nonzero entries `S`**: only the entries
of the gradient `A† (A x - b)` in `S` occur, so any `u` with these entries can take its place. -/
theorem exists_forall_leastSquares_sub_le_sum {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K)
    (S : Finset ι) : ∃ C m : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ ι, nonzeroIndices x = S →
      m ≤ ‖A x - b‖ ^ 2 / 2 ∧ ∀ u : EuclideanSpace ℝ ι,
        (∀ i, x i ≠ 0 → u i = A.adjoint (A x - b) i) →
          ‖A x - b‖ ^ 2 / 2 - m ≤ C * ‖u‖ ^ 2 := by
  classical
  let P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ if i ∈ S then x i else 0
      map_add' := fun x y ↦ by ext i; by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := fun c x ↦ by ext i; by_cases hi : i ∈ S <;> simp [hi] }
  have hP (x : EuclideanSpace ℝ ι) (i : ι) : P x i = if i ∈ S then x i else 0 := rfl
  have hPadj (v : EuclideanSpace ℝ ι) : P.adjoint v = P v := by
    refine ext_inner_left ℝ fun d ↦ ?_
    rw [P.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hP, hP]
    by_cases hi : i ∈ S <;> simp [hi]
  obtain ⟨C, m, hC, h1, h2⟩ := exists_forall_leastSquares_sub_le (A ∘L P) b
  refine ⟨C, m, hC, fun x hx ↦ ?_⟩
  have hmem (i : ι) : i ∈ S ↔ x i ≠ 0 := by simp [← hx]
  have hPx : P x = x := by
    ext i
    rw [hP]
    by_cases hi : x i = 0 <;> simp [hmem, hi]
  have h3 := h1 x
  have h4 := h2 x
  simp only [ContinuousLinearMap.comp_apply, hPx, ContinuousLinearMap.adjoint_comp, hPadj] at h3 h4
  refine ⟨h3, fun u hu ↦ h4.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hP]
  by_cases hi : x i = 0
  · rw [ite_eq_right (by simp [hmem, hi])]
    simpa using sq_nonneg _
  · rw [ite_eq_left ((hmem i).2 hi), hu i hi]

end Support

section Main

variable {ι : Type*} [Fintype ι] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] {A : EuclideanSpace ℝ ι →L[ℝ] K} {b : K} {p : Finset ι → EReal}
  {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ} {x : ℕ → EuclideanSpace ℝ ι}

/-- **Linear convergence for least squares plus a function of the support** (more general than
[ABS, Example 5.4 (a)][AttouchBolteSvaiter2013], and without its boundedness hypothesis). Let `p` be
a function of index sets with values in `(-∞, ∞]`, not constantly `⊤`, and let `x` be a sequence of
the proximal gradient method for `‖A x - b‖² / 2 + p (nonzeroIndices x)` with `γ k ∈ [γ₀, γ₁]`,
`γ₀ > 0`, `γ₁ ‖A‖² < 1`. Then `‖x k - w‖ ≤ C q ^ k` for a point `w`, some `C` and some `q < 1`, and
`w` satisfies the normal equations in the coordinates where it is not zero. -/
theorem proxGrad_leastSquares_add_nonzeroIndices_exists_forall_le_pow (hp : ∀ S, ⊥ < p S)
    (hpdom : ∃ S, p S < ⊤) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγA : γ₁ * ‖A‖ ^ 2 < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * p (nonzeroIndices y)) (x (k + 1))
      (x k - γ k • A.adjoint (A (x k) - b))) :
    ∃ w, (∀ i, w i ≠ 0 → A.adjoint (A w - b) i = 0) ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k := by
  classical
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  have hdom : (effectiveDomain fun y : EuclideanSpace ℝ ι ↦ p (nonzeroIndices y)).Nonempty := by
    obtain ⟨S, hS⟩ := hpdom
    refine ⟨WithLp.toLp 2 fun i ↦ if i ∈ S then 1 else 0, ?_⟩
    have : nonzeroIndices (WithLp.toLp 2 fun i ↦ if i ∈ S then (1 : ℝ) else 0) = S := by
      ext i; simp
    rw [mem_effectiveDomain, this]
    exact hS
  have hgrad := hasGradientAt_norm_sub_sq_div_two A b
  have hdesc := proxGrad_add_mul_norm_sub_sq_le (g := fun y ↦ p (nonzeroIndices y)) hgrad
    (norm_adjoint_apply_sub_sub_le A b) hγ₀ hγ hx
  choose u hu hub using proxGrad_exists_hasFrechetSubgradientAt
    (g := fun y ↦ p (nonzeroIndices y)) hgrad (norm_adjoint_apply_sub_sub_le A b) hγ₀
    (fun k ↦ (hγ k).1) (fun y ↦ hp _) hdom hx
  have hui (k i) (hi : x (k + 1) i ≠ 0) :
      u k i = A.adjoint (A (x (k + 1)) - b) i := (hu k).apply_eq_of_ne_zero (hgrad _) hi
  -- the values are real from the first step on
  have hval (k) : ∃ t : ℝ, p (nonzeroIndices (x (k + 1))) = t := by
    have h := IsProxAt.lt_top_of_const_mul (f := fun y ↦ p (nonzeroIndices y))
      (hγ₀.trans_le (hγ k).1) hdom (hx k)
    exact ⟨_, (EReal.coe_toReal h.ne (hp _).ne').symm⟩
  choose t ht using hval
  set a := (1 - γ₁ * ‖A‖ ^ 2) / (2 * γ₁)
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  set β := γ₀⁻¹ + ‖A‖ ^ 2
  have hβ : 0 < β := by positivity
  let v (k : ℕ) : ℝ := ‖A (x (k + 1)) - b‖ ^ 2 / 2 + t k
  have hv (k) : v (k + 1) + a * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ v k := by
    have h := hdesc (k + 1)
    rw [ht (k + 1), ht k] at h
    exact_mod_cast h
  have hanti : Antitone v := antitone_nat_of_succ_le fun k ↦ by
    have := hv k
    have : 0 ≤ a * ‖x (k + 2) - x (k + 1)‖ ^ 2 := by positivity
    linarith
  have hbdd : BddBelow (range v) := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun S : Finset ι ↦ (p S).toReal).bddBelow
    refine ⟨m, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : m ≤ t k := by
      have := hm ⟨nonzeroIndices (x (k + 1)), rfl⟩
      simpa only [ht k, EReal.toReal_coe] using this
    have : 0 ≤ ‖A (x (k + 1)) - b‖ ^ 2 / 2 := by positivity
    simp only [v]
    linarith
  set l := ⨅ k, v k
  have hlim : Tendsto v atTop (𝓝 l) := tendsto_atTop_ciInf hanti hbdd
  have hl (k) : l ≤ v k := ciInf_le hbdd k
  -- the inequality with the exponent `1 / 2` along the sequence, for each index set
  choose C m hC hCm using exists_forall_leastSquares_sub_le_sum A b
  have hS : ∀ᶠ k in atTop, ∀ S, nonzeroIndices (x (k + 1)) = S → v k - l ≤ C S * ‖u k‖ ^ 2 := by
    refine eventually_all.2 fun S ↦ ?_
    by_cases hc : m S + (p S).toReal ≤ l
    · refine Eventually.of_forall fun k hk ↦ ?_
      have h1 := (hCm S _ hk).2 (u k) (hui k)
      have h2 : (p S).toReal = t k := by rw [← hk, ht k, EReal.toReal_coe]
      simp only [v]
      linarith
    · push Not at hc
      filter_upwards [hlim.eventually_lt_const hc] with k h1 hk
      have h2 : (p S).toReal = t k := by rw [← hk, ht k, EReal.toReal_coe]
      have h3 := (hCm S _ hk).1
      simp only [v] at h1
      linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 hS
  set C₀ := ∑ S, C S
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun S _ ↦ hC S
  set D := √C₀ * β + 1
  have hD : 0 < D := by positivity
  let y (j : ℕ) := x (N + j + 1)
  let r (j : ℕ) := v (N + j) - l
  have hr (j) : 0 ≤ r j := sub_nonneg.2 (hl _)
  have h1 (j) : r (j + 1) + a * ‖y (j + 1) - y j‖ ^ 2 ≤ r j := by
    have : v (N + j + 1) + a * ‖x (N + j + 2) - x (N + j + 1)‖ ^ 2 ≤ v (N + j) := hv (N + j)
    change v (N + j + 1) - l + a * ‖x (N + j + 2) - x (N + j + 1)‖ ^ 2 ≤ v (N + j) - l
    linarith
  have h2 (j) (_ : 0 < r (j + 1)) : r (j + 1) ^ (1 / 2 : ℝ) ≤ D * ‖y (j + 1) - y j‖ := by
    have h3 : r (j + 1) ≤ C₀ * ‖u (N + j + 1)‖ ^ 2 :=
      (hN (N + j + 1) (by omega) _ rfl).trans (by
        gcongr
        exact Finset.single_le_sum (fun S _ ↦ hC S) (Finset.mem_univ _))
    have h4 : ‖u (N + j + 1)‖ ≤ β * ‖y (j + 1) - y j‖ := hub (N + j + 1)
    rw [← Real.sqrt_eq_rpow]
    calc √(r (j + 1)) ≤ √(C₀ * ‖u (N + j + 1)‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = √C₀ * ‖u (N + j + 1)‖ := by rw [Real.sqrt_mul hC₀, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ √C₀ * (β * ‖y (j + 1) - y j‖) := by gcongr
      _ ≤ D * ‖y (j + 1) - y j‖ := by
        rw [← mul_assoc]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
  have hsum := (summable_and_tsum_norm_sub_le_of_descent ha hD (by norm_num) (by norm_num) hr h1
    h2).1
  obtain ⟨w, hw⟩ : ∃ w, Tendsto y atTop (𝓝 w) := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (hsum.congr fun j ↦ by rw [dist_comm, dist_eq_norm]))
  set q := (1 + a / D ^ 2 * r 0 ^ (2 * (1 / 2 : ℝ) - 1))⁻¹
  have hq : q = (1 + a / D ^ 2)⁻¹ := by simp [q]
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by
    rw [hq]
    exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))
  refine ⟨w, fun i hi ↦ ?_, ?_⟩
  · have hu0 : Tendsto (fun j ↦ u (N + j + 1)) atTop (𝓝 0) := squeeze_zero_norm
      (a := fun j ↦ β * ‖y (j + 1) - y j‖) (fun j ↦ hub (N + j + 1))
      (by simpa using hsum.tendsto_atTop_zero.const_mul β)
    have hw' : Tendsto (fun j ↦ y (j + 1)) atTop (𝓝 w) := (tendsto_add_atTop_iff_nat 1).2 hw
    have h3 : Tendsto (fun j ↦ u (N + j + 1) i) atTop (𝓝 0) := by
      have : Continuous fun z : EuclideanSpace ℝ ι ↦ z i := by fun_prop
      exact (this.tendsto 0).comp hu0
    have h4 : Tendsto (fun j ↦ A.adjoint (A (y (j + 1)) - b) i) atTop
        (𝓝 (A.adjoint (A w - b) i)) := by
      have : Continuous fun z ↦ A.adjoint (A z - b) i := by fun_prop
      exact (this.tendsto w).comp hw'
    have h5 : ∀ᶠ j in atTop, y (j + 1) i ≠ 0 := by
      have : Continuous fun z : EuclideanSpace ℝ ι ↦ z i := by fun_prop
      exact ((this.tendsto w).comp hw').eventually_ne hi
    exact tendsto_nhds_unique (h4.congr' (h5.mono fun j hj ↦ (hui (N + j + 1) i hj).symm)) h3
  · have h3 := fun j ↦ (norm_sub_le_tsum_norm_sub hsum hw j).trans
      (le_pow_and_tsum_le_pow_of_descent ha hD (by norm_num) le_rfl hr h1 h2 j).2
    obtain ⟨C', hC'⟩ := exists_forall_le_mul_pow_of_add (u := fun k ↦ ‖x k - w‖) (N := N + 1)
      (Real.sqrt_pos.2 hq0) fun j ↦ by
        have := h3 j
        rwa [show y j = x (N + 1 + j) by simp only [y]; congr 1; omega] at this
    exact ⟨C', √q, ⟨Real.sqrt_pos.2 hq0, by
      rw [Real.sqrt_lt' one_pos]; simpa using hq1⟩, hC'⟩

/-- A point `w` that satisfies the normal equations in the coordinates where it is not zero is a
local minimizer of `‖A x - b‖² / 2 + p (nonzeroIndices x)` if `p` has a larger value at every index
set that strictly contains that of `w`. -/
theorem isLocalMin_leastSquares_add_nonzeroIndices {w : EuclideanSpace ℝ ι}
    (hp : ∀ S, nonzeroIndices w ⊂ S → p (nonzeroIndices w) < p S)
    (hA : ∀ i, w i ≠ 0 → A.adjoint (A w - b) i = 0) :
    IsLocalMin (fun x ↦ ((‖A x - b‖ ^ 2 / 2 : ℝ) : EReal) + p (nonzeroIndices x)) w := by
  have h1 : ∀ᶠ x in 𝓝 w, ∀ S, nonzeroIndices w ⊂ S →
      ((‖A w - b‖ ^ 2 / 2 : ℝ) : EReal) + p (nonzeroIndices w) ≤
        ((‖A x - b‖ ^ 2 / 2 : ℝ) : EReal) + p S := by
    refine eventually_all.2 fun S ↦ ?_
    by_cases hS : nonzeroIndices w ⊂ S
    swap
    · simp [hS]
    have h2 := hp S hS
    obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 h2
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hs1
    have hc : ContinuousAt (fun x ↦ ‖A x - b‖ ^ 2 / 2) w := by fun_prop
    have h3 : r < s := EReal.coe_lt_coe_iff.1 hr2
    filter_upwards [hc.eventually (lt_mem_nhds (show ‖A w - b‖ ^ 2 / 2 - (s - r) <
      ‖A w - b‖ ^ 2 / 2 by linarith))] with x hx _
    calc ((‖A w - b‖ ^ 2 / 2 : ℝ) : EReal) + p (nonzeroIndices w)
        ≤ ((‖A w - b‖ ^ 2 / 2 : ℝ) : EReal) + r := by gcongr
      _ ≤ ((‖A x - b‖ ^ 2 / 2 : ℝ) : EReal) + s := by
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      _ ≤ _ := by gcongr
  filter_upwards [h1, eventually_nonzeroIndices_subset w] with x h2 h3
  rcases h3.eq_or_ssubset with h4 | h4
  · rw [h4]
    refine add_le_add (EReal.coe_le_coe_iff.2 ?_) le_rfl
    -- the linear term of the expansion at `w` vanishes
    have h5 : ⟪A.adjoint (A w - b), x - w⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : w i = 0
      · have : x i = 0 := by
          by_contra hne
          have : i ∈ nonzeroIndices w := h4 ▸ (by simpa using hne)
          exact (by simpa using this : w i ≠ 0) hi
        simp [this, hi]
      · rw [hA i hi, inner_zero_left]
    have e : A x - b = (A w - b) + A (x - w) := by rw [map_sub]; abel
    rw [e, norm_add_sq_real, ← A.adjoint_inner_left, h5]
    nlinarith [sq_nonneg ‖A (x - w)‖]
  · exact h2 _ h4

/-- **Least squares with the number of nonzero entries as penalty** (sharper than
[ABS, Example 5.4 (a)][AttouchBolteSvaiter2013]; compare [Lu, Theorem 3.3][Lu2014]): for `λ > 0` and
steps `γ k ∈ [γ₀, γ₁]` with
`γ₀ > 0`, `γ₁ ‖A‖² < 1`, every sequence of the proximal gradient method converges linearly to a
local minimizer. The first source assumes bounded iterates and concludes convergence to a critical
point; the second has the local minimizer without a rate. -/
theorem proxGrad_leastSquares_add_card_exists_forall_le_pow {lam : ℝ} (hlam : 0 < lam)
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγA : γ₁ * ‖A‖ ^ 2 < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * ((lam * (nonzeroIndices y).card : ℝ) : EReal))
      (x (k + 1)) (x k - γ k • A.adjoint (A (x k) - b))) :
    ∃ w, IsLocalMin (fun y ↦ ‖A y - b‖ ^ 2 / 2 + lam * (nonzeroIndices y).card) w ∧
      (∀ i, w i ≠ 0 → A.adjoint (A w - b) i = 0) ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k := by
  obtain ⟨w, h1, h2⟩ := proxGrad_leastSquares_add_nonzeroIndices_exists_forall_le_pow
    (p := fun S ↦ ((lam * S.card : ℝ) : EReal)) (fun S ↦ EReal.bot_lt_coe _)
    ⟨∅, EReal.coe_lt_top _⟩ hγ₀ hγ hγA hx
  refine ⟨w, ?_, h1, h2⟩
  have h3 := isLocalMin_leastSquares_add_nonzeroIndices (p := fun S ↦ ((lam * S.card : ℝ) : EReal))
    (fun S hS ↦ EReal.coe_lt_coe_iff.2 (by
      have := Finset.card_lt_card hS
      gcongr)) h1
  filter_upwards [h3] with y hy
  exact_mod_cast hy

/-- **Iterative hard thresholding converges linearly.** Let `x (k + 1)` be a vector with at most `s`
nonzero entries nearest to `x k - γ k A† (A x k - b)`, with `γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`,
`γ₁ ‖A‖² < 1`. Then `‖x k - w‖ ≤ C q ^ k` with `q < 1` for a `w` with at most `s` nonzero entries
that satisfies the normal equations in its nonzero coordinates. If `w` has exactly `s` nonzero
entries, it is a local minimizer of the constrained problem. With fewer the theorem does not say
this. -/
theorem iterativeHardThresholding_exists_forall_le_pow {s : ℕ}
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγA : γ₁ * ‖A‖ ^ 2 < 1)
    (hx : ∀ k, (nonzeroIndices (x (k + 1))).card ≤ s ∧ ∀ y, (nonzeroIndices y).card ≤ s →
      ‖x (k + 1) - (x k - γ k • A.adjoint (A (x k) - b))‖ ≤
        ‖y - (x k - γ k • A.adjoint (A (x k) - b))‖) :
    ∃ w, (nonzeroIndices w).card ≤ s ∧ (∀ i, w i ≠ 0 → A.adjoint (A w - b) i = 0) ∧
      ((nonzeroIndices w).card = s →
        IsLocalMinOn (fun y ↦ ‖A y - b‖ ^ 2 / 2) {y | (nonzeroIndices y).card ≤ s} w) ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k := by
  classical
  have hprox (k) : IsProxAt (fun y ↦ (γ k : EReal) * (if (nonzeroIndices y).card ≤ s then 0 else ⊤))
      (x (k + 1)) (x k - γ k • A.adjoint (A (x k) - b)) := fun y ↦ by
    by_cases hy : (nonzeroIndices y).card ≤ s
    · simp only [hy, (hx k).1, ite_true, mul_zero, zero_add]
      have := (hx k).2 y hy
      exact EReal.coe_le_coe_iff.2 (by gcongr)
    · simp only [hy, ite_false, EReal.coe_mul_top_of_pos (hγ₀.trans_le (hγ k).1),
        EReal.top_add_coe, le_top]
  obtain ⟨w, h1, C, q, hq, h2⟩ := proxGrad_leastSquares_add_nonzeroIndices_exists_forall_le_pow
    (p := fun S ↦ if S.card ≤ s then 0 else ⊤) (fun S ↦ by split_ifs <;> simp)
    ⟨∅, by simp⟩ hγ₀ hγ hγA hprox
  have hlim : Tendsto x atTop (𝓝 w) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) h2
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C))
  have hcard : (nonzeroIndices w).card ≤ s := by
    obtain ⟨k, hk⟩ := (((tendsto_add_atTop_iff_nat 1).2 hlim).eventually
      (eventually_nonzeroIndices_subset w)).exists
    exact (Finset.card_le_card hk).trans (hx k).1
  refine ⟨w, hcard, h1, fun hs ↦ ?_, C, q, hq, h2⟩
  have h3 := isLocalMin_leastSquares_add_nonzeroIndices
    (p := fun S ↦ if S.card ≤ s then 0 else ⊤) (fun S hS ↦ by
      have := Finset.card_lt_card hS
      simp [hcard, show ¬ S.card ≤ s by omega]) h1
  refine eventually_nhdsWithin_iff.2 (h3.mono fun y hy hys ↦ ?_)
  have hys : (nonzeroIndices y).card ≤ s := hys
  simpa only [hcard, hys, ite_true, add_zero, EReal.coe_le_coe_iff] using hy

/-- Iterative hard thresholding has a sequence of iterates from every starting point, for all
steps. -/
theorem exists_iterativeHardThresholding_seq (s : ℕ) (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K)
    (γ : ℕ → ℝ) (x₀ : EuclideanSpace ℝ ι) : ∃ x : ℕ → EuclideanSpace ℝ ι, x 0 = x₀ ∧
      ∀ k, (nonzeroIndices (x (k + 1))).card ≤ s ∧ ∀ y, (nonzeroIndices y).card ≤ s →
        ‖x (k + 1) - (x k - γ k • A.adjoint (A (x k) - b))‖ ≤
          ‖y - (x k - γ k • A.adjoint (A (x k) - b))‖ := by
  have hcl : IsClosed {y : EuclideanSpace ℝ ι | (nonzeroIndices y).card ≤ s} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun w hw ↦ ?_)
    filter_upwards [eventually_nonzeroIndices_subset w] with y hy h
    exact hw ((Finset.card_le_card hy).trans h)
  have h (v : EuclideanSpace ℝ ι) : ∃ z : EuclideanSpace ℝ ι, (nonzeroIndices z).card ≤ s ∧
      ∀ y, (nonzeroIndices y).card ≤ s → ‖z - v‖ ≤ ‖y - v‖ := by
    obtain ⟨z, hz, h⟩ := hcl.exists_infDist_eq_dist ⟨0, by simp [nonzeroIndices]⟩ v
    refine ⟨z, hz, fun y hy ↦ ?_⟩
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z, dist_comm y, ← h]
    exact Metric.infDist_le_dist_of_mem hy
  choose P hP using h
  exact ⟨fun k ↦ Nat.rec x₀ (fun k y ↦ P (y - γ k • A.adjoint (A y - b))) k, rfl, fun k ↦ hP _⟩

end Main

end ConvexAnalysis
