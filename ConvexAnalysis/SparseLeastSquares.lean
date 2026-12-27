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
method is **iterative hard thresholding**. In both cases the limit is a local minimizer.

## Main definitions

* `ConvexAnalysis.nonzeroIndices x`: the finite set of the indices `i` with `x i ≠ 0`.

## Main statements

* `ConvexAnalysis.proxGrad_leastSquares_add_nonzeroIndices_exists_forall_le_pow`: **linear
  convergence** `‖x k - w‖ ≤ C q ^ k`, `q < 1`, to a point with `(A† (A w - b)) i = 0` where
  `w i ≠ 0`.
* `ConvexAnalysis.proxGrad_leastSquares_add_card_exists_forall_le_pow`: the penalty `λ |supp x|`;
  the limit is a local minimizer, and its nonzero entries are at least `√(2 γ₀ λ)`.
* `ConvexAnalysis.iterativeHardThresholding_exists_forall_le_pow`: the constraint `|supp x| ≤ s`;
  the limit is a local minimizer on the constraint set. If it has fewer than `s` nonzero entries, it
  solves the normal equation and is a global minimizer.
* `ConvexAnalysis.exists_iterativeHardThresholding_seq`: iterates exist from every start, since the
  sparse vectors form a closed set (`ConvexAnalysis.isClosed_setOf_card_nonzeroIndices_le`).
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

The limit is a fixed point of the method for one of the steps in `[γ₀, γ₁]`
(`ConvexAnalysis.proxGrad_exists_isProxAt_of_tendsto`, for every function of the support that is
monotone, hence lower semicontinuous). Comparing the limit with a vector that differs from it in
one coordinate gives the bounds for the entries and, where an entry may be added, a zero of the
gradient.

**Relation to the sources.** The parts of the results are known in several forms.

* Penalty: [ABS, Example 5.4 (a)][AttouchBolteSvaiter2013] has the convergence of bounded iterates,
  by the KL property of semialgebraic functions, with the Frobenius norm of `A† A` in the bound for
  the steps, where the smaller `‖A‖²` suffices here. [Lu, Theorem 3.3][Lu2014] has convergence to a
  local minimizer without the boundedness hypothesis, for a constant step, every convex function
  with Lipschitz gradient that is bounded below in place of the least squares function, and bounds
  on the variables. Its proof shows that the support is constant from some index on. After that the
  method is the gradient method on a coordinate subspace, so for least squares a linear rate
  follows, although it is not stated there; the complexity bound of linear type,
  [Lu, Theorem 3.4][Lu2014], assumes strong convexity.
* Constraint: the convergence for `γ = 1` and `‖A‖ < 1` is due to Blumensath and Davies
  [BlumensathDavies2008], as they report in [BD, Section III.A][BlumensathDavies2009]. The text of
  the first paper was not available to us. According to
  [Vu–Raich, Section IV-B][VuRaich2022] it has a linear rate, in its equation (3.9). Vu and Raich
  give the asymptotic rate near a limit with exactly `s` nonzero entries, if the corresponding
  columns of `A` are linearly independent. [Beck–Eldar, Theorems 3.1 and 3.2][BeckEldar2013]
  have the fixed-point property of cluster points, for functions with Lipschitz gradient, and the
  convergence for least squares if every `s` columns of `A` are linearly independent.

Here there is no hypothesis on the columns of `A`, the limit may have fewer than `s` nonzero
entries, the steps may vary, and `p` may be any function of the support; the rate is not made
explicit. PaperLib (commit a83cc06) has the hard thresholding operator and its error bounds
(`HardThresholding/Basic.lean`), and the closedness and the projection of the set of sparse vectors
(`Optimization/Nonconvex/TailedL0.lean`), without the iteration. Mathlib has neither. Nothing is
adapted.

## References

* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 5.3.
* [A. Beck, Y. C. Eldar, *Sparsity constrained nonlinear optimization: optimality conditions and
  algorithms*][BeckEldar2013], SIAM J. Optim. 23 (2013), 1480–1509.
* [T. Blumensath, M. E. Davies, *Iterative thresholding for sparse
  approximations*][BlumensathDavies2008], J. Fourier Anal. Appl. 14 (2008), 629–654.
* [T. Blumensath, M. E. Davies, *Iterative hard thresholding for compressed
  sensing*][BlumensathDavies2009], Appl. Comput. Harmon. Anal. 27 (2009), 265–274.
* [Z. Lu, *Iterative hard thresholding methods for `l₀` regularized convex cone
  programming*][Lu2014], Math. Program. 147 (2014), 125–154.
* [T. Vu, R. Raich, *On asymptotic linear convergence of projected gradient descent for constrained
  least squares*][VuRaich2022], IEEE Trans. Signal Process. 70 (2022), 4061–4076.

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
    have h := R.sub_starProjection_mem_orthogonal b
    rw [B.orthogonal_range, LinearMap.mem_ker, ← hx₀] at h
    exact ⟨x₀, by rw [← neg_sub, map_neg, neg_eq_zero]; exact h⟩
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

/-- The vectors with at most `s` nonzero entries form a closed set. -/
theorem isClosed_setOf_card_nonzeroIndices_le (s : ℕ) :
    IsClosed {x : EuclideanSpace ℝ ι | (nonzeroIndices x).card ≤ s} := by
  have h := (lowerSemicontinuous_comp_nonzeroIndices (ι := ι)
    (p := fun S ↦ ((S.card : ℝ) : EReal)) fun S T hST ↦
      EReal.coe_le_coe_iff.2 (Nat.cast_le.2 (Finset.card_le_card hST))).isClosed_preimage
        ((s : ℝ) : EReal)
  simpa only [preimage, mem_Iic, EReal.coe_le_coe_iff, Nat.cast_le] using h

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

/-- A proximal point `w` at `w - v` compared with the vector that differs from it by `t` in the
coordinate `i`. -/
theorem IsProxAt.le_add_single [DecidableEq ι] {f : EuclideanSpace ℝ ι → EReal}
    {w v : EuclideanSpace ℝ ι} (h : IsProxAt f w (w - v)) (i : ι) (t : ℝ) :
    f w ≤ f (w + EuclideanSpace.single i t) + ((t * v i + t ^ 2 / 2 : ℝ) : EReal) := by
  have h1 := h (w + EuclideanSpace.single i t)
  have h2 : ‖w + EuclideanSpace.single i t - (w - v)‖ ^ 2 / 2 =
      (t * v i + t ^ 2 / 2) + ‖w - (w - v)‖ ^ 2 / 2 := by
    rw [show w + EuclideanSpace.single i t - (w - v) = v + EuclideanSpace.single i t by abel,
      sub_sub_cancel, norm_add_sq_real]
    simp [EuclideanSpace.inner_single_right]
    ring
  rw [h2, EReal.coe_add, ← add_assoc] at h1
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.1 h1

/-- A change in one coordinate adds at most one nonzero entry. -/
theorem card_nonzeroIndices_add_single_le [DecidableEq ι] (w : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    (nonzeroIndices (w + EuclideanSpace.single i t)).card ≤ (nonzeroIndices w).card + 1 := by
  refine (Finset.card_le_card (t := insert i (nonzeroIndices w)) fun j hj ↦ ?_).trans
    (Finset.card_insert_le _ _)
  by_cases hij : j = i
  · simp [hij]
  · simpa [hij] using hj

/-- A fixed point `w` of the proximal gradient step for the penalty `λ |supp x|`, with step `s` and
any vector `v` as gradient: the nonzero entries of `w` with `v i = 0` satisfy `2 s λ ≤ (w i)²`, and
`s (v i)² ≤ 2 λ` where `w i = 0`. -/
theorem IsProxAt.sq_bounds_of_card_nonzeroIndices {s lam : ℝ} {w v : EuclideanSpace ℝ ι}
    (hs : 0 < s) (hlam : 0 ≤ lam)
    (h : IsProxAt (fun y ↦ (s : EReal) * ((lam * (nonzeroIndices y).card : ℝ) : EReal)) w
      (w - s • v)) :
    (∀ i, w i ≠ 0 → v i = 0 → 2 * s * lam ≤ w i ^ 2) ∧ ∀ i, w i = 0 → s * v i ^ 2 ≤ 2 * lam := by
  classical
  have key (i : ι) (t : ℝ) : s * (lam * (nonzeroIndices w).card) ≤
      s * (lam * (nonzeroIndices (w + EuclideanSpace.single i t)).card) +
        (t * (s * v i) + t ^ 2 / 2) := by
    exact_mod_cast h.le_add_single i t
  refine ⟨fun i hi hv ↦ ?_, fun i _ ↦ ?_⟩
  · -- remove the entry
    have h3 := key i (-w i)
    have h4 : nonzeroIndices (w + EuclideanSpace.single i (-w i)) = (nonzeroIndices w).erase i := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have h5 : ((nonzeroIndices w).card : ℝ) = ((nonzeroIndices w).erase i).card + 1 := by
      exact_mod_cast (Finset.card_erase_add_one (by simpa using hi)).symm
    rw [h4, h5, hv] at h3
    linarith
  · -- add an entry
    have h3 := key i (-(s * v i))
    have h5 : ((nonzeroIndices (w + EuclideanSpace.single i (-(s * v i)))).card : ℝ) ≤
        (nonzeroIndices w).card + 1 := by
      exact_mod_cast card_nonzeroIndices_add_single_le w i _
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hs.le hlam)
    have h7 : s * (s * v i ^ 2) ≤ s * (2 * lam) := by linarith
    exact le_of_mul_le_mul_left h7 hs

/-- A vector `w` with fewer than `s` nonzero entries that is nearest to `w - r v`, `r > 0`, among
the vectors with at most `s` nonzero entries, has `v = 0` (part of
[Beck–Eldar, Lemma 2.2][BeckEldar2013]). -/
theorem eq_zero_of_forall_norm_sub_le_of_card_lt {s : ℕ} {r : ℝ} {w v : EuclideanSpace ℝ ι}
    (hr : 0 < r) (hw : (nonzeroIndices w).card < s)
    (h : ∀ y : EuclideanSpace ℝ ι, (nonzeroIndices y).card ≤ s →
      ‖w - (w - r • v)‖ ≤ ‖y - (w - r • v)‖) : v = 0 := by
  classical
  ext i
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h (w + EuclideanSpace.single i (-(r * v i)))
    ((card_nonzeroIndices_add_single_le w i _).trans hw)) 2
  rw [sub_sub_cancel, show w + EuclideanSpace.single i (-(r * v i)) - (w - r • v) =
    r • v + EuclideanSpace.single i (-(r * v i)) by abel, norm_add_sq_real] at h1
  simp only [EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul, conj_trivial,
    PiLp.norm_single, norm_neg, Real.norm_eq_abs, sq_abs] at h1
  have h2 : r * v i = 0 := by nlinarith [sq_nonneg (r * v i)]
  simpa [hr.ne'] using h2

/-- **The Polyak–Łojasiewicz inequality on the vectors with nonzero entries `S`**: only the entries
of the gradient `A† (A x - b)` in `S` occur, so any `u` with these entries can take its place. -/
theorem exists_forall_leastSquares_sub_le_of_nonzeroIndices {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) (S : Finset ι) :
    ∃ C m : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ ι, nonzeroIndices x = S →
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
  choose C m hC hCm using exists_forall_leastSquares_sub_le_of_nonzeroIndices A b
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

/-- A sequence that converges linearly converges. -/
private theorem tendsto_of_forall_norm_sub_le_pow {w : EuclideanSpace ℝ ι} {C q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (h : ∀ k, ‖x k - w‖ ≤ C * q ^ k) : Tendsto x atTop (𝓝 w) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) h
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C))

/-- **Least squares with the number of nonzero entries as penalty** (sharper than
[ABS, Example 5.4 (a)][AttouchBolteSvaiter2013]; compare [Lu, Theorem 3.3][Lu2014]): for `λ > 0` and
steps `γ k ∈ [γ₀, γ₁]` with `γ₀ > 0`, `γ₁ ‖A‖² < 1`, every sequence of the proximal gradient method
converges linearly to a local minimizer `w`. A nonzero entry of `w` has absolute value at least
`√(2 γ₀ λ)`, and the gradient vanishes there; in the other coordinates the gradient is at most
`√(2 λ / γ₀)`. The first source assumes bounded iterates and concludes convergence to a critical
point; the second has the local minimizer without a rate. -/
theorem proxGrad_leastSquares_add_card_exists_forall_le_pow {lam : ℝ} (hlam : 0 < lam)
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγA : γ₁ * ‖A‖ ^ 2 < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * ((lam * (nonzeroIndices y).card : ℝ) : EReal))
      (x (k + 1)) (x k - γ k • A.adjoint (A (x k) - b))) :
    ∃ w, IsLocalMin (fun y ↦ ‖A y - b‖ ^ 2 / 2 + lam * (nonzeroIndices y).card) w ∧
      (∀ i, w i ≠ 0 → A.adjoint (A w - b) i = 0 ∧ 2 * γ₀ * lam ≤ w i ^ 2) ∧
      (∀ i, w i = 0 → γ₀ * A.adjoint (A w - b) i ^ 2 ≤ 2 * lam) ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k := by
  classical
  obtain ⟨w, h1, C, q, hq, h2⟩ := proxGrad_leastSquares_add_nonzeroIndices_exists_forall_le_pow
    (p := fun S ↦ ((lam * S.card : ℝ) : EReal)) (fun S ↦ EReal.bot_lt_coe _)
    ⟨∅, EReal.coe_lt_top _⟩ hγ₀ hγ hγA hx
  obtain ⟨s, hs, hfix⟩ := proxGrad_exists_isProxAt_of_tendsto
    (f' := fun y ↦ A.adjoint (A y - b))
    (g := fun y ↦ ((lam * (nonzeroIndices y).card : ℝ) : EReal)) (by fun_prop)
    (lowerSemicontinuous_comp_nonzeroIndices (p := fun S ↦ ((lam * S.card : ℝ) : EReal))
      fun S T hST ↦ EReal.coe_le_coe_iff.2 (by have := Finset.card_le_card hST; gcongr))
    hγ₀ hγ hx (tendsto_of_forall_norm_sub_le_pow hq h2)
  have hs0 : 0 < s := hγ₀.trans_le hs.1
  obtain ⟨h4, h5⟩ := hfix.sq_bounds_of_card_nonzeroIndices hs0 hlam.le
  refine ⟨w, ?_, fun i hi ↦ ⟨h1 i hi, le_trans (by gcongr; exact hs.1) (h4 i hi (h1 i hi))⟩,
    fun i hi ↦ le_trans (by gcongr; exact hs.1) (h5 i hi), C, q, hq, h2⟩
  have h3 := isLocalMin_leastSquares_add_nonzeroIndices
    (p := fun S ↦ ((lam * S.card : ℝ) : EReal)) (fun S hS ↦ EReal.coe_lt_coe_iff.2 (by
      have := Finset.card_lt_card hS
      gcongr)) h1
  filter_upwards [h3] with y hy
  exact_mod_cast hy

/-- **Iterative hard thresholding converges linearly to a local minimizer.** Let `x (k + 1)` be a
vector with at most `s` nonzero entries nearest to `x k - γ k A† (A x k - b)`, with
`γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`, `γ₁ ‖A‖² < 1`. Then `‖x k - w‖ ≤ C q ^ k` with `q < 1`, and the limit
`w`

* is a local minimizer of `‖A y - b‖² / 2` over the vectors with at most `s` nonzero entries,
* satisfies the normal equation in the coordinates where it is not zero,
* satisfies the whole normal equation and is a global minimizer over all vectors if it has fewer
  than `s` nonzero entries,
* is a nearest vector with at most `s` nonzero entries to `w - r A† (A w - b)` for some
  `r ∈ [γ₀, γ₁]`; for a constant step this is the L-stationarity of
  [Beck–Eldar, Theorem 3.1][BeckEldar2013], stated there for cluster points. -/
theorem iterativeHardThresholding_exists_forall_le_pow {s : ℕ}
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγA : γ₁ * ‖A‖ ^ 2 < 1)
    (hx : ∀ k, (nonzeroIndices (x (k + 1))).card ≤ s ∧ ∀ y, (nonzeroIndices y).card ≤ s →
      ‖x (k + 1) - (x k - γ k • A.adjoint (A (x k) - b))‖ ≤
        ‖y - (x k - γ k • A.adjoint (A (x k) - b))‖) :
    ∃ w, (nonzeroIndices w).card ≤ s ∧
      IsLocalMinOn (fun y ↦ ‖A y - b‖ ^ 2 / 2) {y | (nonzeroIndices y).card ≤ s} w ∧
      (∀ i, w i ≠ 0 → A.adjoint (A w - b) i = 0) ∧
      ((nonzeroIndices w).card < s →
        A.adjoint (A w - b) = 0 ∧ ∀ y, ‖A w - b‖ ^ 2 / 2 ≤ ‖A y - b‖ ^ 2 / 2) ∧
      (∃ r ∈ Icc γ₀ γ₁, ∀ y, (nonzeroIndices y).card ≤ s →
        ‖w - (w - r • A.adjoint (A w - b))‖ ≤ ‖y - (w - r • A.adjoint (A w - b))‖) ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k := by
  classical
  let p (S : Finset ι) : EReal := if S.card ≤ s then 0 else ⊤
  -- `p` of the support is the indicator function of the vectors with at most `s` nonzero entries
  have hmul {r : ℝ} (hr : 0 < r) : (fun y ↦ (r : EReal) * p (nonzeroIndices y)) =
      convexIndicator {y : EuclideanSpace ℝ ι | (nonzeroIndices y).card ≤ s} := by
    rw [← const_mul_convexIndicator hr]
    funext y
    congr 1
    by_cases hy : (nonzeroIndices y).card ≤ s
    · exact (ite_eq_left hy).trans (convexIndicator_of_mem hy).symm
    · exact (ite_eq_right hy).trans (convexIndicator_of_notMem hy).symm
  have hprox (k) : IsProxAt (fun y ↦ (γ k : EReal) * p (nonzeroIndices y))
      (x (k + 1)) (x k - γ k • A.adjoint (A (x k) - b)) := by
    rw [hmul (hγ₀.trans_le (hγ k).1)]
    exact (isProxAt_convexIndicator_iff ⟨_, (hx k).1⟩).2 (hx k)
  obtain ⟨w, h1, C, q, hq, h2⟩ := proxGrad_leastSquares_add_nonzeroIndices_exists_forall_le_pow
    (p := p) (fun S ↦ by simp only [p]; split_ifs <;> simp) ⟨∅, by simp [p]⟩ hγ₀ hγ hγA hprox
  have hlim := tendsto_of_forall_norm_sub_le_pow hq h2
  have hcard : (nonzeroIndices w).card ≤ s := by
    obtain ⟨k, hk⟩ := (((tendsto_add_atTop_iff_nat 1).2 hlim).eventually
      (eventually_nonzeroIndices_subset w)).exists
    exact (Finset.card_le_card hk).trans (hx k).1
  have hp : Monotone p := fun S T hST ↦ by
    by_cases hT : T.card ≤ s
    · simp [p, hT, (Finset.card_le_card hST).trans hT]
    · simp [p, hT]
  obtain ⟨r, hr, hfix⟩ := proxGrad_exists_isProxAt_of_tendsto
    (f' := fun y ↦ A.adjoint (A y - b)) (g := fun y ↦ p (nonzeroIndices y))
    (by fun_prop) (lowerSemicontinuous_comp_nonzeroIndices hp) hγ₀ hγ hprox hlim
  have hfix' (y : EuclideanSpace ℝ ι) (hy : (nonzeroIndices y).card ≤ s) :
      ‖w - (w - r • A.adjoint (A w - b))‖ ≤ ‖y - (w - r • A.adjoint (A w - b))‖ := by
    rw [hmul (hγ₀.trans_le hr.1)] at hfix
    exact ((isProxAt_convexIndicator_iff ⟨w, hcard⟩).1 hfix).2 y hy
  have hfull (hlt : (nonzeroIndices w).card < s) :
      A.adjoint (A w - b) = 0 ∧ ∀ y, ‖A w - b‖ ^ 2 / 2 ≤ ‖A y - b‖ ^ 2 / 2 := by
    have h0 := eq_zero_of_forall_norm_sub_le_of_card_lt (hγ₀.trans_le hr.1) hlt hfix'
    refine ⟨h0, fun y ↦ ?_⟩
    have e : A y - b = (A w - b) + A (y - w) := by rw [map_sub]; abel
    rw [e, norm_add_sq_real, ← A.adjoint_inner_left, h0, inner_zero_left]
    nlinarith [sq_nonneg ‖A (y - w)‖]
  refine ⟨w, hcard, ?_, h1, hfull, ⟨r, hr, hfix'⟩, C, q, hq, h2⟩
  rcases hcard.lt_or_eq with hlt | heq
  · exact Eventually.of_forall (hfull hlt).2
  · have h3 := isLocalMin_leastSquares_add_nonzeroIndices (p := p) (fun S hS ↦ by
      have := Finset.card_lt_card hS
      simp [p, hcard, show ¬ S.card ≤ s by omega]) h1
    refine eventually_nhdsWithin_iff.2 (h3.mono fun y hy hys ↦ ?_)
    have hys : (nonzeroIndices y).card ≤ s := hys
    simpa only [p, hcard, hys, ite_true, add_zero, EReal.coe_le_coe_iff] using hy

/-- Iterative hard thresholding has a sequence of iterates from every starting point, for all
steps. -/
theorem exists_iterativeHardThresholding_seq (s : ℕ) (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K)
    (γ : ℕ → ℝ) (x₀ : EuclideanSpace ℝ ι) : ∃ x : ℕ → EuclideanSpace ℝ ι, x 0 = x₀ ∧
      ∀ k, (nonzeroIndices (x (k + 1))).card ≤ s ∧ ∀ y, (nonzeroIndices y).card ≤ s →
        ‖x (k + 1) - (x k - γ k • A.adjoint (A (x k) - b))‖ ≤
          ‖y - (x k - γ k • A.adjoint (A (x k) - b))‖ :=
  exists_projectedGradient_seq (isClosed_setOf_card_nonzeroIndices_le s)
    ⟨0, by simp [nonzeroIndices]⟩ γ (fun y ↦ A.adjoint (A y - b)) x₀

end Main

end ConvexAnalysis
