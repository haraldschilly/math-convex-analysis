/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.DampedNewton
public import ConvexAnalysis.HoffmanBound
public import ConvexAnalysis.KLCalculus
public import ConvexAnalysis.Lasso
public import ConvexAnalysis.PolyhedralImage
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The exponent 1/2 for polyhedral problems

Functions `x ↦ h (A x) + P x` with a linear map `A`, a locally strongly convex `h` and a polyhedral
convex `P` have the Kurdyka–Łojasiewicz exponent `1 / 2`, although they are not strongly convex if
`A` is not injective [Li–Pong, Corollary 5.1][LiPong2018]. This covers least squares and logistic
regression with an `ℓ¹` term or with linear constraints, and convex quadratic programs. The linear
convergence of the proximal gradient method that follows is in `PolyhedralLinearRate.lean`.

## Main definitions

* `ConvexAnalysis.IsLocallyStrongConvexFun h`: `h` is convex and strongly convex near every point of
  its domain. Lemmas give it for strongly convex functions, from the second derivative
  (`ConvexAnalysis.isLocallyStrongConvexFun_coe_of_hessian`,
  `ConvexAnalysis.isLocallyStrongConvexFun_coe_of_deriv2_pos`) and for separable sums
  (`ConvexAnalysis.isLocallyStrongConvexFun_sum_piLp`).

## Main statements

* `ConvexAnalysis.IsPolyhedralFun.hasKLExponent_comp_add`: **the exponent `1 / 2` for
  `h (A x) + P x`**, and `ConvexAnalysis.hasKLExponent_iInf_comp_add` for minima of finitely many
  such functions [Li–Pong, Corollary 5.1][LiPong2018].
* `ConvexAnalysis.IsPolyhedralFun.hasKLExponent_leastSquares_add`,
  `ConvexAnalysis.IsPolyhedralFun.hasKLExponent_quadratic_add`,
  `ConvexAnalysis.hasKLExponent_iInf_quadratic_add`: least squares and convex quadratics plus
  polyhedral functions, and minima of the latter.
* `ConvexAnalysis.IsPolyhedralFun.exists_isMinOn_comp_add`: **existence of minimizers** of
  `h (A x) + P x` for strongly convex `h`, if the function is bounded below;
  `ConvexAnalysis.IsPolyhedralFun.exists_isMinOn_leastSquares_add`,
  `ConvexAnalysis.IsPolyhedralFun.exists_isMinOn_quadratic_add`: least squares and convex
  quadratics.

## Implementation notes

The proof is direct: strong convexity of `h` and Hoffman's bound give the error bound
`dist (x, argmin F) ≤ c √(F x - F z)` near a minimizer `z`
(`ConvexAnalysis.exists_infDist_le_mul_rpow_of_isPolyhedralFun`), and
`ConvexAnalysis.ConvexFun.hasKLExponentAtWith_of_errorBound` turns it into the exponent.
[LiPong2018] goes through the error bound of Luo and Tseng for the proximal gradient step. At points
that are not critical every exponent is trivial, so no minimizer has to exist.

Finite dimension is needed only for the range of `A`: `H` is any real inner product space in the
results on one function, and a Hilbert space for minima, where every function must have a
subgradient on its domain.

Not formalized: nonconvex quadratics [Li–Pong, Corollary 5.2][LiPong2018], and condition (ii) of
[Li–Pong, Corollary 5.1][LiPong2018] (`h` a conjugate of a strongly convex function on a
polyhedron).

PaperLib (`google-deepmind/formal-papers`) has the exponent `1 / 2` for quadratic functions, also
nonconvex ones, on polyhedra and on finite unions of polyhedra in finite-dimensional spaces
(`PolyhedralQuadraticKL.lean`); the `ℓ¹` term and general `h` were not found there. Its
`RestartedFastGradient.lean` proves, from Hoffman's bound, that least squares grows quadratically on
nonempty compact polyhedra, on the whole set and for a gradient method with restarts; the error
bound here is local, without compactness, and for general `h` and `P`. Nothing is adapted from it.
Mathlib has no Kurdyka–Łojasiewicz inequality.

## References

* [G. Li, T. K. Pong, *Calculus of the exponent of Kurdyka–Łojasiewicz inequality and its
  applications to linear convergence of first-order methods*][LiPong2018], Found. Comput. Math. 18
  (2018), 1199–1232; results are cited with the numbers of arXiv:1602.02915v6.

## Tags

Kurdyka–Łojasiewicz exponent, polyhedral function, Hoffman bound, error bound, local strong
convexity, lasso, logistic regression, quadratic program
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Locally strongly convex functions -/

section LocallyStrongConvex

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {h : K → EReal}

/-- `h : K → [-∞, ∞]` is convex and **locally strongly convex on its domain**: every point `w` with
`h w < ⊤` has a neighbourhood on which `h` is real valued and strongly convex, with a modulus that
may depend on `w`. In particular the domain is open
(`ConvexAnalysis.IsLocallyStrongConvexFun.isOpen_effectiveDomain`), so a constraint is not part of
`h`: in `h (A x) + P x`, polyhedral constraints belong in `P`. Examples are strongly convex real
functions (`ConvexAnalysis.isLocallyStrongConvexFun_coe_of_strongConvexOn`), functions that are
strongly convex on every ball (`ConvexAnalysis.isLocallyStrongConvexFun_coe`), such as the
exponential function and the logistic loss
(`ConvexAnalysis.isLocallyStrongConvexFun_coe_of_deriv2_pos`), and separable sums of such functions
(`ConvexAnalysis.isLocallyStrongConvexFun_sum_piLp`). This is what the proofs need of condition (i)
of [Li–Pong, Corollary 5.1][LiPong2018], strong convexity on compact convex subsets of an open
domain. -/
structure IsLocallyStrongConvexFun (h : K → EReal) : Prop where
  /-- `h` is convex. -/
  convexFun : ConvexFun h
  /-- Near every point of its domain, `h` is a strongly convex real function. -/
  exists_strongConvexOn : ∀ w ∈ effectiveDomain h, ∃ U ∈ 𝓝 w, ∃ μ > 0, ∃ h₀ : K → ℝ,
    StrongConvexOn U μ h₀ ∧ ∀ y ∈ U, h y = h₀ y

/-- A locally strongly convex function never takes the value `⊥`. -/
theorem IsLocallyStrongConvexFun.bot_lt (hh : IsLocallyStrongConvexFun h) (w : K) : ⊥ < h w := by
  by_contra h0
  rw [not_bot_lt_iff] at h0
  obtain ⟨U, hU, -, -, h₀, -, hU₀⟩ := hh.exists_strongConvexOn w (by simp [h0])
  exact absurd (h0.symm.trans (hU₀ w (mem_of_mem_nhds hU))) (by simp)

/-- The effective domain of a locally strongly convex function is open. -/
theorem IsLocallyStrongConvexFun.isOpen_effectiveDomain (hh : IsLocallyStrongConvexFun h) :
    IsOpen (effectiveDomain h) := by
  refine isOpen_iff_mem_nhds.2 fun w hw ↦ ?_
  obtain ⟨U, hU, -, -, h₀, -, hU₀⟩ := hh.exists_strongConvexOn w hw
  filter_upwards [hU] with y hy
  rw [mem_effectiveDomain, hU₀ y hy]
  exact EReal.coe_lt_top _

/-- A real convex function that is strongly convex on every ball around `0`, with a modulus that
depends on the ball, is locally strongly convex. -/
theorem isLocallyStrongConvexFun_coe {h : K → ℝ} (hh : ConvexOn ℝ univ h)
    (hs : ∀ r > 0, ∃ μ > 0, StrongConvexOn (ball 0 r) μ h) :
    IsLocallyStrongConvexFun fun y ↦ (h y : EReal) := by
  refine ⟨convexFun_coe_iff.2 hh, fun w _ ↦ ?_⟩
  obtain ⟨μ, hμ, hμ'⟩ := hs (‖w‖ + 1) (by positivity)
  exact ⟨ball 0 (‖w‖ + 1), isOpen_ball.mem_nhds (by simp), μ, hμ, h, hμ', fun _ _ ↦ rfl⟩

/-- A strongly convex real function is locally strongly convex. -/
theorem isLocallyStrongConvexFun_coe_of_strongConvexOn {h : K → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hh : StrongConvexOn univ μ h) : IsLocallyStrongConvexFun fun y ↦ (h y : EReal) :=
  ⟨convexFun_coe_iff.2 (hh.convexOn fun r ↦ by positivity), fun _ _ ↦
    ⟨univ, univ_mem, μ, hμ, h, hh, fun _ _ ↦ rfl⟩⟩

/-- The composition of a locally strongly convex function with a linear isometry, for example its
restriction to a subspace, is locally strongly convex. -/
theorem IsLocallyStrongConvexFun.comp_linearIsometry {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hh : IsLocallyStrongConvexFun h) (e : G →ₗᵢ[ℝ] K) :
    IsLocallyStrongConvexFun fun y ↦ h (e y) := by
  refine ⟨hh.convexFun.comp_linearMap e.toLinearMap, fun w hw ↦ ?_⟩
  obtain ⟨U, hU, μ, hμ, h₀, hh₀, hU₀⟩ := hh.exists_strongConvexOn (e w) hw
  refine ⟨e ⁻¹' U, e.continuous.continuousAt hU, μ, hμ, fun y ↦ h₀ (e y),
    ⟨hh₀.1.linear_preimage e.toLinearMap, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun y hy ↦ hU₀ _ hy⟩
  have := hh₀.2 hx hy ha hb hab
  rwa [← map_smul, ← map_smul, ← map_add, ← map_sub, e.norm_map] at this

/-- **A second derivative criterion**: a real function with a gradient `h'` and a derivative `D y`
of `h'`, whose Hessian is bounded below by a positive constant on every ball, is locally strongly
convex. -/
theorem isLocallyStrongConvexFun_coe_of_hessian {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {h : K → ℝ} {h' : K → K} {D : K → K →L[ℝ] K}
    (hh : ∀ y, HasGradientAt h (h' y) y) (hD : ∀ y, HasFDerivAt h' (D y) y)
    (hs : ∀ r > 0, ∃ μ > 0, ∀ y ∈ ball (0 : K) r, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪D y v, v⟫_ℝ) :
    IsLocallyStrongConvexFun fun y ↦ (h y : EReal) := by
  refine isLocallyStrongConvexFun_coe (strongConvexOn_zero.1 (strongConvexOn_of_hessian convex_univ
    (fun y _ ↦ hh y) (fun y _ ↦ hD y) fun y _ v ↦ ?_)) fun r hr ↦ ?_
  · obtain ⟨μ, hμ, h1⟩ := hs (‖y‖ + 1) (by positivity)
    exact le_trans (by rw [zero_mul]; positivity) (h1 y (by simp) v)
  · obtain ⟨μ, hμ, h1⟩ := hs r hr
    exact ⟨μ, hμ, strongConvexOn_of_hessian (convex_ball 0 r) (fun y _ ↦ hh y) (fun y _ ↦ hD y) h1⟩

/-- A real function on `ℝ` with a continuous, positive second derivative is locally strongly convex;
for example the exponential function and the logistic loss, which are not strongly convex. -/
theorem isLocallyStrongConvexFun_coe_of_deriv2_pos {h h' h'' : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : ∀ t, HasDerivAt h' (h'' t) t) (hc : Continuous h'')
    (hpos : ∀ t, 0 < h'' t) : IsLocallyStrongConvexFun fun t ↦ (h t : EReal) := by
  refine isLocallyStrongConvexFun_coe_of_hessian (fun t ↦ (hh t).hasGradientAt')
    (fun t ↦ (hh' t).hasFDerivAt) fun r hr ↦ ?_
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : ℝ) r).exists_isMinOn
    ⟨0, mem_closedBall_self hr.le⟩ hc.continuousOn
  refine ⟨h'' t, hpos t, fun y hy v ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (isMinOn_iff.1 ht y (ball_subset_closedBall hy))
    (sq_nonneg v)
  simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h1

/-- **A separable sum of locally strongly convex functions is locally strongly convex**:
`x ↦ ∑ i, h i (x i)` on the Hilbert product. The loss of a regression problem with finitely many
data points has this form. -/
theorem isLocallyStrongConvexFun_sum_piLp {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] {h : ∀ i, E i → EReal}
    (hh : ∀ i, IsLocallyStrongConvexFun (h i)) :
    IsLocallyStrongConvexFun fun x : PiLp 2 E ↦ ∑ i, h i (x i) := by
  refine ⟨convexFun_sum_piLp (fun i ↦ (hh i).convexFun) fun i ↦ (hh i).bot_lt, fun w hw ↦ ?_⟩
  rw [mem_effectiveDomain_sum_piLp_iff fun i ↦ (hh i).bot_lt] at hw
  choose U hU μ hμ h₀ hh₀ hU₀ using fun i ↦ (hh i).exists_strongConvexOn (w i) (hw i)
  obtain ⟨ν, hν, hνμ⟩ : ∃ ν > 0, ∀ i, ν ≤ μ i := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min μ
      exact ⟨μ i, hμ i, hi⟩
  refine ⟨{x | ∀ i, x i ∈ U i}, eventually_all.2 fun i ↦
    ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.tendsto w).eventually (hU i), ν, hν,
    fun x ↦ ∑ i, h₀ i (x i), ⟨fun x hx y hy a b ha hb hab i ↦ (hh₀ i).1 (hx i) (hy i) ha hb hab,
    fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have h1 : ∀ i, h₀ i (a • x i + b • y i) ≤ a * h₀ i (x i) + b * h₀ i (y i) -
        a * b * (ν / 2 * ‖x i - y i‖ ^ 2) := fun i ↦ by
      refine ((hh₀ i).2 (hx i) (hy i) ha hb hab).trans ?_
      simp only [smul_eq_mul]
      gcongr
      exact hνμ i
    refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq ?_
    simp only [PiLp.norm_sq_eq_of_L2, smul_eq_mul, PiLp.sub_apply, Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  · rw [EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ hU₀ i _ (hx i)

end LocallyStrongConvex

/-! ### The exponent `1 / 2` -/

section Exponent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {h : K → EReal} {P : H → EReal} {z : H}

/-- **The error bound behind the exponent `1 / 2`**: near a minimizer `z` of `F x = h (A x) + P x`,
with `P` polyhedral and `h` strongly convex near `A z`, `dist (x, [F ≤ F z]) ≤ c √(F x - F z)`.
Strong convexity bounds `‖A x - A z‖²` by a multiple of `F x - F z`, so `x` violates the linear
system `A y = A z`, `P y ≤ P z`, whose solutions are minimizers, by a multiple of `√(F x - F z)`;
Hoffman's bound `ConvexAnalysis.exists_hoffman_of_eq` gives the distance. -/
theorem exists_infDist_le_mul_rpow_of_isPolyhedralFun [FiniteDimensional ℝ K]
    (hP : IsPolyhedralFun P) (A : H →L[ℝ] K)
    {U : Set K} (hU : U ∈ 𝓝 (A z)) {h₀ : K → ℝ} {μ : ℝ} (hμ : 0 < μ) (hh₀ : StrongConvexOn U μ h₀)
    (hU₀ : ∀ y ∈ U, h y = h₀ y) (hz : IsMinOn (fun x ↦ h (A x) + P x) univ z) (hPz : P z < ⊤) :
    ∃ c > 0, ∀ᶠ x in 𝓝 z, h (A z) + P z < h (A x) + P x →
      h (A x) + P x < h (A z) + P z + ((1 : ℝ) : EReal) →
        infDist x {y | h (A y) + P y ≤ h (A z) + P z} ≤
          c * ((h (A x) + P x).toReal - (h (A z) + P z).toReal) ^ (1 / 2 : ℝ) := by
  have hPb := hP.bot_lt
  have hPc := hP.convexFun
  obtain ⟨m, n, a, b, c, d, hab⟩ := hP
  -- a Lipschitz constant of `h₀` near `A z`
  obtain ⟨L, V, hV, hL⟩ := (hh₀.convexOn (by intro r; positivity)).locallyLipschitzOn_interior
    (mem_interior_iff_mem_nhds.2 hU)
  rw [nhdsWithin_eq_nhds.2 (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU))] at hV
  have hAz : A z ∈ U := mem_of_mem_nhds hU
  -- Hoffman's bound for `A y = A z`, `P y ≤ P z`
  set e := stdOrthonormalBasis ℝ K
  obtain ⟨κ, hκ, hH⟩ := exists_hoffman_of_eq
    (Sum.elim (fun i ↦ (a i : H →ₗ[ℝ] ℝ)) fun j ↦ (c j : H →ₗ[ℝ] ℝ))
    (fun j ↦ (innerₗ K (e j)) ∘ₗ (A : H →ₗ[ℝ] K))
  obtain ⟨p, hp⟩ : ∃ p : ℝ, P z = p := ⟨_, (EReal.coe_toReal hPz.ne (hPb z).ne').symm⟩
  have hFz : h (A z) + P z = ((h₀ (A z) + p : ℝ) : EReal) := by
    rw [hU₀ _ hAz, hp, EReal.coe_add]
  have hpz := (hab z p).1 hp.le
  set D := 1 + (L + 1) * (2 / √μ) with hD
  have hμs : 0 < √μ := Real.sqrt_pos.2 hμ
  have hD0 : 0 < D := by positivity
  refine ⟨κ * D, by positivity, ?_⟩
  filter_upwards [A.continuous.continuousAt.eventually hU, A.continuous.continuousAt.eventually hV]
    with x hxU hxV h1 h2
  have hxU : A x ∈ U := hxU
  have hPx : P x < ⊤ := by
    by_contra h0
    rw [not_lt_top_iff.1 h0, hU₀ _ hxU, EReal.coe_add_top, hFz, ← EReal.coe_add] at h2
    exact absurd h2 (by simp)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, P x = q := ⟨_, (EReal.coe_toReal hPx.ne (hPb x).ne').symm⟩
  have hFx : h (A x) + P x = ((h₀ (A x) + q : ℝ) : EReal) := by
    rw [hU₀ _ hxU, hq, EReal.coe_add]
  rw [hFz, hFx, EReal.coe_lt_coe_iff] at h1
  rw [hFz, hFx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h2
  rw [hFz, hFx, EReal.toReal_coe, EReal.toReal_coe]
  set s := h₀ (A x) + q - (h₀ (A z) + p) with hs
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  -- strong convexity at the midpoint of `x` and `z`
  have h3 : μ / 4 * ‖A x - A z‖ ^ 2 ≤ s := by
    have := StrongConvexOn.mul_norm_sub_sq_le_of_midpoint hh₀ hPc (A : H →ₗ[ℝ] K) hxU hAz hq.le
      hp.le (s := h₀ (A z) + p) fun r hr ↦ by
        have hmin := (isMinOn_iff.1 hz ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z) (mem_univ _)).trans
          (add_le_add_right hr _)
        have hmU : A ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z) ∈ U := by
          rw [map_add, map_smul, map_smul]
          exact hh₀.1 hxU hAz (by norm_num) (by norm_num) (by norm_num)
        rwa [hFz, hU₀ _ hmU, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    exact this.trans_eq (by rw [hs, ContinuousLinearMap.coe_coe, sub_self, add_zero])
  set ρ := s ^ (1 / 2 : ℝ) with hρ
  have hρ2 : ρ ^ 2 = s := by rw [hρ, ← Real.sqrt_eq_rpow, Real.sq_sqrt hs0.le]
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hs0.le _
  have hρ1 : s ≤ ρ := by nlinarith
  have h4 : ‖A x - A z‖ ≤ 2 / √μ * ρ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, div_pow, Real.sq_sqrt hμ.le, hρ2]
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  have h5 : |h₀ (A x) - h₀ (A z)| ≤ L * ‖A x - A z‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul _ hxV _ (mem_of_mem_nhds hV)
  have h6 : q - p ≤ D * ρ := by
    have := neg_le_of_abs_le h5
    have h7 : (L : ℝ) * ‖A x - A z‖ ≤ (L + 1) * (2 / √μ * ρ) := by gcongr; linarith
    rw [hD]
    linarith
  have h8 : ‖A x - A z‖ ≤ D * ρ := by
    have : 1 * (2 / √μ * ρ) ≤ (L + 1) * (2 / √μ * ρ) := by gcongr; linarith [L.coe_nonneg]
    rw [hD]
    linarith
  have hqx := (hab x q).1 hq.le
  obtain ⟨y, hy, hy', hxy⟩ := hH (Sum.elim (fun i ↦ b i + p) d) (fun j ↦ ⟪e j, A z⟫_ℝ)
    ⟨z, by
      rintro (i | j)
      · have := hpz.1 i
        simp only [Sum.elim_inl, ContinuousLinearMap.coe_coe]
        linarith
      · exact hpz.2 j, fun j ↦ rfl⟩ x (D * ρ) (by positivity) (by
      rintro (i | j)
      · have := hqx.1 i
        simp only [Sum.elim_inl, ContinuousLinearMap.coe_coe]
        linarith
      · have := hqx.2 j
        simp only [Sum.elim_inr, ContinuousLinearMap.coe_coe]
        nlinarith) fun j ↦ by
      change |⟪e j, A x⟫_ℝ - ⟪e j, A z⟫_ℝ| ≤ _
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [e.norm_eq_one, one_mul]
      exact h8
  have hAy : A y = A z := e.repr.injective (by
    ext j
    rw [e.repr_apply_apply, e.repr_apply_apply]
    exact hy' j)
  have hPy : P y ≤ p := (hab y p).2 ⟨fun i ↦ by
    have := hy (.inl i)
    simp only [Sum.elim_inl, ContinuousLinearMap.coe_coe] at this
    linarith, fun j ↦ hy (.inr j)⟩
  refine (infDist_le_dist_of_mem (show y ∈ {y | h (A y) + P y ≤ _} from ?_)).trans
    (by rw [dist_eq_norm, mul_assoc]; exact hxy)
  change h (A y) + P y ≤ _
  rw [hAy, hU₀ _ hAz, EReal.coe_add]
  exact add_le_add_right hPy _

/-- **The exponent `1 / 2` for `h (A x) + P x` at one point**, with `P` polyhedral, `A` linear and
`h` convex: it is enough that `h` agrees near `A z` with a real function that is strongly convex
there, and that `z ∈ dom ∂_L`. The space `H` may have infinite dimension, only that of the values of
`A` is finite. See `ConvexAnalysis.IsPolyhedralFun.hasKLExponent_comp_add`. -/
theorem IsPolyhedralFun.hasKLExponentAt_comp_add [FiniteDimensional ℝ K]
    (hP : IsPolyhedralFun P) (A : H →L[ℝ] K) (hh : ConvexFun h) {U : Set K} (hU : U ∈ 𝓝 (A z))
    {h₀ : K → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hh₀ : StrongConvexOn U μ h₀) (hU₀ : ∀ y ∈ U, h y = h₀ y)
    (hz : (limitingSubdifferential (fun x ↦ h (A x) + P x) z).Nonempty) :
    HasKLExponentAt (fun x ↦ h (A x) + P x) z (1 / 2) := by
  have hF : ConvexFun fun x ↦ h (A x) + P x :=
    ConvexFun.add_of_bot_lt_right (hh.comp_linearMap (A : H →ₗ[ℝ] K)) hP.convexFun hP.bot_lt
  by_cases hcr : IsCriticalPoint (fun x ↦ h (A x) + P x) z
  · have hmin := hF.isCriticalPoint_iff.1 hcr
    have hPz : P z < ⊤ := by
      by_contra h0
      have := hmin.mem_effectiveDomain
      rw [mem_effectiveDomain, not_lt_top_iff.1 h0, hU₀ _ (mem_of_mem_nhds hU)] at this
      exact absurd this (by simp)
    obtain ⟨c, hc, h1⟩ := exists_infDist_le_mul_rpow_of_isPolyhedralFun hP A hU hμ hh₀ hU₀
      (isMinOn_iff.2 fun y _ ↦ by simpa using hmin.le y) hPz
    refine ⟨c, hF.hasKLExponentAtWith_of_errorBound hz hc one_pos ?_⟩
    convert h1 using 6
    norm_num
  · exact hasKLExponentAt_of_not_isCriticalPoint hz hcr (by norm_num)

/-- **Convex functions `h (A x) + P x` with polyhedral `P` have the exponent `1 / 2`**, special case
of [Li–Pong, Corollary 5.1 (i)][LiPong2018] (one function): `h` is convex and locally strongly
convex on its domain, `A` is a continuous linear map with finite-dimensional range. The reference
assumes `h` twice continuously differentiable and lower semicontinuous on an open domain, and works
in `ℝⁿ`; `H` may be any real inner product space here, and `h` need not be lower semicontinuous. The
function `x ↦ h (A x) + P x` need not be strongly convex, and its minimizers need not be unique. -/
theorem IsPolyhedralFun.hasKLExponent_comp_add (hP : IsPolyhedralFun P)
    (hh : IsLocallyStrongConvexFun h) (A : H →L[ℝ] K) [FiniteDimensional ℝ A.range] :
    HasKLExponent (fun x ↦ h (A x) + P x) (1 / 2) := fun z hz ↦ by
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
  have hd : A z ∈ effectiveDomain h := ((EReal.add_ne_top_iff_ne_top₂ (hh.bot_lt _).ne'
    (hP.bot_lt z).ne').1 (hr ▸ EReal.coe_ne_top r)).1.lt_top
  have hh' := hh.comp_linearIsometry A.range.subtypeₗᵢ
  obtain ⟨U, hU, μ, hμ, h₀, hh₀, hU₀⟩ := hh'.exists_strongConvexOn (A.rangeRestrict z) hd
  exact hP.hasKLExponentAt_comp_add A.rangeRestrict hh'.convexFun hU hμ hh₀ hU₀ hz

/-- `h (A x) + P x` has a subgradient at every point of its domain, for polyhedral `P`, locally
strongly convex `h` and a continuous linear map `A` with finite-dimensional range. -/
theorem IsPolyhedralFun.nonempty_subdifferential_comp_add [CompleteSpace H]
    (hP : IsPolyhedralFun P) (hh : IsLocallyStrongConvexFun h) (A : H →L[ℝ] K)
    [FiniteDimensional ℝ A.range] (hz : h (A z) + P z < ⊤) :
    (subdifferential (fun x ↦ h (A x) + P x) z).Nonempty := by
  obtain ⟨hd, hPz⟩ := (EReal.add_ne_top_iff_ne_top₂ (hh.bot_lt _).ne' (hP.bot_lt z).ne').1 hz.ne
  have hh' := hh.comp_linearIsometry A.range.subtypeₗᵢ
  obtain ⟨v, hv⟩ := hP.nonempty_subdifferential hPz.lt_top
  obtain ⟨w, hw⟩ := hh'.convexFun.nonempty_subdifferential_of_mem_interior
    (x := A.rangeRestrict z) (by rw [hh'.isOpen_effectiveDomain.interior_eq]; exact hd.lt_top)
    (hh'.bot_lt _)
  exact ⟨_, (HasSubgradientAt.comp_continuousLinearMap A.rangeRestrict hw).add hv⟩

/-- **Minima of finitely many functions `h i (A i x) + P i x` have the exponent `1 / 2`**
[Li–Pong, Corollary 5.1 (i)][LiPong2018], with polyhedral `P i`, lower semicontinuous, locally
strongly convex `h i` and continuous linear maps `A i` with finite-dimensional range on a Hilbert
space. The reference has the same `h` and `A` for all `i`, a twice continuously differentiable `h`
and a minimum that is continuous on the domain of its subdifferential. Lower semicontinuity of `h i`
is needed here, unlike for one function (`ConvexAnalysis.IsPolyhedralFun.hasKLExponent_comp_add`):
an inactive function must not fall below the minimum near a point. -/
theorem hasKLExponent_iInf_comp_add [CompleteSpace H] {ι : Type*} [Finite ι] {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)] {h : ∀ i, K i → EReal}
    {P : ι → H → EReal} (hh : ∀ i, IsLocallyStrongConvexFun (h i))
    (hlsc : ∀ i, LowerSemicontinuous (h i)) (hP : ∀ i, IsPolyhedralFun (P i))
    (A : ∀ i, H →L[ℝ] K i) [∀ i, FiniteDimensional ℝ (A i).range] :
    HasKLExponent (fun x ↦ ⨅ i, h i (A i x) + P i x) (1 / 2) := by
  refine .iInf (F := fun i x ↦ h i (A i x) + P i x) (fun i ↦ ?_) (fun i x _ hx ↦ ?_)
    fun i ↦ (hP i).hasKLExponent_comp_add (hh i) (A i)
  · exact LowerSemicontinuous.add_ereal ((hlsc i).comp (A i).continuous)
      (hP i).lowerSemicontinuous
  · have hF : ConvexFun fun x ↦ h i (A i x) + P i x := ConvexFun.add_of_bot_lt_right
      ((hh i).convexFun.comp_linearMap (A i : H →ₗ[ℝ] K i)) (hP i).convexFun (hP i).bot_lt
    rw [hF.limitingSubdifferential_eq]
    exact (hP i).nonempty_subdifferential_comp_add (hh i) (A i) hx

/-! ### Least squares and convex quadratics -/

section LeastSquares

variable [CompleteSpace K]

/-- `‖y - b‖² / 2` is `1`-strongly convex. -/
theorem strongConvexOn_univ_norm_sub_sq_div_two (b : K) :
    StrongConvexOn univ 1 fun y ↦ ‖y - b‖ ^ 2 / 2 :=
  strongConvexOn_norm_sub_sq_div_two (ContinuousLinearMap.id ℝ K) b fun v ↦ by simp

/-- **Least squares plus a polyhedral function has the exponent `1 / 2`**: `‖A x - b‖² / 2 + P x`,
for example with `P = μ ‖·‖₁` or the indicator of a polyhedron, for every linear map `A` with
finite-dimensional range, injective or not. -/
theorem IsPolyhedralFun.hasKLExponent_leastSquares_add (hP : IsPolyhedralFun P) (A : H →L[ℝ] K)
    [FiniteDimensional ℝ A.range] (b : K) :
    HasKLExponent (fun x ↦ ((‖A x - b‖ ^ 2 / 2 : ℝ) : EReal) + P x) (1 / 2) :=
  hP.hasKLExponent_comp_add (h := fun y ↦ ((‖y - b‖ ^ 2 / 2 : ℝ) : EReal))
    (isLocallyStrongConvexFun_coe_of_strongConvexOn one_pos
      (strongConvexOn_univ_norm_sub_sq_div_two b)) A

/-- **Existence of minimizers for `h (A x) + P x`** with a strongly convex real `h` and a polyhedral
`P`: if the function is bounded below and somewhere finite, it has a minimizer, although it need not
be coercive. The values `A x` have to lie in a finite-dimensional space, `H` may be any normed
space. The partial minimum `y ↦ inf {P x | A x = y}` is polyhedral and attained
(`ConvexAnalysis.IsPolyhedralFun.iInf_image`), and `h` plus this function is strongly convex. -/
theorem IsPolyhedralFun.exists_isMinOn_comp_add {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : H → EReal} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] (hP : IsPolyhedralFun P) (A : H →L[ℝ] K) {h : K → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hh : StrongConvexOn univ μ h) (hne : ∃ x, P x < ⊤) {m : ℝ}
    (hm : ∀ x, (m : EReal) ≤ (h (A x) : EReal) + P x) :
    ∃ w, P w < ⊤ ∧ IsMinOn (fun x ↦ (h (A x) : EReal) + P x) univ w := by
  -- the partial minimum of `P` on the fibres of `A` is polyhedral
  set Q : K → EReal := fun y ↦ ⨅ (x) (_ : (A : H →ₗ[ℝ] K) x = y), P x with hQdef
  have hbot : ∀ y, Q y ≠ ⊥ := fun y ↦ ((EReal.bot_lt_coe (m - h y)).trans_le <| le_iInf₂ <| by
    rintro x rfl
    rw [EReal.coe_sub]
    exact EReal.sub_le_of_le_add' (hm x)).ne'
  have hQle : ∀ x, Q (A x) ≤ P x := fun x ↦
    iInf₂_le (f := fun z (_ : (A : H →ₗ[ℝ] K) z = A x) ↦ P z) x rfl
  obtain ⟨x₀, hx₀⟩ := hne
  have hQ : IsPolyhedralFun Q :=
    hP.iInf_image (A : H →ₗ[ℝ] K) (hbot (A x₀)) ((hQle x₀).trans_lt hx₀).ne
  have hhc : Continuous h := continuousOn_univ.1
    ((hh.convexOn (by intro r; positivity)).continuousOn isOpen_univ)
  have hx₀' : (h (A x₀) : EReal) + Q (A x₀) < ⊤ :=
    EReal.add_lt_top (EReal.coe_ne_top _) ((hQle x₀).trans_lt hx₀).ne
  obtain ⟨y, hy, -⟩ := ((strongConvexFun_coe_iff.2 hh).add_convexFun hQ.convexFun
    (fun _ ↦ EReal.bot_lt_coe _) hQ.bot_lt).existsUnique_isMinOn hμ
    (LowerSemicontinuous.add_ereal (Continuous.lowerSemicontinuous_coe hhc)
      hQ.lowerSemicontinuous)
    ⟨fun x ↦ EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, hQ.bot_lt x⟩,
      A x₀, hx₀'⟩
  have hyt : Q y < ⊤ := lt_top_iff_ne_top.2 fun hy' ↦
    ((hy (mem_univ (A x₀))).trans_lt hx₀').ne (by simp [hy'])
  obtain ⟨x, hx, -⟩ : ∃ x, ∃ (_ : (A : H →ₗ[ℝ] K) x = y), P x < ⊤ := by
    simpa only [hQdef, iInf_lt_iff] using hyt
  obtain ⟨w, hw, hPw⟩ := exists_eq_iInf_image hP.isPolyhedralSet_epigraph (A : H →ₗ[ℝ] K)
    ⟨x, hx⟩ (hbot y)
  refine ⟨w, hPw.trans_lt hyt, fun v _ ↦ ?_⟩
  have hw' : A w = y := hw
  change (h (A w) : EReal) + P w ≤ h (A v) + P v
  rw [hw', hPw]
  exact (hy (mem_univ (A v))).trans (add_le_add_right (hQle v) _)

/-- **Existence of solutions of least squares problems with a polyhedral term**: `‖A x - b‖² / 2 +
P x` has a minimizer if it is bounded below and somewhere finite, for example if `P` is the
indicator function of a nonempty polyhedron, or `P ≥ 0`. -/
theorem IsPolyhedralFun.exists_isMinOn_leastSquares_add (hP : IsPolyhedralFun P) (A : H →L[ℝ] K)
    [FiniteDimensional ℝ A.range] (b : K) (hne : ∃ x, P x < ⊤) {m : ℝ}
    (hm : ∀ x, (m : EReal) ≤ ((‖A x - b‖ ^ 2 / 2 : ℝ) : EReal) + P x) :
    ∃ w, P w < ⊤ ∧ IsMinOn (fun x ↦ ((‖A x - b‖ ^ 2 / 2 : ℝ) : EReal) + P x) univ w :=
  hP.exists_isMinOn_comp_add A.rangeRestrict (h := fun w ↦ ‖(w : K) - b‖ ^ 2 / 2) one_pos
    (strongConvexOn_norm_sub_sq_div_two A.range.subtypeL b fun v ↦ by simp) hne hm

omit [CompleteSpace K] in
/-- A positive operator `Q` in finite dimension is `A† A` for a linear map `A` into some `ℝᵐ`, in
the form `‖A x‖² = ⟪Q x, x⟫`. -/
theorem exists_norm_sq_eq_inner_of_isPositive [FiniteDimensional ℝ H] {Q : H →L[ℝ] H}
    (hQ : Q.IsPositive) :
    ∃ (m : ℕ) (A : H →L[ℝ] EuclideanSpace ℝ (Fin m)), ∀ x, ‖A x‖ ^ 2 = ⟪Q x, x⟫_ℝ := by
  obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1 hQ
  refine ⟨m, LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap
    ∘ₗ LinearMap.pi fun i ↦ innerₗ H (u i)), fun x ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [_root_.sum_apply, sum_inner, InnerProductSpace.rankOne_apply,
    real_inner_smul_left, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ ↦ sq ⟪u i, x⟫_ℝ

/-- **A convex quadratic plus a polyhedral function has the exponent `1 / 2`**, special case of
[Li–Pong, Corollary 5.2][LiPong2018] (which also has nonconvex quadratics): `⟪Q x, x⟫ / 2 + P x` for
positive semidefinite `Q`. A linear term is part of `P`. With the indicator of a polyhedron this is
the convex quadratic program. -/
theorem IsPolyhedralFun.hasKLExponent_quadratic_add [FiniteDimensional ℝ H]
    (hP : IsPolyhedralFun P) {Q : H →L[ℝ] H} (hQ : Q.IsPositive) :
    HasKLExponent (fun x ↦ ((⟪Q x, x⟫_ℝ / 2 : ℝ) : EReal) + P x) (1 / 2) := by
  obtain ⟨m, A, hA⟩ := exists_norm_sq_eq_inner_of_isPositive hQ
  simpa only [sub_zero, hA] using hP.hasKLExponent_leastSquares_add A 0

/-- **A convex quadratic program that is feasible and bounded below has a solution**:
`⟪Q x, x⟫ / 2 + P x` with positive semidefinite `Q` and polyhedral `P`, where a linear term is part
of `P`. This is the convex case of the theorem of Frank and Wolfe. -/
theorem IsPolyhedralFun.exists_isMinOn_quadratic_add [FiniteDimensional ℝ H]
    (hP : IsPolyhedralFun P) {Q : H →L[ℝ] H} (hQ : Q.IsPositive) (hne : ∃ x, P x < ⊤) {m : ℝ}
    (hm : ∀ x, (m : EReal) ≤ ((⟪Q x, x⟫_ℝ / 2 : ℝ) : EReal) + P x) :
    ∃ w, P w < ⊤ ∧ IsMinOn (fun x ↦ ((⟪Q x, x⟫_ℝ / 2 : ℝ) : EReal) + P x) univ w := by
  obtain ⟨n, A, hA⟩ := exists_norm_sq_eq_inner_of_isPositive hQ
  simpa only [sub_zero, hA] using hP.exists_isMinOn_leastSquares_add A 0 hne (m := m)
    (by simpa only [sub_zero, hA] using hm)

/-- **Minima of finitely many convex quadratics plus polyhedral functions have the exponent
`1 / 2`**, special case of [Li–Pong, Corollary 5.2][LiPong2018]: there the quadratics may be
nonconvex, but the minimum has to be continuous on the domain of its subdifferential. -/
theorem hasKLExponent_iInf_quadratic_add [FiniteDimensional ℝ H] {ι : Type*} [Finite ι]
    {P : ι → H → EReal} (hP : ∀ i, IsPolyhedralFun (P i)) {Q : ι → H →L[ℝ] H}
    (hQ : ∀ i, (Q i).IsPositive) :
    HasKLExponent (fun x ↦ ⨅ i, ((⟪Q i x, x⟫_ℝ / 2 : ℝ) : EReal) + P i x) (1 / 2) := by
  choose m A hA using fun i ↦ exists_norm_sq_eq_inner_of_isPositive (hQ i)
  have h := hasKLExponent_iInf_comp_add (P := P)
    (h := fun i (y : EuclideanSpace ℝ (Fin (m i))) ↦ ((‖y - 0‖ ^ 2 / 2 : ℝ) : EReal))
    (fun i ↦ isLocallyStrongConvexFun_coe_of_strongConvexOn one_pos
      (strongConvexOn_univ_norm_sub_sq_div_two 0))
    (fun i ↦ (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous) hP A
  simpa only [sub_zero, hA] using h

end LeastSquares

end Exponent

end ConvexAnalysis
