/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.IterateConvergence
public import ConvexAnalysis.KLPolyhedral
public import ConvexAnalysis.KLRates
public import ConvexAnalysis.Polar

/-!
# Linear convergence of the proximal gradient method without strong convexity

If `f + g` is convex and has the Kurdyka–Łojasiewicz exponent `1 / 2` at its minimizers, the
proximal gradient method converges linearly. This applies to `h (A x) + P x` with a polyhedral `P`
and a locally strongly convex `h` (`KLPolyhedral.lean`), for every linear map `A`. For the lasso,
nonnegative least squares and least squares on a polyhedron the hypotheses are only on the data and
the step, since a minimizer exists.

## Main statements

* `ConvexAnalysis.forwardBackward_exists_forall_le_pow`: **linear convergence of the proximal
  gradient method** for convex functions whose sum has the exponent `1 / 2` at its minimizers.
* `ConvexAnalysis.IsPolyhedralFun.exists_forall_le_pow_comp_add`: **the problems `h (A x) + P x`**,
  for example logistic regression with an `ℓ¹` term, if there is a minimizer;
  `ConvexAnalysis.IsPolyhedralFun.leastSquares_exists_forall_le_pow` for least squares plus a
  polyhedral function, if the sum is bounded below.
* `ConvexAnalysis.projectedGradient_leastSquares_exists_forall_le_pow` and
  `ConvexAnalysis.nonnegLeastSquares_exists_forall_le_pow`: **the projected gradient method for
  least squares on a nonempty polyhedron and for nonnegative least squares**.
* `ConvexAnalysis.ista_exists_forall_le_pow`: **linear convergence of ISTA for the lasso**, variant
  of [Bolte et al., Theorem 25][BolteNguyenPeypouquetSuter2017].

## Implementation notes

In all results the iterates converge with `C q ^ k` and the values with `C q ^ (2 k)`, for one
`q < 1`. The constants are not explicit: the exponent holds with a constant near each minimizer, and
the limit depends on the starting point. Finite dimension gives convergence of the iterates in norm;
the descent estimates `ConvexAnalysis.forwardBackward_isDescentSeqTo` hold in Hilbert spaces.

Not formalized: the explicit constants and variable steps of [BolteNguyenPeypouquetSuter2017].

PaperLib (`google-deepmind/formal-papers`, commit a83cc06) has the projected gradient method for
convex quadratic functions `⟪Q x, x⟫ / 2 - ⟪r, x⟫` on a nonempty polyhedron in finite dimension
(`Optimization/FirstOrder/PolyhedralQuadraticPGD.lean`). For steps `α > 0` with `α ‖Q‖ < 2`, and if
a minimizer exists, the distance of the values to the minimum is at most `q ^ k` times the initial
one for a start in the polyhedron (`exists_polyhedralQuad_qlinear_obj`), and the iterates from any
start converge to a minimizer with `C q ^ k` (`exists_mem_polyhedralQuadOptSet_rlinear`). It also
shows that the method can diverge for larger steps. Here the function is `h (A x) + P x` with a
locally strongly convex `h` and any polyhedral `P`, so that the lasso and logistic regression are
included; with `Q = A† A` and `P` the indicator of the polyhedron minus `⟪r, ·⟫` it contains those
quadratic functions. For least squares plus `P` the existence of a minimizer is proved from a lower
bound of the values. The iterates are in finite dimension in both; here `A` may map into any Hilbert
space. The bound for the values has a constant `C` here and none there.

PaperLib also has a linear rate of an accelerated gradient method with restarts for functions with
quadratic growth on a closed convex set, with the example of least squares on compact polyhedra
(`RestartedFastGradient.lean`), and optlib the sublinear rates of the proximal gradient method for
the lasso. A linear rate of ISTA was found in neither. Nothing is adapted from them.

## References

* [J. Bolte, T. P. Nguyen, J. Peypouquet, B. W. Suter, *From error bounds to the complexity of
  first-order descent methods for convex functions*][BolteNguyenPeypouquetSuter2017], Math. Program.
  165 (2017), 471–507; results are cited with the numbers of arXiv:1510.08234v3.

## Tags

proximal gradient method, linear convergence, lasso, ISTA, nonnegative least squares, projected
gradient method, logistic regression, polyhedral function
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → ℝ} {f' : H → H}
  {g : H → EReal} {L γ : ℝ} {x : ℕ → H}

/-! ### The proximal gradient method under the exponent `1 / 2` -/

/-- The proximal gradient method for convex `f`, `g` gives descent sequences of `f + g` with
`a = 1 / γ - L / 2`, `b = 1 / γ + L` for every step `γ` with `γ L < 2`, if the iterates converge to
a minimizer; the space may have infinite dimension. Without convexity of `g`,
`ConvexAnalysis.proxGrad_isDescentSeqTo` needs `γ L < 1`. -/
theorem forwardBackward_isDescentSeqTo [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {w : H}
    (hw : IsMinOn (fun y ↦ (f y : EReal) + g y) univ w) (hxw : Tendsto x atTop (𝓝 w)) :
    IsDescentSeqTo (fun y ↦ (f y : EReal) + g y) (γ⁻¹ - L / 2) (γ⁻¹ + L) x w := by
  have hgb := hgp.bot_lt
  have hconv : ConvexFun fun y ↦ (f y : EReal) + g y :=
    ConvexFun.add_of_bot_lt_right (convexFun_coe_iff.2 hf) hg hgb
  have hprox : ∀ k, IsProxAt (fun y ↦ (γ : EReal) * g y) (x (k + 1)) (x k - γ • f' (x k)) :=
    fun k ↦ by
      rw [isProxAt_const_mul_iff_hasSubgradientAt hg hgp hγ]
      exact (hg.prox_const_mul_eq_iff hglsc hgp hγ).1 (hx k).symm
  have h2 := proxGrad_exists_norm_le (γ := fun _ ↦ γ) hf' hL hγ (fun _ ↦ ⟨le_rfl, le_rfl⟩) hgb
    hgp.nonempty_effectiveDomain hprox
  refine ⟨?_, by positivity, fun k ↦ ?_, h2, id, strictMono_id, hxw, ?_⟩
  · have : 0 < γ⁻¹ * (2 - γ * L) := mul_pos (inv_pos.2 hγ) (by linarith)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hγ.ne'] at this
    linarith
  · by_cases hk : g (x k) = ⊤
    · simp only [hk, EReal.coe_add_top, le_top]
    · obtain ⟨s, hs⟩ : ∃ s : ℝ, g (x k) = s := ⟨_, (EReal.coe_toReal hk (hgb _).ne').symm⟩
      obtain ⟨r, hr, h1⟩ := proxGradStep_le_sub_norm_sq hf' hL hg hglsc hgp hγ hs
      rw [← hx k] at hr h1
      simp only [hr, hs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · -- the values converge, by the subgradient inequality at `w`
    choose W hW hWb using h2
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (f w : EReal) + g w = r := by
      obtain ⟨y, hy⟩ := hgp.nonempty_effectiveDomain
      have := (isMinOn_iff.1 hw y (mem_univ y)).trans_lt
        (EReal.add_lt_top (EReal.coe_ne_top _) hy.ne)
      exact ⟨_, (EReal.coe_toReal this.ne (by simp [(hgb w).ne'])).symm⟩
    have hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
      simpa using ((hxw.comp (tendsto_add_atTop_nat 1)).sub hxw).norm
    have hWt : Tendsto (fun k : ℕ ↦ r + ‖w - x (k + 1)‖ * ((γ⁻¹ + L) * ‖x (k + 1) - x k‖)) atTop
        (𝓝 r) := by
      have h3 : Tendsto (fun k ↦ ‖w - x (k + 1)‖) atTop (𝓝 0) := by
        simpa using ((hxw.comp (tendsto_add_atTop_nat 1)).const_sub w).norm
      simpa using (h3.mul (hstep.const_mul (γ⁻¹ + L))).const_add r
    change Tendsto (fun k ↦ (f (x k) : EReal) + g (x k)) atTop (𝓝 ((f w : EReal) + g w))
    rw [hr, ← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (r : EReal))
      tendsto_const_nhds (EReal.tendsto_coe.2 hWt)
      (fun k ↦ hr ▸ isMinOn_iff.1 hw _ (mem_univ _)) fun k ↦ ?_
    have h3 := hW k
    rw [hconv.limitingSubdifferential_eq, mem_subdifferential] at h3
    obtain ⟨t, ht⟩ := h3.exists_coe
    have h4 := (hasSubgradientAt_iff_of_eq_coe (f := fun y ↦ (f y : EReal) + g y) ht).1 h3 w
    simp only [hr, EReal.coe_le_coe_iff] at h4
    change (f (x (k + 1)) : EReal) + g (x (k + 1)) ≤ _
    rw [show (f (x (k + 1)) : EReal) + g (x (k + 1)) = t from ht, EReal.coe_le_coe_iff]
    have h5 := neg_le_of_abs_le (abs_real_inner_le_norm (w - x (k + 1)) (W k))
    have h6 := mul_le_mul_of_nonneg_left (hWb k) (norm_nonneg (w - x (k + 1)))
    linarith

/-- A geometric bound from an index `N` on is one for all indices, with another constant. -/
theorem exists_forall_le_mul_pow_of_add {u : ℕ → ℝ} {C q : ℝ} {N : ℕ} (hq : 0 < q)
    (h : ∀ k, u (N + k) ≤ C * q ^ k) : ∃ C', ∀ k, u k ≤ C' * q ^ k := by
  obtain ⟨M, hM⟩ := ((Set.finite_Iio N).image fun k ↦ u k / q ^ k).bddAbove
  refine ⟨max M (C / q ^ N), fun k ↦ ?_⟩
  have hk : 0 < q ^ k := pow_pos hq k
  rw [← div_le_iff₀ hk]
  rcases lt_or_ge k N with h1 | h1
  · exact (hM ⟨k, h1, rfl⟩).trans (le_max_left _ _)
  · refine le_max_of_le_right ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [div_le_div_iff₀ hk (pow_pos hq N), pow_add]
    calc u (N + j) * q ^ N ≤ C * q ^ j * q ^ N := by
          gcongr
          exact h j
      _ = _ := by ring

/-- **Linear convergence of the proximal gradient method** without strong convexity: let `f` be
convex with an `L`-Lipschitz gradient, `g` proper, convex and lower semicontinuous, `0 < γ` and
`γ L < 2`. If `f + g` has a minimizer, and the exponent `1 / 2` at every minimizer, then the
iterates converge to a minimizer `w` with `‖x k - w‖ ≤ C q ^ k` and
`F (x (k + 1)) ≤ F w + C q ^ (2 k)` for all `k` and some `q < 1`. The numbers `C`, `q` depend on the
starting point; the constants from some index on are those of
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow_half`. The value at `x 0` may be `⊤`, so the
bound for the values starts at `x 1`. -/
theorem forwardBackward_exists_forall_le_pow [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {xs : H}
    (hxs : IsMinOn (fun y ↦ (f y : EReal) + g y) univ xs)
    (hKL : ∀ w, IsMinOn (fun y ↦ (f y : EReal) + g y) univ w →
      HasKLExponentAt (fun y ↦ (f y : EReal) + g y) w (1 / 2)) :
    ∃ w, IsMinOn (fun y ↦ (f y : EReal) + g y) univ w ∧ ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k,
      ‖x k - w‖ ≤ C * q ^ k ∧
      (f (x (k + 1)) : EReal) + g (x (k + 1)) ≤
        (f w : EReal) + g w + ((C * q ^ (2 * k) : ℝ) : EReal) := by
  obtain ⟨w, hw, hxw⟩ := forwardBackward_exists_tendsto hf hf' hL0 hL hg hglsc hgp hγ hγL hx hxs
  obtain ⟨c, hc⟩ := hKL w hw
  have hD := forwardBackward_isDescentSeqTo hf hf' hL0 hL hg hglsc hgp hγ hγL hx hw hxw
  obtain ⟨N, hN, hN1⟩ := ((hD.eventually_forall_le_pow_half hc).and (eventually_ge_atTop 1)).exists
  set p := (1 + (γ⁻¹ - L / 2) / (c * (γ⁻¹ + L)) ^ 2)⁻¹ with hp
  have hpos : 0 < (γ⁻¹ - L / 2) / (c * (γ⁻¹ + L)) ^ 2 :=
    div_pos hD.pos_left (pow_pos (mul_pos hc.pos hD.pos_right) 2)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hq0 : 0 < √p := Real.sqrt_pos.2 hp0
  have hq1 : √p < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hsq : √p ^ 2 = p := Real.sq_sqrt hp0.le
  set F : H → EReal := fun y ↦ (f y : EReal) + g y
  obtain ⟨C₁, hC₁⟩ := exists_forall_le_mul_pow_of_add (u := fun k ↦ ‖x k - w‖) (N := N) hq0
    fun k ↦ (hN k).2
  -- the values are finite from the first step on
  have hval : ∀ k, ∃ t : ℝ, F (x (k + 1)) = t := fun k ↦
    exists_coe_of_mem_limitingSubdifferential (hD.exists_norm_le k).choose_spec.1
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hc.nonempty.choose_spec
  change F w = r at hr
  have hgap : 0 ≤ (F (x N)).toReal - (F w).toReal := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN1
    obtain ⟨t, ht⟩ := hval M
    have := isMinOn_iff.1 hw (x (M + 1)) (mem_univ _)
    change F w ≤ F (x (M + 1)) at this
    rw [hr, ht, EReal.coe_le_coe_iff] at this
    rw [ht, hr, EReal.toReal_coe, EReal.toReal_coe]
    linarith
  obtain ⟨C₂, hC₂⟩ := exists_forall_le_mul_pow_of_add
    (u := fun k ↦ (F (x k)).toReal - (F w).toReal) (N := N) hp0 fun k ↦
      (hN k).1.trans_eq (mul_comm _ _)
  refine ⟨w, hw, max C₁ (C₂ * p), √p, ⟨hq0, hq1⟩, fun k ↦
    ⟨(hC₁ k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩⟩
  obtain ⟨t, ht⟩ := hval k
  have h1 := hC₂ (k + 1)
  rw [ht, hr, EReal.toReal_coe, EReal.toReal_coe, pow_succ'] at h1
  have h2 := mul_le_mul_of_nonneg_right (le_max_right C₁ (C₂ * p)) (pow_nonneg hp0.le k)
  change F (x (k + 1)) ≤ F w + _
  rw [hr, ht, ← EReal.coe_add, EReal.coe_le_coe_iff, pow_mul, hsq]
  linarith

/-! ### Problems `h (A x) + P x` with polyhedral `P` -/

section Polyhedral

variable [FiniteDimensional ℝ H] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] {P : H → EReal}

/-- **Linear convergence of the proximal gradient method for `h (A x) + P x`** with polyhedral `P`:
let `h` be a real, locally strongly convex function with an `M`-Lipschitz gradient `h'`, `A` a
linear map, injective or not, and `γ > 0` with `γ M ‖A‖² < 2`. If there is a minimizer, the iterates
converge to a minimizer `w` with `‖x k - w‖ ≤ C q ^ k`, and the values at `x (k + 1)` with
`C q ^ (2 k)`, for some `q < 1` and every starting point. An example is logistic regression with an
`ℓ¹` term, where the logistic loss is a separable sum
(`ConvexAnalysis.isLocallyStrongConvexFun_sum_piLp`) that is not strongly convex. -/
theorem IsPolyhedralFun.exists_forall_le_pow_comp_add (hP : IsPolyhedralFun P) (A : H →L[ℝ] K)
    {h : K → ℝ} {h' : K → K} {M : ℝ} (hh : IsLocallyStrongConvexFun fun y ↦ (h y : EReal))
    (hh' : ∀ y, HasGradientAt h (h' y) y) (hM0 : 0 ≤ M)
    (hM : ∀ y z, ‖h' y - h' z‖ ≤ M * ‖y - z‖) (hγ : 0 < γ) (hγA : γ * (M * ‖A‖ ^ 2) < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep (fun y ↦ A.adjoint (h' (A y))) P γ (x k)) {xs : H}
    (hPxs : P xs < ⊤) (hxs : IsMinOn (fun y ↦ (h (A y) : EReal) + P y) univ xs) :
    ∃ w, IsMinOn (fun y ↦ (h (A y) : EReal) + P y) univ w ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k ∧
        (h (A (x (k + 1))) : EReal) + P (x (k + 1)) ≤
          (h (A w) : EReal) + P w + ((C * q ^ (2 * k) : ℝ) : EReal) := by
  have hgrad : ∀ y, HasGradientAt (fun y ↦ h (A y)) (A.adjoint (h' (A y))) y := fun y ↦
    hasGradientAt_comp_of_hasFDerivAt A.hasFDerivAt (hh' (A y))
  refine forwardBackward_exists_forall_le_pow (f := fun y ↦ h (A y))
    ((convexFun_coe_iff.1 hh.convexFun).comp_linearMap (A : H →ₗ[ℝ] K)) hgrad (by positivity)
    (fun y z ↦ ?_) hP.convexFun hP.lowerSemicontinuous ⟨hP.bot_lt, xs, hPxs⟩ hγ hγA hx hxs
    fun w hw ↦ hP.hasKLExponent_comp_add hh A w ⟨0, IsLocalMin.isCriticalPoint
      (Eventually.of_forall fun y ↦ isMinOn_iff.1 hw y (mem_univ y)) ?_ ?_⟩
  · rw [← map_sub]
    calc ‖A.adjoint (h' (A y) - h' (A z))‖ ≤ ‖A‖ * ‖h' (A y) - h' (A z)‖ :=
          norm_adjoint_apply_le A _
      _ ≤ ‖A‖ * (M * (‖A‖ * ‖y - z‖)) := by
          gcongr
          refine (hM _ _).trans ?_
          rw [← map_sub]
          gcongr
          exact A.le_opNorm _
      _ = _ := by ring
  · exact (isMinOn_iff.1 hw xs (mem_univ xs)).trans_lt
      (EReal.add_lt_top (EReal.coe_ne_top _) hPxs.ne)
  · exact EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, hP.bot_lt w⟩

/-- **Linear convergence of the proximal gradient method for `‖A x - b‖² / 2 + P x`** with
polyhedral `P`, for every linear map `A`, injective or not, every step `γ > 0` with `γ ‖A‖² < 2` and
every starting point, if the function is bounded below and somewhere finite. Then it has a minimizer
(`ConvexAnalysis.IsPolyhedralFun.exists_isMinOn_leastSquares_add`). -/
theorem IsPolyhedralFun.leastSquares_exists_forall_le_pow (hP : IsPolyhedralFun P)
    (A : H →L[ℝ] K) (b : K) (hγ : 0 < γ) (hγA : γ * ‖A‖ ^ 2 < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep (fun y ↦ A.adjoint (A y - b)) P γ (x k))
    (hne : ∃ y, P y < ⊤) {m : ℝ}
    (hm : ∀ y, (m : EReal) ≤ ((‖A y - b‖ ^ 2 / 2 : ℝ) : EReal) + P y) :
    ∃ w, IsMinOn (fun y ↦ ((‖A y - b‖ ^ 2 / 2 : ℝ) : EReal) + P y) univ w ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k ∧
        ((‖A (x (k + 1)) - b‖ ^ 2 / 2 : ℝ) : EReal) + P (x (k + 1)) ≤
          ((‖A w - b‖ ^ 2 / 2 : ℝ) : EReal) + P w + ((C * q ^ (2 * k) : ℝ) : EReal) := by
  obtain ⟨xs, hPxs, hxs⟩ := hP.exists_isMinOn_leastSquares_add A b hne hm
  exact hP.exists_forall_le_pow_comp_add A (h := fun y ↦ ‖y - b‖ ^ 2 / 2) (h' := fun y ↦ y - b)
    (M := 1) (isLocallyStrongConvexFun_coe_of_strongConvexOn one_pos
      (strongConvexOn_univ_norm_sub_sq_div_two b))
    (fun y ↦ by simpa using hasGradientAt_norm_sub_sq_div_two (ContinuousLinearMap.id ℝ K) b y)
    zero_le_one (fun y z ↦ by simp) hγ (by rwa [one_mul]) hx hPxs hxs

/-- Two geometric bounds, the second one from the index `1` on, are bounds for all indices with a
common constant. -/
private theorem exists_forall_le_and_le {u v : ℕ → ℝ} {C q : ℝ} (hq : 0 < q)
    (hu : ∀ k, u k ≤ C * q ^ k) (hv : ∀ k, v (k + 1) ≤ C * q ^ (2 * k)) :
    ∃ C', ∀ k, u k ≤ C' * q ^ k ∧ v k ≤ C' * q ^ (2 * k) := by
  obtain ⟨C', hC'⟩ := exists_forall_le_mul_pow_of_add (u := v) (N := 1) (q := q ^ 2) (C := C)
    (by positivity) fun k ↦ by rw [add_comm, ← pow_mul]; exact hv k
  refine ⟨max C C', fun k ↦ ⟨(hu k).trans ?_, (hC' k).trans ?_⟩⟩
  · gcongr
    exact le_max_left _ _
  · rw [← pow_mul]
    gcongr
    exact le_max_right _ _

/-- **Linear convergence of the projected gradient method for least squares on a polyhedron** `S`:
if `S` is not empty, the iterates `x (k + 1) = P_S (x k - γ A† (A x k - b))` with `γ ‖A‖² < 2`
converge to a minimizer `w` of `‖A x - b‖² / 2` on `S`, with `‖x k - w‖ ≤ C q ^ k`, and the values
with `C q ^ (2 k)`, for every linear map `A` and every starting point, in `S` or not. The hypothesis
`hS` holds for solution sets of finitely many linear inequalities and equations, see
`ConvexAnalysis.isPolyhedralFun_convexIndicator_of_eq`. -/
theorem projectedGradient_leastSquares_exists_forall_le_pow {S : Set H}
    (hS : IsPolyhedralFun (convexIndicator S)) (hne : S.Nonempty) (A : H →L[ℝ] K) (b : K)
    (hγ : 0 < γ) (hγA : γ * ‖A‖ ^ 2 < 2)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator S) (x k - γ • A.adjoint (A (x k) - b))) :
    ∃ w ∈ S, IsMinOn (fun y ↦ ‖A y - b‖ ^ 2 / 2) S w ∧ (∀ k, x (k + 1) ∈ S) ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k ∧
        ‖A (x k) - b‖ ^ 2 / 2 - ‖A w - b‖ ^ 2 / 2 ≤ C * q ^ (2 * k) := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hin : ∀ y ∈ S, convexIndicator S y = 0 := fun y hy ↦ convexIndicator_of_mem hy
  have hout : ∀ y ∉ S, convexIndicator S y = ⊤ := fun y hy ↦ convexIndicator_of_notMem hy
  obtain ⟨w, hw, C, q, hq, h⟩ := hS.leastSquares_exists_forall_le_pow A b hγ hγA (x := x)
    (fun k ↦ by rw [hx k, proxGradStep, const_mul_convexIndicator hγ]) ⟨y₀, by simp [hin y₀ hy₀]⟩
    (m := 0) fun y ↦ by
      by_cases hy : y ∈ S
      · rw [hin y hy, add_zero]
        exact_mod_cast (by positivity : (0 : ℝ) ≤ ‖A y - b‖ ^ 2 / 2)
      · rw [hout y hy, EReal.coe_add_top]
        exact le_top
  rw [isMinOn_iff] at hw
  have hwS : w ∈ S := by
    by_contra h0
    have := hw y₀ (mem_univ _)
    simp only [hout w h0, hin y₀ hy₀, EReal.coe_add_top, add_zero, top_le_iff] at this
    exact absurd this (EReal.coe_ne_top _)
  have hxS : ∀ k, x (k + 1) ∈ S := fun k ↦ by
    by_contra h0
    have := (h k).2
    rw [hout _ h0, hin w hwS, EReal.coe_add_top, add_zero, ← EReal.coe_add, top_le_iff] at this
    exact absurd this (EReal.coe_ne_top _)
  obtain ⟨C', hC'⟩ := exists_forall_le_and_le (u := fun k ↦ ‖x k - w‖)
    (v := fun k ↦ ‖A (x k) - b‖ ^ 2 / 2 - ‖A w - b‖ ^ 2 / 2) hq.1 (fun k ↦ (h k).1) fun k ↦ by
      have := (h k).2
      rw [hin _ (hxS k), hin w hwS, add_zero, add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at this
      linarith
  refine ⟨w, hwS, isMinOn_iff.2 fun y hy ↦ ?_, hxS, C', q, hq, hC'⟩
  have := hw y (mem_univ y)
  simpa only [hin y hy, hin w hwS, add_zero, EReal.coe_le_coe_iff] using this

section Euclidean

variable {ι : Type*} [Fintype ι] (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {μ : ℝ}
  {x : ℕ → EuclideanSpace ℝ ι}

/-- **Linear convergence of the projected gradient method for nonnegative least squares**: for every
matrix or linear map `A`, every `b`, every step `γ > 0` with `γ ‖A‖² < 2` and every starting point,
the iterates `x (k + 1) = max (x k - γ A† (A x k - b)) 0`, coordinate by coordinate, converge to a
minimizer `w` of `‖A x - b‖² / 2` over `x ≥ 0`, with `‖x k - w‖ ≤ C q ^ k`, and the values with
`C q ^ (2 k)`, for some `q < 1`. The minimizer need not be unique. -/
theorem nonnegLeastSquares_exists_forall_le_pow (hγ : 0 < γ) (hγA : γ * ‖A‖ ^ 2 < 2)
    (hx : ∀ k, x (k + 1) = WithLp.toLp 2 fun i ↦
      max ((x k - γ • A.adjoint (A (x k) - b)) i) 0) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ IsMinOn (fun y ↦ ‖A y - b‖ ^ 2 / 2) {y | ∀ i, 0 ≤ y i} w ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k ∧
        ‖A (x k) - b‖ ^ 2 / 2 - ‖A w - b‖ ^ 2 / 2 ≤ C * q ^ (2 * k) := by
  obtain ⟨w, hw, hmin, -, h⟩ := projectedGradient_leastSquares_exists_forall_le_pow
    isPolyhedralFun_convexIndicator_nonneg ⟨0, fun i ↦ le_rfl⟩ A b hγ hγA (x := x) fun k ↦ by
      rw [prox_convexIndicator_nonnegOrthant, hx k]
  exact ⟨w, hw, hmin, h⟩

/-- The lasso objective `‖A x - b‖² / 2 + μ ‖x‖₁` with `μ ≥ 0` has a minimizer. For `μ = 0` it is
not coercive if `A` has a kernel. -/
theorem exists_isMinOn_lasso (hμ : 0 ≤ μ) :
    ∃ w, IsMinOn (fun y : EuclideanSpace ℝ ι ↦ ‖A y - b‖ ^ 2 / 2 + μ * ∑ i, |y i|) univ w := by
  obtain ⟨w, -, hw⟩ := (isPolyhedralFun_mul_sum_abs hμ).exists_isMinOn_leastSquares_add A b
    ⟨0, EReal.coe_lt_top _⟩ (m := 0) fun y ↦ by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      positivity
  exact ⟨w, isMinOn_iff.2 fun y _ ↦ by
    simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using isMinOn_iff.1 hw y (mem_univ y)⟩

/-- **Linear convergence of ISTA for the lasso**, for all data, variant of
[Bolte et al., Theorem 25][BolteNguyenPeypouquetSuter2017]: for every matrix or linear map `A`,
injective or not, every `b`, `μ ≥ 0`, every step `γ > 0` with `γ ‖A‖² < 2` and every starting point,
the iterates `x (k + 1) = S_{γ μ} (x k - γ A† (A x k - b))` (soft thresholding) converge to a
minimizer `w` of `F x = ‖A x - b‖² / 2 + μ ‖x‖₁`, with `‖x k - w‖ ≤ C q ^ k` and
`F (x k) - F w ≤ C q ^ (2 k)` for all `k`, for some `q < 1`. The reference has `μ > 0`, allows
variable steps and has explicit constants in terms of a Hoffman constant; here `C` and `q` are not
explicit and may depend on the starting point. Compare the sublinear rate
`ConvexAnalysis.ista_rate_lasso`, whose constant is explicit. -/
theorem ista_exists_forall_le_pow (hμ : 0 ≤ μ) (hγ : 0 < γ) (hγA : γ * ‖A‖ ^ 2 < 2)
    (hx : ∀ k, x (k + 1) = WithLp.toLp 2 fun i ↦
      softThreshold (γ * μ) ((x k - γ • A.adjoint (A (x k) - b)) i)) :
    ∃ w, IsMinOn (fun y ↦ ‖A y - b‖ ^ 2 / 2 + μ * ∑ i, |y i|) univ w ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k ∧
        ‖A (x k) - b‖ ^ 2 / 2 + μ * ∑ i, |x k i| - (‖A w - b‖ ^ 2 / 2 + μ * ∑ i, |w i|) ≤
          C * q ^ (2 * k) := by
  obtain ⟨w, hw, C, q, hq, h⟩ :=
    (isPolyhedralFun_mul_sum_abs hμ).leastSquares_exists_forall_le_pow A b hγ hγA (x := x)
      (fun k ↦ by rw [proxGradStep_mul_sum_abs hγ.le hμ, hx k]) ⟨0, EReal.coe_lt_top _⟩ (m := 0)
      fun y ↦ by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        positivity
  simp only [isMinOn_iff, ← EReal.coe_add, EReal.coe_le_coe_iff] at hw h
  obtain ⟨C', hC'⟩ := exists_forall_le_and_le (u := fun k ↦ ‖x k - w‖)
    (v := fun k ↦ ‖A (x k) - b‖ ^ 2 / 2 + μ * ∑ i, |x k i| -
      (‖A w - b‖ ^ 2 / 2 + μ * ∑ i, |w i|)) hq.1 (fun k ↦ (h k).1) fun k ↦ by
      linarith [(h k).2]
  exact ⟨w, isMinOn_iff.2 hw, C', q, hq, hC'⟩

end Euclidean

end Polyhedral

end ConvexAnalysis
