/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.EntropicMirrorDescent
public import ConvexAnalysis.LegendreFunction
public import ConvexAnalysis.ProxActivation

/-!
# Examples of Legendre functions

Half the squared norm, the negative entropy on the nonnegative orthant and the Burg entropy on the
positive orthant are Legendre functions; `x² / 2` on a half-line is not.

## Main definitions

* `ConvexAnalysis.entropyReal`: `x log x` on `[0, ∞)`, `⊤` elsewhere.
* `ConvexAnalysis.burgReal`: `-log x` on `(0, ∞)`, `⊤` elsewhere.

## Main statements

* `ConvexAnalysis.isLegendre_half_norm_sq`: **`‖x‖² / 2`** on every Hilbert space.
* `ConvexAnalysis.IsLegendre.sum_apply_euclideanSpace`: **separable sums** of Legendre functions on
  `ℝ` are Legendre functions on `EuclideanSpace ℝ ι`. The subdifferential, the gradient and the
  conjugate of a separable sum are computed coordinate by coordinate
  (`ConvexAnalysis.hasSubgradientAt_sum_apply_euclideanSpace_iff`,
  `ConvexAnalysis.IsEssentiallySmooth.gradient_sum_apply_euclideanSpace`,
  `ConvexAnalysis.fenchelConjugate_sum_apply_euclideanSpace`).
* `ConvexAnalysis.isLegendre_sum_entropyReal`, `ConvexAnalysis.fenchelConjugate_sum_entropyReal`:
  **the negative entropy** `∑ i, x i log (x i)` and its conjugate `∑ i, exp (u i - 1)`.
* `ConvexAnalysis.isEssentiallySmooth_orthantEntropy`: the entropy is essentially smooth also on the
  space with the `ℓ₁` norm, which is not an inner product space.
* `ConvexAnalysis.isLegendre_sum_burgReal`: **the Burg entropy** `-∑ i, log (x i)`. Its conjugate in
  one dimension is `-1 - log (-u)` for `u < 0` and `⊤` for `u ≥ 0`
  (`ConvexAnalysis.fenchelConjugate_burgReal_of_neg`,
  `ConvexAnalysis.fenchelConjugate_burgReal_of_nonneg`).
* `ConvexAnalysis.isEssentiallyStrictlyConvex_and_not_isEssentiallySmooth_half_sq_Ici`: `x² / 2` on
  `[0, ∞)` is **essentially strictly convex and not essentially smooth**, and for its conjugate it
  is the other way round.

## Implementation notes

The conjugates of the entropies are read off the Legendre transform
(`ConvexAnalysis.ConvexFun.fenchelConjugate_gradient`), without a computation of suprema. The
entropy has a closed domain and no subgradients on its boundary; the domain of the Burg entropy is
open.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 26.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 13 and 16.

## Tags

Legendre function, entropy, Burg entropy, separable function, conjugate function
-/

@[expose] public section

open Set Filter Topology Gradient
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Half the squared norm -/

/-- **`‖x‖² / 2` is a Legendre function** on every Hilbert space. Its gradient is the identity, and
it is its own conjugate (`ConvexAnalysis.fenchelConjugate_half_norm_sq`). -/
theorem isLegendre_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : IsLegendre fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  exact isLegendre_coe ((strongConvexOn_half_norm_sq convex_univ).strictConvexOn one_pos) fun x ↦
    (hasFDerivAt_half_norm_sq x).differentiableAt

/-! ### Separable sums -/

section Separable

variable {ι : Type*} [Fintype ι] {f : ι → ℝ → EReal}

/-- The domain of a separable sum of functions that never take the value `⊥` is the product of the
domains. -/
theorem mem_effectiveDomain_sum_apply_iff (hbot : ∀ i x, ⊥ < f i x) {x : EuclideanSpace ℝ ι} :
    x ∈ effectiveDomain (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) ↔
      ∀ i, x i ∈ effectiveDomain (f i) := by
  simp only [mem_effectiveDomain]
  constructor
  · intro h i
    by_contra hi
    rw [not_lt, top_le_iff] at hi
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, EReal.top_add_of_ne_bot] at h
    · exact h.false
    · have := bot_lt_sum_apply (f := fun j (_ : Unit) ↦ f j (x j)) (s := Finset.univ.erase i)
        (x := ()) fun j _ ↦ hbot j (x j)
      rw [Finset.sum_apply] at this
      exact this.ne'
  · intro h
    have h1 : ∀ i, f i (x i) = (((f i (x i)).toReal : ℝ) : EReal) := fun i ↦
      (EReal.coe_toReal (h i).ne (hbot i _).ne').symm
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← EReal.coe_finsetSum]
    exact EReal.coe_lt_top _

/-- A separable sum of proper functions is proper. -/
theorem isProper_sum_apply_euclideanSpace (hp : ∀ i, IsProper (f i)) :
    IsProper fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i) := by
  choose z hz using fun i ↦ (hp i).nonempty_effectiveDomain
  refine ⟨fun x ↦ ?_, WithLp.toLp 2 z, (mem_effectiveDomain_sum_apply_iff fun i ↦ (hp i).1).2 hz⟩
  have := bot_lt_sum_apply (f := fun j (_ : Unit) ↦ f j (x j)) (s := Finset.univ)
    (x := ()) fun j _ ↦ (hp j).1 (x j)
  rwa [Finset.sum_apply] at this

/-- **The subdifferential of a separable sum is the product of the subdifferentials**
(special case of [BC, Proposition 16.9][BC], for functions on `ℝ`): for functions that never take
the value `⊥`, `u` is a subgradient of `y ↦ ∑ i, f i (y i)` at `x` iff `u i ∈ ∂(f i) (x i)` for
all `i`. -/
theorem hasSubgradientAt_sum_apply_euclideanSpace_iff (hbot : ∀ i x, ⊥ < f i x)
    {u x : EuclideanSpace ℝ ι} :
    HasSubgradientAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) u x ↔
      ∀ i, HasSubgradientAt (f i) (u i) (x i) := by
  classical
  refine ⟨fun h i ↦ ?_, hasSubgradientAt_sum_apply_euclideanSpace⟩
  have hx := (mem_effectiveDomain_sum_apply_iff hbot).1 h.mem_effectiveDomain
  refine ⟨hx i, hbot i _, fun z ↦ ?_⟩
  by_cases hz : z ∈ effectiveDomain (f i)
  swap
  · rw [mem_effectiveDomain, not_lt, top_le_iff] at hz
    rw [hz]
    exact le_top
  -- change the coordinate `i` of `x` to `z`
  set y : EuclideanSpace ℝ ι := x + EuclideanSpace.single i (z - x i) with hy
  have hyi : y i = z := by simp [hy]
  have hyj : ∀ j ≠ i, y j = x j := fun j hj ↦ by simp [hy, hj]
  have h1 := h.le y
  have hr : ∀ i, f i (x i) = (((f i (x i)).toReal : ℝ) : EReal) := fun i ↦
    (EReal.coe_toReal (hx i).ne (hbot i _).ne').symm
  have hrz : f i z = (((f i z).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effectiveDomain.1 hz).ne (hbot i _).ne').symm
  have hsx : ∑ j, f j (x j) = (((f i (x i)).toReal + ∑ j ∈ Finset.univ.erase i,
      (f j (x j)).toReal : ℝ) : EReal) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), EReal.coe_add, EReal.coe_finsetSum, ← hr i,
      Finset.sum_congr rfl fun j _ ↦ hr j]
  have hsy : ∑ j, f j (y j) = (((f i z).toReal + ∑ j ∈ Finset.univ.erase i,
      (f j (x j)).toReal : ℝ) : EReal) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), EReal.coe_add, EReal.coe_finsetSum, ← hrz,
      hyi, Finset.sum_congr rfl fun j hj ↦ by rw [hyj j (Finset.ne_of_mem_erase hj), hr j]]
  simp only [hsx, hsy] at h1
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, hy, add_sub_cancel_left,
    EuclideanSpace.inner_single_left] at h1
  rw [hr i, hrz, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [conj_trivial, RCLike.inner_apply, mul_comm] at h1 ⊢
  linarith

/-- **A separable sum of Legendre functions on `ℝ` is a Legendre function** on
`EuclideanSpace ℝ ι`. -/
theorem IsLegendre.sum_apply_euclideanSpace (hf : ∀ i, IsLegendre (f i)) :
    IsLegendre fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i) := by
  have hbot : ∀ i x, ⊥ < f i x := fun i ↦ (hf i).isProper.1
  have h1 := fun i ↦ ((hf i).convexFun.isLegendre_iff_forall_subsingleton
    (hf i).lowerSemicontinuous (hf i).isProper).1 (hf i)
  refine ((convexFun_sum_apply_euclideanSpace (fun i ↦ (hf i).convexFun)
    hbot).isLegendre_iff_forall_subsingleton (lowerSemicontinuous_sum_apply_euclideanSpace
      fun i ↦ (hf i).lowerSemicontinuous) (isProper_sum_apply_euclideanSpace
      fun i ↦ (hf i).isProper)).2 ⟨fun x u hu v hv ↦ ?_, fun u x hx y hy ↦ ?_⟩
  · ext i
    exact (h1 i).1 (x i) ((hasSubgradientAt_sum_apply_euclideanSpace_iff hbot).1 hu i)
      ((hasSubgradientAt_sum_apply_euclideanSpace_iff hbot).1 hv i)
  · ext i
    exact (h1 i).2 (u i) ((hasSubgradientAt_sum_apply_euclideanSpace_iff hbot).1 hx i)
      ((hasSubgradientAt_sum_apply_euclideanSpace_iff hbot).1 hy i)

/-- The interior of the domain and the gradient of a separable sum of essentially smooth functions
on `ℝ`, coordinate by coordinate. -/
theorem IsEssentiallySmooth.gradient_sum_apply_euclideanSpace
    (hf : ∀ i, IsEssentiallySmooth (f i))
    (hF : IsEssentiallySmooth fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i))
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, x i ∈ interior (effectiveDomain (f i))) :
    x ∈ interior (effectiveDomain fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) ∧
      ∇ (fun y : EuclideanSpace ℝ ι ↦ (∑ i, f i (y i)).toReal) x =
        WithLp.toLp 2 fun i ↦ ∇ (fun z ↦ (f i z).toReal) (x i) :=
  hF.mem_subdifferential_iff.1 ((hasSubgradientAt_sum_apply_euclideanSpace_iff
    fun i ↦ (hf i).isProper.1).2 fun i ↦ (hf i).mem_subdifferential_iff.2 ⟨hx i, rfl⟩)

/-- **The conjugate of a separable sum** is the separable sum of the conjugates
(special case of [BC, Proposition 13.30][BC], for functions on `ℝ`), for proper functions. -/
theorem fenchelConjugate_sum_apply_euclideanSpace (hp : ∀ i, IsProper (f i)) :
    fenchelConjugate (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) =
      fun u ↦ ∑ i, fenchelConjugate (f i) (u i) := by
  classical
  funext u
  have hbot : ∀ i x, ⊥ < f i x := fun i ↦ (hp i).1
  have hcbot : ∀ i, ⊥ < fenchelConjugate (f i) (u i) := fun i ↦
    bot_lt_fenchelConjugate (hp i).nonempty_effectiveDomain.some_mem _
  -- values of `F*` from below by points of the domains
  have hlow : ∀ x : ι → ℝ, (∀ i, x i ∈ effectiveDomain (f i)) →
      ((∑ i, (x i * u i - (f i (x i)).toReal) : ℝ) : EReal) ≤
        fenchelConjugate (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i)) u := fun x hx ↦ by
    refine (le_of_eq ?_).trans (inner_sub_le_fenchelConjugate _ (WithLp.toLp 2 x) u)
    have h1 : ∀ i, f i (x i) = (((f i (x i)).toReal : ℝ) : EReal) := fun i ↦
      (EReal.coe_toReal (hx i).ne (hbot i _).ne').symm
    have h2 : ∑ i, f i ((WithLp.toLp 2 x : EuclideanSpace ℝ ι) i) =
        ((∑ i, (f i (x i)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ h1 i
    rw [h2, ← EReal.coe_sub, Finset.sum_sub_distrib, PiLp.inner_apply]
    simp [mul_comm]
  -- each conjugate as a supremum of real numbers
  have hsup : ∀ i, ∀ c : ℝ, (c : EReal) < fenchelConjugate (f i) (u i) →
      ∃ z ∈ effectiveDomain (f i), c < z * u i - (f i z).toReal := fun i c hc ↦ by
    obtain ⟨z, hz⟩ := lt_iSup_iff.1 hc
    have hzd : z ∈ effectiveDomain (f i) := by
      by_contra h
      rw [mem_effectiveDomain, not_lt, top_le_iff] at h
      rw [h, EReal.sub_top] at hz
      exact not_lt_bot hz
    refine ⟨z, hzd, ?_⟩
    rw [← (hp i).coe_toReal_of_mem hzd, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz
    simpa [mul_comm] using hz
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    change ((⟪x, u⟫_ℝ : ℝ) : EReal) - ∑ i, f i (x i) ≤ _
    by_cases hx : x ∈ effectiveDomain (fun y : EuclideanSpace ℝ ι ↦ ∑ i, f i (y i))
    swap
    · rw [mem_effectiveDomain, not_lt, top_le_iff] at hx
      rw [hx, EReal.sub_top]
      exact bot_le
    have hx' := (mem_effectiveDomain_sum_apply_iff hbot).1 hx
    have h1 : ∀ i, f i (x i) = (((f i (x i)).toReal : ℝ) : EReal) := fun i ↦
      (EReal.coe_toReal (hx' i).ne (hbot i _).ne').symm
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← EReal.coe_finsetSum, ← EReal.coe_sub,
      PiLp.inner_apply, ← Finset.sum_sub_distrib, EReal.coe_finsetSum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [EReal.coe_sub, ← h1 i]
    exact inner_sub_le_fenchelConjugate _ _ _
  · by_cases htop : ∃ i, fenchelConjugate (f i) (u i) = ⊤
    · obtain ⟨i, hi⟩ := htop
      choose z hz using fun i ↦ (hp i).nonempty_effectiveDomain
      refine le_top.trans (EReal.eq_top_iff_forall_lt _ |>.2 fun c ↦ ?_).ge
      set K := ∑ j ∈ Finset.univ.erase i, (z j * u j - (f j (z j)).toReal) with hK
      obtain ⟨w, hw, hw2⟩ := hsup i (c - K) (hi ▸ EReal.coe_lt_top _)
      refine lt_of_lt_of_le ?_ (hlow (Function.update z i w) fun j ↦ ?_)
      · rw [EReal.coe_lt_coe_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          Function.update_self, Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], ← hK]
        linarith
      · by_cases hj : j = i
        · subst hj
          rwa [Function.update_self]
        · rw [Function.update_of_ne hj]
          exact hz j
    · push Not at htop
      have hr : ∀ i, fenchelConjugate (f i) (u i) =
          (((fenchelConjugate (f i) (u i)).toReal : ℝ) : EReal) := fun i ↦
        (EReal.coe_toReal (htop i) (hcbot i).ne').symm
      rw [Finset.sum_congr rfl fun i _ ↦ hr i, ← EReal.coe_finsetSum]
      refine coe_le_of_forall_sub_mul_le (c := Fintype.card ι) fun ε hε ↦ ?_
      choose z hz hz2 using fun i ↦ hsup i ((fenchelConjugate (f i) (u i)).toReal - ε) (by
        nth_rw 2 [hr i]
        exact EReal.coe_lt_coe_iff.2 (by linarith))
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hlow z hz)
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hz2 i).le
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
      linarith

end Separable

/-! ### The negative entropy -/

section Entropy

/-- The inner product of `ℝ` is the product. -/
private theorem real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The negative entropy on `ℝ`: `x log x` for `x ≥ 0` (so `0` at `0`) and `⊤` for `x < 0`. -/
noncomputable def entropyReal : ℝ → EReal :=
  (fun x ↦ ((x * Real.log x : ℝ) : EReal)) + convexIndicator (Ici 0)

/-- The entropy at a nonnegative number. -/
theorem entropyReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : entropyReal x = (x * Real.log x : ℝ) := by
  rw [entropyReal, Pi.add_apply, convexIndicator_of_mem (mem_Ici.2 hx), add_zero]

/-- The domain of the entropy is `[0, ∞)`. -/
theorem effectiveDomain_entropyReal : effectiveDomain entropyReal = Ici 0 :=
  effectiveDomain_coe_add_convexIndicator _ _

/-- The norm of the derivative of a function on `ℝ`. -/
private theorem norm_fderiv_eq_abs_deriv (φ : ℝ → ℝ) (x : ℝ) : ‖fderiv ℝ φ x‖ = |deriv φ x| := by
  rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]

/-- **The negative entropy `x log x` on `[0, ∞)` is a Legendre function.** -/
theorem isLegendre_entropyReal : IsLegendre entropyReal := by
  refine isLegendre_coe_add_convexIndicator Real.convexOn_mul_log (by simp)
    (Real.strictConvexOn_mul_log.subset interior_subset (convex_Ici 0).interior) ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    exact (Real.hasDerivAt_mul_log hx.ne').differentiableAt
  · simp only [interior_Ici, frontier_Ioi, mem_singleton_iff, forall_eq]
    have h : Tendsto (fun x ↦ -(Real.log x + 1)) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ _
        Real.tendsto_log_nhdsGT_zero)
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [norm_fderiv_eq_abs_deriv, Real.deriv_mul_log (ne_of_gt hx)]
    exact neg_le_abs _
  · exact (lowerSemicontinuous_coe_add_convexIndicator_iff isClosed_Ici).2
      Real.continuous_mul_log.continuousOn.lowerSemicontinuousOn

/-- The gradient of the entropy is `log x + 1` for `x > 0`. -/
theorem gradient_entropyReal {x : ℝ} (hx : 0 < x) :
    ∇ (fun y ↦ (entropyReal y).toReal) x = Real.log x + 1 := by
  have h : (fun y ↦ (entropyReal y).toReal) =ᶠ[𝓝 x] fun y ↦ y * Real.log y :=
    eventuallyEq_toReal_coe_add_convexIndicator (by rwa [interior_Ici])
  rw [h.gradient_eq, gradient_eq_deriv', Real.deriv_mul_log hx.ne']

/-- **The conjugate of the entropy** is `u ↦ exp (u - 1)` (variant of [BC, Example 13.2 (v)][BC],
where the exponential is conjugated). -/
theorem fenchelConjugate_entropyReal :
    fenchelConjugate entropyReal = fun u ↦ ((Real.exp (u - 1) : ℝ) : EReal) := by
  funext u
  have hx := Real.exp_pos (u - 1)
  have hx' : Real.exp (u - 1) ∈ interior (effectiveDomain entropyReal) := by
    rwa [effectiveDomain_entropyReal, interior_Ici]
  have h := isLegendre_entropyReal.convexFun.fenchelConjugate_gradient
    isLegendre_entropyReal.isProper hx' (isLegendre_entropyReal.differentiableAt _ hx')
  rw [gradient_entropyReal hx, Real.log_exp, sub_add_cancel, entropyReal_of_nonneg hx.le,
    EReal.toReal_coe, Real.log_exp, real_inner_eq_mul] at h
  rw [h]
  congr 1
  ring

variable {ι : Type*} [Fintype ι]

/-- **The negative entropy `∑ i, x i log (x i)` on the nonnegative orthant is a Legendre
function** on `EuclideanSpace ℝ ι`. -/
theorem isLegendre_sum_entropyReal :
    IsLegendre fun x : EuclideanSpace ℝ ι ↦ ∑ i, entropyReal (x i) :=
  IsLegendre.sum_apply_euclideanSpace fun _ ↦ isLegendre_entropyReal

/-- **The conjugate of the negative entropy on the orthant** is `u ↦ ∑ i, exp (u i - 1)`. -/
theorem fenchelConjugate_sum_entropyReal :
    fenchelConjugate (fun x : EuclideanSpace ℝ ι ↦ ∑ i, entropyReal (x i)) =
      fun u ↦ ((∑ i, Real.exp (u i - 1) : ℝ) : EReal) := by
  rw [fenchelConjugate_sum_apply_euclideanSpace fun _ ↦ isLegendre_entropyReal.isProper]
  funext u
  simp only [fenchelConjugate_entropyReal, EReal.coe_finsetSum]

/-- **The entropy on the `ℓ₁` space is essentially smooth**: the function `orthantEntropy` of
`ConvexAnalysis.EntropicMirrorDescent` satisfies the hypothesis on `ω` in
`ConvexAnalysis.IsEssentiallySmooth.exists_forall_isMirrorStep`. -/
theorem isEssentiallySmooth_orthantEntropy : IsEssentiallySmooth (orthantEntropy (ι := ι)) := by
  classical
  have hfd : ∀ b ∈ interior (effectiveDomain (orthantEntropy (ι := ι))),
      HasFDerivAt (fun y ↦ (orthantEntropy y).toReal) (negEntropyDeriv b) b := fun b hb ↦ by
    refine (hasFDerivAt_negEntropy
      (mem_interior_effectiveDomain_orthantEntropy_iff.1 hb)).congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 hb] with y hy
    rw [effectiveDomain_orthantEntropy] at hy
    rw [orthantEntropy_of_nonneg hy, EReal.toReal_coe]
  refine ⟨convexFun_orthantEntropy, isProper_orthantEntropy, ⟨WithLp.toLp 1 fun _ ↦ 1,
    mem_interior_effectiveDomain_orthantEntropy fun _ ↦ one_pos⟩,
    fun x hx ↦ (hfd x hx).differentiableAt, fun x hx ↦ ?_⟩
  -- a coordinate of `x` is `0`
  obtain ⟨i, hi⟩ : ∃ i, x i = 0 := by
    by_contra! h
    rw [frontier, interior_interior] at hx
    have h1 : x ∈ effectiveDomain (orthantEntropy (ι := ι)) := by
      have hcl : IsClosed (effectiveDomain (orthantEntropy (ι := ι))) := by
        rw [effectiveDomain_orthantEntropy, ofPred_forall]
        exact isClosed_iInter fun i ↦ isClosed_le continuous_const
          (PiLp.proj (𝕜 := ℝ) 1 (fun _ : ι ↦ ℝ) i).continuous
      exact closure_minimal interior_subset hcl hx.1
    rw [effectiveDomain_orthantEntropy] at h1
    exact hx.2 (mem_interior_effectiveDomain_orthantEntropy fun i ↦ (h1 i).lt_of_ne' (h i))
  have hc : Tendsto (fun y : PiLp 1 fun _ : ι ↦ ℝ ↦ y i)
      (𝓝[interior (effectiveDomain (orthantEntropy (ι := ι)))] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((PiLp.proj (𝕜 := ℝ) 1 (fun _ : ι ↦ ℝ) i).continuous.tendsto x)
      rw [← hi]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mem_interior_effectiveDomain_orthantEntropy_iff.1 hy i
  have h : Tendsto (fun z ↦ -(Real.log z + 1)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ _
      Real.tendsto_log_nhdsGT_zero)
  refine tendsto_atTop_mono' _ ?_ (h.comp hc)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [(hfd y hy).fderiv]
  have h1 := (negEntropyDeriv y).le_opNorm (WithLp.toLp 1 (Pi.single i 1))
  have h2 : ‖(WithLp.toLp 1 (Pi.single i 1) : PiLp 1 fun _ : ι ↦ ℝ)‖ = 1 := by simp
  have h3 : negEntropyDeriv y (WithLp.toLp 1 (Pi.single i 1)) = Real.log (y i) + 1 := by
    simp [negEntropyDeriv]
  rw [h2, mul_one, h3, Real.norm_eq_abs] at h1
  exact (neg_le_abs _).trans h1

end Entropy

/-! ### The Burg entropy -/

section Burg

/-- The Burg entropy on `ℝ`: `-log x` for `x > 0` and `⊤` for `x ≤ 0`. -/
noncomputable def burgReal : ℝ → EReal :=
  (fun x ↦ ((-Real.log x : ℝ) : EReal)) + convexIndicator (Ioi 0)

/-- The Burg entropy at a positive number. -/
theorem burgReal_of_pos {x : ℝ} (hx : 0 < x) : burgReal x = (-Real.log x : ℝ) := by
  rw [burgReal, Pi.add_apply, convexIndicator_of_mem (mem_Ioi.2 hx), add_zero]

/-- The Burg entropy is `⊤` at `x ≤ 0`. -/
theorem burgReal_of_nonpos {x : ℝ} (hx : x ≤ 0) : burgReal x = ⊤ := by
  rw [burgReal, Pi.add_apply, convexIndicator_of_notMem (by simpa using hx), EReal.coe_add_top]

/-- The domain of the Burg entropy is `(0, ∞)`. -/
theorem effectiveDomain_burgReal : effectiveDomain burgReal = Ioi 0 :=
  effectiveDomain_coe_add_convexIndicator _ _

/-- The Burg entropy is lower semicontinuous, though its domain is not closed. -/
theorem lowerSemicontinuous_burgReal : LowerSemicontinuous burgReal := by
  intro x c hc
  rcases lt_or_ge 0 x with hx | hx
  · have h : ContinuousAt (fun y ↦ ((-Real.log y : ℝ) : EReal)) x :=
      continuous_coe_real_ereal.continuousAt.comp (Real.continuousAt_log hx.ne').neg
    rw [burgReal_of_pos hx] at hc
    filter_upwards [h.eventually (lt_mem_nhds hc), lt_mem_nhds hx] with y h1 h2
    rwa [burgReal_of_pos h2]
  · rw [burgReal_of_nonpos hx] at hc
    obtain ⟨K, hK, -⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    filter_upwards [gt_mem_nhds (hx.trans_lt (Real.exp_pos (-K)))] with y hy
    rcases lt_or_ge 0 y with h | h
    · rw [burgReal_of_pos h]
      refine hK.trans (EReal.coe_lt_coe_iff.2 ?_)
      have := (Real.log_lt_iff_lt_exp h).2 hy
      linarith
    · rwa [burgReal_of_nonpos h]

/-- **The Burg entropy `-log x` on `(0, ∞)` is a Legendre function.** -/
theorem isLegendre_burgReal : IsLegendre burgReal := by
  have hs : StrictConvexOn ℝ (Ioi 0) fun x ↦ -Real.log x := strictConcaveOn_log_Ioi.neg
  refine isLegendre_coe_add_convexIndicator hs.convexOn (by simp) (by simpa using hs) ?_ ?_
    lowerSemicontinuous_burgReal
  · intro x hx
    rw [interior_Ioi, mem_Ioi] at hx
    exact (Real.differentiableAt_log hx.ne').neg
  · simp only [interior_Ioi, frontier_Ioi, mem_singleton_iff, forall_eq]
    refine tendsto_inv_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [norm_fderiv_eq_abs_deriv, deriv.fun_neg, Real.deriv_log, abs_neg,
      abs_of_pos (inv_pos.2 hx)]

/-- The gradient of the Burg entropy is `-x⁻¹` for `x > 0`. -/
theorem gradient_burgReal {x : ℝ} (hx : 0 < x) :
    ∇ (fun y ↦ (burgReal y).toReal) x = -x⁻¹ := by
  have h : (fun y ↦ (burgReal y).toReal) =ᶠ[𝓝 x] fun y ↦ -Real.log y :=
    eventuallyEq_toReal_coe_add_convexIndicator (by rwa [interior_Ioi])
  rw [h.gradient_eq, gradient_eq_deriv', deriv.fun_neg, Real.deriv_log]

/-- **The conjugate of the Burg entropy** at `u < 0` is `-1 - log (-u)`
[BC, Example 13.2 (iii)][BC]. -/
theorem fenchelConjugate_burgReal_of_neg {u : ℝ} (hu : u < 0) :
    fenchelConjugate burgReal u = ((-1 - Real.log (-u) : ℝ) : EReal) := by
  have hx : 0 < (-u)⁻¹ := inv_pos.2 (neg_pos.2 hu)
  have hx' : (-u)⁻¹ ∈ interior (effectiveDomain burgReal) := by
    rwa [effectiveDomain_burgReal, interior_Ioi]
  have h := isLegendre_burgReal.convexFun.fenchelConjugate_gradient
    isLegendre_burgReal.isProper hx' (isLegendre_burgReal.differentiableAt _ hx')
  rw [gradient_burgReal hx, inv_inv, neg_neg, burgReal_of_pos hx, EReal.toReal_coe,
    Real.log_inv, real_inner_eq_mul] at h
  rw [h]
  congr 1
  field_simp [hu.ne]

/-- The conjugate of the Burg entropy at `u ≥ 0` is `⊤` [BC, Example 13.2 (iii)][BC]. -/
theorem fenchelConjugate_burgReal_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    fenchelConjugate burgReal u = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).2 fun c ↦ ?_
  have hx := Real.exp_pos (c + 1)
  refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate _ (Real.exp (c + 1)) u)
  rw [burgReal_of_pos hx, ← EReal.coe_sub, EReal.coe_lt_coe_iff, Real.log_exp, real_inner_eq_mul]
  have := mul_nonneg hx.le hu
  linarith

/-- **The Burg entropy `-∑ i, log (x i)` on the positive orthant is a Legendre function** on
`EuclideanSpace ℝ ι`. Its conjugate is the separable sum of the conjugates
(`ConvexAnalysis.fenchelConjugate_sum_apply_euclideanSpace`). -/
theorem isLegendre_sum_burgReal {ι : Type*} [Fintype ι] :
    IsLegendre fun x : EuclideanSpace ℝ ι ↦ ∑ i, burgReal (x i) :=
  IsLegendre.sum_apply_euclideanSpace fun _ ↦ isLegendre_burgReal

end Burg

/-! ### A function that is not essentially smooth -/

/-- **A strictly convex function that is not essentially smooth**: `f x = x² / 2` on `[0, ∞)`, `⊤`
elsewhere, is differentiable in the interior of its domain, but its derivatives stay bounded near
the boundary point `0`, where `f` has the subgradient `0`. So `f` is essentially strictly convex and
not essentially smooth, and its conjugate is essentially smooth and not essentially strictly
convex. -/
theorem isEssentiallyStrictlyConvex_and_not_isEssentiallySmooth_half_sq_Ici :
    let f : ℝ → EReal := (fun x ↦ ((x ^ 2 / 2 : ℝ) : EReal)) + convexIndicator (Ici 0)
    IsEssentiallyStrictlyConvex f ∧ ¬ IsEssentiallySmooth f ∧
      IsEssentiallySmooth (fenchelConjugate f) ∧
      ¬ IsEssentiallyStrictlyConvex (fenchelConjugate f) := by
  intro f
  have hsc : StrictConvexOn ℝ (Ici 0) fun x : ℝ ↦ x ^ 2 / 2 := by
    refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    obtain rfl : a = 1 - b := by linarith
    simp only [smul_eq_mul]
    nlinarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))]
  have hdom : effectiveDomain f = Ici 0 := effectiveDomain_coe_add_convexIndicator _ _
  have hfs : ∀ x : ℝ, 0 ≤ x → f x = ((x ^ 2 / 2 : ℝ) : EReal) := fun x hx ↦ by
    simp [f, convexIndicator_of_mem (mem_Ici.2 hx)]
  have hf0 : HasSubgradientAt f 0 0 := by
    refine hasSubgradientAt_zero_iff.2 ⟨by
        rw [mem_effectiveDomain, hfs 0 le_rfl]; exact EReal.coe_lt_top _,
      by rw [hfs 0 le_rfl]; exact EReal.bot_lt_coe _, isMinOn_univ_iff.2 fun x ↦ ?_⟩
    rcases le_or_gt 0 x with hx | hx
    · rw [hfs 0 le_rfl, hfs x hx, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg x]
    · have : x ∉ effectiveDomain f := by rw [hdom]; simpa using hx
      rw [mem_effectiveDomain, not_lt, top_le_iff] at this
      rw [this]
      exact le_top
  have hp := hf0.isProper
  have hc : ConvexFun f := convexFun_coe_add_convexIndicator_iff.2 hsc.convexOn
  have hl : LowerSemicontinuous f := (lowerSemicontinuous_coe_add_convexIndicator_iff
    isClosed_Ici).2 (Continuous.continuousOn (by fun_prop)).lowerSemicontinuousOn
  have h1 : IsEssentiallyStrictlyConvex f := by
    refine ⟨hc, hp, fun S hS hSc ↦ ?_⟩
    have hS' : S ⊆ Ici 0 := fun x hx ↦
      hdom ▸ HasSubgradientAt.mem_effectiveDomain (hS hx).some_mem
    exact (hsc.subset hS' hSc).congr fun x hx ↦ by rw [hfs x (hS' hx), EReal.toReal_coe]
  have h2 : ¬ IsEssentiallySmooth f := fun h ↦ by
    have h3 := h.subdifferential_eq_empty (x := 0) (by rw [hdom, interior_Ici]; simp)
    exact h3.subset (mem_subdifferential.2 hf0)
  exact ⟨h1, h2, (hc.isEssentiallySmooth_fenchelConjugate_iff hl hp).2 h1,
    fun h ↦ h2 ((hc.isEssentiallyStrictlyConvex_fenchelConjugate_iff hl hp).1 h)⟩

end ConvexAnalysis
