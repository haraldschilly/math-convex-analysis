/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.LimitingSubdifferential
public import ConvexAnalysis.SeparableSum
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Calculus of Fréchet and limiting subdifferentials

Three rules for the Fréchet subdifferential `∂̂f` and the limiting subdifferential `∂_L f` of
nonconvex functions with values in `[-∞, ∞]` [RW, Chapter 10][RW]: minima of finitely many
functions, separable sums `x ↦ ∑ i, f i (x i)` over finitely many blocks, and compositions `g ∘ F`
with a `C¹` map `F` whose derivative is surjective. The rules for smooth perturbations and for two
blocks are in `LimitingSubdifferential.lean`.

## Main statements

* `ConvexAnalysis.limitingSubdifferential_iInf_subset`: `∂_L (min i, f i) x ⊆ ⋃ ∂_L f i x`, the
  union over the `i` with `f i x = min j, f j x`, for `f i` lower semicontinuous at `x`.
* `ConvexAnalysis.hasFrechetSubgradientAt_sum_piLp_iff` and
  `ConvexAnalysis.mem_limitingSubdifferential_sum_piLp_iff`: **separable sums**
  [RW, Proposition 10.5][RW], for every `f i`, and for `f i` lower semicontinuous at `x i`.
* `ConvexAnalysis.frechetSubdifferential_comp_of_surjective` and
  `ConvexAnalysis.limitingSubdifferential_comp_of_surjective`: the **chain rule**
  `∂(g ∘ F) x = F' x† ∂g (F x)` for surjective `F' x` [RW, Exercise 10.7][RW], between Hilbert
  spaces and for every `g`.

## Implementation notes

The chain rule needs no constraint qualification beyond surjectivity and no lower semicontinuity.
The easy inclusion for `∂̂` holds for every differentiable `F`
(`ConvexAnalysis.HasFrechetSubgradientAt.comp_hasFDerivAt`). For the other one, the inverse function
theorem gives a map `ψ` with `F (ψ (h, k)) = k` whose derivative in `h` is the projection
`h - R (F' h)` for a right inverse `R` of `F'`; testing the subgradient inequality along `ψ` shows
`u = F'† R† u` and `R† u ∈ ∂̂g (F x)`. No finite dimension is needed, but both spaces are complete,
for the right inverse and the adjoint.

Mathlib has no subdifferentials of nonconvex functions. PaperLib
(`google-deepmind/formal-papers`, `PointwiseMinKL.lean`, `PolyhedralQuadraticKL.lean`) has the rule
for finite minima; nothing is adapted from it.

## References

* [R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*][RW], Springer, 1998, Chapter 10.

## Tags

limiting subdifferential, Fréchet subdifferential, chain rule, separable sum, pointwise minimum
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f g : H → EReal} {u v x y : H}

/-- A Fréchet subgradient of `f` at `x` is one of every `g ≥ f` near `x` with `g x = f x`. -/
theorem HasFrechetSubgradientAt.of_eventually_le (h : HasFrechetSubgradientAt f u x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ g y) (hx : g x = f x) : HasFrechetSubgradientAt g u x := by
  refine ⟨hx.trans_lt h.mem_effectiveDomain, hx ▸ h.bot_lt,
    fun ε hε ↦ ?_⟩
  filter_upwards [h.eventually_le ε hε, hle] with y h1 h2
  rw [hx]
  exact h1.trans h2

/-! ### Minima of finitely many functions -/

section Infimum

variable {ι : Type*} {F : ι → H → EReal}

/-- A Fréchet subgradient of an infimum of functions is one of every function that attains the
infimum at the point. -/
theorem HasFrechetSubgradientAt.of_iInf {i : ι}
    (h : HasFrechetSubgradientAt (fun y ↦ ⨅ i, F i y) u x) (hi : F i x = ⨅ j, F j x) :
    HasFrechetSubgradientAt (F i) u x :=
  h.of_eventually_le (Eventually.of_forall fun y ↦ iInf_le (fun j ↦ F j y) i) hi

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- A finite infimum of functions that is not `⊤` is attained by one of them. -/
theorem exists_eq_iInf_of_lt_top [Finite ι] (hx : ⨅ i, F i x < ⊤) : ∃ i, F i x = ⨅ j, F j x := by
  cases isEmpty_or_nonempty ι
  · simp at hx
  · exact exists_eq_ciInf_of_finite

/-- **The limiting subdifferential of a minimum of finitely many functions** is contained in the
union of those of the functions that attain it. The functions only have to be lower semicontinuous
at the point. -/
theorem limitingSubdifferential_iInf_subset [Finite ι]
    (hlsc : ∀ i, LowerSemicontinuousAt (F i) x) :
    limitingSubdifferential (fun y ↦ ⨅ i, F i y) x ⊆
      ⋃ i ∈ {i | F i x = ⨅ j, F j x}, limitingSubdifferential (F i) x := by
  rintro u ⟨hx, hbot, xs, us, hxs, hfx, hus, hlim⟩
  choose i hi using fun k ↦ exists_eq_iInf_of_lt_top (F := F) (hus k).mem_effectiveDomain
  -- one index `j` is active infinitely often
  obtain ⟨j, hj⟩ : ∃ j, ∃ᶠ k in atTop, i k = j := by
    by_contra! hne
    obtain ⟨k, hk⟩ := (eventually_all.2 hne).exists
    exact hk _ rfl
  obtain ⟨ψ, hψ, hψj⟩ := extraction_of_frequently_atTop hj
  have hval : ∀ k, F j (xs (ψ k)) = ⨅ l, F l (xs (ψ k)) := fun k ↦ by rw [← hi, hψj]
  have hlimj : Tendsto (fun k ↦ F j (xs (ψ k))) atTop (𝓝 (⨅ l, F l x)) := by
    simp only [hval]
    exact hfx.comp hψ.tendsto_atTop
  have hjx : F j x = ⨅ l, F l x := le_antisymm
    (((hlsc j).le_liminf.trans (liminf_le_liminf_of_le (hxs.comp hψ.tendsto_atTop))).trans
      hlimj.liminf_eq.le) (iInf_le _ j)
  refine mem_iUnion₂.2 ⟨j, hjx, by rwa [mem_effectiveDomain, hjx], by rwa [hjx], xs ∘ ψ, us ∘ ψ,
    hxs.comp hψ.tendsto_atTop, by rwa [hjx], fun k ↦ (hus (ψ k)).of_iInf (hval k),
    hlim.comp hψ.tendsto_atTop⟩

end Infimum

/-! ### Separable sums -/

section Pi

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {f : ∀ i, E i → EReal}

/-- A finite sum in `EReal` is finite only if every term is. -/
theorem finite_of_sum_finite {a : ι → EReal} (h1 : ∑ i, a i < ⊤) (h2 : ⊥ < ∑ i, a i) (i : ι) :
    a i < ⊤ ∧ ⊥ < a i := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 h2
  exact (finite_of_add_finite h1 h2).1

/-- **Fréchet subgradients of a separable sum** `x ↦ ∑ i, f i (x i)` are the vectors of Fréchet
subgradients of the terms, as in [RW, Proposition 10.5][RW]. No hypothesis on the terms is needed;
the reference assumes lower semicontinuous terms with `df i (x i)(0) = 0`. -/
theorem hasFrechetSubgradientAt_sum_piLp_iff {u x : PiLp 2 E} :
    HasFrechetSubgradientAt (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) u x ↔
      ∀ i, HasFrechetSubgradientAt (f i) (u i) (x i) := by
  classical
  constructor
  · intro h i
    have hfin := finite_of_sum_finite h.mem_effectiveDomain h.bot_lt
    choose r hr using fun j ↦ show ∃ r : ℝ, f j (x j) = r from
      ⟨_, (EReal.coe_toReal (hfin j).1.ne (hfin j).2.ne').symm⟩
    set s := ∑ j ∈ Finset.univ.erase i, r j
    have hsum : ∑ j, f j (x j) = ((r i + s : ℝ) : EReal) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hr, EReal.coe_add, EReal.coe_finsetSum]
      simp only [hr]
    rw [hasFrechetSubgradientAt_iff_of_eq_coe
      (f := fun y : PiLp 2 E ↦ ∑ i, f i (y i)) hsum] at h
    rw [hasFrechetSubgradientAt_iff_of_eq_coe (hr i)]
    intro ε hε
    have hcont : Tendsto (fun z : E i ↦ x + PiLp.single 2 i (z - x i)) (𝓝 (x i)) (𝓝 x) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      simp only [add_sub_cancel_left, PiLp.norm_single]
      exact tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
    filter_upwards [hcont.eventually (h ε hε)] with z hz
    have h1 : ∑ j, f j ((x + PiLp.single 2 i (z - x i) : PiLp 2 E) j) = f i z + (s : EReal) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), EReal.coe_finsetSum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← hr j]
        simp [Finset.ne_of_mem_erase hj]
    have h2 : ⟪PiLp.single 2 i (z - x i), u⟫_ℝ = ⟪z - x i, u i⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp
    rw [h1, add_sub_cancel_left, h2, PiLp.norm_single] at hz
    rw [← (addOrderIso s).le_iff_le, addOrderIso_apply, addOrderIso_apply, ← EReal.coe_add]
    refine le_trans (le_of_eq ?_) hz
    congr 1
    ring
  · intro h
    choose r hr using fun i ↦ (h i).exists_coe
    have hsum : ∑ j, f j (x j) = ((∑ j, r j : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      simp only [hr]
    rw [hasFrechetSubgradientAt_iff_of_eq_coe (f := fun y : PiLp 2 E ↦ ∑ i, f i (y i)) hsum]
    intro ε hε
    have hN : (0 : ℝ) < Fintype.card ι + 1 := by positivity
    have h1 : ∀ i, ∀ᶠ y : PiLp 2 E in 𝓝 x,
        ((r i + ⟪y i - x i, u i⟫_ℝ - ε / (Fintype.card ι + 1) * ‖y i - x i‖ : ℝ) : EReal) ≤
          f i (y i) := fun i ↦
      ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.tendsto x).eventually
        ((hasFrechetSubgradientAt_iff_of_eq_coe (hr i)).1 (h i) _ (div_pos hε hN))
    filter_upwards [eventually_all.2 h1] with y hy
    refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hy i)
    rw [← EReal.coe_finsetSum, EReal.coe_le_coe_iff, PiLp.inner_apply, ← Finset.sum_add_distrib]
    have h2 : ∀ i, ‖y i - x i‖ ≤ ‖y - x‖ := fun i ↦ by simpa using PiLp.norm_apply_le (y - x) i
    have h3 : ∑ i, ε / (Fintype.card ι + 1) * ‖y i - x i‖ ≤ ε * ‖y - x‖ := by
      calc _ ≤ ∑ _i : ι, ε / (Fintype.card ι + 1) * ‖y - x‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h2 i) (by positivity)
        _ = Fintype.card ι / (Fintype.card ι + 1) * (ε * ‖y - x‖) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
        _ ≤ 1 * (ε * ‖y - x‖) := mul_le_mul_of_nonneg_right
            ((div_le_one hN).2 (by linarith)) (by positivity)
        _ = _ := one_mul _
    rw [Finset.sum_sub_distrib]
    simp only [PiLp.sub_apply]
    linarith

/-- Vectors of limiting subgradients of the terms are limiting subgradients of the separable sum
`x ↦ ∑ i, f i (x i)`, for all `f i`. -/
theorem mem_limitingSubdifferential_sum_piLp {u x : PiLp 2 E}
    (h : ∀ i, u i ∈ limitingSubdifferential (f i) (x i)) :
    u ∈ limitingSubdifferential (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) x := by
  choose r hr using fun i ↦ exists_coe_of_mem_limitingSubdifferential (h i)
  choose _ _ xs us hxs hfx hus hu using h
  choose a ha using fun k i ↦ (hus i k).exists_coe
  have hsum : ∑ j, f j (x j) = ((∑ j, r j : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    simp only [hr]
  refine mem_limitingSubdifferential_of_tendsto_of_eq_coe (l := atTop) (r := ∑ j, r j)
    (xs := fun k ↦ WithLp.toLp 2 fun i ↦ xs i k) (us := fun k ↦ WithLp.toLp 2 fun i ↦ us i k)
    hsum ?_ ?_ ?_ (Eventually.of_forall fun k ↦
      (hasFrechetSubgradientAt_sum_piLp_iff.2 fun i ↦ hus i k).mem_limitingSubdifferential)
  · exact ((PiLp.continuous_toLp 2 E).tendsto x.ofLp).comp (tendsto_pi_nhds.2 hxs)
  · have h1 : ∀ i, Tendsto (fun k ↦ a k i) atTop (𝓝 (r i)) := fun i ↦ by
      have := hfx i
      simp only [ha, hr] at this
      exact EReal.tendsto_coe.1 this
    simpa only [ha, ← EReal.coe_finsetSum] using EReal.tendsto_coe.2 (tendsto_finsetSum _
      fun i _ ↦ h1 i)
  · exact ((PiLp.continuous_toLp 2 E).tendsto u.ofLp).comp (tendsto_pi_nhds.2 hu)

/-- **The limiting subdifferential of a separable sum** `x ↦ ∑ i, f i (x i)` is the product of those
of the terms [RW, Proposition 10.5][RW], if every `f i` is lower semicontinuous at `x i`. The
reference assumes also that the subderivatives satisfy `df i (x i)(0) = 0`, which is not needed for
this formula. It can fail: for `f x = -√|x|` the subderivative at `0` is `-∞` in the direction
`0`. -/
theorem mem_limitingSubdifferential_sum_piLp_iff {u x : PiLp 2 E}
    (hlsc : ∀ i, LowerSemicontinuousAt (f i) (x i)) :
    u ∈ limitingSubdifferential (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) x ↔
      ∀ i, u i ∈ limitingSubdifferential (f i) (x i) := by
  classical
  refine ⟨fun h i ↦ ?_, mem_limitingSubdifferential_sum_piLp⟩
  have hfin := finite_of_sum_finite h.1 h.2.1
  choose r hr using fun j ↦ show ∃ r : ℝ, f j (x j) = r from
    ⟨_, (EReal.coe_toReal (hfin j).1.ne (hfin j).2.ne').symm⟩
  obtain ⟨-, -, xs, us, hxs, hfx, hus, hu⟩ := h
  have husi := fun k ↦ hasFrechetSubgradientAt_sum_piLp_iff.1 (hus k)
  choose a ha using fun k j ↦ (husi k j).exists_coe
  have hproj : ∀ j, Tendsto (fun k ↦ xs k j) atTop (𝓝 (x j)) := fun j ↦
    ((PiLp.proj 2 E j : PiLp 2 E →L[ℝ] E j).continuous.tendsto x).comp hxs
  have hla : ∀ j, ∀ a' < r j, ∀ᶠ k in atTop, a' < a k j := fun j a' h' ↦
    ((hproj j).eventually (hlsc j a' (show (a' : EReal) < f j (x j) by
      rw [hr]; exact EReal.coe_lt_coe_iff.2 h'))).mono fun k hk ↦ by
      simpa [ha k] using hk
  have hlb : ∀ b' < ∑ j ∈ Finset.univ.erase i, r j,
      ∀ᶠ k in atTop, b' < ∑ j ∈ Finset.univ.erase i, a k j := fun b' h' ↦ by
    have hN : (0 : ℝ) < Fintype.card ι + 1 := by positivity
    set δ := ((∑ j ∈ Finset.univ.erase i, r j) - b') / (Fintype.card ι + 1) with hδ
    have hδ0 : 0 < δ := div_pos (by linarith) hN
    filter_upwards [eventually_all.2 fun j ↦ hla j (r j - δ) (by linarith)] with k hk
    have h1 : ∑ j ∈ Finset.univ.erase i, (r j - δ) ≤ ∑ j ∈ Finset.univ.erase i, a k j :=
      Finset.sum_le_sum fun j _ ↦ (hk j).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Finset.card_le_univ _
    have h3 : δ * (Fintype.card ι + 1) = (∑ j ∈ Finset.univ.erase i, r j) - b' :=
      div_mul_cancel₀ _ hN.ne'
    nlinarith
  have hab : Tendsto (fun k ↦ a k i + ∑ j ∈ Finset.univ.erase i, a k j) atTop
      (𝓝 (r i + ∑ j ∈ Finset.univ.erase i, r j)) := by
    rw [← EReal.tendsto_coe]
    simp only [Finset.add_sum_erase _ _ (Finset.mem_univ i), EReal.coe_finsetSum]
    simpa only [ha, hr] using hfx
  refine ⟨(hfin i).1, (hfin i).2, fun k ↦ xs k i, fun k ↦ us k i, hproj i, ?_,
    fun k ↦ husi k i, ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.tendsto u).comp hu⟩
  simpa only [ha, hr] using EReal.tendsto_coe.2 (tendsto_of_tendsto_add (hla i) hlb hab)

end Pi
/-! ### Compositions with maps whose derivative is surjective -/

section Comp

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace H]
  [CompleteSpace K] {g : K → EReal} {F : H → K} {F' : H →L[ℝ] K} {v : K}

/-- A surjective bounded linear map between Hilbert spaces has a bounded linear right inverse: the
inverse of its restriction to the orthogonal complement of the kernel. Mathlib has this for
a finite-dimensional target, `ContinuousLinearMap.exists_rightInverse_of_surjective`, and, for
Banach spaces, a right inverse that need not be linear,
`ContinuousLinearMap.exists_nonlinearRightInverse_of_surjective`. -/
theorem exists_rightInverse_of_surjective (hF : Function.Surjective F') :
    ∃ R : K →L[ℝ] H, F' ∘L R = ContinuousLinearMap.id ℝ K := by
  have : CompleteSpace F'.ker := F'.isClosed_ker.completeSpace_coe
  set e := ContinuousLinearEquiv.ofBijective (F' ∘L (F'.ker)ᗮ.subtypeL) (by
      refine LinearMap.ker_eq_bot'.2 fun w hw ↦ ?_
      have h1 : (w : H) ∈ F'.ker := hw
      exact Subtype.ext (inner_self_eq_zero (𝕜 := ℝ).1 (w.2 _ h1)))
    (by
      refine LinearMap.range_eq_top.2 fun k ↦ ?_
      obtain ⟨w, rfl⟩ := hF k
      obtain ⟨a, ha, b, hb, rfl⟩ := F'.ker.exists_add_mem_mem_orthogonal w
      exact ⟨⟨b, hb⟩, by simp [show F' a = 0 from ha]⟩)
  refine ⟨(F'.ker)ᗮ.subtypeL ∘L (e.symm : K →L[ℝ] _), ?_⟩
  ext k
  exact e.apply_symm_apply k

/-- A local right inverse of `F` with parameters: if `F` is strictly differentiable at `x` and `R`
is a right inverse of the derivative `F'`, there is `ψ` with `F (ψ (h, k)) = k` near `(0, F x)`,
`ψ (0, F x) = x`, whose derivative there is `(h, k) ↦ (h - R (F' h)) + R k`. -/
private theorem exists_local_rightInverse (hF : HasStrictFDerivAt F F' x) {R : K →L[ℝ] H}
    (hR : F' ∘L R = ContinuousLinearMap.id ℝ K) :
    ∃ ψ : H × K → H, ψ (0, F x) = x ∧ (∀ᶠ p in 𝓝 ((0 : H), F x), F (ψ p) = p.2) ∧
      HasFDerivAt ψ ((ContinuousLinearMap.id ℝ H - R ∘L F') ∘L ContinuousLinearMap.fst ℝ H K +
        R ∘L ContinuousLinearMap.snd ℝ H K) (0, F x) := by
  have hR' : ∀ k, F' (R k) = k := fun k ↦ congr($hR k)
  set L : H × K →L[ℝ] H := (ContinuousLinearMap.id ℝ H - R ∘L F') ∘L ContinuousLinearMap.fst ℝ H K +
    R ∘L ContinuousLinearMap.snd ℝ H K
  set Θ : H × K → H × K := fun p ↦ (p.1, F (x + L p))
  have hL0 : x + L (0, 0) = x := by simp [L]
  have hΘ : HasStrictFDerivAt Θ
      ((ContinuousLinearEquiv.refl ℝ (H × K) : (H × K) ≃L[ℝ] (H × K)) : (H × K) →L[ℝ] (H × K))
      ((0 : H), (0 : K)) := by
    have h1 : HasStrictFDerivAt (fun p : H × K ↦ F (x + L p)) (F' ∘L L) ((0 : H), (0 : K)) :=
      HasStrictFDerivAt.comp (g := F) (f := fun p ↦ x + L p) _ (by rwa [hL0])
        (L.hasStrictFDerivAt.const_add x)
    convert (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0 : H), (0 : K)))).prodMk h1 using 1
    ext p <;> simp [L, hR']
  have hΘ0 : Θ ((0 : H), (0 : K)) = (0, F x) := by simp only [Θ, hL0]
  set G := hΘ.localInverse Θ _ _
  have hG0 : G (0, F x) = ((0 : H), (0 : K)) := by
    rw [← hΘ0]
    exact hΘ.localInverse_apply_image
  refine ⟨fun p ↦ x + L (G p), by simp only [hG0, hL0], ?_, ?_⟩
  · have := hΘ.eventually_right_inverse
    rw [hΘ0] at this
    filter_upwards [this] with p hp
    exact congrArg Prod.snd hp
  · have := hΘ.to_localInverse.hasFDerivAt
    rw [hΘ0] at this
    exact (L.hasFDerivAt.comp (0, F x) this).const_add x

/-- **Chain rule for Fréchet subgradients**, the easy inclusion: `F'† v ∈ ∂̂(g ∘ F) x` for
`v ∈ ∂̂g (F x)`, if `F` is differentiable at `x`. -/
theorem HasFrechetSubgradientAt.comp_hasFDerivAt (hv : HasFrechetSubgradientAt g v (F x))
    (hF : HasFDerivAt F F' x) : HasFrechetSubgradientAt (g ∘ F) ((F'†) v) x := by
  obtain ⟨r, hr⟩ := hv.exists_coe
  rw [hasFrechetSubgradientAt_iff_of_eq_coe hr] at hv
  rw [hasFrechetSubgradientAt_iff_of_eq_coe (f := g ∘ F) hr]
  intro ε hε
  set δ := ε / (‖v‖ + ‖F'‖ + 1) with hδ
  have hN : 0 < ‖v‖ + ‖F'‖ + 1 := by positivity
  have hδ0 : 0 < δ := div_pos hε hN
  have hδN : δ * (‖v‖ + ‖F'‖ + 1) = ε := div_mul_cancel₀ _ hN.ne'
  filter_upwards [hF.continuousAt.eventually (hv δ hδ0),
    (hasFDerivAt_iff_isLittleO.1 hF).def (lt_min hδ0 one_pos)] with y h1 h2
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) h1
  set w := F y - F x - F' (y - x) with hw
  have e : F y - F x = F' (y - x) + w := by rw [hw]; abel
  have hwn : ‖w‖ ≤ δ * ‖y - x‖ := h2.trans (by gcongr; exact min_le_left _ _)
  have hwn1 : ‖w‖ ≤ 1 * ‖y - x‖ := h2.trans (by gcongr; exact min_le_right _ _)
  have h3 : ‖F y - F x‖ ≤ (‖F'‖ + 1) * ‖y - x‖ := by
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (F'.le_opNorm _) hwn1)
  have h4 : -(δ * ‖y - x‖ * ‖v‖) ≤ ⟪w, v⟫_ℝ :=
    (neg_le_neg (mul_le_mul_of_nonneg_right hwn (norm_nonneg v))).trans
      (neg_le_of_abs_le (abs_real_inner_le_norm w v))
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h5 : ⟪F y - F x, v⟫_ℝ = ⟪F' (y - x), v⟫_ℝ + ⟪w, v⟫_ℝ := by rw [e, inner_add_left]
  rw [h5, ← hδN]
  nlinarith [mul_le_mul_of_nonneg_left h3 hδ0.le]

/-- The nontrivial inclusion of the Fréchet chain rule, with the subgradient `R† u` of `g` for a
given right inverse `R` of the derivative. -/
private theorem HasFrechetSubgradientAt.of_comp (hu : HasFrechetSubgradientAt (g ∘ F) u x)
    (hF : HasStrictFDerivAt F F' x) {R : K →L[ℝ] H}
    (hR : F' ∘L R = ContinuousLinearMap.id ℝ K) :
    HasFrechetSubgradientAt g ((R†) u) (F x) ∧ (F'†) ((R†) u) = u := by
  obtain ⟨ψ, hψ0, hψF, hψ⟩ := exists_local_rightInverse hF hR
  set L : H × K →L[ℝ] H := (ContinuousLinearMap.id ℝ H - R ∘L F') ∘L ContinuousLinearMap.fst ℝ H K +
    R ∘L ContinuousLinearMap.snd ℝ H K
  obtain ⟨r, hr⟩ := hu.exists_coe
  have hr' : g (F x) = r := hr
  rw [hasFrechetSubgradientAt_iff_of_eq_coe hr] at hu
  -- the subgradient inequality along `ψ`
  have key : ∀ ε > 0, ∀ᶠ p in 𝓝 ((0 : H), F x),
      ((r + ⟪L (p - (0, F x)), u⟫_ℝ - ε * ‖p - (0, F x)‖ : ℝ) : EReal) ≤ g p.2 := by
    intro ε hε
    set δ := ε / (‖u‖ + ‖L‖ + 1) with hδ
    have hN : 0 < ‖u‖ + ‖L‖ + 1 := by positivity
    have hδ0 : 0 < δ := div_pos hε hN
    have hδN : δ * (‖u‖ + ‖L‖ + 1) = ε := div_mul_cancel₀ _ hN.ne'
    have h1 := hψ.continuousAt.tendsto
    rw [hψ0] at h1
    filter_upwards [h1.eventually (hu δ hδ0), hψF,
      (hasFDerivAt_iff_isLittleO.1 hψ).def (lt_min hδ0 one_pos)] with p h1 h2 h3
    rw [Function.comp_apply, h2] at h1
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h1
    rw [hψ0] at h3
    set q := p - ((0 : H), F x)
    set w := ψ p - x - L q with hw
    have e : ψ p - x = L q + w := by rw [hw]; abel
    have hwn : ‖w‖ ≤ δ * ‖q‖ := h3.trans (by gcongr; exact min_le_left _ _)
    have hwn1 : ‖w‖ ≤ 1 * ‖q‖ := h3.trans (by gcongr; exact min_le_right _ _)
    have h4 : ‖ψ p - x‖ ≤ (‖L‖ + 1) * ‖q‖ := by
      rw [e, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (L.le_opNorm _) hwn1)
    have h5 : -(δ * ‖q‖ * ‖u‖) ≤ ⟪w, u⟫_ℝ :=
      (neg_le_neg (mul_le_mul_of_nonneg_right hwn (norm_nonneg u))).trans
        (neg_le_of_abs_le (abs_real_inner_le_norm w u))
    have h6 : ⟪ψ p - x, u⟫_ℝ = ⟪L q, u⟫_ℝ + ⟪w, u⟫_ℝ := by rw [e, inner_add_left]
    rw [h6, ← hδN]
    nlinarith [mul_le_mul_of_nonneg_left h4 hδ0.le]
  constructor
  · rw [hasFrechetSubgradientAt_iff_of_eq_coe hr']
    intro ε hε
    have h1 : Tendsto (fun k : K ↦ ((0 : H), k)) (𝓝 (F x)) (𝓝 (0, F x)) :=
      (Continuous.prodMk_right (0 : H)).tendsto (F x)
    filter_upwards [h1.eventually (key ε hε)] with k hk
    have e : L (((0 : H), k) - (0, F x)) = R (k - F x) := by simp [L]
    have e2 : ‖((0 : H), k) - (0, F x)‖ = ‖k - F x‖ := by simp [Prod.norm_def]
    rw [e, e2] at hk
    rwa [ContinuousLinearMap.adjoint_inner_right]
  · set P := ContinuousLinearMap.id ℝ H - R ∘L F' with hP
    have h0 : (P†) u = 0 := by
      refine eq_zero_of_forall_eventually_inner_le (x := 0) fun ε hε ↦ ?_
      have h1 : Tendsto (fun h : H ↦ (h, F x)) (𝓝 0) (𝓝 (0, F x)) :=
        (Continuous.prodMk_left (F x)).tendsto 0
      filter_upwards [h1.eventually (key ε hε)] with h hk
      have e : L ((h, F x) - (0, F x)) = P h := by simp [L, hP]
      have e2 : ‖(h, F x) - ((0 : H), F x)‖ = ‖h‖ := by simp [Prod.norm_def]
      rw [e, e2] at hk
      change _ ≤ g (F x) at hk
      rw [hr', EReal.coe_le_coe_iff] at hk
      rw [ContinuousLinearMap.adjoint_inner_right, sub_zero]
      linarith
    rw [hP, map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at h0
    exact (sub_eq_zero.1 h0).symm

/-- **Chain rule for the Fréchet subdifferential**: `∂̂(g ∘ F) x = F'† ∂̂g (F x)` if `F` is strictly
differentiable at `x` with a surjective derivative `F'`, between Hilbert spaces, for every `g`; part
of [RW, Exercise 10.7][RW] (there for `C¹` maps between Euclidean spaces). -/
theorem frechetSubdifferential_comp_of_surjective (hF : HasStrictFDerivAt F F' x)
    (hF' : Function.Surjective F') :
    frechetSubdifferential (g ∘ F) x = (F'†) '' frechetSubdifferential g (F x) := by
  obtain ⟨R, hR⟩ := exists_rightInverse_of_surjective hF'
  refine subset_antisymm ?_ ?_
  · intro u hu
    exact ⟨(R†) u, HasFrechetSubgradientAt.of_comp hu hF hR⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact HasFrechetSubgradientAt.comp_hasFDerivAt hv hF.hasFDerivAt

/-- Surjectivity of the derivative persists near a point of continuity. -/
theorem eventually_surjective_of_continuousAt {D : H → H →L[ℝ] K} (hD : ContinuousAt D x)
    (hs : Function.Surjective (D x)) : ∀ᶠ y in 𝓝 x, Function.Surjective (D y) := by
  obtain ⟨R, hR⟩ := exists_rightInverse_of_surjective hs
  have h1 : ContinuousAt (fun y ↦ D y ∘L R) x :=
    ((ContinuousLinearMap.compL ℝ K H K).flip R).continuous.continuousAt.comp hD
  have h2 : ∀ᶠ y in 𝓝 x, IsUnit (D y ∘L R) :=
    h1.eventually ((Units.isOpen (R := K →L[ℝ] K)).mem_nhds (by
      change IsUnit (D x ∘L R)
      rw [hR]; exact isUnit_one))
  filter_upwards [h2] with y ⟨U, hU⟩ k
  refine ⟨R ((↑U⁻¹ : K →L[ℝ] K) k), ?_⟩
  have := congr($(U.mul_inv) k)
  rwa [hU] at this

/-- **Chain rule for the limiting subdifferential** [RW, Exercise 10.7][RW]:
`∂_L(g ∘ F) x = (F' x)† ∂_L g (F x)` if `F` is `C¹` at `x` and `F' x` is surjective, between Hilbert
spaces and for every `g`. -/
theorem limitingSubdifferential_comp_of_surjective (hF : ContDiffAt ℝ 1 F x)
    (hF' : Function.Surjective (fderiv ℝ F x)) :
    limitingSubdifferential (g ∘ F) x =
      ((fderiv ℝ F x)†) '' limitingSubdifferential g (F x) := by
  have hD : ContinuousAt (fderiv ℝ F) x := hF.continuousAt_fderiv one_ne_zero
  have hst : ∀ᶠ y in 𝓝 x, HasStrictFDerivAt F (fderiv ℝ F y) y :=
    (hF.eventually (by simp)).mono fun y hy ↦ hy.hasStrictFDerivAt_fderiv one_ne_zero
  have hadj : ContinuousAt (fun y ↦ (fderiv ℝ F y)†) x :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := K)).continuous.continuousAt.comp hD
  refine subset_antisymm ?_ ?_
  · rintro u ⟨hx, hbot, xs, us, hxs, hfx, hus, hlim⟩
    obtain ⟨R, hR⟩ := exists_rightInverse_of_surjective hF'
    have hv : ∀ᶠ k in atTop, ∃ v, HasFrechetSubgradientAt g v (F (xs k)) ∧
        ((fderiv ℝ F (xs k))†) v = us k := by
      filter_upwards [hxs.eventually hst,
        hxs.eventually (eventually_surjective_of_continuousAt hD hF')] with k h1 h2
      have : us k ∈ frechetSubdifferential (g ∘ F) (xs k) := hus k
      rwa [frechetSubdifferential_comp_of_surjective h1 h2] at this
    obtain ⟨vs, hvs⟩ : ∃ vs : ℕ → K, ∀ᶠ k in atTop, HasFrechetSubgradientAt g (vs k) (F (xs k)) ∧
        ((fderiv ℝ F (xs k))†) (vs k) = us k := by
      classical
      refine ⟨fun k ↦ if h : ∃ v, HasFrechetSubgradientAt g v (F (xs k)) ∧
        ((fderiv ℝ F (xs k))†) v = us k then h.choose else 0, hv.mono fun k hk ↦ ?_⟩
      simp only [hk, dite_true]
      exact hk.choose_spec
    -- `vs k - (R†) (us k) = (id - (F' (xs k) R)†) (vs k)` is small relative to `vs k`
    set T : ℕ → K →L[ℝ] K := fun k ↦
      ContinuousLinearMap.id ℝ K - R† ∘L ((fderiv ℝ F (xs k))†) with hT
    have hT0 : Tendsto (fun k ↦ ‖T k‖) atTop (𝓝 0) := by
      have h1 : R† ∘L (fderiv ℝ F x)† = ContinuousLinearMap.id ℝ K := by
        rw [← ContinuousLinearMap.adjoint_comp, hR, ContinuousLinearMap.adjoint_id]
      have h2 : Tendsto (fun k ↦ R† ∘L (fderiv ℝ F (xs k))†) atTop
          (𝓝 (R† ∘L (fderiv ℝ F x)†)) :=
        ((ContinuousLinearMap.compL ℝ K H K (R†)).continuous.tendsto _).comp
          (hadj.tendsto.comp hxs)
      rw [h1] at h2
      have h3 := (h2.const_sub (ContinuousLinearMap.id ℝ K)).norm
      simpa using h3
    have hRu : Tendsto (fun k ↦ (R†) (us k)) atTop (𝓝 ((R†) u)) :=
      ((R†).continuous.tendsto u).comp hlim
    have hsub : ∀ᶠ k in atTop, ‖vs k - (R†) (us k)‖ ≤ ‖T k‖ * (2 * (‖(R†) u‖ + 1)) := by
      filter_upwards [hvs, hT0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hRu.norm.eventually (gt_mem_nhds (lt_add_one ‖(R†) u‖))] with k h1 h2 h3
      have e : vs k - (R†) (us k) = T k (vs k) := by simp [hT, h1.2]
      have h4 : ‖T k (vs k)‖ ≤ ‖T k‖ * ‖vs k‖ := (T k).le_opNorm _
      have h5 : ‖vs k‖ ≤ ‖vs k - (R†) (us k)‖ + ‖(R†) (us k)‖ := by
        simpa using norm_add_le (vs k - (R†) (us k)) ((R†) (us k))
      rw [e] at h5 ⊢
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      nlinarith [norm_nonneg (vs k)]
    have hlimv : Tendsto vs atTop (𝓝 ((R†) u)) := by
      have h1 : Tendsto (fun k ↦ vs k - (R†) (us k)) atTop (𝓝 0) :=
        squeeze_zero_norm' hsub (by simpa using hT0.mul_const (2 * (‖(R†) u‖ + 1)))
      simpa using h1.add hRu
    refine ⟨(R†) u, mem_limitingSubdifferential_of_tendsto_of_frechet hx hbot
      (hF.continuousAt.tendsto.comp hxs) hfx hlimv (hvs.mono fun k hk ↦ hk.1), ?_⟩
    have h1 : Tendsto (fun k ↦ ((fderiv ℝ F (xs k))†) (vs k)) atTop
        (𝓝 (((fderiv ℝ F x)†) ((R†) u))) :=
      isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
        ((hadj.tendsto.comp hxs).prodMk_nhds hlimv)
    exact tendsto_nhds_unique (h1.congr' (hvs.mono fun k hk ↦ hk.2)) hlim
  · rintro _ ⟨v, ⟨hx, hbot, ys, vs, hys, hgy, hvs, hlim⟩, rfl⟩
    obtain ⟨R, hR⟩ := exists_rightInverse_of_surjective hF'
    obtain ⟨ψ, hψ0, hψF, hψ⟩ := exists_local_rightInverse hst.self_of_nhds hR
    have h1 : Tendsto (fun k ↦ ((0 : H), ys k)) atTop (𝓝 (0, F x)) :=
      tendsto_const_nhds.prodMk_nhds hys
    have h2 : Tendsto (fun k ↦ ψ (0, ys k)) atTop (𝓝 x) := by
      have := hψ.continuousAt.tendsto.comp h1
      rwa [hψ0] at this
    refine mem_limitingSubdifferential_of_tendsto_of_frechet (l := atTop)
      (xs := fun k ↦ ψ (0, ys k)) (us := fun k ↦ ((fderiv ℝ F (ψ (0, ys k)))†) (vs k)) hx hbot h2 ?_
      (isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
        ((hadj.tendsto.comp h2).prodMk_nhds hlim)) ?_
    · exact hgy.congr' ((h1.eventually hψF).mono fun k hk ↦ by
        change g (ys k) = g (F (ψ (0, ys k)))
        rw [show F (ψ (0, ys k)) = ys k from hk])
    · filter_upwards [h1.eventually hψF, h2.eventually hst] with k h3 h4
      refine HasFrechetSubgradientAt.comp_hasFDerivAt ?_ h4.hasFDerivAt
      rw [show F (ψ (0, ys k)) = ys k from h3]
      exact hvs k

end Comp

end ConvexAnalysis
