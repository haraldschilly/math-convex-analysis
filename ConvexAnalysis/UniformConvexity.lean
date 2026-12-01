/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Algorithms
public import ConvexAnalysis.Minty
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Uniform and strong convexity, uniform and strong monotonicity, quasiconvexity

Variants of convexity and monotonicity [BC, Chapters 10 and 22]: uniformly and strongly convex
functions `f : H → EReal`, uniformly and strongly monotone operators `T : H → Set H`, and
quasiconvex functions. A proper lower semicontinuous uniformly convex function is supercoercive and
has exactly one minimizer, and its subdifferential is uniformly monotone; a strongly monotone
maximal monotone operator is surjective. Strong convexity of `f*` is dual to a Lipschitz gradient
of `f` [BC, Theorem 18.15][BC]. The uniformly monotone cases of the splitting methods are in
`Splitting.lean`.

## Main definitions

* `ConvexAnalysis.IsModulus φ`: `φ : ℝ → ℝ` is increasing on `[0, ∞)` and positive on `(0, ∞)`,
  the conditions on a modulus in [BC, Definitions 10.7 and 22.1][BC].
* `ConvexAnalysis.UniformConvexFun φ f`: `f : E → EReal` is uniformly convex with modulus `φ`,
  `f (a x + b y) ≤ a s + b t - a b φ ‖x - y‖` for real `s ≥ f x`, `t ≥ f y`
  [BC, Definition 10.7][BC]; `ConvexAnalysis.StrongConvexFun m f` is the modulus
  `r ↦ m / 2 * r ^ 2`.
* `ConvexAnalysis.IsUniformlyMonotoneOn T C φ` ([BC, Definition 22.1 (iii)][BC],
  [BC, Remark 22.3][BC]), `ConvexAnalysis.IsStronglyMonotone T β`
  ([BC, Definition 22.1 (iv)][BC]) and `ConvexAnalysis.IsUniformlyMonotoneOnBounded T` (uniformly
  monotone on every bounded set, the hypothesis of [BC, Theorems 26.11 (vi) and 26.14 (iii)][BC]).
* Quasiconvexity is Mathlib's `QuasiconvexOn ℝ univ f`, which applies to `f : E → EReal`
  directly; `ConvexAnalysis.quasiconvexOn_univ_iff_convex_setOf_le_coe` gives the form of
  [BC, Definition 10.20][BC] with real levels.

## Main statements

* `ConvexAnalysis.uniformConvexFun_coe_iff`, `ConvexAnalysis.strongConvexFun_coe_iff`,
  `ConvexAnalysis.uniformConvexFun_coe_add_convexIndicator_iff`: for real valued `f` the notions
  are Mathlib's `UniformConvexOn` and `StrongConvexOn`.
* `ConvexAnalysis.strongConvexFun_iff_convexFun_sub`: `f` is `m`-strongly convex iff
  `f - (m / 2) ‖·‖²` is convex [BC, Proposition 10.8][BC].
* `ConvexAnalysis.UniformConvexFun.add_inner_add_le`: `f x + ⟪y - x, u⟫ + φ ‖y - x‖ ≤ f y` for
  `u ∈ ∂f x` ([BC, Proposition 17.26 (i)][BC]); hence `∂f` is uniformly monotone with modulus
  `2 φ` and strongly monotone for strongly convex `f`
  (`ConvexAnalysis.UniformConvexFun.isUniformlyMonotoneOn_subdifferential`,
  `ConvexAnalysis.StrongConvexFun.isStronglyMonotone_subdifferential`,
  [BC, Example 22.4 (iii), (iv)][BC]).
* `ConvexAnalysis.UniformConvexFun.eventually_mul_norm_le` and
  `ConvexAnalysis.UniformConvexFun.existsUnique_isMinOn`: a proper lower semicontinuous uniformly
  convex function on a Hilbert space is **supercoercive** and has **exactly one minimizer**
  ([BC, Proposition 17.26 (ii), (iii)][BC]); for strongly convex functions
  `ConvexAnalysis.StrongConvexFun.eventually_mul_norm_le` and
  `ConvexAnalysis.StrongConvexFun.existsUnique_isMinOn` ([BC, Corollary 11.17][BC]).
* `ConvexAnalysis.IsMaximalMonotone.existsUnique_mem_of_isStronglyMonotone`: a maximal monotone
  `β`-strongly monotone operator, `β > 0`, is **surjective with unique preimages**, in particular
  it has exactly one zero ([BC, Proposition 22.11 (ii)][BC], [BC, Corollary 23.37 (ii)][BC]); an
  operator uniformly monotone on bounded sets has at most one zero
  (`ConvexAnalysis.IsUniformlyMonotoneOnBounded.subsingleton_setOf_mem`).
* `ConvexAnalysis.StrongConvexFun.hasGradientAt_fenchelConjugate` and
  `ConvexAnalysis.StrongConvexFun.exists_hasGradientAt_fenchelConjugate`: the conjugate of a
  proper lower semicontinuous `m`-strongly convex function is Fréchet differentiable with an
  `m⁻¹`-Lipschitz gradient, the point `x` with `u ∈ ∂f x`. Conversely
  `ConvexAnalysis.strongConvexFun_fenchelConjugate_of_descent`: the descent inequality with
  constant `L` makes `f*` `L⁻¹`-strongly convex. Together
  `ConvexAnalysis.strongConvexFun_fenchelConjugate_iff`: a lower semicontinuous convex
  `f : H → ℝ` has an `L`-Lipschitz gradient iff `f*` is `L⁻¹`-strongly convex
  ([BC, Theorem 18.15][BC], (i) ⇔ (vii)).
* Quasiconvex functions: convex functions are quasiconvex (`ConvexAnalysis.ConvexFun.quasiconvexOn`,
  [BC, Example 10.21][BC]), suprema and minima with constants are quasiconvex
  (`ConvexAnalysis.quasiconvexOn_iSup`, `ConvexAnalysis.QuasiconvexOn.min_const`,
  [BC, Proposition 10.24, Example 10.23][BC]), and lower semicontinuous quasiconvex functions are
  weakly lower semicontinuous
  (`ConvexAnalysis.QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm`,
  [BC, Proposition 10.25][BC]). The characterization by `f (a x + b y) ≤ max (f x) (f y)`
  [BC, Proposition 10.26][BC] is Mathlib's `quasiconvexOn_iff_le_max`.

## Implementation notes

As for `ConvexAnalysis.ConvexFun`, uniform convexity of `f : E → EReal` is stated with real upper
bounds `s ≥ f x`, `t ≥ f y` in place of the values, so it needs no arithmetic in `EReal`; for
proper `f` it is the inequality [BC, (10.2)][BC] on `dom f`, and points outside `dom f` impose no
condition. The modulus `φ : ℝ → ℝ` has real values, as in Mathlib's `UniformConvexOn`; the
conditions on it are a separate hypothesis `ConvexAnalysis.IsModulus φ`, and a modulus of [BC]
with values in `[0, ∞]` can be replaced by its minimum with `1`.

[BC] proves supercoercivity with the exact modulus of convexity and its growth
`ϕ (γ t) ≥ γ² ϕ t` [BC, Proposition 10.12][BC]. Here the second differences of `f` at `n + 1`
equally spaced points of a segment give the quadratic growth directly
(`ConvexAnalysis.UniformConvexFun.eventually_mul_norm_le`). The minimizer is the limit of a
minimizing sequence, a Cauchy sequence by uniform convexity, and the surjectivity of a strongly
monotone maximal monotone `T` follows from Minty's theorem for `T - β id`, without the coercivity
argument of [BC, Corollary 21.24][BC].

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 10, 11, 17, 18 and 22.

## Tags

uniformly convex function, strongly convex function, modulus of convexity, supercoercive function,
uniformly monotone operator, strongly monotone operator, quasiconvex function, Fenchel conjugate,
Lipschitz gradient
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

section Modulus

variable {φ : ℝ → ℝ}

/-- `φ : ℝ → ℝ` is a **modulus** of uniform convexity or monotonicity: it is increasing on
`[0, ∞)` and positive on `(0, ∞)`, the conditions of [BC, Definitions 10.7 and 22.1][BC]
("increasing and vanishing only at `0`"). The value `φ 0` plays no role, and `φ` is real valued:
a modulus with values in `[0, ∞]` can be replaced by its minimum with `1`. -/
structure IsModulus (φ : ℝ → ℝ) : Prop where
  /-- A modulus is increasing on `[0, ∞)`. -/
  monotoneOn : MonotoneOn φ (Ici 0)
  /-- A modulus is positive on `(0, ∞)`. -/
  pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < φ t

/-- `t ↦ c t²` is a modulus for `c > 0`; it is the modulus of strong convexity and strong
monotonicity. -/
theorem isModulus_const_mul_sq {c : ℝ} (hc : 0 < c) : IsModulus fun t ↦ c * t ^ 2 where
  monotoneOn _ ha _ _ hab := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hc.le
  pos _ ht := by positivity

/-- A modulus is nonnegative on `(0, ∞)`. -/
theorem IsModulus.nonneg (hφ : IsModulus φ) {t : ℝ} (ht : 0 < t) : 0 ≤ φ t :=
  (hφ.pos ht).le

/-- If `φ t ≤ 0` for a modulus `φ` and `t ≥ 0`, then `t = 0`. -/
theorem IsModulus.eq_zero_of_le_zero (hφ : IsModulus φ) {t : ℝ} (ht : 0 ≤ t) (h : φ t ≤ 0) :
    t = 0 := by
  by_contra hne
  exact (hφ.pos (lt_of_le_of_ne ht (Ne.symm hne))).not_ge h

/-- If `φ (t k) ≤ r k` for a modulus `φ`, `t k ≥ 0` and `r k → 0`, then `t k → 0`. This is how a
modulus turns convergence of the monotonicity or convexity defect into convergence in norm. -/
theorem IsModulus.tendsto_zero {ι : Type*} {l : Filter ι} {t r : ι → ℝ} (hφ : IsModulus φ)
    (ht : ∀ k, 0 ≤ t k) (h : ∀ k, φ (t k) ≤ r k) (hr : Tendsto r l (𝓝 0)) :
    Tendsto t l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hr.eventually (gt_mem_nhds (hφ.pos hε))] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (ht k)]
  by_contra hle
  rw [not_lt] at hle
  have := hφ.monotoneOn (mem_Ici.2 hε.le) (mem_Ici.2 (ht k)) hle
  linarith [h k]

end Modulus

section Functions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ ψ : ℝ → ℝ} {f : E → EReal}
  {m : ℝ}

/-- `f : E → EReal` is **uniformly convex with modulus `φ`** [BC, Definition 10.7][BC]: for
`f x ≤ s`, `f y ≤ t` (real `s`, `t`) and `a, b ≥ 0` with `a + b = 1`,
`f (a x + b y) ≤ a s + b t - a b φ ‖x - y‖`. As for `ConvexAnalysis.ConvexFun`, the values of `f`
enter through real upper bounds, so no arithmetic in `EReal` is needed; for proper `f` this is
[BC, (10.2)][BC], and for real valued `f` it is Mathlib's `UniformConvexOn univ φ f`
(`ConvexAnalysis.uniformConvexFun_coe_iff`). The conditions on `φ` are separate
(`ConvexAnalysis.IsModulus`). -/
def UniformConvexFun (φ : ℝ → ℝ) (f : E → EReal) : Prop :=
  ∀ ⦃x y : E⦄ ⦃s t : ℝ⦄, f x ≤ s → f y ≤ t → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤ ((a * s + b * t - a * b * φ ‖x - y‖ : ℝ) : EReal)

/-- `f : E → EReal` is **`m`-strongly convex** [BC, Definition 10.7][BC]: uniformly convex with
modulus `r ↦ m / 2 * r ^ 2`, the modulus of Mathlib's `StrongConvexOn`
(`ConvexAnalysis.strongConvexFun_coe_iff`). [BC] calls this "strongly convex with constant
`m`". -/
def StrongConvexFun (m : ℝ) (f : E → EReal) : Prop :=
  UniformConvexFun (fun r ↦ m / (2 : ℝ) * r ^ 2) f

/-- For a real valued function, `ConvexAnalysis.UniformConvexFun` is Mathlib's
`UniformConvexOn univ`. -/
theorem uniformConvexFun_coe_iff {f : E → ℝ} :
    UniformConvexFun φ (fun x ↦ (f x : EReal)) ↔ UniformConvexOn univ φ f := by
  constructor
  · intro h
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := h (s := f x) (t := f y) le_rfl le_rfl ha hb hab
    rw [EReal.coe_le_coe_iff] at h1
    simpa only [smul_eq_mul] using h1
  · rintro ⟨-, h⟩ x y s t hs ht a b ha hb hab
    rw [EReal.coe_le_coe_iff] at hs ht ⊢
    have h1 := h (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_left ht hb]

/-- For a real valued function, `ConvexAnalysis.StrongConvexFun` is Mathlib's
`StrongConvexOn univ`. -/
theorem strongConvexFun_coe_iff {f : E → ℝ} :
    StrongConvexFun m (fun x ↦ (f x : EReal)) ↔ StrongConvexOn univ m f :=
  uniformConvexFun_coe_iff

/-- `f + ι_s` is uniformly convex with modulus `φ` iff `f` is uniformly convex on `s` with modulus
`φ` in the sense of Mathlib's `UniformConvexOn s φ f` (which includes the convexity of `s`); this
is the uniform convexity on `s` of [BC, (10.3)][BC] for convex `s`. -/
theorem uniformConvexFun_coe_add_convexIndicator_iff {f : E → ℝ} {s : Set E} :
    UniformConvexFun φ (fun x ↦ (f x : EReal) + convexIndicator s x) ↔ UniformConvexOn s φ f := by
  have hval : ∀ {x} {c : ℝ}, (f x : EReal) + convexIndicator s x ≤ c ↔ x ∈ s ∧ f x ≤ c := by
    intro x c
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx]
  constructor
  · intro h
    have hs : Convex ℝ s := fun x hx y hy a b ha hb hab ↦
      (hval.1 (h (s := f x) (t := f y) (hval.2 ⟨hx, le_rfl⟩) (hval.2 ⟨hy, le_rfl⟩) ha hb
        hab)).1
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := (hval.1 (h (s := f x) (t := f y) (hval.2 ⟨hx, le_rfl⟩) (hval.2 ⟨hy, le_rfl⟩) ha hb
      hab)).2
    simpa only [smul_eq_mul] using h1
  · rintro ⟨hs, h⟩ x y s' t hx hy a b ha hb hab
    obtain ⟨hxs, hx⟩ := hval.1 hx
    obtain ⟨hys, hy⟩ := hval.1 hy
    refine hval.2 ⟨hs hxs hys ha hb hab, ?_⟩
    have h1 := h hxs hys ha hb hab
    simp only [smul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- A uniformly convex function is uniformly convex with every smaller modulus. -/
theorem UniformConvexFun.mono (hf : UniformConvexFun φ f) (hψφ : ∀ r, 0 ≤ r → ψ r ≤ φ r) :
    UniformConvexFun ψ f := fun x y _ _ hx hy a b ha hb hab ↦
  (hf hx hy ha hb hab).trans (EReal.coe_le_coe_iff.2 (by
    nlinarith [mul_le_mul_of_nonneg_left (hψφ _ (norm_nonneg (x - y))) (mul_nonneg ha hb)]))

/-- An `m`-strongly convex function is `m'`-strongly convex for `m' ≤ m`. -/
theorem StrongConvexFun.mono {m' : ℝ} (hf : StrongConvexFun m f) (hm : m' ≤ m) :
    StrongConvexFun m' f :=
  UniformConvexFun.mono hf fun r _ ↦ by
    have := sq_nonneg r
    nlinarith

/-- A uniformly convex function with a modulus that is nonnegative on `(0, ∞)` is convex
([BC, Definition 10.7][BC] and the remark after it). -/
theorem UniformConvexFun.convexFun (hf : UniformConvexFun φ f) (hφ : ∀ r, 0 < r → 0 ≤ φ r) :
    ConvexFun f := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
  simp only [mem_epigraph, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  by_cases hxy : x = y
  · subst hxy
    rw [Convex.combo_self hab]
    obtain rfl : a = 1 - b := by linarith
    rcases le_total s t with hst | hst
    · exact hx.trans (EReal.coe_le_coe_iff.2 (by nlinarith [mul_nonneg hb (sub_nonneg.2 hst)]))
    · exact hy.trans (EReal.coe_le_coe_iff.2 (by nlinarith [mul_nonneg ha (sub_nonneg.2 hst)]))
  · refine (hf hx hy ha hb hab).trans (EReal.coe_le_coe_iff.2 ?_)
    have := hφ _ (norm_pos_iff.2 (sub_ne_zero.2 hxy))
    nlinarith [mul_nonneg (mul_nonneg ha hb) this]

/-- An `m`-strongly convex function with `m ≥ 0` is convex. -/
theorem StrongConvexFun.convexFun (hf : StrongConvexFun m f) (hm : 0 ≤ m) : ConvexFun f :=
  UniformConvexFun.convexFun hf fun _ _ ↦ by positivity

/-- A uniformly convex function with a modulus `φ` (`ConvexAnalysis.IsModulus`) is convex. -/
theorem UniformConvexFun.convexFun_of_isModulus (hf : UniformConvexFun φ f) (hφ : IsModulus φ) :
    ConvexFun f :=
  hf.convexFun fun _ hr ↦ hφ.nonneg hr

end Functions

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : ℝ → ℝ} {f : H → EReal}
  {m : ℝ} {u v x y : H}

/-- The identity behind [BC, Proposition 10.8][BC] (Mathlib's private `aux_sub` in
`Mathlib.Analysis.Convex.Strong`, with real bounds in place of values). -/
private theorem combo_add_half_norm_sq {a b s t : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hab : a + b = 1)
    (x y : H) :
    a * (s + m / 2 * ‖x‖ ^ 2) + b * (t + m / 2 * ‖y‖ ^ 2) - a * b * (m / 2 * ‖x - y‖ ^ 2) =
      a * s + b * t + m / 2 * ‖a • x + b • y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
  obtain rfl := eq_sub_of_add_eq hab
  ring

/-- For real `c` and `s`, `f x - c ≤ s ↔ f x ≤ s + c`. -/
private theorem sub_coe_le_coe_iff {a : EReal} {c s : ℝ} :
    a - (c : EReal) ≤ (s : EReal) ↔ a ≤ ((s + c : ℝ) : EReal) := by
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)),
    EReal.coe_add]

/-- For real `c` and `s`, `a + c ≤ s ↔ a ≤ s - c`. -/
private theorem add_coe_le_coe_iff {a : EReal} {c s : ℝ} :
    a + (c : EReal) ≤ (s : EReal) ↔ a ≤ ((s - c : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c))
    (.inl (EReal.coe_ne_top c))]

/-- **Strong convexity via convexity** [BC, Proposition 10.8][BC]: `f` is `m`-strongly convex iff
`f - (m / 2) ‖·‖²` is convex, for every `f : H → EReal` and every `m` ([BC] states it for proper
`f` and `m > 0`). For real valued `f` this is Mathlib's `strongConvexOn_iff_convex`. -/
theorem strongConvexFun_iff_convexFun_sub :
    StrongConvexFun m f ↔ ConvexFun fun x ↦ f x - ((m / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  constructor
  · rintro hf ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
    simp only [mem_epigraph, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
    rw [sub_coe_le_coe_iff] at hx hy ⊢
    have h := hf hx hy ha hb hab
    rwa [combo_add_half_norm_sq hb ha hab] at h
  · intro hg x y s t hx hy a b ha hb hab
    have hx' : f x - ((m / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≤ ((s - m / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
      rw [sub_coe_le_coe_iff, sub_add_cancel]
      exact hx
    have hy' : f y - ((m / 2 * ‖y‖ ^ 2 : ℝ) : EReal) ≤ ((t - m / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by
      rw [sub_coe_le_coe_iff, sub_add_cancel]
      exact hy
    have h := hg.apply_smul_add_smul_le hx' hy' ha hb hab
    rw [sub_coe_le_coe_iff] at h
    refine h.trans (le_of_eq ?_)
    have e := combo_add_half_norm_sq (m := m) (s := s - m / 2 * ‖x‖ ^ 2)
      (t := t - m / 2 * ‖y‖ ^ 2) hb ha hab x y
    simp only [sub_add_cancel] at e
    rw [e]

/-- For a convex `g`, `g + (m / 2) ‖·‖²` is `m`-strongly convex. -/
theorem ConvexFun.strongConvexFun_add (hg : ConvexFun f) (m : ℝ) :
    StrongConvexFun m fun x ↦ f x + ((m / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [strongConvexFun_iff_convexFun_sub]
  convert hg using 2 with x
  rw [EReal.add_sub_cancel_right]

/-- The tilt `f + ⟪a, ·⟫` of a uniformly convex function is uniformly convex with the same
modulus. -/
theorem UniformConvexFun.add_inner (hf : UniformConvexFun φ f) (a : H) :
    UniformConvexFun φ fun x ↦ f x + ⟪a, x⟫_ℝ := by
  intro x y s t hx hy α β hα hβ hαβ
  rw [add_coe_le_coe_iff] at hx hy ⊢
  refine (hf hx hy hα hβ hαβ).trans (le_of_eq ?_)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  congr 1
  ring

/-- **The subgradient inequality of a uniformly convex function** ([BC, Proposition 17.26 (i)][BC]
with a subgradient in place of the directional derivative, as in the proof of
[BC, Example 22.4 (iii)][BC]): if `u ∈ ∂f x`, then `f x + ⟪y - x, u⟫ + φ ‖y - x‖ ≤ f y`. -/
theorem UniformConvexFun.add_inner_add_le (hf : UniformConvexFun φ f)
    (hu : HasSubgradientAt f u x) (y : H) :
    f x + ((⟪y - x, u⟫_ℝ + φ ‖y - x‖ : ℝ) : EReal) ≤ f y := by
  obtain ⟨r, hr⟩ := hu.exists_coe
  rcases eq_or_ne (f y) ⊤ with hy | hy
  · rw [hy]
    exact le_top
  obtain ⟨t, ht⟩ : ∃ t : ℝ, f y = t :=
    ⟨(f y).toReal, (EReal.coe_toReal hy (hu.isProper.ne_bot y)).symm⟩
  rw [hr, ht, ← EReal.coe_add, EReal.coe_le_coe_iff]
  -- for `α ∈ (0, 1)`: `⟪y - x, u⟫ + (1 - α) φ ‖y - x‖ ≤ t - r`
  have key : ∀ α : ℝ, 0 < α → α < 1 → ⟪y - x, u⟫_ℝ + (1 - α) * φ ‖y - x‖ ≤ t - r := by
    intro α h0 h1
    have h := hf (x := y) (y := x) ht.le hr.le h0.le (by linarith : (0 : ℝ) ≤ 1 - α) (by ring)
    have hs := hu.le (α • y + (1 - α) • x)
    rw [hr, show α • y + (1 - α) • x - x = α • (y - x) by module, real_inner_smul_left,
      ← EReal.coe_add] at hs
    have h2 := EReal.coe_le_coe_iff.1 (hs.trans h)
    have h3 : α * (⟪y - x, u⟫_ℝ + (1 - α) * φ ‖y - x‖) ≤ α * (t - r) := by nlinarith
    exact le_of_mul_le_mul_left h3 h0
  -- let `α → 0`
  have hlim : Tendsto (fun α : ℝ ↦ ⟪y - x, u⟫_ℝ + (1 - α) * φ ‖y - x‖) (𝓝[>] 0)
      (𝓝 (⟪y - x, u⟫_ℝ + φ ‖y - x‖)) := by
    have hc : Continuous fun α : ℝ ↦ ⟪y - x, u⟫_ℝ + (1 - α) * φ ‖y - x‖ := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), ⟪y - x, u⟫_ℝ + (1 - α) * φ ‖y - x‖ ≤ t - r := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα using key α hα.1 hα.2
  have := le_of_tendsto hlim hev
  linarith

/-- The subgradient inequality of an `m`-strongly convex function: if `u ∈ ∂f x`, then
`f x + ⟪y - x, u⟫ + (m / 2) ‖y - x‖² ≤ f y`. For real valued differentiable `f` this is
`ConvexAnalysis.StrongConvexOn.add_hasGradientWithinAt_add_le`. -/
theorem StrongConvexFun.add_inner_add_le (hf : StrongConvexFun m f)
    (hu : HasSubgradientAt f u x) (y : H) :
    f x + ((⟪y - x, u⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y :=
  UniformConvexFun.add_inner_add_le hf hu y

end InnerProduct

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T S : H → Set H}
  {C D : Set H} {φ : ℝ → ℝ} {β : ℝ} {f : H → EReal} {m : ℝ}

/-- `T : H → Set H` is **uniformly monotone on `C` with modulus `φ`**
([BC, Definition 22.1 (iii)][BC], and [BC, Remark 22.3][BC] for a subset `C`):
`⟪x - y, u - v⟫ ≥ φ ‖x - y‖` for `x, y ∈ C`, `u ∈ T x`, `v ∈ T y`. With `C = univ` this is
uniform monotonicity. The conditions on `φ` are separate (`ConvexAnalysis.IsModulus`). -/
def IsUniformlyMonotoneOn (T : H → Set H) (C : Set H) (φ : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃u v⦄, u ∈ T x → v ∈ T y → φ ‖x - y‖ ≤ ⟪x - y, u - v⟫_ℝ

/-- `T : H → Set H` is **`β`-strongly monotone** [BC, Definition 22.1 (iv)][BC]:
`⟪x - y, u - v⟫ ≥ β ‖x - y‖²` for `u ∈ T x`, `v ∈ T y`; that is, `T - β id` is monotone
(`ConvexAnalysis.isStronglyMonotone_iff_isMonotoneOp_sub`). -/
def IsStronglyMonotone (T : H → Set H) (β : ℝ) : Prop :=
  ∀ ⦃x y u v⦄, u ∈ T x → v ∈ T y → β * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ

/-- `T : H → Set H` is **uniformly monotone on bounded sets**: on every bounded set `C`, `T` is
uniformly monotone with some modulus. This is the hypothesis "uniformly monotone on every nonempty
bounded subset of `dom T`" of [BC, Theorems 26.11 (vi) and 26.14 (iii)][BC]. -/
def IsUniformlyMonotoneOnBounded (T : H → Set H) : Prop :=
  ∀ C : Set H, IsBounded C → ∃ φ, IsModulus φ ∧ IsUniformlyMonotoneOn T C φ

/-- Uniform monotonicity on a set passes to subsets. -/
theorem IsUniformlyMonotoneOn.mono (hT : IsUniformlyMonotoneOn T C φ) (hDC : D ⊆ C) :
    IsUniformlyMonotoneOn T D φ :=
  fun _ hx _ hy _ _ hu hv ↦ hT (hDC hx) (hDC hy) hu hv

/-- A uniformly monotone operator (on all of `H`, with a modulus nonnegative on `(0, ∞)`) is
monotone. -/
theorem IsUniformlyMonotoneOn.isMonotoneOp (hT : IsUniformlyMonotoneOn T univ φ)
    (hφ : ∀ t, 0 < t → 0 ≤ φ t) : IsMonotoneOp T := by
  intro x y u v hu hv
  by_cases hxy : x = y
  · rw [hxy, sub_self, inner_zero_left]
  · exact (hφ _ (norm_pos_iff.2 (sub_ne_zero.2 hxy))).trans (hT (mem_univ x) (mem_univ y) hu hv)

/-- `T` is `β`-strongly monotone iff `T - β id` is monotone [BC, Definition 22.1 (iv)][BC]. -/
theorem isStronglyMonotone_iff_isMonotoneOp_sub :
    IsStronglyMonotone T β ↔ IsMonotoneOp fun x ↦ T x - {β • x} := by
  constructor
  · rintro h x y _ _ ⟨u, hu, _, rfl, rfl⟩ ⟨v, hv, _, rfl, rfl⟩
    have h1 := h hu hv
    rw [show u - β • x - (v - β • y) = (u - v) - β • (x - y) by rw [smul_sub]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  · intro h x y u v hu hv
    have h1 := h (Set.sub_mem_sub hu (mem_singleton (β • x)))
      (Set.sub_mem_sub hv (mem_singleton (β • y)))
    rw [show u - β • x - (v - β • y) = (u - v) - β • (x - y) by rw [smul_sub]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    linarith

/-- A `β`-strongly monotone operator is uniformly monotone with modulus `t ↦ β t²` on every set. -/
theorem IsStronglyMonotone.isUniformlyMonotoneOn (hT : IsStronglyMonotone T β) (C : Set H) :
    IsUniformlyMonotoneOn T C fun t ↦ β * t ^ 2 :=
  fun _ _ _ _ _ _ hu hv ↦ hT hu hv

/-- A `β`-strongly monotone operator with `β ≥ 0` is monotone. -/
theorem IsStronglyMonotone.isMonotoneOp (hT : IsStronglyMonotone T β) (hβ : 0 ≤ β) :
    IsMonotoneOp T :=
  fun _ _ _ _ hu hv ↦ (by positivity : 0 ≤ β * _).trans (hT hu hv)

/-- A uniformly monotone operator with a modulus is uniformly monotone on bounded sets. -/
theorem IsUniformlyMonotoneOn.isUniformlyMonotoneOnBounded (hT : IsUniformlyMonotoneOn T univ φ)
    (hφ : IsModulus φ) : IsUniformlyMonotoneOnBounded T :=
  fun _ _ ↦ ⟨φ, hφ, hT.mono (subset_univ _)⟩

/-- A `β`-strongly monotone operator with `β > 0` is uniformly monotone on bounded sets. -/
theorem IsStronglyMonotone.isUniformlyMonotoneOnBounded (hT : IsStronglyMonotone T β)
    (hβ : 0 < β) : IsUniformlyMonotoneOnBounded T :=
  (hT.isUniformlyMonotoneOn univ).isUniformlyMonotoneOnBounded (isModulus_const_mul_sq hβ)

/-- The sum of an operator uniformly monotone on `C` and a monotone operator is uniformly monotone
on `C` with the same modulus. -/
theorem IsUniformlyMonotoneOn.add (hT : IsUniformlyMonotoneOn T C φ) (hS : IsMonotoneOp S) :
    IsUniformlyMonotoneOn (fun x ↦ T x + S x) C φ := by
  rintro x hx y hy _ _ ⟨u, hu, u', hu', rfl⟩ ⟨v, hv, v', hv', rfl⟩
  rw [show u + u' - (v + v') = (u - v) + (u' - v') by abel, inner_add_right]
  linarith [hT hx hy hu hv, hS hu' hv']

/-- The sum of a monotone operator and an operator uniformly monotone on `C` is uniformly
monotone on `C` with the same modulus. -/
theorem IsUniformlyMonotoneOn.add_left (hT : IsUniformlyMonotoneOn T C φ) (hS : IsMonotoneOp S) :
    IsUniformlyMonotoneOn (fun x ↦ S x + T x) C φ := by
  simpa only [add_comm (S _)] using hT.add hS

/-- The sum of an operator uniformly monotone on bounded sets and a monotone operator is uniformly
monotone on bounded sets. -/
theorem IsUniformlyMonotoneOnBounded.add (hT : IsUniformlyMonotoneOnBounded T)
    (hS : IsMonotoneOp S) : IsUniformlyMonotoneOnBounded fun x ↦ T x + S x := fun C hC ↦
  let ⟨φ, hφ, h⟩ := hT C hC
  ⟨φ, hφ, h.add hS⟩

/-- The sum of a monotone operator and an operator uniformly monotone on bounded sets is
uniformly monotone on bounded sets. -/
theorem IsUniformlyMonotoneOnBounded.add_left (hT : IsUniformlyMonotoneOnBounded T)
    (hS : IsMonotoneOp S) : IsUniformlyMonotoneOnBounded fun x ↦ S x + T x := fun C hC ↦
  let ⟨φ, hφ, h⟩ := hT C hC
  ⟨φ, hφ, h.add_left hS⟩

/-- An operator uniformly monotone on `C` takes no value at two different points of `C`: if
`w ∈ T x` and `w ∈ T y` with `x, y ∈ C`, then `x = y`. -/
theorem IsUniformlyMonotoneOn.eq_of_mem (hT : IsUniformlyMonotoneOn T C φ) (hφ : IsModulus φ)
    {x y w : H} (hx : x ∈ C) (hy : y ∈ C) (hwx : w ∈ T x) (hwy : w ∈ T y) : x = y := by
  have h := hT hx hy hwx hwy
  rw [sub_self, inner_zero_right] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (hφ.eq_zero_of_le_zero (norm_nonneg _) h))

/-- An operator uniformly monotone on bounded sets has at most one zero, and more generally takes
each value `w` at most once: `T⁻¹ w` is a subsingleton (such an operator is strictly monotone, and
[BC, Proposition 23.35][BC] is the case `w = 0` for strictly monotone operators). -/
theorem IsUniformlyMonotoneOnBounded.subsingleton_setOf_mem (hT : IsUniformlyMonotoneOnBounded T)
    (w : H) : {x | w ∈ T x}.Subsingleton := by
  intro x hx y hy
  obtain ⟨φ, hφ, h⟩ := hT {x, y} ((Set.finite_singleton y).insert x).isBounded
  exact h.eq_of_mem hφ (mem_insert x _) (mem_insert_of_mem x rfl) hx hy

/-- **Uniform monotonicity of the subdifferential** [BC, Example 22.4 (iii)][BC]: the
subdifferential of a function uniformly convex with modulus `φ` is uniformly monotone with
modulus `2 φ`. -/
theorem UniformConvexFun.isUniformlyMonotoneOn_subdifferential (hf : UniformConvexFun φ f) :
    IsUniformlyMonotoneOn (subdifferential f) univ fun t ↦ 2 * φ t := by
  intro x _ y _ u v hu hv
  have h1 := hf.add_inner_add_le hu y
  have h2 := hf.add_inner_add_le hv x
  obtain ⟨r, hr⟩ := hu.exists_coe
  obtain ⟨t, ht⟩ := hv.exists_coe
  rw [hr, ht, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  rw [norm_sub_rev y x] at h1
  have e : ⟪x - y, u - v⟫_ℝ = -⟪y - x, u⟫_ℝ - ⟪x - y, v⟫_ℝ := by
    rw [inner_sub_right, ← neg_sub x y, inner_neg_left]
    ring
  rw [e]
  linarith

/-- **Strong monotonicity of the subdifferential** [BC, Example 22.4 (iv)][BC]: the
subdifferential of an `m`-strongly convex function is `m`-strongly monotone. For real valued
differentiable `f` this is
`ConvexAnalysis.StrongConvexOn.mul_norm_sub_sq_le_inner_of_hasGradientWithinAt`. -/
theorem StrongConvexFun.isStronglyMonotone_subdifferential (hf : StrongConvexFun m f) :
    IsStronglyMonotone (subdifferential f) m := fun x y _ _ hu hv ↦ by
  have h := UniformConvexFun.isUniformlyMonotoneOn_subdifferential hf (mem_univ x) (mem_univ y)
    hu hv
  simp only at h
  linarith

/-- The subdifferential of a function uniformly convex with a modulus is uniformly monotone on
bounded sets. -/
theorem UniformConvexFun.isUniformlyMonotoneOnBounded_subdifferential
    (hf : UniformConvexFun φ f) (hφ : IsModulus φ) :
    IsUniformlyMonotoneOnBounded (subdifferential f) :=
  hf.isUniformlyMonotoneOn_subdifferential.isUniformlyMonotoneOnBounded
    ⟨fun _ ha _ hb hab ↦ by linarith [hφ.monotoneOn ha hb hab],
      fun _ ht ↦ by linarith [hφ.pos ht]⟩

/-- `T - β id` is maximal monotone if `T` is maximal monotone and `β`-strongly monotone,
`β ≥ 0`. -/
theorem IsMaximalMonotone.sub_smul_id (hT : IsMaximalMonotone T) (hs : IsStronglyMonotone T β)
    (hβ : 0 ≤ β) : IsMaximalMonotone fun x ↦ T x - {β • x} := by
  refine ⟨isStronglyMonotone_iff_isMonotoneOp_sub.1 hs, fun x w hrel ↦ ?_⟩
  have hmem : w + β • x ∈ T x := hT.2 x _ fun y v hv ↦ by
    have h := hrel y (v - β • y) (Set.sub_mem_sub hv (mem_singleton _))
    rw [show w + β • x - v = (w - (v - β • y)) + β • (x - y) by rw [smul_sub]; abel,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := sq_nonneg ‖x - y‖
    nlinarith
  exact ⟨w + β • x, hmem, β • x, rfl, add_sub_cancel_right w _⟩

/-- **A strongly monotone maximal monotone operator is surjective, with unique preimages**
([BC, Proposition 22.11 (ii)][BC] and, for single-valued operators,
[BC, Example 22.12 (iii)][BC]): if `T` is maximal monotone and `β`-strongly monotone with `β > 0`,
then every `w` has exactly one `x` with `w ∈ T x`. The proof applies Minty's theorem to the
maximal monotone operator `T - β id` instead of the coercivity argument of [BC]. -/
theorem IsMaximalMonotone.existsUnique_mem_of_isStronglyMonotone [CompleteSpace H]
    (hT : IsMaximalMonotone T) (hs : IsStronglyMonotone T β) (hβ : 0 < β) (w : H) :
    ∃! x, w ∈ T x := by
  have hR := ((hT.sub_smul_id hs hβ.le).const_smul (inv_pos.2 hβ)).resolvent_nonempty (β⁻¹ • w)
  obtain ⟨p, hp⟩ := hR
  rw [mem_resolvent, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hβ.ne'), inv_inv] at hp
  obtain ⟨u, hu, _, rfl, he⟩ := hp
  have hw : u = w := by
    have : β • (β⁻¹ • w - p) = w - β • p := by
      rw [smul_sub, smul_inv_smul₀ hβ.ne']
    rw [this] at he
    simpa using he
  refine ⟨p, hw ▸ hu, fun y hy ↦ ?_⟩
  exact ((hs.isUniformlyMonotoneOnBounded hβ).subsingleton_setOf_mem w) hy (hw ▸ hu)

/-- A strongly monotone maximal monotone operator has exactly one zero
([BC, Proposition 22.11 (ii)][BC] and [BC, Corollary 23.37 (ii)][BC]). -/
theorem IsMaximalMonotone.existsUnique_zero_mem_of_isStronglyMonotone [CompleteSpace H]
    (hT : IsMaximalMonotone T) (hs : IsStronglyMonotone T β) (hβ : 0 < β) :
    ∃! x, 0 ∈ T x :=
  hT.existsUnique_mem_of_isStronglyMonotone hs hβ 0

end Operators

section Minimizers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : ℝ → ℝ} {f : H → EReal}
  {m : ℝ}

/-- Discrete growth from second differences: if `2 F (j + 1) + c ≤ F j + F (j + 2)` for
`j + 2 ≤ n`, then `F 0 + n (F 1 - F 0) + n (n - 1) / 2 c ≤ F n`. -/
private theorem le_of_two_mul_add_le {F : ℕ → ℝ} {c : ℝ} {n : ℕ}
    (h : ∀ j, j + 2 ≤ n → 2 * F (j + 1) + c ≤ F j + F (j + 2)) :
    F 0 + n * (F 1 - F 0) + n * (n - 1) / 2 * c ≤ F n := by
  have hd : ∀ j, j + 1 ≤ n → F 1 - F 0 + j * c ≤ F (j + 1) - F j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 : 2 * F (j + 1) + c ≤ F j + F (j + 1 + 1) := h j (by omega)
      have h2 := ih (by omega)
      push_cast
      linarith
  have hs : ∀ k, k ≤ n → F 0 + k * (F 1 - F 0) + k * (k - 1) / 2 * c ≤ F k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hd k (by omega)
      push_cast
      linarith
  exact hs n le_rfl

/-- **Quadratic growth of a uniformly convex function**, the estimate behind
[BC, Proposition 17.26 (ii)][BC]: if `⟪·, u⟫ - c` is an affine minorant of `f`, `f x₀ = r` and
`n ≥ 1`, then
`f y ≥ ⟪y, u⟫ - c - (n - 1) (r - ⟪x₀, u⟫ + c) + n (n - 1) / 4 φ (2 ‖y - x₀‖ / n)`. The proof
compares `f` at the `n + 1` equally spaced points of the segment `[x₀, y]`: their second
differences are at least `φ (2 ‖y - x₀‖ / n) / 2`. [BC] uses the superquadratic growth of the
exact modulus of convexity [BC, Proposition 10.12][BC] instead. -/
private theorem UniformConvexFun.le_of_affine_minorant (hf : UniformConvexFun φ f)
    (hc : ConvexFun f) (hp : IsProper f) {u : H} {c : ℝ}
    (hmin : ∀ y, ((⟪y, u⟫_ℝ - c : ℝ) : EReal) ≤ f y) {x₀ : H} {r : ℝ} (hx₀ : f x₀ = r)
    (y : H) {n : ℕ} (hn : 1 ≤ n) :
    ((⟪y, u⟫_ℝ - c - (n - 1) * (r - (⟪x₀, u⟫_ℝ - c)) +
      n * (n - 1) / 4 * φ (2 * ‖y - x₀‖ / n) : ℝ) : EReal) ≤ f y := by
  rcases eq_or_ne (f y) ⊤ with hy | hy
  · rw [hy]
    exact le_top
  obtain ⟨t, ht⟩ : ∃ t : ℝ, f y = t := ⟨(f y).toReal, (EReal.coe_toReal hy (hp.ne_bot y)).symm⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set p : ℕ → H := fun j ↦ x₀ + ((j : ℝ) / n) • (y - x₀) with hp_def
  -- the values along the segment are finite
  have hfin : ∀ j, j ≤ n → f (p j) = ((f (p j)).toReal : EReal) := by
    intro j hj
    have hj' : (j : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hj)
    have hj0 : 0 ≤ (j : ℝ) / n := by positivity
    have e : p j = (1 - (j : ℝ) / n) • x₀ + ((j : ℝ) / n) • y := by
      simp only [hp_def]
      module
    have hle := hc.apply_smul_add_smul_le hx₀.le ht.le (sub_nonneg.2 hj') hj0 (by ring)
    rw [← e] at hle
    exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle) (hp.ne_bot _)).symm
  set F : ℕ → ℝ := fun j ↦ (f (p j)).toReal - (⟪p j, u⟫_ℝ - c) with hF
  have hp0 : p 0 = x₀ := by simp [hp_def]
  have hpn : p n = y := by
    simp only [hp_def]
    rw [div_self hn0.ne', one_smul, add_sub_cancel]
  -- the second differences are at least `φ (2 ‖y - x₀‖ / n) / 2`
  have hsec : ∀ j, j + 2 ≤ n →
      2 * F (j + 1) + φ (2 * ‖y - x₀‖ / n) / 2 ≤ F j + F (j + 2) := by
    intro j hj
    have e1 : (1 / 2 : ℝ) • p j + (1 / 2 : ℝ) • p (j + 2) = p (j + 1) := by
      simp only [hp_def]
      push_cast
      module
    have e2 : ‖p j - p (j + 2)‖ = 2 * ‖y - x₀‖ / n := by
      have : p j - p (j + 2) = (-(2 / (n : ℝ))) • (y - x₀) := by
        simp only [hp_def]
        push_cast
        module
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      ring
    have h := hf (hfin j (by omega)).le (hfin (j + 2) hj).le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [e1, e2, hfin (j + 1) (by omega), EReal.coe_le_coe_iff] at h
    have hi : ⟪p (j + 1), u⟫_ℝ = 1 / 2 * ⟪p j, u⟫_ℝ + 1 / 2 * ⟪p (j + 2), u⟫_ℝ := by
      rw [← e1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [hF]
    linarith
  have hF1 : 0 ≤ F 1 := by
    have h := hmin (p 1)
    rw [hfin 1 hn, EReal.coe_le_coe_iff] at h
    simp only [hF]
    linarith
  have hgrow := le_of_two_mul_add_le hsec
  have hF0 : F 0 = r - (⟪x₀, u⟫_ℝ - c) := by
    simp only [hF]
    rw [hp0, hx₀, EReal.toReal_coe]
  have hFn : F n = t - (⟪y, u⟫_ℝ - c) := by
    simp only [hF]
    rw [hpn, ht, EReal.toReal_coe]
  rw [hF0, hFn] at hgrow
  rw [ht, EReal.coe_le_coe_iff]
  have := mul_nonneg hn0.le hF1
  linarith

/-- **Supercoercivity of uniformly convex functions** [BC, Proposition 17.26 (ii)][BC]: a proper
lower semicontinuous function, uniformly convex with a modulus `φ`, grows faster than every linear
function: for every `M`, `M ‖y‖ ≤ f y` for all `y` of large norm. -/
theorem UniformConvexFun.eventually_mul_norm_le [CompleteSpace H] (hf : UniformConvexFun φ f)
    (hφ : IsModulus φ) (hlsc : LowerSemicontinuous f) (hp : IsProper f) (M : ℝ) :
    ∀ᶠ y in cobounded H, ((M * ‖y‖ : ℝ) : EReal) ≤ f y := by
  have hc := hf.convexFun_of_isModulus hφ
  obtain ⟨u, c, hmin⟩ := hc.exists_affine_minorant hlsc hp.ne_bot
  obtain ⟨x₀, hx₀⟩ := hp.nonempty_effectiveDomain
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r :=
    ⟨(f x₀).toReal, (EReal.coe_toReal hx₀.ne (hp.ne_bot x₀)).symm⟩
  set d := r - (⟪x₀, u⟫_ℝ - c) with hd_def
  have hd : 0 ≤ d := by
    have := hmin x₀
    rw [hr, EReal.coe_le_coe_iff] at this
    linarith
  set κ := φ 2 / 4 with hκ_def
  have hκ : 0 < κ := by
    have := hφ.pos two_pos
    positivity
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  set K := M' + ‖u‖ + d
  set K' := (M' + ‖u‖) * ‖x₀‖ + |c|
  have hK : 0 ≤ K := by positivity
  have hK' : 0 ≤ K' := by positivity
  set T := 3 + (K + K' + 1) / κ
  have hT3 : 3 ≤ T := by
    have : 0 ≤ (K + K' + 1) / κ := by positivity
    linarith
  filter_upwards [eventually_cobounded_le_norm (T + ‖x₀‖)] with y hy
  set R := ‖y - x₀‖
  have hyR := norm_sub_norm_le y x₀
  have hR : T ≤ R := by linarith
  set n := ⌊R⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hnR : (n : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRn : R < n + 1 := Nat.lt_floor_add_one R
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hφn : φ 2 ≤ φ (2 * R / n) :=
    hφ.monotoneOn (mem_Ici.2 zero_le_two) (mem_Ici.2 (by positivity))
      (by rw [le_div_iff₀ hn0]; linarith)
  refine le_trans ?_ (hf.le_of_affine_minorant hc hp hmin hr y hn1)
  rw [EReal.coe_le_coe_iff]
  -- the estimates
  have h1 : -(‖y‖ * ‖u‖) ≤ ⟪y, u⟫_ℝ := by
    have := abs_real_inner_le_norm y u
    linarith [neg_abs_le ⟪y, u⟫_ℝ]
  have h2 : M * ‖y‖ ≤ M' * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg y)
  have h3 : (n - 1 : ℝ) * d ≤ R * d := mul_le_mul_of_nonneg_right (by linarith) hd
  have h4 : (R - 1) * (R - 2) * κ ≤ n * (n - 1) / 4 * φ (2 * R / n) := by
    have hnn : (R - 1) * (R - 2) ≤ n * (n - 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hn0.le
    have : 0 ≤ (n : ℝ) * (n - 1) := mul_nonneg hn0.le (by linarith)
    calc (R - 1) * (R - 2) * κ ≤ n * (n - 1) * κ := mul_le_mul_of_nonneg_right hnn hκ.le
      _ ≤ n * (n - 1) / 4 * φ (2 * R / n) := by
        rw [hκ_def]
        nlinarith
  have h5 : K * R + K' ≤ (R - 1) * (R - 2) * κ := by
    have hRT : K + K' + 1 ≤ κ * (R - 3) := by
      have : (K + K' + 1) / κ ≤ R - 3 := by linarith
      rwa [div_le_iff₀ hκ, mul_comm] at this
    nlinarith
  have h6 : ‖y‖ ≤ R + ‖x₀‖ := by
    have := norm_le_norm_add_norm_sub' y x₀
    linarith [norm_sub_rev y x₀]
  have h7 : M' * ‖y‖ + ‖y‖ * ‖u‖ ≤ (M' + ‖u‖) * (R + ‖x₀‖) := by
    have := mul_le_mul_of_nonneg_left h6 (add_nonneg hM' (norm_nonneg u))
    linarith
  have h8 : -|c| ≤ -c := by linarith [le_abs_self c]
  linarith

/-- A proper lower semicontinuous function, uniformly convex with a modulus, is bounded below. -/
theorem UniformConvexFun.exists_coe_le [CompleteSpace H] (hf : UniformConvexFun φ f)
    (hφ : IsModulus φ) (hlsc : LowerSemicontinuous f) (hp : IsProper f) :
    ∃ b : ℝ, ∀ y, (b : EReal) ≤ f y := by
  obtain ⟨u, c, hmin⟩ := (hf.convexFun_of_isModulus hφ).exists_affine_minorant hlsc hp.ne_bot
  obtain ⟨ρ, -, hρ⟩ :=
    Filter.hasBasis_cobounded_norm.eventually_iff.1 (hf.eventually_mul_norm_le hφ hlsc hp 0)
  refine ⟨min 0 (-(|ρ| * ‖u‖) - c), fun y ↦ ?_⟩
  by_cases hy : ρ ≤ ‖y‖
  · have h := hρ hy
    rw [zero_mul] at h
    exact (EReal.coe_le_coe_iff.2 (min_le_left _ _)).trans h
  · refine le_trans (EReal.coe_le_coe_iff.2 ((min_le_right _ _).trans ?_)) (hmin y)
    have h1 := abs_real_inner_le_norm y u
    have h2 : ‖y‖ * ‖u‖ ≤ |ρ| * ‖u‖ :=
      mul_le_mul_of_nonneg_right ((not_le.1 hy).le.trans (le_abs_self ρ)) (norm_nonneg u)
    linarith [neg_abs_le ⟪y, u⟫_ℝ]

/-- **A uniformly convex function has exactly one minimizer** [BC, Proposition 17.26 (iii)][BC]:
a proper lower semicontinuous function on a Hilbert space, uniformly convex with a modulus `φ`,
has a unique minimizer. The proof takes a minimizing sequence, a Cauchy sequence by uniform
convexity (as in [BC, Corollary 11.30 (iii)][BC]), once `f` is known to be bounded below
(`ConvexAnalysis.UniformConvexFun.exists_coe_le`). -/
theorem UniformConvexFun.existsUnique_isMinOn [CompleteSpace H] (hf : UniformConvexFun φ f)
    (hφ : IsModulus φ) (hlsc : LowerSemicontinuous f) (hp : IsProper f) :
    ∃! x, IsMinOn f univ x := by
  obtain ⟨b, hb⟩ := hf.exists_coe_le hφ hlsc hp
  obtain ⟨z, hz⟩ := hp.nonempty_effectiveDomain
  have hMbot : ⊥ < ⨅ y, f y := lt_of_lt_of_le (EReal.bot_lt_coe b) (le_iInf hb)
  have hMtop : (⨅ y, f y) < ⊤ := (iInf_le f z).trans_lt hz
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (⨅ y, f y) = m := ⟨_, (EReal.coe_toReal hMtop.ne hMbot.ne').symm⟩
  have hfm : ∀ y, (m : EReal) ≤ f y := fun y ↦ hm ▸ iInf_le f y
  -- the midpoint inequality: `φ ‖a - a'‖ ≤ 2 s + 2 s' - 4 m`
  have hmid : ∀ a a' (s s' : ℝ), f a ≤ s → f a' ≤ s' → φ ‖a - a'‖ ≤ 2 * s + 2 * s' - 4 * m := by
    intro a a' s s' ha ha'
    have h := hf ha ha' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h2 := EReal.coe_le_coe_iff.1 ((hfm _).trans h)
    linarith
  -- a minimizing sequence
  have hseq : ∀ n : ℕ, ∃ y, f y < ((m + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦ by
    refine iInf_lt_iff.1 ?_
    rw [hm, EReal.coe_lt_coe_iff]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose y hy using hseq
  have hcau : CauchySeq y := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hφε := hφ.pos hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < φ ε / 4 by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    by_contra hle
    rw [not_lt] at hle
    have h := hmid (y n) (y N) _ _ (hy n).le (hy N).le
    have hmono := hφ.monotoneOn (mem_Ici.2 hε.le) (mem_Ici.2 (norm_nonneg _)) hle
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith
  obtain ⟨p, hpl⟩ := cauchySeq_tendsto_of_complete hcau
  -- the limit is a minimizer, by lower semicontinuity
  have hfp : f p ≤ m := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have h1 : ∀ᶠ n in atTop, (c : EReal) < f (y n) := hpl.eventually (hlsc p c hc2)
    have h2 : ∀ᶠ n : ℕ in atTop, m + 1 / ((n : ℝ) + 1) < c := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m
      rw [add_zero] at ht
      exact ht.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.1 hc1))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    have := hn1.trans (hy n)
    rw [EReal.coe_lt_coe_iff] at this
    linarith
  refine ⟨p, isMinOn_univ_iff.2 fun w ↦ hfp.trans (hfm w), fun q hq ↦ ?_⟩
  -- uniqueness
  have h := hmid q p m m ((isMinOn_univ_iff.1 hq p).trans hfp) hfp
  have h0 : ‖q - p‖ = 0 := hφ.eq_zero_of_le_zero (norm_nonneg _) (by linarith)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- **Supercoercivity of strongly convex functions** [BC, Corollary 11.17][BC]: a proper lower
semicontinuous `m`-strongly convex function, `m > 0`, satisfies `M ‖y‖ ≤ f y` for all `y` of large
norm, for every `M`. -/
theorem StrongConvexFun.eventually_mul_norm_le [CompleteSpace H] (hf : StrongConvexFun m f)
    (hm : 0 < m) (hlsc : LowerSemicontinuous f) (hp : IsProper f) (M : ℝ) :
    ∀ᶠ y in cobounded H, ((M * ‖y‖ : ℝ) : EReal) ≤ f y :=
  UniformConvexFun.eventually_mul_norm_le hf (isModulus_const_mul_sq (half_pos hm)) hlsc hp M

/-- **A strongly convex function has exactly one minimizer** [BC, Corollary 11.17][BC]: a proper
lower semicontinuous `m`-strongly convex function, `m > 0`, on a Hilbert space has a unique
minimizer. -/
theorem StrongConvexFun.existsUnique_isMinOn [CompleteSpace H] (hf : StrongConvexFun m f)
    (hm : 0 < m) (hlsc : LowerSemicontinuous f) (hp : IsProper f) : ∃! x, IsMinOn f univ x :=
  UniformConvexFun.existsUnique_isMinOn hf (isModulus_const_mul_sq (half_pos hm)) hlsc hp

end Minimizers

section Quasiconvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal}

/-- Quasiconvexity of `f : E → EReal` is Mathlib's `QuasiconvexOn ℝ univ f`: all sublevel sets
`{x | f x ≤ r}`, `r : EReal`, are convex. It suffices to check real levels, as in
[BC, Definition 10.20][BC]. -/
theorem quasiconvexOn_univ_iff_convex_setOf_le_coe :
    QuasiconvexOn ℝ univ f ↔ ∀ t : ℝ, Convex ℝ {x | f x ≤ t} := by
  constructor
  · intro h t
    simpa only [mem_univ, true_and] using h t
  · intro h r
    have e : {x | x ∈ univ ∧ f x ≤ r} = ⋂ (t : ℝ) (_ : r < t), {x | f x ≤ t} := by
      ext x
      simp only [mem_univ, true_and, mem_ofPred_eq, mem_iInter]
      exact EReal.le_of_forall_lt_iff_le.symm
    change Convex ℝ {x | x ∈ univ ∧ f x ≤ r}
    rw [e]
    exact convex_iInter₂ fun t _ ↦ h t

/-- A convex function is quasiconvex [BC, Example 10.21][BC]. For real valued functions this is
Mathlib's `ConvexOn.quasiconvexOn`. -/
theorem ConvexFun.quasiconvexOn (hf : ConvexFun f) : QuasiconvexOn ℝ univ f :=
  quasiconvexOn_univ_iff_convex_setOf_le_coe.2 hf.convex_setOf_le_coe

/-- The supremum of a family of quasiconvex functions is quasiconvex [BC, Proposition 10.24][BC].
For two functions this is Mathlib's `QuasiconvexOn.sup`. -/
theorem quasiconvexOn_iSup {ι : Sort*} {f : ι → E → EReal}
    (hf : ∀ i, QuasiconvexOn ℝ univ (f i)) : QuasiconvexOn ℝ univ fun x ↦ ⨆ i, f i x := by
  intro r
  have e : {x | x ∈ univ ∧ ⨆ i, f i x ≤ r} = ⋂ i, {x | x ∈ univ ∧ f i x ≤ r} := by
    ext x
    simp only [mem_univ, true_and, mem_ofPred_eq, mem_iInter, iSup_le_iff]
  change Convex ℝ {x | x ∈ univ ∧ ⨆ i, f i x ≤ r}
  rw [e]
  exact convex_iInter fun i ↦ hf i r

/-- The minimum of a quasiconvex function and a constant is quasiconvex
[BC, Example 10.23][BC]. -/
theorem QuasiconvexOn.min_const (hf : QuasiconvexOn ℝ univ f) (η : EReal) :
    QuasiconvexOn ℝ univ fun x ↦ min (f x) η := by
  intro r
  by_cases hη : η ≤ r
  · have e : {x | x ∈ univ ∧ min (f x) η ≤ r} = univ :=
      eq_univ_of_forall fun x ↦ ⟨mem_univ x, (min_le_right _ _).trans hη⟩
    change Convex ℝ {x | x ∈ univ ∧ min (f x) η ≤ r}
    rw [e]
    exact convex_univ
  · have e : {x | x ∈ univ ∧ min (f x) η ≤ r} = {x | x ∈ univ ∧ f x ≤ r} := by
      ext x
      simp only [mem_univ, true_and, mem_ofPred_eq, min_le_iff, hη, or_false]
    change Convex ℝ {x | x ∈ univ ∧ min (f x) η ≤ r}
    rw [e]
    exact hf r

/-- **Weak lower semicontinuity of quasiconvex functions** [BC, Proposition 10.25][BC]: a lower
semicontinuous quasiconvex function is lower semicontinuous for the weak topology, since its
sublevel sets are closed and convex, hence weakly closed. The convex case is
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_comp_toWeakSpace_symm`. -/
theorem QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm (hf : QuasiconvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) : LowerSemicontinuous (f ∘ (toWeakSpace ℝ E).symm) := by
  intro w y hy
  obtain ⟨t, hyt, htf⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have hS : IsClosed (toWeakSpace ℝ E '' {x | f x ≤ t}) :=
    Convex.isClosed_image_toWeakSpace (quasiconvexOn_univ_iff_convex_setOf_le_coe.1 hf t)
      (hlsc.isClosed_preimage t)
  have hw : w ∈ (toWeakSpace ℝ E '' {x | f x ≤ t})ᶜ := by
    rintro ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply] at htf
    exact (not_le.2 htf) hx
  filter_upwards [hS.isOpen_compl.mem_nhds hw] with w' hw'
  refine hyt.trans (not_le.1 fun h ↦ hw' ⟨_, h, ?_⟩)
  simp

end Quasiconvex

section Conjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {m : ℝ}
  {T : H → Set H} {β : ℝ}

/-- The inverse of a `β`-strongly monotone operator, `β > 0`, is `β⁻¹`-Lipschitz: if `u ∈ T x` and
`v ∈ T y`, then `‖x - y‖ ≤ β⁻¹ ‖u - v‖` (compare [BC, Example 22.7][BC]: `T⁻¹` is even
`β`-cocoercive). -/
theorem IsStronglyMonotone.norm_sub_le (hT : IsStronglyMonotone T β) (hβ : 0 < β) {x y u v : H}
    (hu : u ∈ T x) (hv : v ∈ T y) : ‖x - y‖ ≤ β⁻¹ * ‖u - v‖ := by
  have h := (hT hu hv).trans (real_inner_le_norm (x - y) (u - v))
  rw [le_inv_mul_iff₀ hβ]
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · nlinarith

/-- The tilt `f + ⟪a, ·⟫` of a lower semicontinuous function is lower semicontinuous. -/
private theorem lowerSemicontinuous_add_inner (hlsc : LowerSemicontinuous f) (a : H) :
    LowerSemicontinuous fun x ↦ f x + ⟪a, x⟫_ℝ :=
  hlsc.add' (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
    fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- The tilt `f + ⟪a, ·⟫` of a proper function is proper. -/
private theorem IsProper.add_inner (hp : IsProper f) (a : H) :
    IsProper fun x ↦ f x + ⟪a, x⟫_ℝ := by
  obtain ⟨z, hz⟩ := hp.nonempty_effectiveDomain
  exact ⟨fun x ↦ EReal.bot_lt_add_iff.2 ⟨hp.bot_lt x, EReal.bot_lt_coe _⟩,
    ⟨z, EReal.add_lt_top hz.ne (EReal.coe_ne_top _)⟩⟩

/-- The value `f* u = ⟪x, u⟫ - f x` at a subgradient `u ∈ ∂f x`, as a real number. -/
private theorem HasSubgradientAt.fenchelConjugate_eq_coe {u x : H} (h : HasSubgradientAt f u x) :
    fenchelConjugate f u = ((⟪x, u⟫_ℝ - (f x).toReal : ℝ) : EReal) := by
  obtain ⟨r, hr⟩ := h.exists_coe
  rw [h.fenchelConjugate_eq, hr, EReal.toReal_coe, EReal.coe_sub]

/-- The gradient of the conjugate of an `m`-strongly convex function is `m⁻¹`-Lipschitz
([BC, Theorem 18.15][BC], (vii) ⇒ (i), applied to `f*`): if `u ∈ ∂f x` and `v ∈ ∂f y`, then
`‖x - y‖ ≤ m⁻¹ ‖u - v‖`. -/
theorem StrongConvexFun.norm_sub_le_of_hasSubgradientAt (hf : StrongConvexFun m f) (hm : 0 < m)
    {u v x y : H} (hx : HasSubgradientAt f u x) (hy : HasSubgradientAt f v y) :
    ‖x - y‖ ≤ m⁻¹ * ‖u - v‖ :=
  (StrongConvexFun.isStronglyMonotone_subdifferential hf).norm_sub_le hm hx hy

variable [CompleteSpace H]

/-- **The subdifferential of a strongly convex function is surjective**: for a proper lower
semicontinuous `m`-strongly convex `f`, `m > 0`, every `u` is a subgradient of `f` somewhere, at
the unique minimizer of `f - ⟪u, ·⟫` (compare [BC, Proposition 22.11 (ii)][BC] for `∂f`). -/
theorem StrongConvexFun.exists_hasSubgradientAt (hf : StrongConvexFun m f) (hm : 0 < m)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (u : H) : ∃ x, HasSubgradientAt f u x := by
  obtain ⟨x, hx, -⟩ := StrongConvexFun.existsUnique_isMinOn (UniformConvexFun.add_inner hf (-u))
    hm (lowerSemicontinuous_add_inner hlsc (-u)) (hp.add_inner (-u))
  refine ⟨x, ?_⟩
  have h := ((hp.add_inner (-u)).zero_mem_subdifferential_iff).2 hx
  rw [mem_subdifferential, hasSubgradientAt_add_inner_iff, zero_sub, neg_neg] at h
  exact h

/-- The conjugate of a proper lower semicontinuous strongly convex function is real valued. -/
theorem StrongConvexFun.fenchelConjugate_eq_coe_toReal (hf : StrongConvexFun m f) (hm : 0 < m)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (u : H) :
    fenchelConjugate f u = ((fenchelConjugate f u).toReal : EReal) := by
  obtain ⟨x, hx⟩ := hf.exists_hasSubgradientAt hm hlsc hp u
  rw [hx.fenchelConjugate_eq_coe, EReal.toReal_coe]

/-- **The conjugate of a strongly convex function is differentiable** ([BC, Theorem 18.15][BC],
(vii) ⇒ (i), applied to `f*`): for a proper lower semicontinuous `m`-strongly convex `f`, `m > 0`,
the conjugate `f*` is Fréchet differentiable, and its gradient at `u` is the point `x` with
`u ∈ ∂f x`. The gradient is `m⁻¹`-Lipschitz
(`ConvexAnalysis.StrongConvexFun.norm_sub_le_of_hasSubgradientAt`). The proof bounds
`f* v - f* u - ⟪x, v - u⟫` between `0` and `‖v - u‖² / m` by the Fenchel–Young inequality and the
strong monotonicity of `∂f`. -/
theorem StrongConvexFun.hasGradientAt_fenchelConjugate (hf : StrongConvexFun m f) (hm : 0 < m)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) {u x : H} (hx : HasSubgradientAt f u x) :
    HasGradientAt (fun v ↦ (fenchelConjugate f v).toReal) x u := by
  have hmono := StrongConvexFun.isStronglyMonotone_subdifferential hf
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : H ↦ ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound m⁻¹ (Eventually.of_forall fun h ↦ ?_)
  obtain ⟨y, hy⟩ := hf.exists_hasSubgradientAt hm hlsc hp (u + h)
  -- `f* (u + h) = ⟪y, u + h⟫ - f y` and `f* u = ⟪x, u⟫ - f x`
  rw [hy.fenchelConjugate_eq_coe, hx.fenchelConjugate_eq_coe, EReal.toReal_coe, EReal.toReal_coe,
    InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le, norm_pow, norm_norm]
  -- Fenchel–Young at `(x, u + h)` and at `(y, u)`
  have h1 := inner_sub_le_fenchelConjugate f x (u + h)
  have h2 := inner_sub_le_fenchelConjugate f y u
  obtain ⟨r, hr⟩ := hx.exists_coe
  obtain ⟨t, ht⟩ := hy.exists_coe
  rw [hy.fenchelConjugate_eq_coe, hr, ht, EReal.toReal_coe, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at h1
  rw [hx.fenchelConjugate_eq_coe, hr, ht, EReal.toReal_coe, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at h2
  rw [hr, ht, EReal.toReal_coe, EReal.toReal_coe]
  -- strong monotonicity: `‖y - x‖ ≤ m⁻¹ ‖h‖`
  have h3 := hmono.norm_sub_le hm hy hx
  rw [add_sub_cancel_left] at h3
  have h4 : ⟪y - x, h⟫_ℝ ≤ m⁻¹ * ‖h‖ ^ 2 := by
    have := real_inner_le_norm (y - x) h
    nlinarith [norm_nonneg h]
  simp only [inner_add_right] at h1 ⊢
  rw [inner_sub_left] at h4
  constructor <;> nlinarith [norm_nonneg h, sq_nonneg ‖h‖, inv_pos.2 hm]

/-- **Lipschitz gradient of the conjugate of a strongly convex function** ([BC, Theorem 18.15][BC],
(vii) ⇒ (i), applied to `f*`): for a proper lower semicontinuous `m`-strongly convex `f`, `m > 0`,
the conjugate `f*` is real valued, Fréchet differentiable, and has an `m⁻¹`-Lipschitz gradient. -/
theorem StrongConvexFun.exists_hasGradientAt_fenchelConjugate (hf : StrongConvexFun m f)
    (hm : 0 < m) (hlsc : LowerSemicontinuous f) (hp : IsProper f) :
    ∃ G : H → H, (∀ u, HasGradientAt (fun v ↦ (fenchelConjugate f v).toReal) (G u) u) ∧
      ∀ u v, ‖G u - G v‖ ≤ m⁻¹ * ‖u - v‖ := by
  choose G hG using hf.exists_hasSubgradientAt hm hlsc hp
  exact ⟨G, fun u ↦ hf.hasGradientAt_fenchelConjugate hm hlsc hp (hG u),
    fun u v ↦ hf.norm_sub_le_of_hasSubgradientAt hm (hG u) (hG v)⟩

omit [CompleteSpace H] in
/-- `a ‖p‖² + b ‖q‖² = ‖a p + b q‖² + a b ‖p - q‖²` for `a + b = 1`. -/
private theorem mul_norm_sq_add_mul_norm_sq {a b : ℝ} (hab : a + b = 1) (p q : H) :
    a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 = ‖a • p + b • q‖ ^ 2 + a * b * ‖p - q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  obtain rfl := eq_sub_of_add_eq hab
  ring

omit [CompleteSpace H] in
/-- **Strong convexity of the conjugate from the descent inequality** ([BC, Theorem 18.15][BC],
(iii) ⇒ (vii)): if `f y ≤ f x + ⟪f' x, y - x⟫ + L / 2 ‖y - x‖²` for all `x`, `y`, with `L > 0`,
then `f*` is `L⁻¹`-strongly convex. No convexity of `f` is needed. The proof bounds
`⟪x, u⟫ - f x + ‖u - f' x‖² / (2 L) ≤ f* u` with the point `y = x + (u - f' x) / L`. -/
theorem strongConvexFun_fenchelConjugate_of_descent {f : H → ℝ} {f' : H → H} {L : ℝ}
    (hL : 0 < L) (hD : ∀ x y, f y ≤ f x + ⟪f' x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    StrongConvexFun L⁻¹ (fenchelConjugate fun x ↦ (f x : EReal)) := by
  intro u v s t hu hv a b ha hb hab
  rw [fenchelConjugate_le_iff] at hu hv ⊢
  intro x
  set g := f' x
  have key : ∀ (w : H) (s : ℝ), (∀ y, ((⟪y, w⟫_ℝ : ℝ) : EReal) - (f y : EReal) ≤ s) →
      ⟪x, w⟫_ℝ - f x + ‖w - g‖ ^ 2 / (2 * L) ≤ s := by
    intro w s h
    have h1 := h (x + L⁻¹ • (w - g))
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
    have h2 := hD x (x + L⁻¹ • (w - g))
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h2
    rw [inner_add_left, real_inner_smul_left] at h1
    have e : ⟪w - g, w⟫_ℝ - ⟪g, w - g⟫_ℝ = ‖w - g‖ ^ 2 := by
      rw [real_inner_comm (w - g) g, ← inner_sub_right, real_inner_self_eq_norm_sq]
    have e2 : L / 2 * (L⁻¹ ^ 2 * ‖w - g‖ ^ 2) = L⁻¹ * ‖w - g‖ ^ 2 / 2 := by
      field_simp
    have e3 : ‖w - g‖ ^ 2 / (2 * L) = L⁻¹ * ‖w - g‖ ^ 2 / 2 := by
      field_simp
    rw [e2] at h2
    rw [e3]
    have e4 : L⁻¹ * ⟪w - g, w⟫_ℝ - L⁻¹ * ⟪g, w - g⟫_ℝ = L⁻¹ * ‖w - g‖ ^ 2 := by
      rw [← mul_sub, e]
    linarith
  have hu' := key u s hu
  have hv' := key v t hv
  have hid := mul_norm_sq_add_mul_norm_sq hab (u - g) (v - g)
  have e7 : a • (u - g) + b • (v - g) = a • u + b • v - g := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [e7, show u - g - (v - g) = u - v by abel] at hid
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  have hsq := sq_nonneg ‖a • u + b • v - g‖
  have hL' : 0 < (2 * L)⁻¹ := by positivity
  have h5 : a * (⟪x, u⟫_ℝ - f x + ‖u - g‖ ^ 2 / (2 * L)) +
      b * (⟪x, v⟫_ℝ - f x + ‖v - g‖ ^ 2 / (2 * L)) ≤ a * s + b * t := by
    nlinarith [mul_le_mul_of_nonneg_left hu' ha, mul_le_mul_of_nonneg_left hv' hb]
  have e6 : L⁻¹ / 2 = (2 * L)⁻¹ := by field_simp
  rw [e6]
  obtain rfl := eq_sub_of_add_eq hab
  simp only [div_eq_mul_inv] at h5
  nlinarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsq :
    (1 - b) * b * ‖u - v‖ ^ 2 ≤ ‖(1 - b) • u + b • v - g‖ ^ 2 + (1 - b) * b * ‖u - v‖ ^ 2)
    hL'.le]

/-- **Strong convexity of the conjugate of a smooth function** ([BC, Theorem 18.15][BC],
(i) ⇒ (vii)): if `f` has an `L`-Lipschitz gradient `f'`, `L > 0`, then `f*` is `L⁻¹`-strongly
convex. No convexity of `f` is needed. -/
theorem strongConvexFun_fenchelConjugate {f : H → ℝ} {f' : H → H} {L : ℝ} (hL : 0 < L)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hLip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) :
    StrongConvexFun L⁻¹ (fenchelConjugate fun x ↦ (f x : EReal)) :=
  strongConvexFun_fenchelConjugate_of_descent hL (descent_lemma hf' hLip)

/-- **Duality of strong convexity and smoothness** ([BC, Theorem 18.15][BC], (i) ⇔ (vii), there
for continuous `f`): a lower semicontinuous convex `f : H → ℝ` is Fréchet differentiable with an
`L`-Lipschitz gradient, `L > 0`, iff its conjugate `f*` is `L⁻¹`-strongly convex. The direction
⇐ applies `ConvexAnalysis.StrongConvexFun.exists_hasGradientAt_fenchelConjugate` to `f*` and uses
`f** = f` (Fenchel–Moreau). -/
theorem strongConvexFun_fenchelConjugate_iff {f : H → ℝ} {L : ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) (hL : 0 < L) :
    StrongConvexFun L⁻¹ (fenchelConjugate fun x ↦ (f x : EReal)) ↔
      ∃ f' : H → H, (∀ x, HasGradientAt f (f' x) x) ∧ ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖ := by
  refine ⟨fun h ↦ ?_, fun ⟨f', hf', hLip⟩ ↦ strongConvexFun_fenchelConjugate hL hf' hLip⟩
  set g := fenchelConjugate fun x ↦ (f x : EReal)
  have hcoe : ConvexFun fun x ↦ (f x : EReal) := convexFun_coe_iff.2 hf
  have hlsc' : LowerSemicontinuous fun x ↦ (f x : EReal) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hlsc EReal.coe_strictMono.monotone
  have hgp : IsProper g := by
    obtain ⟨u, c, hmin⟩ := hcoe.exists_affine_minorant hlsc' fun _ ↦ EReal.coe_ne_bot _
    exact isProper_fenchelConjugate_iff.2
      ⟨⟨0, by simp [mem_effectiveDomain]⟩, u, c, hmin⟩
  obtain ⟨G, hG, hGL⟩ := h.exists_hasGradientAt_fenchelConjugate (inv_pos.2 hL)
    (lowerSemicontinuous_fenchelConjugate _) hgp
  have hgg : (fun v ↦ (fenchelConjugate g v).toReal) = f := by
    funext v
    rw [fenchelConjugate_fenchelConjugate_coe hf hlsc, EReal.toReal_coe]
  refine ⟨G, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have := hG x
    rwa [hgg] at this
  · simpa only [inv_inv] using hGL x y

end Conjugate

end ConvexAnalysis
