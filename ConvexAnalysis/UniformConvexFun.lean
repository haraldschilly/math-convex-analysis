/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniformly and strongly convex functions with values in `EReal`

The definitions of uniform and strong convexity for `f : E → EReal` [BC, Definition 10.7][BC], the
moduli they use, and the existence of exactly one minimizer: a proper lower semicontinuous
uniformly convex function on a Banach space that is bounded below has exactly one minimizer. The
proximal points of `Prox.lean` are the case `f + ‖· - x‖² / 2`. The theory of uniformly convex
functions and uniformly monotone operators is in `UniformConvexity.lean`.

## Main definitions

* `ConvexAnalysis.IsModulus φ`: `φ : ℝ → ℝ` is increasing on `[0, ∞)`, vanishes at `0` and is
  positive on `(0, ∞)`, the conditions on a modulus in [BC, Definitions 10.7 and 22.1][BC].
* `ConvexAnalysis.UniformConvexFun φ f`: `f : E → EReal` is uniformly convex with modulus `φ`,
  `f (a x + b y) ≤ a s + b t - a b φ ‖x - y‖` for real `s ≥ f x`, `t ≥ f y`
  [BC, Definition 10.7][BC]; `ConvexAnalysis.StrongConvexFun m f` is the modulus
  `r ↦ m / 2 * r ^ 2`.

## Main statements

* `ConvexAnalysis.uniformConvexFun_coe_iff`, `ConvexAnalysis.strongConvexFun_coe_iff`,
  `ConvexAnalysis.uniformConvexFun_coe_add_convexIndicator_iff`,
  `ConvexAnalysis.strongConvexFun_coe_add_convexIndicator_iff`: for real valued `f` the notions
  are Mathlib's `UniformConvexOn` and `StrongConvexOn`.
* `ConvexAnalysis.ConvexFun.strongConvexFun_add_norm_sub_sq`: `f + (m / 2) ‖· - z‖²` is
  `m`-strongly convex for convex `f`.
* `ConvexAnalysis.UniformConvexFun.existsUnique_isMinOn_of_coe_le`: a proper lower semicontinuous
  function on a Banach space, uniformly convex with a modulus and bounded below by a real number,
  has **exactly one minimizer**.
* `ConvexAnalysis.StrongConvexOn.existsUnique_isMinOn`: a real valued function, strongly convex and
  lower semicontinuous on a nonempty closed set `s` of a Banach space, has exactly one minimizer on
  `s`; it is bounded below by
  `ConvexAnalysis.StrongConvexOn.exists_forall_le_of_lowerSemicontinuousWithinAt`. For a set `s`
  that need not be closed:
  `ConvexAnalysis.StrongConvexOn.existsUnique_isMinOn_of_lowerSemicontinuous`.

## Implementation notes

As for `ConvexAnalysis.ConvexFun`, uniform convexity of `f : E → EReal` is stated with real upper
bounds `s ≥ f x`, `t ≥ f y` in place of the values, so it needs no arithmetic in `EReal`; for
proper `f` it is the inequality [BC, (10.2)][BC] on `dom f`, and points outside `dom f` impose no
condition. The modulus `φ : ℝ → ℝ` has real values, as in Mathlib's `UniformConvexOn`; the
conditions on it are a separate hypothesis `ConvexAnalysis.IsModulus φ`, and a modulus of [BC]
with values in `[0, ∞]` can be replaced by its minimum with `1`.

The minimizer is the limit of a minimizing sequence, a Cauchy sequence by uniform convexity (as in
[BC, Corollary 11.30 (iii)][BC]).

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 10 and 11.

## Tags

uniformly convex function, strongly convex function, modulus of convexity, minimizer
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section Modulus

variable {φ : ℝ → ℝ}

/-- `φ : ℝ → ℝ` is a **modulus** of uniform convexity or monotonicity: it is increasing on
`[0, ∞)`, `φ 0 = 0` and `φ` is positive on `(0, ∞)`, the conditions of
[BC, Definitions 10.7 and 22.1][BC] ("increasing and vanishing only at `0`"). The values on
`(-∞, 0)` play no role. `φ` is real valued: a modulus with values in `[0, ∞]` can be replaced by
its minimum with `1`. -/
structure IsModulus (φ : ℝ → ℝ) : Prop where
  /-- A modulus is increasing on `[0, ∞)`. -/
  monotoneOn : MonotoneOn φ (Ici 0)
  /-- A modulus vanishes at `0`. -/
  map_zero : φ 0 = 0
  /-- A modulus is positive on `(0, ∞)`. -/
  pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < φ t

/-- `t ↦ c t²` is a modulus for `c > 0`; it is the modulus of strong convexity and strong
monotonicity. -/
theorem isModulus_const_mul_sq {c : ℝ} (hc : 0 < c) : IsModulus fun t ↦ c * t ^ 2 where
  monotoneOn _ ha _ _ hab := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hc.le
  map_zero := by simp
  pos _ ht := by positivity

/-- A positive multiple of a modulus is a modulus. -/
theorem IsModulus.const_mul (hφ : IsModulus φ) {c : ℝ} (hc : 0 < c) :
    IsModulus fun t ↦ c * φ t where
  monotoneOn _ ha _ hb hab := mul_le_mul_of_nonneg_left (hφ.monotoneOn ha hb hab) hc.le
  map_zero := by simp [hφ.map_zero]
  pos _ ht := mul_pos hc (hφ.pos ht)

/-- A modulus is nonnegative on `[0, ∞)`. -/
theorem IsModulus.nonneg (hφ : IsModulus φ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact hφ.map_zero.ge
  · exact (hφ.pos ht).le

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

/-- For real `c` and `s`, `a - c ≤ s ↔ a ≤ s + c` in `EReal`. -/
theorem ereal_sub_coe_le_coe_iff {a : EReal} {c s : ℝ} :
    a - (c : EReal) ≤ (s : EReal) ↔ a ≤ ((s + c : ℝ) : EReal) := by
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)),
    EReal.coe_add]

/-- For real `c` and `s`, `a + c ≤ s ↔ a ≤ s - c` in `EReal`. -/
theorem ereal_add_coe_le_coe_iff {a : EReal} {c s : ℝ} :
    a + (c : EReal) ≤ (s : EReal) ↔ a ≤ ((s - c : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c))
    (.inl (EReal.coe_ne_top c))]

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

/-- `f + ι_s` is `m`-strongly convex iff `f` is `m`-strongly convex on `s` in the sense of
Mathlib's `StrongConvexOn s m f`. -/
theorem strongConvexFun_coe_add_convexIndicator_iff {f : E → ℝ} {s : Set E} :
    StrongConvexFun m (fun x ↦ (f x : EReal) + convexIndicator s x) ↔ StrongConvexOn s m f :=
  uniformConvexFun_coe_add_convexIndicator_iff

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

/-- The sum of an `m`-strongly convex and a convex function that never take the value `⊥` is
`m`-strongly convex. -/
theorem StrongConvexFun.add_convexFun {g : E → EReal} (hf : StrongConvexFun m f)
    (hg : ConvexFun g) (hfb : ∀ x, ⊥ < f x) (hgb : ∀ x, ⊥ < g x) :
    StrongConvexFun m fun x ↦ f x + g x := by
  have key : ∀ {x : E} {s : ℝ}, f x + g x ≤ s → ∃ a b : ℝ, f x = a ∧ g x = b ∧ a + b ≤ s := by
    intro x s h
    have h1 := h.trans_lt (EReal.coe_lt_top s)
    have hfx : f x ≠ ⊤ := fun h2 ↦ by
      rw [h2, EReal.top_add_of_ne_bot (hgb x).ne'] at h1
      exact h1.false
    have hgx : g x ≠ ⊤ := fun h2 ↦ by
      rw [h2, EReal.add_top_of_ne_bot (hfb x).ne'] at h1
      exact h1.false
    refine ⟨_, _, (EReal.coe_toReal hfx (hfb x).ne').symm,
      (EReal.coe_toReal hgx (hgb x).ne').symm, ?_⟩
    rwa [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hfx (hfb x).ne',
      EReal.coe_toReal hgx (hgb x).ne']
  intro x y s t hx hy a b ha hb hab
  obtain ⟨p, q, hp, hq, hpq⟩ := key hx
  obtain ⟨p', q', hp', hq', hpq'⟩ := key hy
  refine (add_le_add (hf hp.le hp'.le ha hb hab)
    (hg.apply_smul_add_smul_le hq.le hq'.le ha hb hab)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith [mul_le_mul_of_nonneg_left hpq ha, mul_le_mul_of_nonneg_left hpq' hb]

/-- A uniformly convex function with a modulus `φ` (`ConvexAnalysis.IsModulus`) is convex. -/
theorem UniformConvexFun.convexFun_of_isModulus (hf : UniformConvexFun φ f) (hφ : IsModulus φ) :
    ConvexFun f :=
  hf.convexFun fun _ hr ↦ hφ.nonneg hr.le

/-- **Exactly one minimizer** (the step of [BC, Proposition 17.26 (iii)][BC] after
boundedness below): a proper lower semicontinuous function on a Banach space, uniformly convex
with a modulus `φ` and bounded below by a real number, has a unique minimizer. The proof takes a
minimizing sequence, a Cauchy sequence by uniform convexity (as in
[BC, Corollary 11.30 (iii)][BC]); the limit is a minimizer by lower semicontinuity. -/
theorem UniformConvexFun.existsUnique_isMinOn_of_coe_le [CompleteSpace E]
    (hf : UniformConvexFun φ f) (hφ : IsModulus φ) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) {b : ℝ} (hb : ∀ y, (b : EReal) ≤ f y) :
    ∃! x, IsMinOn f univ x := by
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

/-- **Strongly convex functions are bounded below**: if `f` is `m`-strongly convex on `s`, `m > 0`,
and lower semicontinuous within `s` at one point `z ∈ s`, then `f` is bounded below on `s`. On a
ball around `z` this is semicontinuity; outside it, strong convexity along the segment to `z` gives
a bound that is quadratic in the distance. The space need not be complete. -/
theorem StrongConvexOn.exists_forall_le_of_lowerSemicontinuousWithinAt {f : E → ℝ} {s : Set E}
    (hf : StrongConvexOn s m f) (hm : 0 < m) {z : E} (hz : z ∈ s)
    (hlsc : LowerSemicontinuousWithinAt f s z) : ∃ b : ℝ, ∀ y ∈ s, b ≤ f y := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hlsc (f z - 1) (by linarith))
  -- the least value of the quadratic `m / 2 d² - c d`
  set c : ℝ := 2 / r + m * r / 4 with hc
  refine ⟨min (f z - 1) (f z - c ^ 2 / (2 * m)), fun y hy ↦ ?_⟩
  by_cases hyr : dist y z < r
  · exact (min_le_left _ _).trans (hball ⟨Metric.mem_ball.2 hyr, hy⟩ : f z - 1 < f y).le
  refine (min_le_right _ _).trans ?_
  rw [not_lt, dist_eq_norm] at hyr
  set d := ‖y - z‖ with hd
  have hd0 : 0 < d := hr.trans_le hyr
  -- the point of the segment at distance `r / 2` from `z`
  set a : ℝ := r / (2 * d) with ha
  have ha0 : 0 < a := by positivity
  have hrd : r = 2 * a * d := by rw [ha]; field_simp
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; linarith
  have hin : a • y + (1 - a) • z ∈ s := hf.1 hy hz ha0.le (by linarith) (by ring)
  have hdist : a • y + (1 - a) • z ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, show a • y + (1 - a) • z - z = a • (y - z) by module,
      norm_smul, Real.norm_of_nonneg ha0.le, ← hd]
    nlinarith
  have h1 : f z - 1 < f (a • y + (1 - a) • z) := hball ⟨hdist, hin⟩
  have h2 := hf.2 hy hz ha0.le (by linarith : 0 ≤ 1 - a) (by ring)
  simp only [smul_eq_mul, ← hd] at h2
  have h3 : -1 ≤ a * (f y - f z - (1 - a) * (m / 2 * d ^ 2)) := by linarith
  have h4 : -(2 * d / r) ≤ f y - f z - (1 - a) * (m / 2 * d ^ 2) := by
    have e : 2 * d / r = 1 / a := by rw [ha]; field_simp
    rw [e, ← neg_div, div_le_iff₀ ha0]
    linarith
  have h5 : a * d ^ 2 = r * d / 2 := by rw [ha]; field_simp
  have h6 : m / 2 * d ^ 2 - c * d ≤ f y - f z := by
    have e : c * d = 2 * d / r + m / 2 * (a * d ^ 2) := by rw [h5, hc]; ring
    rw [e]
    linarith
  have h7 : -(c ^ 2 / (2 * m)) ≤ m / 2 * d ^ 2 - c * d := by
    have e : m / 2 * d ^ 2 - c * d + c ^ 2 / (2 * m) = (m * d - c) ^ 2 / (2 * m) := by
      field_simp
      ring
    have : 0 ≤ (m * d - c) ^ 2 / (2 * m) := by positivity
    linarith
  linarith

/-- **Exactly one minimizer on a nonempty subset of a Banach space**: a function that is
`m`-strongly convex on `s`, `m > 0`, has exactly one minimizer on `s`, if it is lower semicontinuous
as an extended valued function with the value `⊤` outside `s`. The set `s` need not be closed, as
for the barrier `-log` on `(0, ∞)`; for closed `s` see
`ConvexAnalysis.StrongConvexOn.existsUnique_isMinOn`. -/
theorem StrongConvexOn.existsUnique_isMinOn_of_lowerSemicontinuous [CompleteSpace E] {f : E → ℝ}
    {s : Set E} (hf : StrongConvexOn s m f) (hm : 0 < m) (hne : s.Nonempty)
    (hFl : LowerSemicontinuous fun x ↦ (f x : EReal) + convexIndicator s x) :
    ∃! x, x ∈ s ∧ IsMinOn f s x := by
  obtain ⟨z, hz⟩ := hne
  set F : E → EReal := fun x ↦ (f x : EReal) + convexIndicator s x with hF
  have hFs : ∀ {y}, y ∈ s → F y = f y := fun hy ↦ by simp [hF, hy]
  obtain ⟨b, hb⟩ :=
    StrongConvexOn.exists_forall_le_of_lowerSemicontinuousWithinAt hf hm hz fun c hc ↦ by
      have h := hFl z c (show (c : EReal) < F z by rw [hFs hz]; exact EReal.coe_lt_coe_iff.2 hc)
      filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hys
      change (c : EReal) < F y at hy
      rwa [hFs hys, EReal.coe_lt_coe_iff] at hy
  have hFn : ∀ {y}, y ∉ s → F y = ⊤ := fun hy ↦ by simp [hF, hy]
  have hFb : ∀ y, (b : EReal) ≤ F y := fun y ↦ by
    by_cases hy : y ∈ s
    · rw [hFs hy, EReal.coe_le_coe_iff]
      exact hb y hy
    · simp [hFn hy]
  have hFp : IsProper F :=
    ⟨fun y ↦ (EReal.bot_lt_coe b).trans_le (hFb y), z, by simp [hFs hz]⟩
  have hiff : ∀ x, IsMinOn F univ x ↔ x ∈ s ∧ IsMinOn f s x := fun x ↦ by
    rw [isMinOn_univ_iff]
    constructor
    · intro h
      have hx : x ∈ s := by
        by_contra hx
        have := h z
        rw [hFn hx, hFs hz, top_le_iff] at this
        exact EReal.coe_ne_top _ this
      refine ⟨hx, isMinOn_iff.2 fun y hy ↦ ?_⟩
      have := h y
      rwa [hFs hx, hFs hy, EReal.coe_le_coe_iff] at this
    · rintro ⟨hx, h⟩ y
      by_cases hy : y ∈ s
      · rw [hFs hx, hFs hy, EReal.coe_le_coe_iff]
        exact isMinOn_iff.1 h y hy
      · simp [hFn hy]
  have h := UniformConvexFun.existsUnique_isMinOn_of_coe_le
    (strongConvexFun_coe_add_convexIndicator_iff.2 hf) (isModulus_const_mul_sq (half_pos hm)) hFl
    hFp hFb
  exact (existsUnique_congr hiff).1 h

/-- **Exactly one minimizer on a closed set of a Banach space**: a function that is `m`-strongly
convex, `m > 0`, and lower semicontinuous on a nonempty closed set `s` has exactly one minimizer on
`s`. In Hilbert spaces and for extended valued functions this is
`ConvexAnalysis.StrongConvexFun.existsUnique_isMinOn`. -/
theorem StrongConvexOn.existsUnique_isMinOn [CompleteSpace E] {f : E → ℝ} {s : Set E}
    (hf : StrongConvexOn s m f) (hm : 0 < m) (hs : IsClosed s) (hne : s.Nonempty)
    (hlsc : LowerSemicontinuousOn f s) : ∃! x, x ∈ s ∧ IsMinOn f s x :=
  StrongConvexOn.existsUnique_isMinOn_of_lowerSemicontinuous hf hm hne
    ((lowerSemicontinuous_coe_add_convexIndicator_iff hs).2 hlsc)

end Functions

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal}

/-- `‖·‖² / 2` is `1`-strongly convex on every convex set of a real inner product space. -/
theorem strongConvexOn_half_norm_sq {C : Set H} (hC : Convex ℝ C) :
    StrongConvexOn C 1 fun x : H ↦ ‖x‖ ^ 2 / 2 := by
  refine strongConvexOn_iff_convex.2 ?_
  have e : (fun x : H ↦ ‖x‖ ^ 2 / 2 - 1 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    funext x
    ring
  rw [e]
  exact convexOn_const 0 hC

/-- `a ‖p‖² + b ‖q‖² = ‖a p + b q‖² + a b ‖p - q‖²` for `a + b = 1`. -/
theorem mul_norm_sq_add_mul_norm_sq {a b : ℝ} (hab : a + b = 1) (p q : H) :
    a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 = ‖a • p + b • q‖ ^ 2 + a * b * ‖p - q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  obtain rfl := eq_sub_of_add_eq hab
  ring

/-- For a convex `f`, `f + (m / 2) ‖· - z‖²` is `m`-strongly convex, for every `m` and `z`. -/
theorem ConvexFun.strongConvexFun_add_norm_sub_sq (hf : ConvexFun f) (m : ℝ) (z : H) :
    StrongConvexFun m fun x ↦ f x + ((m / 2 * ‖x - z‖ ^ 2 : ℝ) : EReal) := by
  intro x y s t hx hy a b ha hb hab
  rw [ereal_add_coe_le_coe_iff] at hx hy ⊢
  refine (hf.apply_smul_add_smul_le hx hy ha hb hab).trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
  have hid := mul_norm_sq_add_mul_norm_sq hab (x - z) (y - z)
  rw [show a • (x - z) + b • (y - z) = a • x + b • y - z by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul],
    show x - z - (y - z) = x - y by abel] at hid
  linear_combination (-(m / 2)) * hid

end InnerProduct

end ConvexAnalysis
