/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Cocoercive
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Mul

/-!
# d.c. functions

A function is **d.c.** (a difference of convex functions) on a convex set `C` if it is `p - q` on
`C` with `p` and `q` convex on `C` [HT, Definition I.2][HT]. The class is a vector space, closed
under finite maxima and minima, absolute values and positive and negative parts
[HT, Theorem I.7][HT]. Functions with a Lipschitz gradient are d.c., and so are twice
continuously differentiable functions on compact convex sets (the local form of
[HT, Corollary I.1][HT]); so is the bilinear function `(x, y) ↦ ⟪x, y⟫` [HT, Example I.6][HT].
In the canonical d.c. program, the minimization of a linear function under a convex and a
reverse convex constraint, an essential reverse convex constraint is binding at every solution
(a step in the proof of [HT, Theorem I.10][HT]), and a solution satisfies HT's optimality
condition [HT, Theorem X.1][HT].

## Main definitions

* `ConvexAnalysis.IsDC C f`: `f` is d.c. on `C`, `f = p - q` on `C` with `p`, `q` convex on `C`.

## Main statements

* `ConvexAnalysis.ConvexOn.isDC`, `ConvexAnalysis.ConcaveOn.isDC`: convex and concave functions
  are d.c.
* `ConvexAnalysis.IsDC.add`, `ConvexAnalysis.IsDC.neg`, `ConvexAnalysis.IsDC.sub`,
  `ConvexAnalysis.IsDC.const_mul`, `ConvexAnalysis.IsDC.sum`: **linear combinations**
  [HT, Theorem I.7 (i)][HT].
* `ConvexAnalysis.IsDC.sup`, `ConvexAnalysis.IsDC.inf`, `ConvexAnalysis.IsDC.finset_sup'`,
  `ConvexAnalysis.IsDC.finset_inf'`: **maxima and minima** of finitely many d.c. functions
  [HT, Theorem I.7 (ii)][HT], with the decomposition
  `max (p₁ - q₁) (p₂ - q₂) = max (p₁ + q₂) (p₂ + q₁) - (q₁ + q₂)`.
* `ConvexAnalysis.IsDC.abs`, `ConvexAnalysis.IsDC.max_zero`, `ConvexAnalysis.IsDC.min_zero`:
  `|f| = 2 max p q - (p + q)`, `f⁺ = max p q - q`, `f⁻ = p - max p q` [HT, Theorem I.7 (iii)][HT].
* `ConvexAnalysis.isDC_of_convexOn_add_mul_norm_sq`: `f` is d.c. if `f + c ‖·‖²` is convex for
  some `c ≥ 0` (a weakly convex function).
* `ConvexAnalysis.isDC_of_lipschitz_gradient`: a function whose gradient is Lipschitz on a convex
  set is d.c. there, `f = (L / 2) ‖·‖² - ((L / 2) ‖·‖² - f)`.
* `ConvexAnalysis.ContDiffOn.isDC`: a `C²` function on an open set is d.c. on every compact convex
  subset (the argument in the proof of [HT, Corollary I.1][HT]).
* `ConvexAnalysis.isDC_inner`: `(x, y) ↦ ⟪x, y⟫ = ‖x + y‖² / 4 - ‖x - y‖² / 4` is d.c.
  [HT, Example I.6][HT].
* `ConvexAnalysis.IsMinOn.reverseConvex_binding`: in the canonical d.c. program
  `min c` on `C ∩ {g ≥ 0}`, an essential reverse convex constraint is binding, `g x̄ = 0`, at
  every minimizer `x̄` (the first step of the proof of [HT, Theorem I.10][HT]).
* `ConvexAnalysis.IsMinOn.reverseConvex_nonpos`, `ConvexAnalysis.IsMinOn.isGreatest_reverseConvex`:
  the **optimality condition** for the canonical d.c. program,
  `max {g z | z ∈ C, c z ≤ c x̄} = 0` at a minimizer (the necessary part of
  [HT, Theorem X.1][HT]).

## Implementation notes

* Functions are real valued with Mathlib's `ConvexOn ℝ C`, as in [HT] and the other files on
  global optimization (`ConvexAnalysis.ConcaveMinimization`); outside `C` they are arbitrary.
  `ConvexOn ℝ C p` contains the convexity of `C`, so `IsDC C f` implies that `C` is convex
  (`ConvexAnalysis.IsDC.convex`), as in [HT, Definition I.2][HT].
* [HT, Corollary I.1][HT] states that every `C²` function on `ℝⁿ` is d.c. on `ℝⁿ`. Its proof
  shows that such a function is locally d.c. and then applies Hartman's theorem
  [HT, Theorem I.8][HT] (a locally d.c. function is d.c.), whose proof [HT] omits ("extension
  techniques"); Hartman's theorem is not formalized here. `ConvexAnalysis.ContDiffOn.isDC` is the
  local step on compact convex sets, in any real Hilbert space.
* The canonical d.c. program is stated with a convex set `C` (for `C = {h ≤ 0}`, `h` convex)
  and `g` lower semicontinuous at the points concerned; the results need neither convexity of `g`
  nor boundedness of `C`.
  The rest of [HT, Theorem I.10][HT] (a solution on the boundary of `C`, through an extreme point
  of a supporting face) and the sufficiency in [HT, Theorem X.1][HT] (under HT's stability,
  [HT, Definition X.1][HT]) are not formalized, nor the reduction of a d.c. program to canonical
  form [HT, Theorem I.9][HT].
* Products of d.c. functions ([HT, Section I.3.1][HT], citing Hiriart-Urruty 1985; not used in
  [HT]) and the d.c. property of `d_M²` for closed `M` ([HT, Example I.4][HT], Asplund) are not
  formalized.
* Mathlib has no d.c. functions, and no open Mathlib pull request covers them (searched on
  2026-12-03 for "difference of convex", "DC function", "DC programming"); optlib does not have
  them, and a text search of the version branches of ReasBook (2026-12-26) found none (it states
  Toland's duality, see `ConvexAnalysis.DCProgramming`).

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996,
  Section I.1 (Definition I.2), Section I.3 (Theorems I.7, I.8, I.9, I.10, Corollary I.1,
  Example I.6, Definitions I.5, I.6) and Section X.1.1 (Theorem X.1).
* [P. Hartman, *On functions representable as a difference of convex functions*][Hartman1959],
  Pacific J. Math. 9 (1959), 707–713.

## Tags

d.c. function, difference of convex functions, d.c. decomposition, weakly convex function,
canonical d.c. program, reverse convex constraint, global optimization
-/

@[expose] public section

open Set Function Filter Topology

open scoped InnerProductSpace

namespace ConvexAnalysis

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {f g : E → ℝ}

/-- `f` is **d.c.** (a difference of convex functions) on `C` [HT, Definition I.2][HT]: there are
functions `p` and `q`, convex on `C`, with `f x = p x - q x` for every `x ∈ C`. Since `ConvexOn`
contains the convexity of `C`, a function can be d.c. only on a convex set, as in [HT]. -/
def IsDC (C : Set E) (f : E → ℝ) : Prop :=
  ∃ p q : E → ℝ, ConvexOn ℝ C p ∧ ConvexOn ℝ C q ∧ ∀ x ∈ C, f x = p x - q x

/-- A set on which some function is d.c. is convex. -/
theorem IsDC.convex (hf : IsDC C f) : Convex ℝ C := by
  obtain ⟨p, -, hp, -⟩ := hf
  exact hp.1

/-- Being d.c. on `C` depends only on the values on `C`. -/
theorem IsDC.congr (hf : IsDC C f) (hfg : EqOn f g C) : IsDC C g := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  exact ⟨p, q, hp, hq, fun x hx ↦ (hfg hx).symm.trans (h x hx)⟩

/-- A d.c. function on `C` is d.c. on every convex subset. -/
theorem IsDC.mono {D : Set E} (hf : IsDC C f) (hD : Convex ℝ D) (hDC : D ⊆ C) : IsDC D f := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  exact ⟨p, q, hp.subset hDC hD, hq.subset hDC hD, fun x hx ↦ h x (hDC hx)⟩

/-- A convex function is d.c.: `f = f - 0`. -/
theorem ConvexOn.isDC (hf : ConvexOn ℝ C f) : IsDC C f :=
  ⟨f, 0, hf, convexOn_const 0 hf.1, fun x _ ↦ by simp⟩

/-- A concave function is d.c.: `f = 0 - (-f)`. -/
theorem ConcaveOn.isDC (hf : ConcaveOn ℝ C f) : IsDC C f :=
  ⟨0, -f, convexOn_const 0 hf.1, hf.neg, fun x _ ↦ by simp⟩

/-- Constant functions are d.c. on convex sets. -/
theorem isDC_const (hC : Convex ℝ C) (c : ℝ) : IsDC C fun _ ↦ c :=
  ConvexOn.isDC (convexOn_const c hC)

/-- The negative of a d.c. function is d.c.: `-(p - q) = q - p`. -/
theorem IsDC.neg (hf : IsDC C f) : IsDC C fun x ↦ -f x := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  exact ⟨q, p, hq, hp, fun x hx ↦ by simp only [h x hx]; ring⟩

/-- The sum of two d.c. functions is d.c. [HT, Theorem I.7 (i)][HT]. -/
theorem IsDC.add (hf : IsDC C f) (hg : IsDC C g) : IsDC C fun x ↦ f x + g x := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  obtain ⟨p', q', hp', hq', h'⟩ := hg
  exact ⟨p + p', q + q', hp.add hp', hq.add hq', fun x hx ↦ by
    simp only [Pi.add_apply, h x hx, h' x hx]; ring⟩

/-- The difference of two d.c. functions is d.c. [HT, Theorem I.7 (i)][HT]. -/
theorem IsDC.sub (hf : IsDC C f) (hg : IsDC C g) : IsDC C fun x ↦ f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A real multiple of a d.c. function is d.c. [HT, Theorem I.7 (i)][HT]: for `c ≥ 0` the
decomposition is `c p - c q`, for `c < 0` it is `(-c) q - (-c) p`. -/
theorem IsDC.const_mul (hf : IsDC C f) (c : ℝ) : IsDC C fun x ↦ c * f x := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  rcases le_total 0 c with hc | hc
  · exact ⟨fun x ↦ c • p x, fun x ↦ c • q x, hp.smul hc, hq.smul hc, fun x hx ↦ by
      simp only [smul_eq_mul, h x hx]; ring⟩
  · exact ⟨fun x ↦ (-c) • q x, fun x ↦ (-c) • p x, hq.smul (neg_nonneg.2 hc),
      hp.smul (neg_nonneg.2 hc), fun x hx ↦ by simp only [smul_eq_mul, h x hx]; ring⟩

/-- A finite sum of d.c. functions is d.c. [HT, Theorem I.7 (i)][HT]. -/
theorem IsDC.sum {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} (hC : Convex ℝ C)
    (hF : ∀ i ∈ s, IsDC C (F i)) : IsDC C fun x ↦ ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDC_const hC 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- A linear combination of finitely many d.c. functions is d.c. [HT, Theorem I.7 (i)][HT]. -/
theorem IsDC.sum_mul {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} (c : ι → ℝ) (hC : Convex ℝ C)
    (hF : ∀ i ∈ s, IsDC C (F i)) : IsDC C fun x ↦ ∑ i ∈ s, c i * F i x :=
  IsDC.sum s hC fun i hi ↦ (hF i hi).const_mul (c i)

/-- The maximum of two d.c. functions is d.c. [HT, Theorem I.7 (ii)][HT]:
`max (p₁ - q₁) (p₂ - q₂) = max (p₁ + q₂) (p₂ + q₁) - (q₁ + q₂)`. -/
theorem IsDC.sup (hf : IsDC C f) (hg : IsDC C g) : IsDC C fun x ↦ max (f x) (g x) := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  obtain ⟨p', q', hp', hq', h'⟩ := hg
  refine ⟨(p + q') ⊔ (p' + q), q + q', (hp.add hq').sup (hp'.add hq), hq.add hq', fun x hx ↦ ?_⟩
  simp only [Pi.sup_apply, Pi.add_apply, h x hx, h' x hx]
  rw [← max_sub_sub_right]
  congr 1 <;> ring

/-- The minimum of two d.c. functions is d.c. [HT, Theorem I.7 (ii)][HT]:
`min f g = -max (-f) (-g)`. -/
theorem IsDC.inf (hf : IsDC C f) (hg : IsDC C g) : IsDC C fun x ↦ min (f x) (g x) := by
  refine (hf.neg.sup hg.neg).neg.congr fun x _ ↦ ?_
  simp only [max_neg_neg, neg_neg]

/-- The maximum of finitely many d.c. functions is d.c. [HT, Theorem I.7 (ii)][HT]. -/
theorem IsDC.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {F : ι → E → ℝ}
    (hF : ∀ i ∈ s, IsDC C (F i)) : IsDC C fun x ↦ s.sup' hs fun i ↦ F i x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hF i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hF i (Finset.mem_cons_self i s)).sup (ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))

/-- The minimum of finitely many d.c. functions is d.c. [HT, Theorem I.7 (ii)][HT]. -/
theorem IsDC.finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {F : ι → E → ℝ}
    (hF : ∀ i ∈ s, IsDC C (F i)) : IsDC C fun x ↦ s.inf' hs fun i ↦ F i x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hF i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hF i (Finset.mem_cons_self i s)).inf (ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))

/-- The absolute value of a d.c. function is d.c. [HT, Theorem I.7 (iii)][HT]:
`|p - q| = 2 max p q - (p + q)`. -/
theorem IsDC.abs (hf : IsDC C f) : IsDC C fun x ↦ |f x| := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  refine ⟨fun x ↦ (2 : ℝ) • max (p x) (q x), p + q, (hp.sup hq).smul zero_le_two, hp.add hq,
    fun x hx ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, h x hx]
  rcases le_total (p x) (q x) with hpq | hpq
  · rw [max_eq_right hpq, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left hpq, abs_of_nonneg (by linarith)]; ring

/-- The positive part `max f 0` of a d.c. function is d.c. [HT, Theorem I.7 (iii)][HT]:
`max (p - q) 0 = max p q - q`. -/
theorem IsDC.max_zero (hf : IsDC C f) : IsDC C fun x ↦ max (f x) 0 :=
  hf.sup (isDC_const hf.convex 0)

/-- The negative part `min f 0` of a d.c. function is d.c. [HT, Theorem I.7 (iii)][HT]:
`min (p - q) 0 = p - max p q`. This is HT's `f⁻ = min {0, f} ≤ 0`; Mathlib's `negPart` is
`max (-f) 0 = -min f 0`, d.c. by `ConvexAnalysis.IsDC.neg`. -/
theorem IsDC.min_zero (hf : IsDC C f) : IsDC C fun x ↦ min (f x) 0 :=
  hf.inf (isDC_const hf.convex 0)

end VectorSpace

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : E → ℝ}

/-- `x ↦ c ‖x‖²` is convex for `c ≥ 0`, on every convex set of a real normed space. -/
theorem convexOn_const_mul_norm_sq (hC : Convex ℝ C) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ C fun x : E ↦ c * ‖x‖ ^ 2 :=
  ((convexOn_norm hC).pow (fun _ _ ↦ norm_nonneg _) 2).smul hc

/-- **A weakly convex function is d.c.**: if `f + c ‖·‖²` is convex on `C` for some `c ≥ 0`, then
`f = (f + c ‖·‖²) - c ‖·‖²` is d.c. on `C`. This is the argument in the proof of
[HT, Corollary I.1][HT]. -/
theorem isDC_of_convexOn_add_mul_norm_sq {c : ℝ} (hc : 0 ≤ c)
    (hf : ConvexOn ℝ C fun x ↦ f x + c * ‖x‖ ^ 2) : IsDC C f :=
  ⟨fun x ↦ f x + c * ‖x‖ ^ 2, fun x ↦ c * ‖x‖ ^ 2, hf, convexOn_const_mul_norm_sq hf.1 hc,
    fun x _ ↦ by ring⟩

end Normed

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H} {f : H → ℝ}
  {f' : H → H} {L : ℝ}

/-- **A function with a Lipschitz gradient is d.c.**: if `f` has the gradient `f' x` within the
convex set `C` at every point of `C` and `‖f' x - f' y‖ ≤ L ‖x - y‖` on `C`, then `f` is d.c. on
`C`, `f = (L / 2) ‖·‖² - ((L / 2) ‖·‖² - f)` (the second function is convex by
`ConvexAnalysis.convexOn_div_two_mul_norm_sq_sub`). No sign of `L` is assumed: a negative `L`
is replaced by `0`. -/
theorem isDC_of_lipschitz_gradient [CompleteSpace H] (hC : Convex ℝ C)
    (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) : IsDC C f := by
  set L' := max L 0
  have hL' : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L' * ‖x - y‖ := fun x hx y hy ↦
    (hL x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨fun x ↦ L' / 2 * ‖x‖ ^ 2, fun x ↦ L' / 2 * ‖x‖ ^ 2 - f x,
    convexOn_const_mul_norm_sq hC (by positivity), convexOn_div_two_mul_norm_sq_sub hC hf' hL',
    fun x _ ↦ by ring⟩

/-- **A `C²` function is d.c. on compact convex sets**: if `f` is twice continuously
differentiable on an open set `U` of a real Hilbert space, then `f` is d.c. on every compact
convex `C ⊆ U`. This is the local step in the proof of [HT, Corollary I.1][HT]: the second
derivative is bounded on `C`, so the gradient is Lipschitz on `C`
(`ConvexAnalysis.isDC_of_lipschitz_gradient`). [HT] concludes with Hartman's theorem that a `C²`
function on `ℝⁿ` is d.c. on `ℝⁿ`; that step is not formalized. -/
theorem ContDiffOn.isDC [CompleteSpace H] {U : Set H} (hf : ContDiffOn ℝ 2 f U) (hU : IsOpen U)
    (hC : Convex ℝ C) (hCc : IsCompact C) (hCU : C ⊆ U) : IsDC C f := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hdd : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ f) x) U :=
    hd.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcont : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ f) x) C := hdd.mono hCU
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn (E := H →L[ℝ] H →L[ℝ] ℝ) hCc hcont
  have hdiff : ∀ x ∈ C, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx ↦
    (hd.differentiableOn one_ne_zero x (hCU hx)).differentiableAt (hU.mem_nhds (hCU hx))
  have hlip : ∀ x ∈ C, ∀ y ∈ C, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M * ‖x - y‖ := fun x hx y hy ↦
    hC.norm_image_sub_le_of_norm_fderiv_le hdiff (fun z hz ↦ hM z hz) hy hx
  refine isDC_of_lipschitz_gradient (f' := gradient f) (L := M) hC (fun x hx ↦ ?_)
    fun x hx y hy ↦ ?_
  · exact HasGradientAt.hasGradientWithinAt (DifferentiableAt.hasGradientAt
      ((hf.differentiableOn (by norm_num) x (hCU hx)).differentiableAt (hU.mem_nhds (hCU hx))))
  · simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hlip x hx y hy

/-- **The inner product is d.c.** [HT, Example I.6][HT]: on `H × H`,
`⟪x, y⟫ = ‖x + y‖² / 4 - ‖x - y‖² / 4`, both terms convex. -/
theorem isDC_inner : IsDC univ fun z : H × H ↦ ⟪z.1, z.2⟫_ℝ := by
  have hsq : ConvexOn ℝ univ fun w : H ↦ (1 / 4 : ℝ) * ‖w‖ ^ 2 :=
    convexOn_const_mul_norm_sq convex_univ (by norm_num)
  refine ⟨fun z ↦ (1 / 4 : ℝ) * ‖z.1 + z.2‖ ^ 2, fun z ↦ (1 / 4 : ℝ) * ‖z.1 - z.2‖ ^ 2,
    hsq.comp_linearMap (LinearMap.fst ℝ H H + LinearMap.snd ℝ H H),
    hsq.comp_linearMap (LinearMap.fst ℝ H H - LinearMap.snd ℝ H H), fun z _ ↦ ?_⟩
  show ⟪z.1, z.2⟫_ℝ = 1 / 4 * ‖z.1 + z.2‖ ^ 2 - 1 / 4 * ‖z.1 - z.2‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_comm z.1 z.2]
  ring

end InnerProduct

section Canonical

/-! ### The canonical d.c. program

[HT, Definition I.5][HT]: minimize a linear function `c` subject to a convex constraint
`x ∈ C` (in [HT], `C = {h ≤ 0}` with `h` convex) and a reverse convex constraint `g x ≥ 0`
(`g` convex). The reverse convex constraint is essential [HT, Definition I.6][HT] if
`min_C c < min_{C ∩ {g ≥ 0}} c`, that is, if some `w ∈ C` has `c w < c x̄` at a minimizer `x̄`. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {g : E → ℝ}
  {c : E →ₗ[ℝ] ℝ} {x w : E}

/-- **Optimality criterion for the canonical d.c. program**, the necessary part of
[HT, Theorem X.1][HT]: if `x̄` minimizes `c` on `C ∩ {g ≥ 0}` (`C` convex) and the reverse convex
constraint is essential (some `w ∈ C` has `c w < c x̄`), then `g z ≤ 0` at every `z ∈ C` with
`c z ≤ c x̄` where `g` is lower semicontinuous. Otherwise the points `z + t (w - z)`, `t > 0`
small, would be feasible and better. [HT] proves it through its duality between objective and
constraints, for convex `g` on `ℝⁿ`; neither convexity nor more than lower semicontinuity at `z`
is needed. -/
theorem IsMinOn.reverseConvex_nonpos (hC : Convex ℝ C) (hmin : IsMinOn c (C ∩ {z | 0 ≤ g z}) x)
    (hw : w ∈ C) (hcw : c w < c x) {z : E} (hz : z ∈ C) (hcz : c z ≤ c x)
    (hg : LowerSemicontinuousAt g z) : g z ≤ 0 := by
  by_contra! hpos
  set γ : ℝ → E := fun t ↦ z + t • (w - z)
  have hγ : Tendsto γ (𝓝 0) (𝓝 z) := by
    have : Continuous γ := by fun_prop
    simpa [γ] using this.tendsto 0
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g (γ t) :=
    (hγ.eventually (hg 0 hpos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hgt, ht⟩ := (h1.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hmem : γ t ∈ C ∩ {z | 0 ≤ g z} := ⟨hC.add_smul_sub_mem hz hw ⟨ht.1.le, ht.2.le⟩, hgt.le⟩
  have := hmin hmem
  simp only [mem_ofPred_eq, γ, map_add, map_smul, map_sub, smul_eq_mul] at this
  nlinarith [ht.1, ht.2]

/-- **The reverse convex constraint is binding** at every solution of the canonical d.c. program
(the first step of the proof of [HT, Theorem I.10][HT]): if `x̄` minimizes `c` on `C ∩ {g ≥ 0}`
(`C` convex, `g` lower semicontinuous at `x̄`) and the constraint is essential, then `g x̄ = 0`.
[HT, Theorem I.10][HT] itself states that, for bounded `C = {h ≤ 0}` and convex `g`, some
solution lies on the boundaries of both constraint sets. -/
theorem IsMinOn.reverseConvex_binding (hC : Convex ℝ C) (hmin : IsMinOn c (C ∩ {z | 0 ≤ g z}) x)
    (hx : x ∈ C ∩ {z | 0 ≤ g z}) (hw : w ∈ C) (hcw : c w < c x)
    (hg : LowerSemicontinuousAt g x) : g x = 0 :=
  le_antisymm (IsMinOn.reverseConvex_nonpos hC hmin hw hcw hx.1 le_rfl hg) hx.2

/-- **HT's optimality condition** (9) for the canonical d.c. program, the necessary part of
[HT, Theorem X.1][HT]: at a solution `x̄` with an essential reverse convex constraint and `g`
lower semicontinuous, `max {g z | z ∈ C, c z ≤ c x̄} = 0`. -/
theorem IsMinOn.isGreatest_reverseConvex (hC : Convex ℝ C)
    (hmin : IsMinOn c (C ∩ {z | 0 ≤ g z}) x) (hx : x ∈ C ∩ {z | 0 ≤ g z}) (hw : w ∈ C)
    (hcw : c w < c x) (hg : LowerSemicontinuous g) :
    IsGreatest (g '' (C ∩ {z | c z ≤ c x})) 0 :=
  ⟨⟨x, ⟨hx.1, show c x ≤ c x from le_rfl⟩, IsMinOn.reverseConvex_binding hC hmin hx hw hcw (hg x)⟩,
    fun _ ⟨z, ⟨hz, hcz⟩, hgz⟩ ↦ hgz ▸ IsMinOn.reverseConvex_nonpos hC hmin hw hcw hz hcz (hg z)⟩

end Canonical

end ConvexAnalysis
