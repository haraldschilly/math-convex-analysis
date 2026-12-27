/-
Copyright (c) 2026 Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten. All rights reserved.
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten, Harald Schilly, Claude Opus 5.6

Adapted from the project oka (https://github.com/chrisflav/oka, Apache License 2.0),
commit 60e2b6115f79362c3e0f96899499808f451c494d, files
`Oka/Analysis/Polynomial/SignGap.lean`, `Oka/Data/Real/OrderIsoExtend.lean` and
`Oka/Analysis/Polynomial/SignDiagram.lean`.
Changes: the three files are one, in the namespace `SignDiagram` of this library and as a
module; a lemma that Mathlib has now is taken from there; module docstring rewritten; adapted to the
current Mathlib and to the style of this library.
-/
module

public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Sign diagrams of finitely many real polynomials

Two families `u`, `v` of real polynomials with the same index set have the same *sign diagram* if an
order automorphism `φ` of `ℝ` satisfies `sign (v i (φ y)) = sign (u i y)` for all `i` and `y`. This
file proves the inductive step of Hörmander's proof of the Tarski–Seidenberg theorem: the sign
diagram of a family that contains the derivative of `p`, together with the signs of `p` at the roots
of the family, determines the sign diagram of the family with `p` added.

## Main definitions

* `ConvexAnalysis.SignDiagram.SameGap Z y y'`: no point of the finite set `Z` separates `y` from
  `y'`.
* `ConvexAnalysis.SignDiagram.LeftAnchor Z p y`, `ConvexAnalysis.SignDiagram.RightAnchor Z p y`: the
  sign of `p` at the neighbour of `y` in `Z` leaves room for a root of `p` between them.

## Main statements

* `ConvexAnalysis.SignDiagram.exists_orderIso_signTransport`: **Hörmander's step**.
* `ConvexAnalysis.SignDiagram.sign_eval_of_not_leftAnchor`,
  `ConvexAnalysis.SignDiagram.sign_eval_of_not_rightAnchor`,
  `ConvexAnalysis.SignDiagram.exists_root_of_anchor`: the sign of `p` between neighbouring points of
  a finite set that contains the roots of `p'`.
* `ConvexAnalysis.SignDiagram.exists_orderIso_extend`: a strictly monotone map on a finite set of
  real numbers extends to an order automorphism of `ℝ`.

## Implementation notes

The statements and proofs are those of the project oka (see the file header). As its sources, oka
names Appendix A.2 of Hörmander's book [Hormander2005] and Section 1.4 of the book of Bochnak, Coste
and Roy [BochnakCosteRoy1998]; these numbers are taken from there. Between two
neighbouring points of a finite set that contains the roots of `p'`, the polynomial `p` is strictly
monotone; so it has at most one root there, and the signs of `p` at the two points and of `p'`
between them decide whether it has one.
Mathlib has Sturm's theorem, but no sign diagrams of families.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators II*][Hormander2005],
  Springer, 2005.
* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][BochnakCosteRoy1998], Springer, 1998,
  Chapter 1.

## Tags

sign diagram, real polynomial, Tarski–Seidenberg theorem, Cohen–Hörmander algorithm
-/

@[expose] public section

open Set Filter Polynomial

namespace ConvexAnalysis.SignDiagram

/-! ### Signs between the roots of the derivative -/

/-- `y` and `y'` lie in the same gap of the finite set `Z`: no point of `Z` separates them. -/
def SameGap (Z : Finset ℝ) (y y' : ℝ) : Prop := ∀ z ∈ Z, z < y ↔ z < y'

namespace SameGap

variable {Z : Finset ℝ} {y y' y'' : ℝ}

/-- Every point lies in its own gap. -/
@[refl] lemma refl (Z : Finset ℝ) (y : ℝ) : SameGap Z y y := fun _ _ ↦ Iff.rfl

/-- `SameGap Z` is symmetric. -/
lemma symm (h : SameGap Z y y') : SameGap Z y' y := fun z hz ↦ (h z hz).symm

/-- `SameGap Z` is transitive. -/
lemma trans (h : SameGap Z y y') (h' : SameGap Z y' y'') : SameGap Z y y'' :=
  fun z hz ↦ (h z hz).trans (h' z hz)

/-- Two points of the same gap of `Z`, both outside `Z`, span a segment disjoint from `Z`. -/
lemma notMem_uIcc (h : SameGap Z y y') (hy : y ∉ Z) (hy' : y' ∉ Z) :
    ∀ z ∈ Z, z ∉ uIcc y y' := by
  intro z hz hzI
  have h1 : z ≠ y := fun e ↦ hy (e ▸ hz)
  have h2 : z ≠ y' := fun e ↦ hy' (e ▸ hz)
  rcases le_total y y' with hle | hle
  · rw [uIcc_of_le hle] at hzI
    exact not_lt.2 hzI.1 ((h z hz).2 (lt_of_le_of_ne hzI.2 h2))
  · rw [uIcc_of_ge hle] at hzI
    exact not_lt.2 hzI.1 ((h z hz).1 (lt_of_le_of_ne hzI.2 h1))

end SameGap

/-- A real polynomial with positive derivative on the interior of a convex set is strictly
monotone on it. -/
theorem strictMonoOn_eval (p : ℝ[X]) {D : Set ℝ} (hD : Convex ℝ D)
    (h : ∀ t ∈ interior D, 0 < (derivative p).eval t) : StrictMonoOn (fun x ↦ p.eval x) D :=
  strictMonoOn_of_deriv_pos hD p.continuous.continuousOn
    (fun t ht ↦ by rw [Polynomial.deriv]; exact h t ht)

section Gap

variable {Z : Finset ℝ} {p : ℝ[X]}

/-- `y` has a *left anchor* for `p` in `Z`: if `y` has a left neighbour `a` in `Z`, then `p(a)`
has sign opposite to `p'(y)`. -/
def LeftAnchor (Z : Finset ℝ) (p : ℝ[X]) (y : ℝ) : Prop :=
  ∀ a ∈ Z, a < y → (∀ z ∈ Z, z < y → z ≤ a) →
    SignType.sign (p.eval a) = -SignType.sign ((derivative p).eval y)

/-- `y` has a *right anchor* for `p` in `Z`: if `y` has a right neighbour `b` in `Z`, then `p(b)`
has the sign of `p'(y)`. -/
def RightAnchor (Z : Finset ℝ) (p : ℝ[X]) (y : ℝ) : Prop :=
  ∀ b ∈ Z, y < b → (∀ z ∈ Z, y < z → b ≤ z) →
    SignType.sign (p.eval b) = SignType.sign ((derivative p).eval y)

private lemma pos_of_free (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {y t : ℝ}
    (hy : 0 < (derivative p).eval y) (hfree : ∀ s ∈ uIcc y t, s ∉ Z) :
    0 < (derivative p).eval t := by
  have := sign_eval_eq_of_forall_ne_zero (P := derivative p) (a := y) (b := t)
    (fun s hs h0 ↦ hfree s hs (hZ s h0))
  rw [sign_pos hy] at this
  exact sign_eq_one_iff.1 this.symm

private lemma derivative_ne_zero_of_pos {y : ℝ} (hy : 0 < (derivative p).eval y) :
    0 < p.degree := by
  by_contra h
  rw [eq_C_of_degree_le_zero (not_lt.1 h)] at hy
  simp at hy

private lemma lt_of_leftNbr (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {y a : ℝ}
    (hyZ : y ∉ Z) (hy : 0 < (derivative p).eval y) (ha : a < y)
    (hmax : ∀ z ∈ Z, z < y → z ≤ a) : p.eval a < p.eval y := by
  refine strictMonoOn_eval p (convex_Icc a y) (fun t ht ↦ ?_) ⟨le_rfl, ha.le⟩
    ⟨ha.le, le_rfl⟩ ha
  rw [interior_Icc] at ht
  refine pos_of_free hZ hy fun s hs hsZ ↦ ?_
  rw [uIcc_of_ge ht.2.le] at hs
  rcases hs.2.lt_or_eq with hs' | rfl
  · exact absurd (hmax s hsZ hs') (not_le.2 (ht.1.trans_le hs.1))
  · exact hyZ hsZ

private lemma lt_of_rightNbr (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {y b : ℝ}
    (hyZ : y ∉ Z) (hy : 0 < (derivative p).eval y) (hb : y < b)
    (hmin : ∀ z ∈ Z, y < z → b ≤ z) : p.eval y < p.eval b := by
  refine strictMonoOn_eval p (convex_Icc y b) (fun t ht ↦ ?_) ⟨le_rfl, hb.le⟩
    ⟨hb.le, le_rfl⟩ hb
  rw [interior_Icc] at ht
  refine pos_of_free hZ hy fun s hs hsZ ↦ ?_
  rw [uIcc_of_le ht.1.le] at hs
  rcases hs.1.lt_or_eq with hs' | rfl
  · exact absurd (hmin s hsZ hs') (not_le.2 (hs.2.trans_lt ht.2))
  · exact hyZ hsZ

private lemma exists_left (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {y : ℝ} (hyZ : y ∉ Z)
    (hy : 0 < (derivative p).eval y) (hL : LeftAnchor Z p y) :
    ∃ α < y, p.eval α < 0 ∧ ∀ z ∈ Z, z < y → z ≤ α := by
  by_cases hex : ∃ z ∈ Z, z < y
  · have hne : (Z.filter (· < y)).Nonempty := by
      obtain ⟨z, hz, hzy⟩ := hex
      exact ⟨z, Finset.mem_filter.2 ⟨hz, hzy⟩⟩
    set a := (Z.filter (· < y)).max' hne
    have ha := Finset.mem_filter.1 ((Z.filter (· < y)).max'_mem hne)
    have hmax : ∀ z ∈ Z, z < y → z ≤ a :=
      fun z hz hzy ↦ (Z.filter (· < y)).le_max' z (Finset.mem_filter.2 ⟨hz, hzy⟩)
    have := hL a ha.1 ha.2 hmax
    rw [sign_pos hy] at this
    exact ⟨a, ha.2, sign_eq_neg_one_iff.1 this, hmax⟩
  · push Not at hex
    have hmono : StrictMonoOn (fun x ↦ p.eval x) (Iic y) := by
      refine strictMonoOn_eval p (convex_Iic y) (fun t ht ↦ ?_)
      rw [interior_Iic] at ht
      refine pos_of_free hZ hy fun s hs hsZ ↦ ?_
      rw [uIcc_of_ge ht.le] at hs
      exact hyZ (le_antisymm hs.2 (hex s hsZ) ▸ hsZ)
    have hev := (abs_tendsto_atBot (P := p) (derivative_ne_zero_of_pos hy)).eventually
      (eventually_gt_atTop |p.eval y|)
    obtain ⟨t, ht1, ht2⟩ := (hev.and (eventually_lt_atBot y)).exists
    refine ⟨t, ht2, ?_, fun z hz hzy ↦ absurd (hex z hz) (not_le.2 hzy)⟩
    have hlt := hmono (mem_Iic.2 ht2.le) (mem_Iic.2 le_rfl) ht2
    by_contra hnn
    rw [abs_of_nonneg (not_lt.1 hnn)] at ht1
    exact absurd (ht1.trans hlt) (not_lt.2 (le_abs_self _))

private lemma exists_right (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {y : ℝ} (hyZ : y ∉ Z)
    (hy : 0 < (derivative p).eval y) (hR : RightAnchor Z p y) :
    ∃ β > y, 0 < p.eval β ∧ ∀ z ∈ Z, y < z → β ≤ z := by
  by_cases hex : ∃ z ∈ Z, y < z
  · have hne : (Z.filter (y < ·)).Nonempty := by
      obtain ⟨z, hz, hzy⟩ := hex
      exact ⟨z, Finset.mem_filter.2 ⟨hz, hzy⟩⟩
    set b := (Z.filter (y < ·)).min' hne
    have hb := Finset.mem_filter.1 ((Z.filter (y < ·)).min'_mem hne)
    have hmin : ∀ z ∈ Z, y < z → b ≤ z :=
      fun z hz hzy ↦ (Z.filter (y < ·)).min'_le z (Finset.mem_filter.2 ⟨hz, hzy⟩)
    have := hR b hb.1 hb.2 hmin
    rw [sign_pos hy] at this
    exact ⟨b, hb.2, sign_eq_one_iff.1 this, hmin⟩
  · push Not at hex
    have hmono : StrictMonoOn (fun x ↦ p.eval x) (Ici y) := by
      refine strictMonoOn_eval p (convex_Ici y) (fun t ht ↦ ?_)
      rw [interior_Ici] at ht
      refine pos_of_free hZ hy fun s hs hsZ ↦ ?_
      rw [uIcc_of_le ht.le] at hs
      exact hyZ (le_antisymm (hex s hsZ) hs.1 ▸ hsZ)
    have hev := (abs_tendsto_atTop (P := p) (derivative_ne_zero_of_pos hy)).eventually
      (eventually_gt_atTop |p.eval y|)
    obtain ⟨t, ht1, ht2⟩ := (hev.and (eventually_gt_atTop y)).exists
    refine ⟨t, ht2, ?_, fun z hz hzy ↦ absurd (hex z hz) (not_le.2 hzy)⟩
    have hlt := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht2.le) ht2
    by_contra hnn
    have h0 : 0 ≤ -p.eval t := by linarith [not_lt.1 hnn]
    rw [abs_of_nonpos (not_lt.1 hnn)] at ht1
    linarith [neg_abs_le (p.eval y)]

private lemma exists_root_of_anchor_pos (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {y : ℝ}
    (hyZ : y ∉ Z) (hy : 0 < (derivative p).eval y) (hL : LeftAnchor Z p y)
    (hR : RightAnchor Z p y) :
    ∃ r, r ∉ Z ∧ p.eval r = 0 ∧ SameGap Z y r ∧
      ∀ y', y' ∉ Z → SameGap Z y y' → SignType.sign (p.eval y') = SignType.sign (y' - r) := by
  obtain ⟨α, hαy, hpα, hα⟩ := exists_left hZ hyZ hy hL
  obtain ⟨β, hβy, hpβ, hβ⟩ := exists_right hZ hyZ hy hR
  have hfree : ∀ z ∈ Z, z ∉ Ioo α β := by
    intro z hz hzI
    rcases lt_trichotomy z y with h | rfl | h
    · exact absurd (hα z hz h) (not_le.2 hzI.1)
    · exact hyZ hz
    · exact absurd (hβ z hz h) (not_le.2 hzI.2)
  have hposI : ∀ t ∈ Ioo α β, 0 < (derivative p).eval t := by
    intro t ht
    refine pos_of_free hZ hy fun s hs hsZ ↦ hfree s hsZ ?_
    exact (ordConnected_Ioo.uIcc_subset ⟨hαy, hβy⟩ ht) hs
  have hmono : StrictMonoOn (fun x ↦ p.eval x) (Icc α β) :=
    strictMonoOn_eval p (convex_Icc α β) (fun t ht ↦ hposI t (by rwa [interior_Icc] at ht))
  have h0 : (0 : ℝ) ∈ Icc (p.eval α) (p.eval β) := ⟨hpα.le, hpβ.le⟩
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (hαy.trans hβy).le
    p.continuous.continuousOn h0
  have hrα : r ≠ α := by rintro rfl; simp [hr0] at hpα
  have hrβ : r ≠ β := by rintro rfl; simp [hr0] at hpβ
  have hrI : r ∈ Ioo α β := ⟨lt_of_le_of_ne hr.1 hrα.symm, lt_of_le_of_ne hr.2 hrβ⟩
  have hrZ : r ∉ Z := fun h ↦ hfree r h hrI
  have hgap : SameGap Z y r := by
    intro z hz
    constructor
    · intro h
      exact (hα z hz h).trans_lt hrI.1
    · intro h
      by_contra h'
      rcases (not_lt.1 h').lt_or_eq with h'' | rfl
      · exact absurd (hβ z hz h'') (not_le.2 (h.trans hrI.2))
      · exact hyZ hz
  refine ⟨r, hrZ, hr0, hgap, fun y' hy'Z hy' ↦ ?_⟩
  have hgap' : SameGap Z r y' := hgap.symm.trans hy'
  have hfree' := hgap'.notMem_uIcc hrZ hy'Z
  have hmono' : StrictMonoOn (fun x ↦ p.eval x) (uIcc r y') := by
    refine strictMonoOn_eval p (convex_uIcc r y') (fun t ht ↦ ?_)
    refine pos_of_free hZ (hposI r hrI) fun s hs hsZ ↦ hfree' s hsZ ?_
    exact (ordConnected_uIcc.uIcc_subset left_mem_uIcc (interior_subset ht)) hs
  rcases lt_trichotomy y' r with h | rfl | h
  · have := hmono' right_mem_uIcc left_mem_uIcc h
    simp only [hr0] at this
    rw [sign_neg this, sign_neg (sub_neg.2 h)]
  · simp [hr0]
  · have := hmono' left_mem_uIcc right_mem_uIcc h
    simp only [hr0] at this
    rw [sign_pos this, sign_pos (sub_pos.2 h)]

private lemma hZ_neg (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) :
    ∀ t, (derivative (-p)).eval t = 0 → t ∈ Z :=
  fun t ht ↦ hZ t (by simpa using ht)

private lemma leftAnchor_neg {y : ℝ} : LeftAnchor Z (-p) y ↔ LeftAnchor Z p y := by
  simp [LeftAnchor, Left.sign_neg, neg_eq_iff_eq_neg]

private lemma rightAnchor_neg {y : ℝ} : RightAnchor Z (-p) y ↔ RightAnchor Z p y := by
  simp [RightAnchor, Left.sign_neg]

/-- If `y ∉ Z` has a left neighbour `a` in `Z` at which `p` does not have the sign opposite to
`p'(y)`, then `p(y)` has the sign of `p'(y)`. -/
theorem sign_eval_of_not_leftAnchor (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {y : ℝ}
    (hyZ : y ∉ Z) (hL : ¬ LeftAnchor Z p y) :
    SignType.sign (p.eval y) = SignType.sign ((derivative p).eval y) := by
  have hne : (derivative p).eval y ≠ 0 := fun h ↦ hyZ (hZ y h)
  unfold LeftAnchor at hL
  push Not at hL
  obtain ⟨a, ha, hay, hmax, hsa⟩ := hL
  rcases hne.lt_or_gt with hneg | hpos
  · have hpos' : 0 < (derivative (-p)).eval y := by simpa using hneg
    have hlt := lt_of_leftNbr (hZ_neg hZ) hyZ hpos' hay hmax
    rw [sign_neg hneg] at hsa ⊢
    have hpa : p.eval a ≤ 0 := by
      by_contra h
      exact hsa (by rw [sign_pos (not_le.1 h)]; rfl)
    simp only [eval_neg] at hlt
    exact sign_neg (by linarith)
  · have hlt := lt_of_leftNbr hZ hyZ hpos hay hmax
    rw [sign_pos hpos] at hsa ⊢
    have hpa : 0 ≤ p.eval a := by
      by_contra h
      exact hsa (sign_neg (not_le.1 h))
    exact sign_pos (by linarith)

/-- If `y ∉ Z` has a right neighbour `b` in `Z` at which `p` does not have the sign of `p'(y)`,
then `p(y)` has the sign opposite to `p'(y)`. -/
theorem sign_eval_of_not_rightAnchor (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {y : ℝ}
    (hyZ : y ∉ Z) (hR : ¬ RightAnchor Z p y) :
    SignType.sign (p.eval y) = -SignType.sign ((derivative p).eval y) := by
  have hne : (derivative p).eval y ≠ 0 := fun h ↦ hyZ (hZ y h)
  unfold RightAnchor at hR
  push Not at hR
  obtain ⟨b, hb, hyb, hmin, hsb⟩ := hR
  rcases hne.lt_or_gt with hneg | hpos
  · have hpos' : 0 < (derivative (-p)).eval y := by simpa using hneg
    have hlt := lt_of_rightNbr (hZ_neg hZ) hyZ hpos' hyb hmin
    rw [sign_neg hneg] at hsb ⊢
    have hpb : 0 ≤ p.eval b := by
      by_contra h
      exact hsb (sign_neg (not_le.1 h))
    simp only [eval_neg] at hlt
    rw [sign_pos (by linarith)]
    rfl
  · have hlt := lt_of_rightNbr hZ hyZ hpos hyb hmin
    rw [sign_pos hpos] at hsb ⊢
    have hpb : p.eval b ≤ 0 := by
      by_contra h
      exact hsb (sign_pos (not_le.1 h))
    rw [sign_neg (by linarith)]

/-- If `y ∉ Z` is anchored on both sides, then `p` has a root `r` in the gap of `y`, and on that
gap `p` has the sign of `p'(y) * (y' - r)`. -/
theorem exists_root_of_anchor (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {y : ℝ}
    (hyZ : y ∉ Z) (hL : LeftAnchor Z p y) (hR : RightAnchor Z p y) :
    ∃ r, r ∉ Z ∧ p.eval r = 0 ∧ SameGap Z y r ∧
      ∀ y', y' ∉ Z → SameGap Z y y' → SignType.sign (p.eval y') =
        SignType.sign ((derivative p).eval y) * SignType.sign (y' - r) := by
  have hne : (derivative p).eval y ≠ 0 := fun h ↦ hyZ (hZ y h)
  rcases hne.lt_or_gt with hneg | hpos
  · have hpos' : 0 < (derivative (-p)).eval y := by simpa using hneg
    obtain ⟨r, hrZ, hr0, hgap, hsign⟩ := exists_root_of_anchor_pos (hZ_neg hZ) hyZ hpos'
      (leftAnchor_neg.2 hL) (rightAnchor_neg.2 hR)
    refine ⟨r, hrZ, by simpa using hr0, hgap, fun y' hy'Z hy' ↦ ?_⟩
    have := hsign y' hy'Z hy'
    rw [eval_neg, Left.sign_neg] at this
    rw [sign_neg hneg, ← this]
    simp
  · obtain ⟨r, hrZ, hr0, hgap, hsign⟩ := exists_root_of_anchor_pos hZ hyZ hpos hL hR
    refine ⟨r, hrZ, hr0, hgap, fun y' hy'Z hy' ↦ ?_⟩
    rw [hsign y' hy'Z hy', sign_pos hpos, one_mul]

/-- A root of `p` outside `Z` is anchored on both sides. -/
theorem anchor_of_root (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {r : ℝ} (hrZ : r ∉ Z)
    (hr0 : p.eval r = 0) : LeftAnchor Z p r ∧ RightAnchor Z p r := by
  have hpr' : (derivative p).eval r ≠ 0 := fun h ↦ hrZ (hZ r h)
  refine ⟨?_, ?_⟩
  · by_contra hL
    have := sign_eval_of_not_leftAnchor hZ hrZ hL
    rw [hr0, sign_zero, eq_comm, sign_eq_zero_iff] at this
    exact hpr' this
  · by_contra hR
    have := sign_eval_of_not_rightAnchor hZ hrZ hR
    rw [hr0, sign_zero, eq_comm] at this
    exact hpr' (by simpa using this)

/-- Each gap of `Z` contains at most one root of `p`. -/
theorem eq_of_sameGap_of_root (hZ : ∀ t, (derivative p).eval t = 0 → t ∈ Z) {r r' : ℝ}
    (hrZ : r ∉ Z) (hr'Z : r' ∉ Z) (hr0 : p.eval r = 0) (hr'0 : p.eval r' = 0)
    (hgap : SameGap Z r r') : r = r' := by
  have hpr' : (derivative p).eval r ≠ 0 := fun h ↦ hrZ (hZ r h)
  obtain ⟨hL, hR⟩ := anchor_of_root hZ hrZ hr0
  obtain ⟨s, -, -, -, hsign⟩ := exists_root_of_anchor hZ hrZ hL hR
  have h1 := hsign r hrZ (SameGap.refl Z r)
  have h2 := hsign r' hr'Z hgap
  rw [hr0, sign_zero, eq_comm, mul_eq_zero, sign_eq_zero_iff, sign_eq_zero_iff] at h1
  rw [hr'0, sign_zero, eq_comm, mul_eq_zero, sign_eq_zero_iff, sign_eq_zero_iff] at h2
  rcases h1 with h1 | h1
  · exact absurd h1 hpr'
  rcases h2 with h2 | h2
  · exact absurd h2 hpr'
  linarith

end Gap

/-! ### Extension of finite matchings to order automorphisms of `ℝ` -/

/-- The piecewise affine map fixing `(-∞, c]`, sending `u` to `v` (for `c < u`, `c < v`) and
translating `[u, ∞)`. -/
private noncomputable def fixIicFun (c u v : ℝ) (y : ℝ) : ℝ :=
  if y ≤ c then y else if y ≤ u then c + (y - c) * ((v - c) / (u - c)) else y - u + v

private lemma fixIicFun_strictMono {c u v : ℝ} (hu : c < u) (hv : c < v) :
    StrictMono (fixIicFun c u v) := by
  have hk : 0 < (v - c) / (u - c) := div_pos (by linarith) (by linarith)
  have hku : (u - c) * ((v - c) / (u - c)) = v - c := by
    field_simp [(by linarith : u - c ≠ 0)]
  intro y₁ y₂ h
  have hm : ∀ y, c < y → y ≤ u → c < c + (y - c) * ((v - c) / (u - c)) ∧
      c + (y - c) * ((v - c) / (u - c)) ≤ v := by
    intro y hy hyu
    refine ⟨by nlinarith [mul_pos (show 0 < y - c by linarith) hk], ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right (show y - c ≤ u - c by linarith) hk.le]
  unfold fixIicFun
  split_ifs with h1 h2 h3 h4 h3 h4 h5 h6
  · exact h
  · linarith [(hm y₂ (by linarith) (by assumption)).1]
  · linarith
  · linarith
  · nlinarith [mul_lt_mul_of_pos_right h hk]
  · linarith [(hm y₁ (by linarith) (by assumption)).2]
  · linarith
  · linarith
  · linarith

private lemma fixIicFun_surjective {c u v : ℝ} (hu : c < u) (hv : c < v) :
    Function.Surjective (fixIicFun c u v) := by
  intro w
  have huc : u - c ≠ 0 := by linarith
  have hvc : v - c ≠ 0 := by linarith
  by_cases hw : w ≤ c
  · exact ⟨w, by simp [fixIicFun, hw]⟩
  by_cases hw' : w ≤ v
  · refine ⟨c + (w - c) * ((u - c) / (v - c)), ?_⟩
    have h1 : 0 < (w - c) * ((u - c) / (v - c)) :=
      mul_pos (by linarith) (div_pos (by linarith) (by linarith))
    have h2 : (w - c) * ((u - c) / (v - c)) ≤ u - c := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : ¬ c + (w - c) * ((u - c) / (v - c)) ≤ c := by linarith
    have h4 : c + (w - c) * ((u - c) / (v - c)) ≤ u := by linarith
    simp only [fixIicFun, h3, h4, ite_false, ite_true]
    field_simp
    ring
  · refine ⟨w - v + u, ?_⟩
    have h3 : ¬ w - v + u ≤ c := by linarith
    have h4 : ¬ w - v + u ≤ u := by linarith
    simp only [fixIicFun, h3, h4, ite_false]
    ring

/-- For `c < u` and `c < v` there is an order automorphism of `ℝ` fixing `(-∞, c]` pointwise and
sending `u` to `v`. -/
theorem exists_orderIso_fix_Iic {c u v : ℝ} (hu : c < u) (hv : c < v) :
    ∃ χ : ℝ ≃o ℝ, (∀ y ≤ c, χ y = y) ∧ χ u = v := by
  refine ⟨StrictMono.orderIsoOfSurjective _ (fixIicFun_strictMono hu hv)
    (fixIicFun_surjective hu hv), fun y hy ↦ by simp [fixIicFun, hy], ?_⟩
  have h3 : ¬ u ≤ c := by linarith
  simp only [StrictMono.coe_orderIsoOfSurjective, fixIicFun, h3, le_refl, ite_true, ite_false]
  field_simp [(by linarith : u - c ≠ 0)]
  ring

/-- **Finite extension property of `ℝ`.** A map that is strictly monotone on a finite set `A`
agrees on `A` with some order automorphism of `ℝ`. -/
theorem exists_orderIso_extend (A : Finset ℝ) (e : ℝ → ℝ) (he : StrictMonoOn e A) :
    ∃ ψ : ℝ ≃o ℝ, ∀ a ∈ A, ψ a = e a := by
  induction A using Finset.induction_on_max generalizing e with
  | empty => exact ⟨OrderIso.refl ℝ, by simp⟩
  | insert m s hm ih =>
    obtain ⟨ψ', hψ'⟩ := ih e (he.mono (by simp))
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨OrderIso.addRight (e m - m), ?_⟩
      simp
    · set c := s.max' hs
      have hcs : c ∈ s := s.max'_mem hs
      have hcm : c < m := hm c hcs
      have h1 : ψ' c < ψ' m := ψ'.strictMono hcm
      have h2 : ψ' c < e m := by
        rw [hψ' c hcs]
        exact he (by simp [hcs]) (by simp) hcm
      obtain ⟨χ, hχ, hχm⟩ := exists_orderIso_fix_Iic h1 h2
      refine ⟨ψ'.trans χ, ?_⟩
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · simpa using hχm
      · simp only [OrderIso.trans_apply]
        rw [hχ _ (ψ'.monotone (s.le_max' a ha)), hψ' a ha]

/-! ### Hörmander's step -/

section Transport

variable {Z : Finset ℝ} (ψ : ℝ ≃o ℝ) {p q : ℝ[X]} {y : ℝ}

/-- Left anchors are transported by an order automorphism `ψ` that preserves the signs of
`p` on `Z` and of `p'` at `y`. -/
lemma leftAnchor_image_iff (hZ : ∀ z ∈ Z, SignType.sign (q.eval (ψ z)) = SignType.sign (p.eval z))
    (hd : SignType.sign ((derivative q).eval (ψ y)) = SignType.sign ((derivative p).eval y)) :
    LeftAnchor (Z.image ψ) q (ψ y) ↔ LeftAnchor Z p y := by
  constructor
  · intro h a ha hay hmax
    have := h (ψ a) (Finset.mem_image_of_mem ψ ha) (ψ.lt_iff_lt.2 hay) (by
      intro z' hz' hlt
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
      exact ψ.le_iff_le.2 (hmax z hz (ψ.lt_iff_lt.1 hlt)))
    rwa [hZ a ha, hd] at this
  · intro h a' ha' hay hmax
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    rw [hZ a ha, hd]
    exact h a ha (ψ.lt_iff_lt.1 hay) (fun z hz hzy ↦
      ψ.le_iff_le.1 (hmax (ψ z) (Finset.mem_image_of_mem ψ hz) (ψ.lt_iff_lt.2 hzy)))

/-- Right anchors are transported by an order automorphism `ψ` that preserves the signs of
`p` on `Z` and of `p'` at `y`. -/
lemma rightAnchor_image_iff (hZ : ∀ z ∈ Z, SignType.sign (q.eval (ψ z)) = SignType.sign (p.eval z))
    (hd : SignType.sign ((derivative q).eval (ψ y)) = SignType.sign ((derivative p).eval y)) :
    RightAnchor (Z.image ψ) q (ψ y) ↔ RightAnchor Z p y := by
  constructor
  · intro h b hb hyb hmin
    have := h (ψ b) (Finset.mem_image_of_mem ψ hb) (ψ.lt_iff_lt.2 hyb) (by
      intro z' hz' hlt
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
      exact ψ.le_iff_le.2 (hmin z hz (ψ.lt_iff_lt.1 hlt)))
    rwa [hZ b hb, hd] at this
  · intro h b' hb' hyb hmin
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    rw [hZ b hb, hd]
    exact h b hb (ψ.lt_iff_lt.1 hyb) (fun z hz hzy ↦
      ψ.le_iff_le.1 (hmin (ψ z) (Finset.mem_image_of_mem ψ hz) (ψ.lt_iff_lt.2 hzy)))

/-- An order automorphism carries gaps of `Z` to gaps of `ψ '' Z`. -/
lemma sameGap_image_iff {y' : ℝ} : SameGap (Z.image ψ) (ψ y) (ψ y') ↔ SameGap Z y y' := by
  constructor
  · intro h z hz
    simpa only [ψ.lt_iff_lt] using h (ψ z) (Finset.mem_image_of_mem ψ hz)
  · intro h z' hz'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    simpa only [ψ.lt_iff_lt] using h z hz

/-- An order automorphism preserves the sign of differences. -/
lemma sign_sub_orderIso (a b : ℝ) : SignType.sign (ψ a - ψ b) = SignType.sign (a - b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [sign_neg (sub_neg.2 (ψ.lt_iff_lt.2 h)), sign_neg (sub_neg.2 h)]
  · simp
  · rw [sign_pos (sub_pos.2 (ψ.lt_iff_lt.2 h)), sign_pos (sub_pos.2 h)]

end Transport

/-- **Hörmander's step.** Let `φ` match the sign diagrams of two families `u`, `v` of nonzero
real polynomials indexed by `G`. Suppose `p' = u d` and `q' = v d` for some `d ∈ G`, and that `φ`
matches the signs of `p` and `q` at the roots of the members of `u`. Then some order automorphism
`ψ` matches the sign diagrams of the families enlarged by `p` and by `q`. -/
theorem exists_orderIso_signTransport {I : Type*} (u v : I → ℝ[X]) (G : Finset I)
    (φ : ℝ ≃o ℝ)
    (hφ : ∀ i ∈ G, ∀ y, SignType.sign ((v i).eval (φ y)) = SignType.sign ((u i).eval y))
    (hu : ∀ i ∈ G, u i ≠ 0) {p q : ℝ[X]} {d : I} (hd : d ∈ G)
    (hpd : derivative p = u d) (hqd : derivative q = v d)
    (hroot : ∀ i ∈ G, ∀ z, (u i).eval z = 0 →
      SignType.sign (q.eval (φ z)) = SignType.sign (p.eval z)) :
    ∃ ψ : ℝ ≃o ℝ,
      (∀ i ∈ G, ∀ y, SignType.sign ((v i).eval (ψ y)) = SignType.sign ((u i).eval y)) ∧
      ∀ y, SignType.sign (q.eval (ψ y)) = SignType.sign (p.eval y) := by
  classical
  set Z : Finset ℝ := G.biUnion fun i ↦ (u i).roots.toFinset with hZdef
  have memZ : ∀ y, y ∈ Z ↔ ∃ i ∈ G, (u i).eval y = 0 := by
    intro y
    simp only [Z, Finset.mem_biUnion, Multiset.mem_toFinset]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, (mem_roots (hu i hi)).1 h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, (mem_roots (hu i hi)).2 h⟩
  have memZφ : ∀ y, y ∈ Z.image φ ↔ ∃ i ∈ G, (v i).eval y = 0 := by
    intro y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, hi, h⟩ := (memZ z).1 hz
      refine ⟨i, hi, ?_⟩
      have := hφ i hi z
      rwa [h, sign_zero, sign_eq_zero_iff] at this
    · rintro ⟨i, hi, h⟩
      refine ⟨φ.symm y, (memZ _).2 ⟨i, hi, ?_⟩, φ.apply_symm_apply y⟩
      have := hφ i hi (φ.symm y)
      rwa [φ.apply_symm_apply, h, sign_zero, eq_comm, sign_eq_zero_iff] at this
  have hZp : ∀ t, (derivative p).eval t = 0 → t ∈ Z :=
    fun t ht ↦ (memZ t).2 ⟨d, hd, hpd ▸ ht⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hu d hd (by rw [← hpd]; simp)
  have hZφ : ∀ z ∈ Z, SignType.sign (q.eval (φ z)) = SignType.sign (p.eval z) := by
    intro z hz
    obtain ⟨i, hi, h⟩ := (memZ z).1 hz
    exact hroot i hi z h
  have hdφ : ∀ y, SignType.sign ((derivative q).eval (φ y)) =
      SignType.sign ((derivative p).eval y) := by
    intro y
    rw [hpd, hqd]
    exact hφ d hd y
  have hZq : ∀ (χ : ℝ ≃o ℝ), Z.image χ = Z.image φ →
      ∀ t, (derivative q).eval t = 0 → t ∈ Z.image χ := by
    intro χ hχ t ht
    rw [hχ]
    exact (memZφ t).2 ⟨d, hd, hqd ▸ ht⟩
  have hnotZ : ∀ (χ : ℝ ≃o ℝ) y, y ∉ Z → χ y ∉ Z.image χ := by
    intro χ y hy h
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 h
    exact hy (χ.injective hzy ▸ hz)
  -- the roots of `p` off `Z`, and the matching roots of `q`
  set Rp := p.roots.toFinset.filter (· ∉ Z) with hRpdef
  have memRp : ∀ r, r ∈ Rp ↔ p.eval r = 0 ∧ r ∉ Z := by
    intro r
    simp [Rp, mem_roots hp0]
  have hρ : ∀ r ∈ Rp, ∃ ρ, ρ ∉ Z.image φ ∧ q.eval ρ = 0 ∧ SameGap (Z.image φ) (φ r) ρ := by
    intro r hr
    obtain ⟨hr0, hrZ⟩ := (memRp r).1 hr
    obtain ⟨hL, hR⟩ := anchor_of_root hZp hrZ hr0
    obtain ⟨ρ, hρZ, hρ0, hgap, -⟩ := exists_root_of_anchor (hZq φ rfl) (hnotZ φ r hrZ)
      ((leftAnchor_image_iff φ hZφ (hdφ r)).2 hL) ((rightAnchor_image_iff φ hZφ (hdφ r)).2 hR)
    exact ⟨ρ, hρZ, hρ0, hgap⟩
  choose! ρ hρZ hρ0 hρgap using hρ
  have key1 : ∀ z ∈ Z, ∀ r ∈ Rp, z < r → φ z < ρ r := fun z hz r hr h ↦
    (hρgap r hr (φ z) (Finset.mem_image_of_mem φ hz)).1 (φ.lt_iff_lt.2 h)
  have key2 : ∀ z ∈ Z, ∀ r ∈ Rp, r < z → ρ r < φ z := by
    intro z hz r hr h
    have h1 : ¬ φ z < ρ r := fun h' ↦
      (not_lt.2 h.le) (φ.lt_iff_lt.1 ((hρgap r hr (φ z) (Finset.mem_image_of_mem φ hz)).2 h'))
    exact lt_of_le_of_ne (not_lt.1 h1) (fun e ↦ hρZ r hr (e ▸ Finset.mem_image_of_mem φ hz))
  have key3 : ∀ r ∈ Rp, ∀ r' ∈ Rp, r < r' → ∃ z ∈ Z, r < z ∧ z < r' := by
    intro r hr r' hr' h
    by_contra hcon
    push Not at hcon
    obtain ⟨hr0, hrZ⟩ := (memRp r).1 hr
    obtain ⟨hr'0, hr'Z⟩ := (memRp r').1 hr'
    have hgap : SameGap Z r r' := by
      intro z hz
      refine ⟨fun h' ↦ h'.trans h, fun h' ↦ ?_⟩
      by_contra h''
      have hrz : r < z := lt_of_le_of_ne (not_lt.1 h'') (fun e ↦ hrZ (e ▸ hz))
      exact (not_lt.2 (hcon z hz hrz)) h'
    exact absurd (eq_of_sameGap_of_root hZp hrZ hr'Z hr0 hr'0 hgap) h.ne
  -- the finite matching and its extension `ψ`
  set E : ℝ → ℝ := fun y ↦ if y ∈ Z then φ y else ρ y with hEdef
  have hEmono : StrictMonoOn E ↑(Z ∪ Rp) := by
    intro a ha b hb hab
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
    have hRZ : ∀ r ∈ Rp, r ∉ Z := fun r hr ↦ ((memRp r).1 hr).2
    by_cases haZ : a ∈ Z <;> by_cases hbZ : b ∈ Z <;> simp only [E, haZ, hbZ, ite_true, ite_false]
    · exact φ.lt_iff_lt.2 hab
    · exact key1 a haZ b (hb.resolve_left hbZ) hab
    · exact key2 b hbZ a (ha.resolve_left haZ) hab
    · obtain ⟨z, hz, h1, h2⟩ := key3 a (ha.resolve_left haZ) b (hb.resolve_left hbZ) hab
      exact (key2 z hz a (ha.resolve_left haZ) h1).trans (key1 z hz b (hb.resolve_left hbZ) h2)
  obtain ⟨ψ, hψ⟩ := exists_orderIso_extend (Z ∪ Rp) E hEmono
  have hψZ : ∀ z ∈ Z, ψ z = φ z := fun z hz ↦ by
    rw [hψ z (Finset.mem_union_left _ hz)]
    simp [E, hz]
  have hψR : ∀ r ∈ Rp, ψ r = ρ r := fun r hr ↦ by
    rw [hψ r (Finset.mem_union_right _ hr)]
    simp [E, ((memRp r).1 hr).2]
  have himg : Z.image ψ = Z.image φ := Finset.image_congr (fun z hz ↦ hψZ z hz)
  have hZψ : ∀ z ∈ Z, SignType.sign (q.eval (ψ z)) = SignType.sign (p.eval z) :=
    fun z hz ↦ by rw [hψZ z hz]; exact hZφ z hz
  have hgapψφ : ∀ y, SameGap (Z.image ψ) (ψ y) (φ y) := by
    intro y z' hz'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    rw [ψ.lt_iff_lt, hψZ z hz, φ.lt_iff_lt]
  -- the members of `G`
  have hG : ∀ i ∈ G, ∀ y, SignType.sign ((v i).eval (ψ y)) = SignType.sign ((u i).eval y) := by
    intro i hi y
    by_cases hy : y ∈ Z
    · rw [hψZ y hy]
      exact hφ i hi y
    · rw [← hφ i hi y]
      have hφy : φ y ∉ Z.image ψ := by rw [himg]; exact hnotZ φ y hy
      refine sign_eval_eq_of_forall_ne_zero (fun t ht h0 ↦ ?_)
      have htZ : t ∈ Z.image ψ := by rw [himg]; exact (memZφ t).2 ⟨i, hi, h0⟩
      exact (hgapψφ y).notMem_uIcc (hnotZ ψ y hy) hφy t htZ ht
  refine ⟨ψ, hG, fun y ↦ ?_⟩
  by_cases hyZ : y ∈ Z
  · exact hZψ y hyZ
  have hdψ : SignType.sign ((derivative q).eval (ψ y)) =
      SignType.sign ((derivative p).eval y) := by
    rw [hpd, hqd]
    exact hG d hd y
  have hZqψ := hZq ψ himg
  have hψy := hnotZ ψ y hyZ
  by_cases hL : LeftAnchor Z p y
  · by_cases hR : RightAnchor Z p y
    · obtain ⟨r, hrZ, hr0, hgap, hsign⟩ := exists_root_of_anchor hZp hyZ hL hR
      have hrRp : r ∈ Rp := (memRp r).2 ⟨hr0, hrZ⟩
      obtain ⟨r', -, -, -, hsign'⟩ := exists_root_of_anchor hZqψ hψy
        ((leftAnchor_image_iff ψ hZψ hdψ).2 hL) ((rightAnchor_image_iff ψ hZψ hdψ).2 hR)
      have hq'ne : SignType.sign ((derivative q).eval (ψ y)) ≠ 0 := by
        rw [hdψ, Ne, sign_eq_zero_iff]
        exact fun h ↦ hyZ (hZp y h)
      have h1 := hsign' (ψ r) (hnotZ ψ r hrZ) ((sameGap_image_iff ψ).2 hgap)
      rw [hψR r hrRp, hρ0 r hrRp, sign_zero, eq_comm, mul_eq_zero] at h1
      have hrr' : ρ r = r' := by
        rcases h1 with h1 | h1
        · exact absurd h1 hq'ne
        · linarith [sign_eq_zero_iff.1 h1]
      rw [hsign' (ψ y) hψy (SameGap.refl _ _), hsign y hyZ (SameGap.refl _ _), hdψ, ← hrr',
        ← hψR r hrRp, sign_sub_orderIso]
    · rw [sign_eval_of_not_rightAnchor hZqψ hψy (mt (rightAnchor_image_iff ψ hZψ hdψ).1 hR),
        sign_eval_of_not_rightAnchor hZp hyZ hR, hdψ]
  · rw [sign_eval_of_not_leftAnchor hZqψ hψy (mt (leftAnchor_image_iff ψ hZψ hdψ).1 hL),
      sign_eval_of_not_leftAnchor hZp hyZ hL, hdψ]

end ConvexAnalysis.SignDiagram
