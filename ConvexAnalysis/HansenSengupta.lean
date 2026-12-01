/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalDyadic

/-!
# The Hansen–Sengupta operator

The **Hansen–Sengupta operator** of [Hansen–Sengupta][HansenSengupta1981] is the interval Newton
operator computed by one sweep of the preconditioned interval Gauss–Seidel method. For a box `X`,
a point `x₀ ∈ X`, an interval matrix `G` enclosing the preconditioned slopes `Y A` of `f` and an
interval vector `b` enclosing `Y f(x₀)`, it replaces the sides of `X` one after the other by
```
X'ᵢ = (x₀ᵢ - (bᵢ + ∑_{j ≠ i} Gᵢⱼ (X'ⱼ - x₀ⱼ)) / Gᵢᵢ) ∩ Xᵢ,
```
where `X'ⱼ = Xⱼ` for the sides not yet replaced; this needs `0 ∉ Gᵢᵢ`. It is the operator
`H(x̃, x) = x̃ + Γ(C A, -C F(x̃), x - x̃)` of [Neumaier, Section 5.1][Neumaier1990], (14) there,
with Neumaier's Gauss–Seidel operator `Γ` of [Neumaier, Section 4.3][Neumaier1990], (15) there.
It encloses the zeros of `f` in `X` at least as tightly as the Krawczyk operator with the same
preconditioner ([Neumaier, Theorem 4.3.5][Neumaier1990] and (15) of Section 5.1), and its
existence test succeeds on boxes where the Krawczyk test fails
(`ConvexAnalysis.existsUnique_circle_inter_hyperbola_hansenSengupta`).

The test `X' ⊆ int X` certifies by itself that every matrix of the interval matrix is invertible;
no regularity is assumed. With the dyadic evaluator of `ConvexAnalysis.IntervalDyadic`, the test
is a computable function whose result the kernel checks.

## Main definitions

* `ConvexAnalysis.IntervalArith.inter X Y`: the intersection of two intervals, `none` if empty.
* `ConvexAnalysis.gaussSeidelSweep G c x₀ l x`: one **Gauss–Seidel sweep** for the real linear
  system `G (x - x₀) = -c`, through the rows in the order of the list `l`.
* `ConvexAnalysis.hansenSengupta G b x₀ hG l X`: the **Hansen–Sengupta operator** in real interval
  arithmetic, with the rows in the order of `l`; `none` if an intersection is empty.
* `ConvexAnalysis.DyadicInterval.hansenSenguptaSweep`,
  `ConvexAnalysis.RatArithExpr.hansenSenguptaTest`:
  the sweep in dyadic interval arithmetic, checking side by side that the new side lies inside the
  box, and the **dyadic Hansen–Sengupta test** for a system `F : Fin n → RatArithExpr (Fin n)`.

## Main statements

* `ConvexAnalysis.exists_hansenSengupta_eq_some_of_mulVec_eq`: every solution in `X` of a linear
  system `B (x - x₀) = -c` with `B ∈ G` and `c ∈ b` lies in the result
  ([Neumaier, Proposition 4.3.4][Neumaier1990], (16) there).
* `ConvexAnalysis.isUnit_of_hansenSengupta`,
  `ConvexAnalysis.mem_box_of_hansenSengupta_of_mulVec_eq`: if the sweep visits every row at most
  once and its result `X'` lies in the interior of `X`, side by side, then **every real matrix in
  `G` is invertible**, and the solutions of `B (x - x₀) = -c` with `B ∈ G`, `c ∈ b` lie in `X'`.
  [Neumaier, Theorem 4.4.5 (ii)][Neumaier1990] proves more for the natural order of the rows: `G` is
  an H-matrix.
* `ConvexAnalysis.mem_hansenSengupta_of_eq_zero`,
  `ConvexAnalysis.ne_zero_of_hansenSengupta_eq_none`:
  every zero of `f` in `X` lies in `X'`, and if an intersection is empty, `f` has no zero in `X`
  ([Neumaier, Theorem 5.1.8 (i), (ii)][Neumaier1990], for slopes at `x₀`
  [Neumaier, Corollary 5.4.3 (i), (ii)][Neumaier1990]).
* `ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta`: the **Hansen–Sengupta test**
  ([Neumaier, Theorem 5.1.8 (iii)][Neumaier1990], found by Moore and Qi): if `X' ⊆ int X`, side by
  side, then `f` has exactly one zero in `X`;
  `ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta_pderiv` is the form with automatic
  derivatives.
* `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`: if the dyadic test
  returns `true`, the system has exactly one zero in the box.

## Implementation notes

* Gauss–Seidel, not Jacobi: the sides are replaced in place, so row `i` uses the new sides of the
  rows before it. The order of the rows is a list `l`; the inclusion of the zeros holds for every
  list, the existence test needs a list without repetitions (`l.Nodup`, as for one sweep in
  Neumaier's natural order, `List.finRange n` in the computation), and the test can only succeed
  if every row is visited. The diagonal entries `Gᵢᵢ` must not contain `0` (the hypothesis `hG`):
  Neumaier's `Γ` also treats `0 ∈ Gᵢᵢ` with extended division, which is not needed for the tests.
* Regularity from the test. Neumaier proves that `G` is an H-matrix via his fixed point inverse
  ([Neumaier, Theorems 4.3.9 and 4.4.5][Neumaier1990]). Here the argument is more direct, and
  proves only what the existence test needs. For a real matrix `B ∈ G` and `c ∈ b`, the point
  sweep `φ = ConvexAnalysis.gaussSeidelSweep B c x₀ l` is an affine map whose values on `X` lie in
  `X'`, since every interval operation contains the corresponding real operation
  (`ConvexAnalysis.gaussSeidelSweep_mem_of_hansenSengupta`; here `l.Nodup` is used). If
  `X' ⊆ int X`, the linear part `ψ` of `φ` maps the box `|u| ≤ w` (`w` the side lengths of `X`)
  into `|v| < w`, so it has no nonzero fixed point
  (`ConvexAnalysis.eq_zero_of_isFixedPt_of_forall_abs_lt`). The solutions of `B v = 0` are fixed
  points of `ψ`, so `B` is invertible; Brouwer's theorem gives a fixed point of `φ` in `X`, which is
  then the solution of `B (x - x₀) = -c`. Every slope matrix is then invertible and the interval
  Newton set lies in `X`, and the interval Newton test
  (`ConvexAnalysis.existsUnique_eq_zero_of_intervalNewton_subset`) gives a unique zero.
* Hypotheses. The interval matrix `G` and vector `b` are any enclosures of `Y A` (for the slope
  matrices `A`) and of `Y f(x₀)`; the interval products `∑ₖ Yᵢₖ Mₖⱼ` and `∑ₖ Yᵢₖ Fx₀ₖ` are such
  enclosures (`ConvexAnalysis.IntervalArith.mul_apply_mem_sum_mul_pure`,
  `ConvexAnalysis.IntervalArith.mulVec_apply_mem_sum_mul_pure`). Neumaier assumes
  `x₀ ∈ interior X`; here `x₀ ∈ X` suffices.
* The dyadic test. `ConvexAnalysis.DyadicInterval.hansenSenguptaSweep` computes the new side
  `i` with the operations of the `inclusion` tactic and stops unless it lies strictly inside
  `(lo i, hi i)`; then the intersection with the box is the side itself, so no intersection is
  computed. The real operator with the real enclosures then has a result in the interior of the box
  (`ConvexAnalysis.DyadicInterval.hansenSengupta_eq_some_of_hansenSenguptaSweep_eq_some`), and the
  real-interval theorem applies.
* Searches on 2026-12-01 (Mathlib `5a27f5e`): Mathlib has no interval Gauss–Seidel method,
  Hansen–Sengupta operator or interval linear systems; no pull request (any state) matches
  "interval Newton", "Gauss-Seidel", "Gauss Seidel", "Hansen", "Hansen-Sengupta", "Krawczyk" or
  "interval linear system".

## References

* [E. Hansen, S. Sengupta, *Bounding solutions of systems of equations using interval
  analysis*][HansenSengupta1981], BIT 21 (1981), 203–211.
* [R. E. Moore, L. Qi, *A successive interval test for nonlinear systems*][MooreQi1982], SIAM J.
  Numer. Anal. 19 (1982), 845–850.
* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Sections 4.3, 4.4, 5.1 and 5.4. Neumaier credits Theorem 5.1.8 (i), (ii) for the
  Hansen–Sengupta operator to Hansen and Sengupta (1981) and (iii) to Moore and Qi (1982).

## Tags

Hansen–Sengupta operator, interval Gauss–Seidel method, interval Newton method, existence test,
verified computation, computer-assisted proof
-/

@[expose] public section

open Set Function Matrix Inclusion Inclusion.IntervalDyadicReal

namespace ConvexAnalysis

/-! ### Intersections and interval products -/

namespace IntervalArith

section Inter

variable {X Y Z : NonemptyInterval ℝ} {x : ℝ}

/-- The **intersection** `X ∩ Y` of two intervals, or `none` if it is empty. -/
noncomputable def inter (X Y : NonemptyInterval ℝ) : Option (NonemptyInterval ℝ) :=
  if h : max X.fst Y.fst ≤ min X.snd Y.snd then some ⟨(max X.fst Y.fst, min X.snd Y.snd), h⟩
  else none

/-- The endpoints of a nonempty intersection. -/
theorem fst_snd_of_inter_eq_some (h : inter X Y = some Z) :
    Z.fst = max X.fst Y.fst ∧ Z.snd = min X.snd Y.snd := by
  unfold inter at h
  split_ifs at h with h'
  cases h
  exact ⟨rfl, rfl⟩

/-- The points of a nonempty intersection are the common points. -/
theorem mem_of_inter_eq_some (h : inter X Y = some Z) : x ∈ Z ↔ x ∈ X ∧ x ∈ Y := by
  obtain ⟨h1, h2⟩ := fst_snd_of_inter_eq_some h
  simp only [NonemptyInterval.mem_def, h1, h2, max_le_iff, le_min_iff]
  tauto

/-- A common point of two intervals lies in their intersection, which is not empty. -/
theorem exists_inter_eq_some (hX : x ∈ X) (hY : x ∈ Y) : ∃ Z, inter X Y = some Z ∧ x ∈ Z :=
  ⟨_, dite_eq_left (max_le (le_min (hX.1.trans hX.2) (hX.1.trans hY.2))
    (le_min (hY.1.trans hX.2) (hY.1.trans hY.2))), max_le hX.1 hY.1, le_min hX.2 hY.2⟩

/-- If `Y ≤ X`, the intersection of `X` and `Y` is `Y`. -/
theorem inter_eq_some_of_le (h : Y ≤ X) : inter X Y = some Y := by
  rw [NonemptyInterval.le_def] at h
  have h1 : max X.fst Y.fst = Y.fst := max_eq_right h.1
  have h2 : min X.snd Y.snd = Y.snd := min_eq_right h.2
  unfold inter
  rw [dite_eq_left (by rw [h1, h2]; exact Y.fst_le_snd)]
  exact congrArg some (NonemptyInterval.ext (Prod.ext h1 h2))

/-- If the intersection `Z` of `X` and `Y` lies in the interior of `X`, then it is all of `Y`:
every point of `Y` lies in `Z`. -/
theorem mem_of_inter_eq_some_of_lt (h : inter X Y = some Z)
    (hlt : X.fst < Z.fst ∧ Z.snd < X.snd) (hy : x ∈ Y) : x ∈ Z := by
  obtain ⟨h1, h2⟩ := fst_snd_of_inter_eq_some h
  rw [h1, h2] at hlt
  have h1' : max X.fst Y.fst = Y.fst := by
    rcases le_total X.fst Y.fst with h | h
    · exact max_eq_right h
    · rw [max_eq_left h] at hlt
      exact absurd hlt.1 (lt_irrefl _)
  have h2' : min X.snd Y.snd = Y.snd := by
    rcases le_total Y.snd X.snd with h | h
    · exact min_eq_right h
    · rw [min_eq_left h] at hlt
      exact absurd hlt.2 (lt_irrefl _)
  rw [NonemptyInterval.mem_def, h1, h2, h1', h2']
  exact hy

end Inter

variable {ι : Type*} [Fintype ι]

/-- **Interval matrix products**: if the entries of `A` lie in the interval matrix `M`, the
entries of `Y * A` lie in the interval matrix `∑ k, Yᵢₖ Mₖⱼ` computed in interval arithmetic. -/
theorem mul_apply_mem_sum_mul_pure {Y A : Matrix ι ι ℝ} {M : ι → ι → NonemptyInterval ℝ}
    (hA : ∀ k j, A k j ∈ M k j) (i j : ι) :
    (Y * A) i j ∈ ∑ k, mul (NonemptyInterval.pure (Y i k)) (M k j) := by
  rw [Matrix.mul_apply]
  exact sum_mem_sum fun k _ ↦ mul_mem_mul (NonemptyInterval.mem_pure_self _) (hA k j)

/-- **Interval matrix-vector products**: if `v k ∈ F k` for all `k`, then the coordinates of
`Y *ᵥ v` lie in the intervals `∑ k, Yᵢₖ Fₖ` computed in interval arithmetic. -/
theorem mulVec_apply_mem_sum_mul_pure {Y : Matrix ι ι ℝ} {v : ι → ℝ}
    {F : ι → NonemptyInterval ℝ} (hv : ∀ k, v k ∈ F k) (i : ι) :
    (Y *ᵥ v) i ∈ ∑ k, mul (NonemptyInterval.pure (Y i k)) (F k) := by
  simp only [Matrix.mulVec, dotProduct]
  exact sum_mem_sum fun k _ ↦ mul_mem_mul (NonemptyInterval.mem_pure_self _) (hv k)

end IntervalArith

/-! ### Gauss–Seidel sweeps of a real linear system -/

section PointSweep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ} {c x₀ : ι → ℝ}

/-- One **Gauss–Seidel step** for the linear system `G (x - x₀) = -c` in the row `i`: the
coordinate `x i` is replaced by the solution of the `i`-th equation, the other coordinates kept,
`x i ↦ x₀ i - (c i + ∑_{j ≠ i} G i j (x j - x₀ j)) / G i i`. -/
noncomputable def gaussSeidelStep (G : Matrix ι ι ℝ) (c x₀ x : ι → ℝ) (i : ι) : ι → ℝ :=
  update x i (x₀ i - (c i + ∑ j ∈ Finset.univ.erase i, G i j * (x j - x₀ j)) / G i i)

/-- One **Gauss–Seidel sweep** for `G (x - x₀) = -c`: the Gauss–Seidel steps in the rows of the
list `l`, one after the other. -/
noncomputable def gaussSeidelSweep (G : Matrix ι ι ℝ) (c x₀ : ι → ℝ) (l : List ι) (x : ι → ℝ) :
    ι → ℝ :=
  l.foldl (gaussSeidelStep G c x₀) x

/-- The sweep through `i :: l` is the step in the row `i`, followed by the sweep through `l`. -/
theorem gaussSeidelSweep_cons (i : ι) (l : List ι) (x : ι → ℝ) :
    gaussSeidelSweep G c x₀ (i :: l) x = gaussSeidelSweep G c x₀ l (gaussSeidelStep G c x₀ x i) :=
  rfl

/-- The sweep is affine: differences of sweeps are sweeps of the homogeneous system. -/
theorem gaussSeidelSweep_sub (l : List ι) (x y : ι → ℝ) :
    gaussSeidelSweep G c x₀ l x - gaussSeidelSweep G c x₀ l y =
      gaussSeidelSweep G 0 0 l (x - y) := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    rw [gaussSeidelSweep_cons, gaussSeidelSweep_cons, gaussSeidelSweep_cons, ih]
    congr 1
    funext k
    simp only [gaussSeidelStep, Pi.sub_apply]
    rcases eq_or_ne k i with rfl | hk
    · have hs : ∑ j ∈ Finset.univ.erase k, G k j * (x j - x₀ j) -
          ∑ j ∈ Finset.univ.erase k, G k j * (y j - x₀ j) =
          ∑ j ∈ Finset.univ.erase k, G k j * (x j - y j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [update_self, Pi.zero_apply, sub_zero, zero_add]
      rw [← hs]
      ring
    · simp only [update_of_ne hk, Pi.sub_apply]

/-- The sweep of the homogeneous system is homogeneous. -/
theorem gaussSeidelSweep_smul (l : List ι) (t : ℝ) (u : ι → ℝ) :
    gaussSeidelSweep G 0 0 l (t • u) = t • gaussSeidelSweep G 0 0 l u := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    rw [gaussSeidelSweep_cons, gaussSeidelSweep_cons, ← ih]
    congr 1
    funext k
    simp only [gaussSeidelStep, Pi.zero_apply, sub_zero, zero_add, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne k i with rfl | hk
    · have hs : ∑ j ∈ Finset.univ.erase k, G k j * (t * u j) =
          t * ∑ j ∈ Finset.univ.erase k, G k j * u j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [update_self, hs]
      ring
    · simp only [update_of_ne hk, Pi.smul_apply, smul_eq_mul]

/-- A solution of `G (x - x₀) = -c` is not changed by a Gauss–Seidel step in a row with
`G i i ≠ 0`. -/
theorem gaussSeidelStep_eq_self {i : ι} (hG : G i i ≠ 0) {x : ι → ℝ}
    (hx : G *ᵥ (x - x₀) = -c) : gaussSeidelStep G c x₀ x i = x := by
  refine update_eq_self_iff.2 ?_
  have h := congrFun hx i
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  simp only [Pi.sub_apply, Pi.neg_apply] at h
  have : (c i + ∑ j ∈ Finset.univ.erase i, G i j * (x j - x₀ j)) / G i i = x₀ i - x i := by
    rw [div_eq_iff hG]
    linear_combination h
  rw [this]
  ring

/-- A solution of `G (x - x₀) = -c` is a fixed point of every sweep through rows with nonzero
diagonal entries. -/
theorem gaussSeidelSweep_eq_self {l : List ι} (hl : ∀ i ∈ l, G i i ≠ 0) {x : ι → ℝ}
    (hx : G *ᵥ (x - x₀) = -c) : gaussSeidelSweep G c x₀ l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [gaussSeidelSweep_cons, gaussSeidelStep_eq_self (hl i List.mem_cons_self) hx]
    exact ih fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)

/-- The Gauss–Seidel sweep is continuous. -/
theorem continuous_gaussSeidelSweep (l : List ι) : Continuous (gaussSeidelSweep G c x₀ l) := by
  induction l with
  | nil => exact continuous_id
  | cons i l ih =>
    exact ih.comp (continuous_id.update i (by fun_prop))

variable {a b : ι → ℝ} {l : List ι}

/-- If the sweep maps the box `Icc a b` into its interior, the homogeneous sweep maps the box
`|u| ≤ b - a` into the open box `|v| < b - a`. -/
private theorem abs_gaussSeidelSweep_lt (hab : a ≤ b)
    (hφ : ∀ x ∈ Icc a b, ∀ i, a i < gaussSeidelSweep G c x₀ l x i ∧
      gaussSeidelSweep G c x₀ l x i < b i)
    (u : ι → ℝ) (hu : ∀ j, |u j| ≤ (b - a) j) (i : ι) :
    |gaussSeidelSweep G 0 0 l u i| < (b - a) i := by
  obtain ⟨x, hx, x', hx', rfl⟩ := exists_mem_Icc_sub_eq hab hu
  rw [← gaussSeidelSweep_sub, Pi.sub_apply, abs_sub_lt_iff, Pi.sub_apply]
  have h1 := hφ x hx i
  have h2 := hφ x' hx' i
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- If the sweep maps the box `Icc a b` into its interior, it has at most one fixed point. -/
private theorem eq_of_isFixedPt_gaussSeidelSweep (hab : a ≤ b)
    (hφ : ∀ x ∈ Icc a b, ∀ i, a i < gaussSeidelSweep G c x₀ l x i ∧
      gaussSeidelSweep G c x₀ l x i < b i)
    {x y : ι → ℝ} (hx : IsFixedPt (gaussSeidelSweep G c x₀ l) x)
    (hy : IsFixedPt (gaussSeidelSweep G c x₀ l) y) : x = y := by
  refine sub_eq_zero.1 (eq_zero_of_isFixedPt_of_forall_abs_lt (sub_nonneg.2 hab)
    (gaussSeidelSweep_smul l) (abs_gaussSeidelSweep_lt hab hφ) ?_)
  change gaussSeidelSweep G 0 0 l (x - y) = x - y
  rw [← gaussSeidelSweep_sub, hx.eq, hy.eq]

/-- **Regularity from a Gauss–Seidel sweep**: if the sweep through rows with nonzero diagonal
entries maps the box `Icc a b` into its interior, side by side, then `G` is invertible. -/
theorem isUnit_of_gaussSeidelSweep (hab : a ≤ b) (hl : ∀ i ∈ l, G i i ≠ 0)
    (hφ : ∀ x ∈ Icc a b, ∀ i, a i < gaussSeidelSweep G c x₀ l x i ∧
      gaussSeidelSweep G c x₀ l x i < b i) : IsUnit G := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  refine sub_eq_zero.1 (eq_zero_of_isFixedPt_of_forall_abs_lt (sub_nonneg.2 hab)
    (gaussSeidelSweep_smul l) (abs_gaussSeidelSweep_lt hab hφ) ?_)
  exact gaussSeidelSweep_eq_self (c := 0) (x₀ := 0) hl
    (by rw [sub_zero, mulVec_sub, hvw, sub_self, neg_zero])

/-- **The solution lies in the box**: if the sweep through rows with nonzero diagonal entries
maps the box `Icc a b` into its interior, side by side, then every solution of
`G (x - x₀) = -c` lies in the box. By Brouwer's theorem the sweep has a fixed point in the box,
and it has only one fixed point. -/
theorem mem_Icc_of_gaussSeidelSweep (hab : a ≤ b) (hl : ∀ i ∈ l, G i i ≠ 0)
    (hφ : ∀ x ∈ Icc a b, ∀ i, a i < gaussSeidelSweep G c x₀ l x i ∧
      gaussSeidelSweep G c x₀ l x i < b i)
    {x : ι → ℝ} (hx : G *ᵥ (x - x₀) = -c) : x ∈ Icc a b := by
  obtain ⟨y, hy, hfix⟩ := exists_isFixedPt_Icc hab (continuous_gaussSeidelSweep l).continuousOn
    fun z hz ↦ ⟨fun i ↦ (hφ z hz i).1.le, fun i ↦ (hφ z hz i).2.le⟩
  rwa [eq_of_isFixedPt_gaussSeidelSweep hab hφ (gaussSeidelSweep_eq_self hl hx) hfix]

end PointSweep

/-! ### The Hansen–Sengupta operator in interval arithmetic -/

/-- A sweep `l.foldlM step X` with steps that change only the coordinate of their row does not
change the coordinates of rows outside `l`. -/
private theorem foldlM_apply_of_notMem {ι β : Type*}
    {step : (ι → β) → ι → Option (ι → β)}
    (hstep : ∀ X i X', step X i = some X' → ∀ k ≠ i, X' k = X k) {l : List ι} {X X' : ι → β}
    (h : l.foldlM step X = some X') {k : ι} (hk : k ∉ l) : X' k = X k := by
  induction l generalizing X with
  | nil => cases h; rfl
  | cons i l ih =>
    obtain ⟨Y, hY, hrest⟩ := Option.bind_eq_some_iff.1 h
    rw [ih hrest fun h ↦ hk (List.mem_cons_of_mem _ h),
      hstep X i Y hY k fun h ↦ hk (h ▸ List.mem_cons_self)]

section HansenSengupta

open IntervalArith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → ι → NonemptyInterval ℝ}
  {b : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ} {hG : ∀ i, (0 : ℝ) ∉ G i i}
  {X X' : ι → NonemptyInterval ℝ} {l : List ι}

/-- One step of the **Hansen–Sengupta operator** in the row `i`: the side `X i` is replaced by
its intersection with `x₀ i - (b i + ∑_{j ≠ i} G i j (X j - x₀ j)) / G i i`, computed in
interval arithmetic; `none` if the intersection is empty. -/
noncomputable def hansenSenguptaStep (G : ι → ι → NonemptyInterval ℝ)
    (b : ι → NonemptyInterval ℝ) (x₀ : ι → ℝ) (hG : ∀ i, (0 : ℝ) ∉ G i i)
    (X : ι → NonemptyInterval ℝ) (i : ι) : Option (ι → NonemptyInterval ℝ) :=
  (inter (X i) (NonemptyInterval.pure (x₀ i) - mul (b i + ∑ j ∈ Finset.univ.erase i,
    mul (G i j) (X j - NonemptyInterval.pure (x₀ j))) (inv (G i i) (hG i)))).map (update X i)

/-- The **Hansen–Sengupta operator** `H(x₀, X) = x₀ + Γ(G, -b, X - x₀)` of
[Neumaier, Section 5.1][Neumaier1990], (14) there, with `G` an interval matrix enclosing the
preconditioned slopes `Y A` and `b` an interval vector enclosing `Y f(x₀)`: one sweep of the
interval Gauss–Seidel method ([Neumaier, Section 4.3][Neumaier1990], (15) there) through the
rows in the order of the list `l`, each row replacing its side by
`(x₀ i - (b i + ∑_{j ≠ i} G i j (X j - x₀ j)) / G i i) ∩ X i` with the current sides `X j`. It
needs `0 ∉ G i i` (`hG`), and it is `none` if some intersection is empty, which proves that `f`
has no zero in `X` (`ConvexAnalysis.ne_zero_of_hansenSengupta_eq_none`). -/
noncomputable def hansenSengupta (G : ι → ι → NonemptyInterval ℝ) (b : ι → NonemptyInterval ℝ)
    (x₀ : ι → ℝ) (hG : ∀ i, (0 : ℝ) ∉ G i i) (l : List ι) (X : ι → NonemptyInterval ℝ) :
    Option (ι → NonemptyInterval ℝ) :=
  l.foldlM (hansenSenguptaStep G b x₀ hG) X

/-- The Hansen–Sengupta operator through `i :: l`: the step in the row `i`, then the operator
through `l`. -/
theorem hansenSengupta_cons (i : ι) :
    hansenSengupta G b x₀ hG (i :: l) X =
      (hansenSenguptaStep G b x₀ hG X i).bind (hansenSengupta G b x₀ hG l) :=
  rfl

/-- A step of the Hansen–Sengupta operator changes only the side of its row. -/
theorem hansenSenguptaStep_apply_of_ne {i : ι} (h : hansenSenguptaStep G b x₀ hG X i = some X')
    {k : ι} (hk : k ≠ i) : X' k = X k := by
  obtain ⟨Z, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact update_of_ne hk _ _

/-- **Inclusion property of a step**: for a real matrix `B` in `G`, a vector `c` in `b` and a
point `x` of the box `X`, the new coordinate `x₀ i - (c i + ∑_{j ≠ i} B i j (x j - x₀ j)) / B i i`
of the Gauss–Seidel step lies in the interval that the step intersects with `X i`. -/
theorem gaussSeidelStep_apply_mem {B : Matrix ι ι ℝ} (hB : ∀ i j, B i j ∈ G i j) {c : ι → ℝ}
    (hc : ∀ i, c i ∈ b i) {x : ι → ℝ} (hx : x ∈ box X) (i : ι) :
    gaussSeidelStep B c x₀ x i i ∈ NonemptyInterval.pure (x₀ i) - mul (b i +
      ∑ j ∈ Finset.univ.erase i, mul (G i j) (X j - NonemptyInterval.pure (x₀ j)))
        (inv (G i i) (hG i)) := by
  rw [gaussSeidelStep, update_self, div_eq_mul_inv]
  exact NonemptyInterval.sub_mem_sub _ _ (NonemptyInterval.mem_pure_self _)
    (mul_mem_mul (add_mem_add (hc i) (sum_mem_sum fun j _ ↦ mul_mem_mul (hB i j)
      (NonemptyInterval.sub_mem_sub _ _ (mem_box.1 hx j) (NonemptyInterval.mem_pure_self _))))
      (inv_mem_inv _ (hB i i)))

omit [Fintype ι] in
/-- The point `update x i y` lies in the box `update X i Z` if `x ∈ box X` and `y ∈ Z`. -/
private theorem update_mem_box {x : ι → ℝ} (hx : x ∈ box X) {i : ι} {y : ℝ}
    {Z : NonemptyInterval ℝ} (hy : y ∈ Z) : update x i y ∈ box (update X i Z) := by
  refine mem_box.2 fun k ↦ ?_
  rcases eq_or_ne k i with rfl | hk
  · simpa using hy
  · simpa [update_of_ne hk] using mem_box.1 hx k

/-- **The Gauss–Seidel operator contains the solutions**: if `B (x - x₀) = -c` for a real matrix
`B` in `G`, a vector `c` in `b` and a point `x` of the box `X`, then the Hansen–Sengupta operator
of `X` (for any order `l` of the rows) is not empty and contains `x`. This is (16) of
[Neumaier, Proposition 4.3.4][Neumaier1990], `Σ(A, b) ∩ x ⊆ Γ(A, b, x)`. -/
theorem exists_hansenSengupta_eq_some_of_mulVec_eq {B : Matrix ι ι ℝ}
    (hB : ∀ i j, B i j ∈ G i j) {c : ι → ℝ} (hc : ∀ i, c i ∈ b i) {x : ι → ℝ}
    (hx : B *ᵥ (x - x₀) = -c) (l : List ι) (hxX : x ∈ box X) :
    ∃ X', hansenSengupta G b x₀ hG l X = some X' ∧ x ∈ box X' := by
  induction l generalizing X with
  | nil => exact ⟨X, rfl, hxX⟩
  | cons i l ih =>
    have hBi : B i i ≠ 0 := fun h ↦ hG i (h ▸ hB i i)
    have hxi := gaussSeidelStep_apply_mem (hG := hG) (x₀ := x₀) hB hc hxX i
    rw [gaussSeidelStep_eq_self hBi hx] at hxi
    obtain ⟨Z, hZ, hxZ⟩ := exists_inter_eq_some (mem_box.1 hxX i) hxi
    have hstep : hansenSenguptaStep G b x₀ hG X i = some (update X i Z) := by
      rw [hansenSenguptaStep, hZ, Option.map_some]
    obtain ⟨X', hX', hxX'⟩ := ih (X := update X i Z)
      (by simpa using update_mem_box (i := i) hxX hxZ)
    exact ⟨X', by rw [hansenSengupta_cons, hstep, Option.bind_some, hX'], hxX'⟩

/-- **The point sweep stays in the Hansen–Sengupta operator**: let `B` be a real matrix in `G`
and `c` a vector in `b`, and let the sweep through the rows of `l`, without repetitions, give
`X'` with every side `X' k`, `k ∈ l`, in the interior of `X k`. Then for every point `x` of the
box `X`, the real Gauss–Seidel sweep of `B (x - x₀) = -c` from `x` ends in the box `X'`. The new
coordinate of each step lies in the interval that the step intersects with `X i`, and that
interval lies in `X i` because the intersection lies in its interior. -/
theorem gaussSeidelSweep_mem_of_hansenSengupta {B : Matrix ι ι ℝ} (hB : ∀ i j, B i j ∈ G i j)
    {c : ι → ℝ} (hc : ∀ i, c i ∈ b i) (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ hG l X = some X')
    (hlt : ∀ k ∈ l, (X k).fst < (X' k).fst ∧ (X' k).snd < (X k).snd) {x : ι → ℝ}
    (hx : x ∈ box X) : gaussSeidelSweep B c x₀ l x ∈ box X' := by
  induction l generalizing X x with
  | nil =>
    cases hH
    exact hx
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [hansenSengupta_cons] at hH
    obtain ⟨Y, hY, hrest⟩ := Option.bind_eq_some_iff.1 hH
    obtain ⟨Z, hZ, rfl⟩ := Option.map_eq_some_iff.1 hY
    have hX'i : X' i = Z := by
      rw [foldlM_apply_of_notMem (fun _ _ _ h _ hk ↦ hansenSenguptaStep_apply_of_ne h hk)
        hrest hl.1, update_self]
    have hi := hlt i List.mem_cons_self
    rw [hX'i] at hi
    have hq := mem_of_inter_eq_some_of_lt hZ hi
      (gaussSeidelStep_apply_mem (hG := hG) (x₀ := x₀) hB hc hx i)
    rw [gaussSeidelSweep_cons]
    refine ih hl.2 hrest (fun k hk ↦ ?_) ?_
    · have hki : k ≠ i := fun h ↦ hl.1 (h ▸ hk)
      rw [update_of_ne hki]
      exact hlt k (List.mem_cons_of_mem _ hk)
    · simpa only [gaussSeidelStep, update_self] using update_mem_box (i := i) hx hq

/-- Under the Hansen–Sengupta test, the point sweep maps the box `X` into its interior. -/
private theorem gaussSeidelSweep_lt_of_hansenSengupta {B : Matrix ι ι ℝ}
    (hB : ∀ i j, B i j ∈ G i j) {c : ι → ℝ} (hc : ∀ i, c i ∈ b i) (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ hG l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) :
    ∀ x ∈ Icc (fun i ↦ (X i).fst) (fun i ↦ (X i).snd), ∀ i,
      (X i).fst < gaussSeidelSweep B c x₀ l x i ∧ gaussSeidelSweep B c x₀ l x i < (X i).snd := by
  intro x hx i
  have h := mem_box.1 (gaussSeidelSweep_mem_of_hansenSengupta hB hc hl hH (fun k _ ↦ hX' k) hx) i
  exact ⟨(hX' i).1.trans_le h.1, h.2.trans_lt (hX' i).2⟩

/-- **The Hansen–Sengupta test certifies regularity**: if the sweep through the rows of `l`,
without repetitions, gives `X'` with every side `X' i` in the interior of `X i`, then every real
matrix `B` in the interval matrix `G` is invertible. [Neumaier, Theorem 4.4.5 (ii)][Neumaier1990]
shows, for the natural order of the rows, that `G` is even an H-matrix. -/
theorem isUnit_of_hansenSengupta (hl : l.Nodup) (hH : hansenSengupta G b x₀ hG l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) {B : Matrix ι ι ℝ}
    (hB : ∀ i j, B i j ∈ G i j) : IsUnit B :=
  isUnit_of_gaussSeidelSweep (c := fun i ↦ (b i).fst) (x₀ := x₀) (fun i ↦ (X i).fst_le_snd)
    (fun i _ h ↦ hG i (h ▸ hB i i))
    (gaussSeidelSweep_lt_of_hansenSengupta hB (fun i ↦ fst_mem (b i)) hl hH hX')

/-- **The Hansen–Sengupta operator encloses the solution set**: under the Hansen–Sengupta test
(as in `ConvexAnalysis.isUnit_of_hansenSengupta`), the solution of `B (x - x₀) = -c` for a real
matrix `B` in `G` and a vector `c` in `b` lies in `X'`. Compare
[Neumaier, Theorem 4.4.5 (ii)][Neumaier1990], `A^F b ⊆ int x`. -/
theorem mem_box_of_hansenSengupta_of_mulVec_eq (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ hG l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) {B : Matrix ι ι ℝ}
    (hB : ∀ i j, B i j ∈ G i j) {c : ι → ℝ} (hc : ∀ i, c i ∈ b i) {x : ι → ℝ}
    (hx : B *ᵥ (x - x₀) = -c) : x ∈ box X' := by
  have hBl : ∀ i ∈ l, B i i ≠ 0 := fun i _ h ↦ hG i (h ▸ hB i i)
  have hφ := gaussSeidelSweep_lt_of_hansenSengupta hB hc hl hH hX'
  have hxX := mem_Icc_of_gaussSeidelSweep (fun i ↦ (X i).fst_le_snd) hBl hφ hx
  rw [← gaussSeidelSweep_eq_self hBl hx]
  exact gaussSeidelSweep_mem_of_hansenSengupta hB hc hl hH (fun k _ ↦ hX' k) hxX

variable {f : (ι → ℝ) → ι → ℝ} {Y : Matrix ι ι ℝ}

omit [DecidableEq ι] in
/-- A slope `A` of `f` between a zero `x` and `x₀` solves the preconditioned linear system
`(Y A) (x - x₀) = -(Y f(x₀))`. -/
private theorem mul_mulVec_sub_eq {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (h : f x - f x₀ = A *ᵥ (x - x₀)) (hfx : f x = 0) :
    (Y * A) *ᵥ (x - x₀) = -(Y *ᵥ f x₀) := by
  rw [← mulVec_mulVec, ← h, hfx, zero_sub, mulVec_neg]

/-- **The zeros lie in the Hansen–Sengupta operator** ([Hansen–Sengupta][HansenSengupta1981];
[Neumaier, Theorem 5.1.8 (i)][Neumaier1990] and, for slopes at `x₀`,
[Neumaier, Corollary 5.4.3 (i)][Neumaier1990]): if every matrix of `𝒜` encloses the slopes of
`f` at `x₀` on the box `X`, `G` encloses the matrices `Y A` with `A ∈ 𝒜` and `b` encloses
`Y f(x₀)`, then for every order `l` of the rows and every zero `x` of `f` in `X`, the
Hansen–Sengupta operator is not empty and contains `x`. -/
theorem mem_hansenSengupta_of_eq_zero {𝒜 : Set (Matrix ι ι ℝ)}
    (h𝒜 : IsSlopeEnclosureAt 𝒜 f x₀ (box X)) (hG𝒜 : ∀ A ∈ 𝒜, ∀ i j, (Y * A) i j ∈ G i j)
    (hb : ∀ i, (Y *ᵥ f x₀) i ∈ b i) (l : List ι) {x : ι → ℝ} (hx : x ∈ box X) (hfx : f x = 0) :
    ∃ X', hansenSengupta G b x₀ hG l X = some X' ∧ x ∈ box X' := by
  obtain ⟨A, hA, h⟩ := isSlopeEnclosureAt_iff.1 h𝒜 x hx
  exact exists_hansenSengupta_eq_some_of_mulVec_eq (hG𝒜 A hA) hb (mul_mulVec_sub_eq h hfx) l hx

/-- **The Hansen–Sengupta exclusion test** ([Neumaier, Theorem 5.1.8 (ii)][Neumaier1990],
[Neumaier, Corollary 5.4.3 (ii)][Neumaier1990]): with the enclosures of
`ConvexAnalysis.mem_hansenSengupta_of_eq_zero`, if some intersection of the sweep is empty,
then `f` has no zero in `X`. -/
theorem ne_zero_of_hansenSengupta_eq_none {𝒜 : Set (Matrix ι ι ℝ)}
    (h𝒜 : IsSlopeEnclosureAt 𝒜 f x₀ (box X)) (hG𝒜 : ∀ A ∈ 𝒜, ∀ i j, (Y * A) i j ∈ G i j)
    (hb : ∀ i, (Y *ᵥ f x₀) i ∈ b i) (hH : hansenSengupta G b x₀ hG l X = none) {x : ι → ℝ}
    (hx : x ∈ box X) : f x ≠ 0 := fun hfx ↦ by
  obtain ⟨X', hX', -⟩ := mem_hansenSengupta_of_eq_zero h𝒜 hG𝒜 hb l hx hfx
  rw [hH] at hX'
  cases hX'

/-- **The Hansen–Sengupta existence test** ([Neumaier, Theorem 5.1.8 (iii)][Neumaier1990], due
to [Moore–Qi][MooreQi1982]): let the interval matrix `M` enclose the slopes of the continuous map
`f` on the box `X`, let `G` enclose the matrices `Y A` for all `A` with entries in `M` (for
example the interval products `∑ k, Yᵢₖ Mₖⱼ`,
`ConvexAnalysis.IntervalArith.mul_apply_mem_sum_mul_pure`), let `b` enclose `Y f(x₀)` with
`x₀ ∈ X`, and let the Hansen–Sengupta operator through the rows of `l`, without repetitions, give
`X'` with every side `X' i` in the interior of `X i`. Then `f` has exactly one zero in `X`. No
regularity is assumed: every matrix with entries in `M` is invertible
(`ConvexAnalysis.isUnit_of_hansenSengupta`), and the interval Newton set lies in `X'`. Neumaier
assumes a Lipschitz matrix, `x₀ ∈ interior X` and the natural order of the rows. -/
theorem existsUnique_eq_zero_of_hansenSengupta {M : ι → ι → NonemptyInterval ℝ}
    (hf : ContinuousOn f (box X)) (h𝒜 : IsSlopeEnclosure {A | ∀ k j, A k j ∈ M k j} f (box X))
    (hGM : ∀ A : Matrix ι ι ℝ, (∀ k j, A k j ∈ M k j) → ∀ i j, (Y * A) i j ∈ G i j)
    (hb : ∀ i, (Y *ᵥ f x₀) i ∈ b i) (hx₀ : x₀ ∈ box X) (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ hG l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) :
    ∃! x, x ∈ box X ∧ f x = 0 := by
  rw [setOf_forall_mem_eq_matrixIcc] at h𝒜
  have hmem : ∀ A ∈ matrixIcc (fun k j ↦ (M k j).fst) (fun k j ↦ (M k j).snd),
      ∀ k j, A k j ∈ M k j := fun A hA ↦ by
    rwa [← setOf_forall_mem_eq_matrixIcc] at hA
  have hunit : ∀ A ∈ matrixIcc (fun k j ↦ (M k j).fst) (fun k j ↦ (M k j).snd), IsUnit A :=
    fun A hA ↦ isUnit_of_mul_isUnit_right (isUnit_of_hansenSengupta hl hH hX' (hGM A (hmem A hA)))
  have hN : intervalNewton f (matrixIcc (fun k j ↦ (M k j).fst) (fun k j ↦ (M k j).snd)) x₀ ⊆
      box X := by
    intro z hz
    obtain ⟨A, hA, hAz⟩ := mem_intervalNewton.1 hz
    have hz' : (Y * A) *ᵥ (z - x₀) = -(Y *ᵥ f x₀) := by
      rw [← mulVec_mulVec, ← neg_sub x₀ z, mulVec_neg, hAz, mulVec_neg]
    exact box_mono (fun i ↦ NonemptyInterval.le_def.2 ⟨(hX' i).1.le, (hX' i).2.le⟩)
      (mem_box_of_hansenSengupta_of_mulVec_eq hl hH hX' (hGM A (hmem A hA)) hb hz')
  exact existsUnique_eq_zero_of_intervalNewton_subset (fun i ↦ (X i).fst_le_snd) hf
    (isCompact_matrixIcc _ _) (convex_matrixIcc _ _) hunit h𝒜 hx₀ hN

/-- **The Hansen–Sengupta test with automatic derivatives**: for a system `F : ι → ArithExpr ι`
with rounded evaluations `M k j` of the partial derivatives `ArithExpr.pderiv j (F k)` on the box
`X` (as in `ConvexAnalysis.existsUnique_eq_zero_of_intervalKrawczyk_pderiv`), an enclosure `G` of
the matrices `Y A` with entries of `A` in `M`, an enclosure `b` of `Y F(x₀)` with `x₀ ∈ X`, and a
sweep through the rows of `l` without repetitions whose result `X'` lies in the interior of `X`,
side by side, the system `F x = 0` has exactly one solution in `X`. This is
`ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta` with the slope enclosure
`ConvexAnalysis.isSlopeEnclosure_of_isRoundedEval_pderiv`; the dyadic test
`ConvexAnalysis.RatArithExpr.hansenSenguptaTest` computes all inputs. -/
theorem existsUnique_eq_zero_of_hansenSengupta_pderiv {F : ι → ArithExpr ι}
    {M : ι → ι → NonemptyInterval ℝ}
    (hM : ∀ k j, ArithExpr.IsRoundedEval X (ArithExpr.pderiv j (F k)) (M k j))
    (hGM : ∀ A : Matrix ι ι ℝ, (∀ k j, A k j ∈ M k j) → ∀ i j, (Y * A) i j ∈ G i j)
    (hb : ∀ i, (Y *ᵥ fun k ↦ (F k).eval x₀) i ∈ b i) (hx₀ : x₀ ∈ box X) (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ hG l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) :
    ∃! x, x ∈ box X ∧ (fun k ↦ (F k).eval x) = 0 :=
  existsUnique_eq_zero_of_hansenSengupta (continuousOn_of_isRoundedEval_pderiv hM)
    (isSlopeEnclosure_of_isRoundedEval_pderiv hM) hGM hb hx₀ hl hH hX'

end HansenSengupta

/-! ### The Hansen–Sengupta test computed with dyadic intervals -/

namespace DyadicInterval

variable {n : ℕ}

/-- The new side `x₀ i - (b i + ∑_{j ≠ i} G i j (X j - x₀ j)) / G i i` of the Hansen–Sengupta
step in the row `i`, computed with the intervals of the `inclusion` tactic: the rational point
`x₀` is enclosed by `Inclusion.IntervalDyadicReal.rat`, products are rounded outward to multiples
of `2⁻ᵖʳᵉᶜ`, and the inverse is `ConvexAnalysis.DyadicInterval.inv`. It encloses the interval of
`ConvexAnalysis.hansenSenguptaStep`
(`ConvexAnalysis.DyadicInterval.forall_mem_hansenSenguptaSide`). -/
def hansenSenguptaSide (prec : ℕ) (G : Fin n → Fin n → Inclusion.Interval Dyadic)
    (b : Fin n → Inclusion.Interval Dyadic) (x₀ : Fin n → ℚ)
    (X : Fin n → Inclusion.Interval Dyadic) (i : Fin n) : Inclusion.Interval Dyadic :=
  (rat (x₀ i) prec).sub (roundOut (((b i).add (DyadicInterval.sum fun j ↦
    if j = i then Interval.singleton 0
    else roundOut ((G i j).mul ((X j).sub (rat (x₀ j) prec))) prec)).mul
      (DyadicInterval.inv (G i i) prec)) prec)

/-- One **checked step** of the Hansen–Sengupta sweep in dyadic arithmetic: the new side of the
row `i` replaces `X i` if it lies strictly inside `(lo i, hi i)`; otherwise the sweep stops with
`none`. Inside the box, the intersection with the box is the new side itself. -/
def hansenSenguptaCheckStep (prec : ℕ) (G : Fin n → Fin n → Inclusion.Interval Dyadic)
    (b : Fin n → Inclusion.Interval Dyadic) (x₀ lo hi : Fin n → ℚ)
    (X : Fin n → Inclusion.Interval Dyadic) (i : Fin n) :
    Option (Fin n → Inclusion.Interval Dyadic) :=
  if isInside (hansenSenguptaSide prec G b x₀ X i) (lo i) (hi i) then
    some fun k ↦ if k = i then hansenSenguptaSide prec G b x₀ X i else X k
  else none

/-- The **checked Hansen–Sengupta sweep** in dyadic arithmetic through the rows of `l`: it
succeeds if every new side lies strictly inside the box `(lo, hi)`. -/
def hansenSenguptaSweep (prec : ℕ) (G : Fin n → Fin n → Inclusion.Interval Dyadic)
    (b : Fin n → Inclusion.Interval Dyadic) (x₀ lo hi : Fin n → ℚ) (l : List (Fin n))
    (X : Fin n → Inclusion.Interval Dyadic) : Option (Fin n → Inclusion.Interval Dyadic) :=
  l.foldlM (hansenSenguptaCheckStep prec G b x₀ lo hi) X

/-- `excludesZero I`: the interval `I` of the `inclusion` tactic is bounded and does not contain
`0`. -/
def excludesZero (I : Inclusion.Interval Dyadic) : Bool :=
  match I with
  | ⟨some l, some u⟩ => decide (0 < l ∨ u < 0)
  | _ => false

/-- The points of an interval `I` with `excludesZero I` are not `0`. -/
theorem ne_zero_of_excludesZero {I : Inclusion.Interval Dyadic} (h : excludesZero I = true)
    {x : ℝ} (hx : x ∈ I) : x ≠ 0 := by
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hx
  rcases I with ⟨_ | l, _ | u⟩ <;> simp only [excludesZero, Bool.false_eq_true] at h
  rw [decide_eq_true_eq] at h
  have hl := hx.1 l rfl
  have hu := hx.2 u rfl
  rintro rfl
  rcases h with h | h
  · have := Dyadic.toReal_lt_toReal.2 h
    rw [Dyadic.toReal_zero] at this
    linarith
  · have := Dyadic.toReal_lt_toReal.2 h
    rw [Dyadic.toReal_zero] at this
    linarith

/-- Interval inverses, compared with `ConvexAnalysis.DyadicInterval.inv`. -/
theorem forall_mem_inv {R : NonemptyInterval ℝ} (h : (0 : ℝ) ∉ R)
    {I : Inclusion.Interval Dyadic} (hRI : ∀ y ∈ R, y ∈ I) (prec : ℕ) :
    ∀ y ∈ IntervalArith.inv R h, y ∈ DyadicInterval.inv I prec := by
  intro y hy
  rw [← SetLike.mem_coe, IntervalArith.coe_inv] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact DyadicInterval.inv_mem (hRI r hr) prec

/-- Sums of intervals over `j ≠ i`, compared with `ConvexAnalysis.DyadicInterval.sum` with the
term `0` at `j = i`. -/
theorem forall_mem_sum_erase {R : Fin n → NonemptyInterval ℝ}
    {f : Fin n → Inclusion.Interval Dyadic} (i : Fin n) (h : ∀ j ≠ i, ∀ y ∈ R j, y ∈ f j) :
    ∀ y ∈ ∑ j ∈ Finset.univ.erase i, R j,
      y ∈ DyadicInterval.sum fun j ↦ if j = i then Interval.singleton 0 else f j := by
  have e : ∑ j ∈ Finset.univ.erase i, R j = ∑ j, if j = i then 0 else R j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  rw [e]
  refine forall_mem_sum fun j ↦ ?_
  split_ifs with hj
  · intro y hy
    rw [← NonemptyInterval.pure_zero, NonemptyInterval.mem_pure] at hy
    have h0 := Interval.mem_map_singleton (0 : Dyadic) Dyadic.toReal
    rw [Dyadic.toReal_zero] at h0
    simpa [mem_iff_mem_map, hy] using h0
  · exact h j hj

/-- **The dyadic side encloses the real side**: if the points of the real intervals `Gr i j`,
`br i` and `S j` lie in the dyadic intervals `G i j`, `b i` and `X j`, then the interval that
the real step `ConvexAnalysis.hansenSenguptaStep` intersects with `S i` lies in
`ConvexAnalysis.DyadicInterval.hansenSenguptaSide`. -/
theorem forall_mem_hansenSenguptaSide {prec : ℕ} {G : Fin n → Fin n → Inclusion.Interval Dyadic}
    {b : Fin n → Inclusion.Interval Dyadic} {x₀ : Fin n → ℚ}
    {X : Fin n → Inclusion.Interval Dyadic} {Gr : Fin n → Fin n → NonemptyInterval ℝ}
    {br S : Fin n → NonemptyInterval ℝ} (hG0 : ∀ i, (0 : ℝ) ∉ Gr i i)
    (hG : ∀ i j, ∀ y ∈ Gr i j, y ∈ G i j) (hb : ∀ i, ∀ y ∈ br i, y ∈ b i)
    (hSX : ∀ j, ∀ y ∈ S j, y ∈ X j) (i : Fin n) :
    ∀ y ∈ NonemptyInterval.pure ((x₀ i : ℚ) : ℝ) - IntervalArith.mul (br i +
      ∑ j ∈ Finset.univ.erase i, IntervalArith.mul (Gr i j)
        (S j - NonemptyInterval.pure ((x₀ j : ℚ) : ℝ))) (IntervalArith.inv (Gr i i) (hG0 i)),
      y ∈ hansenSenguptaSide prec G b x₀ X i :=
  forall_mem_sub (forall_mem_pure prec) (forall_mem_roundOut_mul prec (forall_mem_add (hb i)
    (forall_mem_sum_erase i fun j _ ↦ forall_mem_roundOut_mul prec (hG i j)
      (forall_mem_sub (hSX j) (forall_mem_pure prec)))) (forall_mem_inv (hG0 i) (hG i i) prec))

/-- **A successful dyadic sweep gives a successful real sweep**: let the real interval matrix
`Gr` and vector `br` lie in the dyadic `G` and `b`, point by point, with `0 ∉ Gr i i`, let the
real box `S` lie in the dyadic box `X`, and let the sides `S k`, `k ∈ l`, be `[lo k, hi k]`. If
the checked dyadic sweep through the rows of `l`, without repetitions, succeeds, then the real
Hansen–Sengupta operator `ConvexAnalysis.hansenSengupta` with `Gr` and `br` is not empty, and its
sides `k ∈ l` lie in the open intervals `(lo k, hi k)`. -/
theorem hansenSengupta_eq_some_of_hansenSenguptaSweep_eq_some {prec : ℕ}
    {G : Fin n → Fin n → Inclusion.Interval Dyadic} {b : Fin n → Inclusion.Interval Dyadic}
    {x₀ lo hi : Fin n → ℚ} {Gr : Fin n → Fin n → NonemptyInterval ℝ}
    {br : Fin n → NonemptyInterval ℝ} (hG0 : ∀ i, (0 : ℝ) ∉ Gr i i)
    (hG : ∀ i j, ∀ y ∈ Gr i j, y ∈ G i j) (hb : ∀ i, ∀ y ∈ br i, y ∈ b i) {l : List (Fin n)}
    (hl : l.Nodup) {S : Fin n → NonemptyInterval ℝ} {X : Fin n → Inclusion.Interval Dyadic}
    (hSX : ∀ j, ∀ y ∈ S j, y ∈ X j) (hS : ∀ k ∈ l, (S k).fst = lo k ∧ (S k).snd = hi k)
    {X' : Fin n → Inclusion.Interval Dyadic}
    (h : hansenSenguptaSweep prec G b x₀ lo hi l X = some X') :
    ∃ S', hansenSengupta Gr br (fun j ↦ (x₀ j : ℝ)) hG0 l S = some S' ∧
      ∀ k ∈ l, (lo k : ℝ) < (S' k).fst ∧ (S' k).snd < hi k := by
  induction l generalizing S X with
  | nil => exact ⟨S, rfl, by simp⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨X₁, hX₁, hrest⟩ := Option.bind_eq_some_iff.1 h
    simp only [hansenSenguptaCheckStep] at hX₁
    split_ifs at hX₁ with hin
    cases hX₁
    set Qr := NonemptyInterval.pure ((x₀ i : ℚ) : ℝ) - IntervalArith.mul (br i +
      ∑ j ∈ Finset.univ.erase i, IntervalArith.mul (Gr i j)
        (S j - NonemptyInterval.pure ((x₀ j : ℚ) : ℝ))) (IntervalArith.inv (Gr i i) (hG0 i))
      with hQr
    have hQ := forall_mem_hansenSenguptaSide (prec := prec) (G := G) (b := b) (x₀ := x₀) hG0 hG
      hb hSX i
    have hIoo : ∀ y ∈ Qr, y ∈ Ioo (lo i : ℝ) (hi i) := fun y hy ↦
      mem_Ioo_of_isInside hin (hQ y hy)
    have hle : Qr ≤ S i := by
      rw [NonemptyInterval.le_def, (hS i List.mem_cons_self).1, (hS i List.mem_cons_self).2]
      exact ⟨(hIoo _ (IntervalArith.fst_mem _)).1.le, (hIoo _ (IntervalArith.snd_mem _)).2.le⟩
    have hstep : hansenSenguptaStep Gr br (fun j ↦ (x₀ j : ℝ)) hG0 S i = some (update S i Qr) := by
      change (IntervalArith.inter (S i) Qr).map (update S i) = _
      rw [IntervalArith.inter_eq_some_of_le hle, Option.map_some]
    have hSX₁ : ∀ j, ∀ y ∈ update S i Qr j,
        y ∈ (fun k ↦ if k = i then hansenSenguptaSide prec G b x₀ X i else X k) j := by
      intro j y hy
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self] at hy
        simpa using hQ y hy
      · rw [update_of_ne hj] at hy
        simpa [hj] using hSX j y hy
    have hS₁ : ∀ k ∈ l, (update S i Qr k).fst = lo k ∧ (update S i Qr k).snd = hi k := by
      intro k hk
      rw [update_of_ne (show k ≠ i from fun h ↦ hl.1 (h ▸ hk))]
      exact hS k (List.mem_cons_of_mem _ hk)
    obtain ⟨S', hS', hlt⟩ := ih hl.2 hSX₁ hS₁ hrest
    refine ⟨S', by rw [hansenSengupta_cons, hstep, Option.bind_some, hS'], fun k hk ↦ ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · rw [foldlM_apply_of_notMem (fun _ _ _ h _ hk ↦ hansenSenguptaStep_apply_of_ne h hk) hS'
        hl.1, update_self]
      exact ⟨(hIoo _ (IntervalArith.fst_mem _)).1, (hIoo _ (IntervalArith.snd_mem _)).2⟩
    · exact hlt k hk

end DyadicInterval

namespace RatArithExpr

open DyadicInterval

variable {n : ℕ}

/-- The **Hansen–Sengupta test computed with dyadic intervals** for the system
`F : Fin n → RatArithExpr (Fin n)` on the box `[lo, hi]`, with the rational point `x₀` and the
rational preconditioner `Y` (an approximate inverse of the Jacobian at `x₀`), at the precision
`2⁻ᵖʳᵉᶜ`. As `ConvexAnalysis.RatArithExpr.krawczykTest`, it checks `lo ≤ x₀ ≤ hi` and evaluates
`F` at `x₀` and the symbolic partial derivatives on a dyadic box containing `[lo, hi]`; it computes
the interval products `G = Y M` and `b = Y F(x₀)`, checks `0 ∉ G i i`, and runs the checked
Hansen–Sengupta sweep `ConvexAnalysis.DyadicInterval.hansenSenguptaSweep` through the rows
`0, 1, …, n - 1`. If it returns `true`, the system has exactly one zero in the box
(`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`). -/
def hansenSenguptaTest (prec : ℕ) (F : Fin n → RatArithExpr (Fin n)) (lo hi x₀ : Fin n → ℚ)
    (Y : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  let X := fun i ↦ ofRat (lo i) (hi i) prec
  let P := fun i ↦ ofRat (x₀ i) (x₀ i) prec
  let Fx₀ := fun k ↦ (F k).dyadicEval prec P
  let M := fun k j ↦ ((F k).pderiv j).dyadicEval prec X
  let G := fun i j ↦ DyadicInterval.sum fun k ↦
    roundOut ((rat (Y i k) prec).mul ((M k j).elim (Interval.univ Dyadic) toInterval)) prec
  let b := fun i ↦ DyadicInterval.sum fun k ↦
    roundOut ((rat (Y i k) prec).mul ((Fx₀ k).elim (Interval.univ Dyadic) toInterval)) prec
  (List.finRange n).all (fun i ↦ decide (lo i ≤ x₀ i ∧ x₀ i ≤ hi i) && (Fx₀ i).isSome &&
      (List.finRange n).all (fun j ↦ (M i j).isSome) && excludesZero (G i i)) &&
    (hansenSenguptaSweep prec G b x₀ lo hi (List.finRange n) fun j ↦ toInterval (X j)).isSome

/-- **A verified computation of a unique zero by the Hansen–Sengupta test**: if the dyadic test
`ConvexAnalysis.RatArithExpr.hansenSenguptaTest` succeeds, the system of equations
`(F k).toArithExpr.eval x = 0` has exactly one solution `x` in the box `[lo, hi]`. Nothing else is
assumed, and the hypothesis can be proved by `decide +kernel`. The proof goes through the real
interval statement `ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta_pderiv`
([Neumaier, Theorem 5.1.8 (iii)][Neumaier1990]) with slopes from interval differentiation and the
real enclosures `Y M` and `Y F(x₀)` of the computed intervals
(`ConvexAnalysis.DyadicInterval.hansenSengupta_eq_some_of_hansenSenguptaSweep_eq_some`). -/
theorem existsUnique_eq_zero_of_hansenSenguptaTest {prec : ℕ} {F : Fin n → RatArithExpr (Fin n)}
    {lo hi x₀ : Fin n → ℚ} {Y : Matrix (Fin n) (Fin n) ℚ}
    (h : hansenSenguptaTest prec F lo hi x₀ Y = true) :
    ∃! x, x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) ∧
      (fun k ↦ (F k).toArithExpr.eval x) = 0 := by
  simp only [hansenSenguptaTest, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, hsweep⟩ := h
  have hx₀ : ∀ i, lo i ≤ x₀ i ∧ x₀ i ≤ hi i := fun i ↦ (h1 i).1.1.1
  have hF₀ : ∀ k, ∃ D, (F k).dyadicEval prec (fun i ↦ ofRat (x₀ i) (x₀ i) prec) = some D :=
    fun k ↦ Option.isSome_iff_exists.1 (h1 k).1.1.2
  have hM : ∀ k j, ∃ D, ((F k).pderiv j).dyadicEval prec (fun i ↦ ofRat (lo i) (hi i) prec) =
      some D := fun k j ↦ Option.isSome_iff_exists.1 ((h1 k).1.2 j)
  choose DF hDF using hF₀
  choose DM hDM using hM
  have hz := fun i ↦ (h1 i).2
  simp only [hDF, hDM, Option.elim] at hz hsweep
  obtain ⟨X', hX'⟩ := Option.isSome_iff_exists.1 hsweep
  have hab : (fun i ↦ (lo i : ℝ)) ≤ fun i ↦ (hi i : ℝ) := fun i ↦
    Rat.cast_le.2 ((hx₀ i).1.trans (hx₀ i).2)
  let Xr : Fin n → NonemptyInterval ℝ := fun i ↦ ⟨((lo i : ℝ), (hi i : ℝ)), hab i⟩
  have hXd : ∀ i, ∀ x ∈ Xr i, x ∈ toReal (ofRat (lo i) (hi i) prec) := fun i _ hx ↦
    mem_toReal_ofRat prec hx.1 hx.2
  let Yr := Y.map (Rat.cast : ℚ → ℝ)
  let Mr : Fin n → Fin n → NonemptyInterval ℝ := fun k j ↦ toReal (DM k j)
  let Gr : Fin n → Fin n → NonemptyInterval ℝ := fun i j ↦
    ∑ k, IntervalArith.mul (NonemptyInterval.pure (Yr i k)) (Mr k j)
  let br : Fin n → NonemptyInterval ℝ := fun i ↦
    ∑ k, IntervalArith.mul (NonemptyInterval.pure (Yr i k)) (toReal (DF k))
  have hGd : ∀ i j, ∀ y ∈ Gr i j, y ∈ DyadicInterval.sum fun k ↦
      roundOut ((rat (Y i k) prec).mul (toInterval (DM k j))) prec := fun i j ↦
    forall_mem_sum fun k ↦ forall_mem_roundOut_mul prec (forall_mem_pure prec)
      fun _ hy ↦ mem_toReal_iff.1 hy
  have hbd : ∀ i, ∀ y ∈ br i, y ∈ DyadicInterval.sum fun k ↦
      roundOut ((rat (Y i k) prec).mul (toInterval (DF k))) prec := fun i ↦
    forall_mem_sum fun k ↦ forall_mem_roundOut_mul prec (forall_mem_pure prec)
      fun _ hy ↦ mem_toReal_iff.1 hy
  have hG0 : ∀ i, (0 : ℝ) ∉ Gr i i := fun i h0 ↦ ne_zero_of_excludesZero (hz i) (hGd i i 0 h0) rfl
  obtain ⟨S', hS', hlt⟩ := hansenSengupta_eq_some_of_hansenSenguptaSweep_eq_some hG0 hGd hbd
    (List.nodup_finRange n) (S := Xr) (fun j y hy ↦ mem_toReal_iff.1 (hXd j y hy))
    (fun _ _ ↦ ⟨rfl, rfl⟩) hX'
  have hMr : ∀ k j, ArithExpr.IsRoundedEval Xr (ArithExpr.pderiv j (F k).toArithExpr) (Mr k j) :=
    fun k j ↦ by
      rw [← toArithExpr_pderiv]
      exact isRoundedEval_dyadicEval (fun i ↦ IntervalArith.le_of_forall_mem (hXd i)) (hDM k j)
  have hFx₀ : ∀ k, (F k).toArithExpr.eval (fun i ↦ (x₀ i : ℝ)) ∈ toReal (DF k) := fun k ↦
    eval_mem_of_dyadicEval (fun _ ↦ le_rfl) (hDF k)
      (IntervalArith.mem_box.2 fun i ↦ mem_toReal_ofRat prec le_rfl le_rfl)
  exact existsUnique_eq_zero_of_hansenSengupta_pderiv (Y := Yr) hMr
    (fun A hA i j ↦ IntervalArith.mul_apply_mem_sum_mul_pure hA i j)
    (fun i ↦ IntervalArith.mulVec_apply_mem_sum_mul_pure hFx₀ i)
    ⟨fun i ↦ Rat.cast_le.2 (hx₀ i).1, fun i ↦ Rat.cast_le.2 (hx₀ i).2⟩ (List.nodup_finRange n)
    hS' fun i ↦ hlt i (List.mem_finRange i)

end RatArithExpr

end ConvexAnalysis
