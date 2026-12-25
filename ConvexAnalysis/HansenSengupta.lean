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
where `X'ⱼ = Xⱼ` for the sides not yet replaced; a row with `0 ∈ Gᵢᵢ` leaves its side unchanged.
It is the operator `H(x̃, x) = x̃ + Γ(C A, -C F(x̃), x - x̃)` of
[Neumaier, Section 5.1][Neumaier1990], (14) there, with Neumaier's Gauss–Seidel operator `Γ` of
[Neumaier, Section 4.3][Neumaier1990], (15) there, and one sweep of the iteration (7.10) of
[Moore–Kearfott–Cloud, Section 7.5][MooreKearfottCloud2009]. It encloses the zeros of `f` in `X`
at least as tightly as the Krawczyk operator with the same preconditioner
([Neumaier, Theorem 4.3.5][Neumaier1990] and (15) of Section 5.1), and its existence test succeeds
on boxes where the Krawczyk test fails
(`ConvexAnalysis.existsUnique_circle_inter_hyperbola_hansenSengupta`).

The test `X' ⊆ int X` certifies by itself that every matrix of the interval matrix is invertible;
no regularity is assumed. With the dyadic evaluator of `ConvexAnalysis.IntervalDyadic`, the
operator is a computable function whose result the kernel checks: an empty result excludes the
zeros, every zero lies in the result, and a result inside the box proves a unique zero.

## Main definitions

* `ConvexAnalysis.gaussSeidelSweep G c x₀ l x`: one **Gauss–Seidel sweep** for the real linear
  system `G (x - x₀) = -c`, through the rows in the order of the list `l`.
* `ConvexAnalysis.hansenSengupta G b x₀ l X`: the **Hansen–Sengupta operator** in real interval
  arithmetic, with the rows in the order of `l`, intersecting in Mathlib's lattice `Interval ℝ`;
  `none` if an intersection is empty.
* `ConvexAnalysis.DyadicInterval.inter`, `ConvexAnalysis.DyadicInterval.hansenSenguptaSweep`: the
  intersection of two intervals of the `inclusion` tactic (`none` if empty) and the sweep in
  dyadic interval arithmetic.
* `ConvexAnalysis.RatArithExpr.hansenSenguptaBox prec F x₀ Y X`: the **dyadic Hansen–Sengupta
  operator** of a system `F : Fin n → RatArithExpr (Fin n)` on a dyadic box `X`, with the
  derivatives computed symbolically; `ConvexAnalysis.RatArithExpr.hansenSenguptaTest` and
  `ConvexAnalysis.RatArithExpr.hansenSenguptaEnclosureTest`: the **dyadic Hansen–Sengupta test**
  on a rational box, and the test that the operator lies in a given rational box.

## Main statements

* `ConvexAnalysis.exists_hansenSengupta_eq_some_of_mulVec_eq`: every solution in `X` of a linear
  system `B (x - x₀) = -c` with `B ∈ G` and `c ∈ b` lies in the result
  ([Neumaier, Proposition 4.3.4][Neumaier1990], (16) there).
* `ConvexAnalysis.isUnit_of_hansenSengupta`,
  `ConvexAnalysis.mem_box_of_hansenSengupta_of_mulVec_eq`: if the sweep visits every row at most
  once and its result `X'` lies in the interior of `X`, side by side, then **every real matrix in
  `G` is invertible**, and the solutions of `B (x - x₀) = -c` with `B ∈ G`, `c ∈ b` lie in `X'`.
  [Neumaier, Theorem 4.4.5 (ii)][Neumaier1990] proves more for the natural order of the rows: `G` is
  an H-matrix (not formalized; it rests on Theorem 4.3.9). Neumaier's operator `Γ` and his fixed
  point inverse are in `ConvexAnalysis.IntervalGaussSeidel`; at `x₀ = 0` the operator here is `Γ`
  for `G y = -b` when no diagonal entry contains `0`
  (`ConvexAnalysis.IntervalArith.hansenSengupta_zero_eq_gaussSeidelOp`).
* `ConvexAnalysis.mem_hansenSengupta_of_eq_zero`,
  `ConvexAnalysis.ne_zero_of_hansenSengupta_eq_none`:
  every zero of `f` in `X` lies in `X'`, and if an intersection is empty, `f` has no zero in `X`
  ([Neumaier, Theorem 5.1.8 (i), (ii)][Neumaier1990], for slopes at `x₀`
  [Neumaier, Corollary 5.4.3 (i), (ii)][Neumaier1990]).
* `ConvexAnalysis.exists_eq_zero_of_hansenSengupta`,
  `ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta`: the **Hansen–Sengupta test**
  ([Neumaier, Theorem 5.1.8 (iii)][Neumaier1990], found by Moore and Qi): if `X' ⊆ int X`, side by
  side, then a continuous `f` with slopes at `x₀` in `M` has a zero in `X'`
  ([Neumaier, Corollary 5.4.3 (iii)][Neumaier1990]), and with slopes in `M` between all points of
  `X` exactly one zero in `X`;
  `ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta_pderiv` is the form with automatic
  derivatives.
* `ConvexAnalysis.RatArithExpr.mem_hansenSenguptaBox_of_eq_zero`,
  `ConvexAnalysis.RatArithExpr.exists_ne_zero_of_hansenSenguptaBox_eq_none`: every zero of the
  system in the dyadic box lies in the computed operator, and if it is `none`, the system has no
  zero in the box.
* `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`: if the dyadic test
  returns `true`, the system has exactly one zero in the box (`_real`: one equation in one
  variable); `ConvexAnalysis.RatArithExpr.mem_Icc_of_hansenSenguptaEnclosureTest`: its zeros lie in
  the tighter box of the enclosure test.

## Implementation notes

* Gauss–Seidel, not Jacobi: the sides are replaced in place, so row `i` uses the new sides of the
  rows before it. The order of the rows is a list `l`; the inclusion of the zeros holds for every
  list, the existence test needs a list without repetitions (`l.Nodup`, as for one sweep in
  Neumaier's natural order, `List.finRange n` in the computation), and the test can only succeed
  if every row is visited. A row with `0 ∈ Gᵢᵢ` leaves its side unchanged, so the inclusion and
  exclusion theorems hold for every interval matrix, and the existence test fails by itself on
  such a row (its side is not in the interior). Neumaier's `Γ` and
  [Moore–Kearfott–Cloud, Section 7.5][MooreKearfottCloud2009] treat `0 ∈ Gᵢᵢ` with extended
  division, which can split a side into two intervals; that is not done here.
* Intersections are those of Mathlib's lattice `Interval ℝ = WithBot (NonemptyInterval ℝ)`
  (`Interval.coe_inf`), whose `⊥` is the empty interval; the real operator is not computed, so
  the kernel never evaluates them. The dyadic sweep intersects with Mathlib's
  `Inclusion.Interval.inter` and checks for emptiness (`ConvexAnalysis.DyadicInterval.inter`).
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
  Newton set lies in `X'`, and the interval Newton test
  (`ConvexAnalysis.exists_eq_zero_of_intervalNewton_subset`) gives a zero.
  [Moore–Kearfott–Cloud, Theorem 8.4][MooreKearfottCloud2009] concludes from
  `N(X) = y + V ⊆ int X` when `V` encloses the whole solution set of the interval linear system;
  the intersected sweep encloses only the solutions in `X`, so that theorem does not apply
  directly, and the regularity is proved here instead.
* Hypotheses. The interval matrix `G` and vector `b` are any enclosures of `Y A` (for the slope
  matrices `A`) and of `Y f(x₀)`; the interval products `∑ₖ Yᵢₖ Mₖⱼ` and `∑ₖ Yᵢₖ Fx₀ₖ` are such
  enclosures (`ConvexAnalysis.IntervalArith.mul_apply_mem_sum_mul_pure`,
  `ConvexAnalysis.IntervalArith.mulVec_apply_mem_sum_mul_pure`). Neumaier assumes
  `x₀ ∈ interior X`; here `x₀ ∈ X` suffices. The continuity of `f` follows from its slopes in the
  bounded interval matrix (`ConvexAnalysis.IsSlopeEnclosure.continuousOn`); only the existence
  form with slopes at `x₀`, `ConvexAnalysis.exists_eq_zero_of_hansenSengupta`, assumes it.
* The dyadic operator. `ConvexAnalysis.DyadicInterval.hansenSenguptaSweep` computes the new side
  `i` with the operations of the `inclusion` tactic, intersects it with the current side, and
  skips the row unless the diagonal entry excludes `0`. Its result contains every zero of `f` in
  the box, by the same argument as for the real operator, point by point
  (`ConvexAnalysis.DyadicInterval.exists_hansenSenguptaSweep_eq_some_of_mulVec_eq`); if every
  side lies strictly inside the rational box, the real operator has a result in the interior of
  the box (`ConvexAnalysis.DyadicInterval.hansenSengupta_eq_some_of_hansenSenguptaSweep_eq_some`),
  and the real-interval theorem applies. `ConvexAnalysis.RatArithExpr.hansenSenguptaBox` works on a
  dyadic box, so its exclusion form fits the bisection test
  `ConvexAnalysis.DyadicInterval.allPieces` of `ConvexAnalysis.IntervalBranchAndBound` as a
  pruning predicate.
* Searches on 2026-12-01 (Mathlib `5a27f5e`): Mathlib has no interval Gauss–Seidel method,
  Hansen–Sengupta operator or interval linear systems; no pull request (any state) matches
  "interval Newton", "Gauss-Seidel", "Gauss Seidel", "Hansen", "Hansen-Sengupta", "Krawczyk" or
  "interval linear system".

## References

* [E. Hansen, S. Sengupta, *Bounding solutions of systems of equations using interval
  analysis*][HansenSengupta1981], BIT 21 (1981), 203–211.
* [R. E. Moore, L. Qi, *A successive interval test for nonlinear systems*][MooreQi1982], SIAM J.
  Numer. Anal. 19 (1982), 845–850.
* [R. E. Moore, R. B. Kearfott, M. J. Cloud, *Introduction to Interval
  Analysis*][MooreKearfottCloud2009], SIAM, 2009, Section 7.5 (the interval Gauss–Seidel method,
  (7.10)) and Section 8.4 (Theorem 8.4).
* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Sections 4.3, 4.4, 5.1 and 5.4. Neumaier credits Theorem 5.1.8 (i), (ii) for the
  Hansen–Sengupta operator to Hansen and Sengupta (1981) and (iii) to Moore and Qi (1982).

## Tags

Hansen–Sengupta operator, interval Gauss–Seidel method, interval Newton method, existence test,
exclusion test, verified computation, computer-assisted proof
-/

@[expose] public section

open Set Function Matrix Inclusion Inclusion.IntervalDyadicReal

namespace ConvexAnalysis

/-! ### Intersections and interval products -/

namespace IntervalArith

section Inter

variable {X Y Z : NonemptyInterval ℝ} {x : ℝ}

/-- **An interval that meets `[a, b]` only inside `(a, b)` lies in `(a, b)`**: if `t` is
order-connected, `s` contains `[a, b]`, and `s ∩ t` is nonempty and lies in `(a, b)`, then
`t ⊆ (a, b)`; otherwise `t` would contain `a` or `b`. -/
theorem subset_Ioo_of_inter_subset_Ioo {s t : Set ℝ} (ht : t.OrdConnected) {a b : ℝ}
    (hs : Icc a b ⊆ s) (hst : s ∩ t ⊆ Ioo a b) (hne : (s ∩ t).Nonempty) : t ⊆ Ioo a b := by
  obtain ⟨z, hz⟩ := hne
  have hzab := hst hz
  have hab : a ≤ b := (hzab.1.trans hzab.2).le
  intro y hy
  constructor
  · by_contra h
    exact lt_irrefl a (hst ⟨hs ⟨le_rfl, hab⟩, ht.out hy hz.2 ⟨not_lt.1 h, hzab.1.le⟩⟩).1
  · by_contra h
    exact lt_irrefl b (hst ⟨hs ⟨hab, le_rfl⟩, ht.out hz.2 hy ⟨hzab.2.le, not_lt.1 h⟩⟩).2

/-- The points of the intersection `X ⊓ Y` in Mathlib's lattice `Interval ℝ`, if it is the
interval `Z`, are the common points of `X` and `Y`. -/
theorem mem_of_inf_eq_coe (h : (X : _root_.Interval ℝ) ⊓ Y = Z) : x ∈ Z ↔ x ∈ X ∧ x ∈ Y := by
  have h' := congrArg (fun I : _root_.Interval ℝ ↦ (I : Set ℝ)) h
  simp only [Interval.coe_inf, Interval.coe_coe] at h'
  exact (Set.ext_iff.1 h' x).symm

/-- A common point of two intervals lies in their intersection in `Interval ℝ`, which is an
interval, not `⊥`. -/
theorem exists_inf_eq_coe (hX : x ∈ X) (hY : x ∈ Y) :
    ∃ Z : NonemptyInterval ℝ, (X : _root_.Interval ℝ) ⊓ Y = Z ∧ x ∈ Z := by
  have hne : (X : _root_.Interval ℝ) ⊓ Y ≠ ⊥ := fun h ↦ by
    have h' := congrArg (fun I : _root_.Interval ℝ ↦ (I : Set ℝ)) h
    simp only [Interval.coe_inf, Interval.coe_coe, Interval.coe_bot] at h'
    exact (Set.eq_empty_iff_forall_notMem.1 h') x ⟨hX, hY⟩
  obtain ⟨Z, hZ⟩ := WithBot.ne_bot_iff_exists.1 hne
  exact ⟨Z, hZ.symm, (mem_of_inf_eq_coe hZ.symm).2 ⟨hX, hY⟩⟩

/-- If the intersection `Z` of `X` and `Y` in `Interval ℝ` lies in the interior of `X`, then it is
all of `Y`: every point of `Y` lies in `Z`. -/
theorem mem_of_inf_eq_coe_of_lt (h : (X : _root_.Interval ℝ) ⊓ Y = Z)
    (hlt : X.fst < Z.fst ∧ Z.snd < X.snd) (hx : x ∈ Y) : x ∈ Z := by
  have ht : (Y : Set ℝ).OrdConnected := by
    rw [NonemptyInterval.coe_def]
    exact ordConnected_Icc
  have hsub := subset_Ioo_of_inter_subset_Ioo (s := (X : Set ℝ)) ht (fun y hy ↦ hy)
    (fun y hy ↦ by
      have hz := (mem_of_inf_eq_coe h).2 hy
      exact ⟨hlt.1.trans_le hz.1, hz.2.trans_lt hlt.2⟩)
    ⟨Z.fst, (mem_of_inf_eq_coe h).1 (fst_mem Z)⟩ hx
  exact (mem_of_inf_eq_coe h).2 ⟨⟨hsub.1.le, hsub.2.le⟩, hx⟩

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
  {b : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ} {X X' : ι → NonemptyInterval ℝ} {l : List ι}

open Classical in
/-- One step of the **Hansen–Sengupta operator** in the row `i`: if `0 ∉ G i i`, the side `X i`
is replaced by its intersection with `x₀ i - (b i + ∑_{j ≠ i} G i j (X j - x₀ j)) / G i i`,
computed in interval arithmetic and intersected in Mathlib's lattice `Interval ℝ`; the result is
`none` if the intersection is empty. If `0 ∈ G i i`, the step leaves the box unchanged. -/
noncomputable def hansenSenguptaStep (G : ι → ι → NonemptyInterval ℝ)
    (b : ι → NonemptyInterval ℝ) (x₀ : ι → ℝ) (X : ι → NonemptyInterval ℝ) (i : ι) :
    Option (ι → NonemptyInterval ℝ) :=
  if h : (0 : ℝ) ∈ G i i then some X
  else Option.map (update X i) (((X i : _root_.Interval ℝ) ⊓ ↑(NonemptyInterval.pure (x₀ i) -
    mul (b i + ∑ j ∈ Finset.univ.erase i, mul (G i j) (X j - NonemptyInterval.pure (x₀ j)))
      (inv (G i i) h)) : _root_.Interval ℝ))

/-- A step of the Hansen–Sengupta operator in a row with `0 ∈ G i i` leaves the box unchanged. -/
theorem hansenSenguptaStep_of_zero_mem {i : ι} (h : (0 : ℝ) ∈ G i i) :
    hansenSenguptaStep G b x₀ X i = some X :=
  dite_eq_left h

/-- A step of the Hansen–Sengupta operator in a row with `0 ∉ G i i` intersects the side. -/
theorem hansenSenguptaStep_of_zero_notMem {i : ι} (h : (0 : ℝ) ∉ G i i) :
    hansenSenguptaStep G b x₀ X i = Option.map (update X i) (((X i : _root_.Interval ℝ) ⊓
      ↑(NonemptyInterval.pure (x₀ i) - mul (b i + ∑ j ∈ Finset.univ.erase i,
        mul (G i j) (X j - NonemptyInterval.pure (x₀ j))) (inv (G i i) h)) : _root_.Interval ℝ)) :=
  dite_eq_right h

/-- The **Hansen–Sengupta operator** `H(x₀, X) = x₀ + Γ(G, -b, X - x₀)` of
[Neumaier, Section 5.1][Neumaier1990], (14) there, with `G` an interval matrix enclosing the
preconditioned slopes `Y A` and `b` an interval vector enclosing `Y f(x₀)`: one sweep of the
interval Gauss–Seidel method ([Neumaier, Section 4.3][Neumaier1990], (15) there;
[Moore–Kearfott–Cloud, Section 7.5][MooreKearfottCloud2009], (7.10) there) through the rows in the
order of the list `l`, each row with `0 ∉ G i i` replacing its side by
`(x₀ i - (b i + ∑_{j ≠ i} G i j (X j - x₀ j)) / G i i) ∩ X i` with the current sides `X j`, and
each row with `0 ∈ G i i` leaving it unchanged. It is `none` if some intersection is empty, which
proves that `f` has no zero in `X` (`ConvexAnalysis.ne_zero_of_hansenSengupta_eq_none`). -/
noncomputable def hansenSengupta (G : ι → ι → NonemptyInterval ℝ) (b : ι → NonemptyInterval ℝ)
    (x₀ : ι → ℝ) (l : List ι) (X : ι → NonemptyInterval ℝ) : Option (ι → NonemptyInterval ℝ) :=
  l.foldlM (hansenSenguptaStep G b x₀) X

/-- The Hansen–Sengupta operator through `i :: l`: the step in the row `i`, then the operator
through `l`. -/
theorem hansenSengupta_cons (i : ι) :
    hansenSengupta G b x₀ (i :: l) X =
      (hansenSenguptaStep G b x₀ X i).bind (hansenSengupta G b x₀ l) :=
  rfl

/-- A step of the Hansen–Sengupta operator changes only the side of its row. -/
theorem hansenSenguptaStep_apply_of_ne {i : ι} (h : hansenSenguptaStep G b x₀ X i = some X')
    {k : ι} (hk : k ≠ i) : X' k = X k := by
  by_cases h0 : (0 : ℝ) ∈ G i i
  · rw [hansenSenguptaStep_of_zero_mem h0, Option.some_inj] at h
    rw [h]
  · rw [hansenSenguptaStep_of_zero_notMem h0] at h
    obtain ⟨Z, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact update_of_ne hk _ _

/-- **Inclusion property of a step**: for a real matrix `B` in `G`, a vector `c` in `b` and a
point `x` of the box `X`, the new coordinate `x₀ i - (c i + ∑_{j ≠ i} B i j (x j - x₀ j)) / B i i`
of the Gauss–Seidel step lies in the interval that the step in a row with `0 ∉ G i i` intersects
with `X i`. -/
theorem gaussSeidelStep_apply_mem {B : Matrix ι ι ℝ} (hB : ∀ i j, B i j ∈ G i j) {c : ι → ℝ}
    (hc : ∀ i, c i ∈ b i) {x : ι → ℝ} (hx : x ∈ box X) (i : ι) (hG : (0 : ℝ) ∉ G i i) :
    gaussSeidelStep B c x₀ x i i ∈ NonemptyInterval.pure (x₀ i) - mul (b i +
      ∑ j ∈ Finset.univ.erase i, mul (G i j) (X j - NonemptyInterval.pure (x₀ j)))
        (inv (G i i) hG) := by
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
    ∃ X', hansenSengupta G b x₀ l X = some X' ∧ x ∈ box X' := by
  induction l generalizing X with
  | nil => exact ⟨X, rfl, hxX⟩
  | cons i l ih =>
    by_cases h0 : (0 : ℝ) ∈ G i i
    · obtain ⟨X', hX', hxX'⟩ := ih hxX
      exact ⟨X', by rw [hansenSengupta_cons, hansenSenguptaStep_of_zero_mem h0, Option.bind_some,
        hX'], hxX'⟩
    have hBi : B i i ≠ 0 := fun h ↦ h0 (h ▸ hB i i)
    have hxi := gaussSeidelStep_apply_mem (x₀ := x₀) hB hc hxX i h0
    rw [gaussSeidelStep_eq_self hBi hx] at hxi
    obtain ⟨Z, hZ, hxZ⟩ := exists_inf_eq_coe (mem_box.1 hxX i) hxi
    have hstep : hansenSenguptaStep G b x₀ X i = some (update X i Z) := by
      rw [hansenSenguptaStep_of_zero_notMem h0, hZ]
      rfl
    obtain ⟨X', hX', hxX'⟩ := ih (X := update X i Z)
      (by simpa using update_mem_box (i := i) hxX hxZ)
    exact ⟨X', by rw [hansenSengupta_cons, hstep, Option.bind_some, hX'], hxX'⟩

/-- **The test skips no row**: if the sweep through the rows of `l`, without repetitions, gives
`X'` with every side `X' k`, `k ∈ l`, in the interior of `X k`, then `0 ∉ G i i` for every row
`i ∈ l`: a skipped row keeps its side. -/
theorem zero_notMem_of_hansenSengupta (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ l X = some X')
    (hlt : ∀ k ∈ l, (X k).fst < (X' k).fst ∧ (X' k).snd < (X k).snd) {i : ι} (hi : i ∈ l) :
    (0 : ℝ) ∉ G i i := by
  induction l generalizing X with
  | nil => cases hi
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [hansenSengupta_cons] at hH
    obtain ⟨Y, hY, hrest⟩ := Option.bind_eq_some_iff.1 hH
    rcases List.mem_cons.1 hi with rfl | hi
    · intro h0
      rw [hansenSenguptaStep_of_zero_mem h0, Option.some_inj] at hY
      subst hY
      have hX'i := foldlM_apply_of_notMem
        (fun _ _ _ h _ hk ↦ hansenSenguptaStep_apply_of_ne h hk) hrest hl.1
      have h := hlt i List.mem_cons_self
      rw [hX'i] at h
      exact lt_irrefl _ h.1
    · refine ih hl.2 hrest (fun k hk ↦ ?_) hi
      rw [hansenSenguptaStep_apply_of_ne hY fun h ↦ hl.1 (h ▸ hk)]
      exact hlt k (List.mem_cons_of_mem _ hk)

/-- **The point sweep stays in the Hansen–Sengupta operator**: let `B` be a real matrix in `G`
and `c` a vector in `b`, and let the sweep through the rows of `l`, without repetitions, give
`X'` with every side `X' k`, `k ∈ l`, in the interior of `X k`. Then for every point `x` of the
box `X`, the real Gauss–Seidel sweep of `B (x - x₀) = -c` from `x` ends in the box `X'`. The new
coordinate of each step lies in the interval that the step intersects with `X i`, and that
interval lies in `X i` because the intersection lies in its interior. -/
theorem gaussSeidelSweep_mem_of_hansenSengupta {B : Matrix ι ι ℝ} (hB : ∀ i j, B i j ∈ G i j)
    {c : ι → ℝ} (hc : ∀ i, c i ∈ b i) (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ l X = some X')
    (hlt : ∀ k ∈ l, (X k).fst < (X' k).fst ∧ (X' k).snd < (X k).snd) {x : ι → ℝ}
    (hx : x ∈ box X) : gaussSeidelSweep B c x₀ l x ∈ box X' := by
  induction l generalizing X x with
  | nil =>
    cases hH
    exact hx
  | cons i l ih =>
    have h0 := zero_notMem_of_hansenSengupta hl hH hlt List.mem_cons_self
    rw [List.nodup_cons] at hl
    rw [hansenSengupta_cons, hansenSenguptaStep_of_zero_notMem h0] at hH
    obtain ⟨Y, hY, hrest⟩ := Option.bind_eq_some_iff.1 hH
    obtain ⟨Z, hZ, rfl⟩ := Option.map_eq_some_iff.1 hY
    have hX'i : X' i = Z := by
      rw [foldlM_apply_of_notMem (fun _ _ _ h _ hk ↦ hansenSenguptaStep_apply_of_ne h hk)
        hrest hl.1, update_self]
    have hi := hlt i List.mem_cons_self
    rw [hX'i] at hi
    have hq := mem_of_inf_eq_coe_of_lt hZ hi
      (gaussSeidelStep_apply_mem (x₀ := x₀) hB hc hx i h0)
    rw [gaussSeidelSweep_cons]
    refine ih hl.2 hrest (fun k hk ↦ ?_) ?_
    · have hki : k ≠ i := fun h ↦ hl.1 (h ▸ hk)
      rw [update_of_ne hki]
      exact hlt k (List.mem_cons_of_mem _ hk)
    · simpa only [gaussSeidelStep, update_self] using update_mem_box (i := i) hx hq

/-- Under the Hansen–Sengupta test, the point sweep maps the box `X` into its interior. -/
private theorem gaussSeidelSweep_lt_of_hansenSengupta {B : Matrix ι ι ℝ}
    (hB : ∀ i j, B i j ∈ G i j) {c : ι → ℝ} (hc : ∀ i, c i ∈ b i) (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) :
    ∀ x ∈ Icc (fun i ↦ (X i).fst) (fun i ↦ (X i).snd), ∀ i,
      (X i).fst < gaussSeidelSweep B c x₀ l x i ∧ gaussSeidelSweep B c x₀ l x i < (X i).snd := by
  intro x hx i
  have h := mem_box.1 (gaussSeidelSweep_mem_of_hansenSengupta hB hc hl hH (fun k _ ↦ hX' k) hx) i
  exact ⟨(hX' i).1.trans_le h.1, h.2.trans_lt (hX' i).2⟩

/-- **The Hansen–Sengupta test certifies regularity**: if the sweep through the rows of `l`,
without repetitions, gives `X'` with every side `X' i` in the interior of `X i`, then every real
matrix `B` in the interval matrix `G` is invertible. [Neumaier, Theorem 4.4.5 (ii)][Neumaier1990]
shows, for the natural order of the rows, that `G` is even an H-matrix; that theorem rests on his
Theorem 4.3.9 and is not formalized (`ConvexAnalysis.IntervalGaussSeidel` has the operator `Γ`
and the fixed point inverse). -/
theorem isUnit_of_hansenSengupta (hl : l.Nodup) (hH : hansenSengupta G b x₀ l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) {B : Matrix ι ι ℝ}
    (hB : ∀ i j, B i j ∈ G i j) : IsUnit B :=
  isUnit_of_gaussSeidelSweep (c := fun i ↦ (b i).fst) (x₀ := x₀) (fun i ↦ (X i).fst_le_snd)
    (fun i hi h ↦ zero_notMem_of_hansenSengupta hl hH (fun k _ ↦ hX' k) hi (h ▸ hB i i))
    (gaussSeidelSweep_lt_of_hansenSengupta hB (fun i ↦ fst_mem (b i)) hl hH hX')

/-- **The Hansen–Sengupta operator encloses the solution set**: under the Hansen–Sengupta test
(as in `ConvexAnalysis.isUnit_of_hansenSengupta`), the solution of `B (x - x₀) = -c` for a real
matrix `B` in `G` and a vector `c` in `b` lies in `X'`. Compare
[Neumaier, Theorem 4.4.5 (ii)][Neumaier1990], `A^F b ⊆ int x`. -/
theorem mem_box_of_hansenSengupta_of_mulVec_eq (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) {B : Matrix ι ι ℝ}
    (hB : ∀ i j, B i j ∈ G i j) {c : ι → ℝ} (hc : ∀ i, c i ∈ b i) {x : ι → ℝ}
    (hx : B *ᵥ (x - x₀) = -c) : x ∈ box X' := by
  have hBl : ∀ i ∈ l, B i i ≠ 0 := fun i hi h ↦
    zero_notMem_of_hansenSengupta hl hH (fun k _ ↦ hX' k) hi (h ▸ hB i i)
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
    ∃ X', hansenSengupta G b x₀ l X = some X' ∧ x ∈ box X' := by
  obtain ⟨A, hA, h⟩ := isSlopeEnclosureAt_iff.1 h𝒜 x hx
  exact exists_hansenSengupta_eq_some_of_mulVec_eq (hG𝒜 A hA) hb (mul_mulVec_sub_eq h hfx) l hx

/-- **The Hansen–Sengupta exclusion test** ([Neumaier, Theorem 5.1.8 (ii)][Neumaier1990],
[Neumaier, Corollary 5.4.3 (ii)][Neumaier1990]): with the enclosures of
`ConvexAnalysis.mem_hansenSengupta_of_eq_zero`, if some intersection of the sweep is empty,
then `f` has no zero in `X`. -/
theorem ne_zero_of_hansenSengupta_eq_none {𝒜 : Set (Matrix ι ι ℝ)}
    (h𝒜 : IsSlopeEnclosureAt 𝒜 f x₀ (box X)) (hG𝒜 : ∀ A ∈ 𝒜, ∀ i j, (Y * A) i j ∈ G i j)
    (hb : ∀ i, (Y *ᵥ f x₀) i ∈ b i) (hH : hansenSengupta G b x₀ l X = none) {x : ι → ℝ}
    (hx : x ∈ box X) : f x ≠ 0 := fun hfx ↦ by
  obtain ⟨X', hX', -⟩ := mem_hansenSengupta_of_eq_zero h𝒜 hG𝒜 hb l hx hfx
  rw [hH] at hX'
  cases hX'

/-- **The Hansen–Sengupta existence test with slopes at `x₀`**
([Neumaier, Corollary 5.4.3 (iii)][Neumaier1990]): let the interval matrix `M` enclose the slopes
of the continuous map `f` at `x₀` on the box `X`, let `G` enclose the matrices `Y A` for all `A`
with entries in `M`, let `b` enclose `Y f(x₀)`, and let the Hansen–Sengupta operator through the
rows of `l`, without repetitions, give `X'` with every side `X' i` in the interior of `X i`. Then
`f` has a zero in `X'`. Every matrix with entries in `M` is invertible
(`ConvexAnalysis.isUnit_of_hansenSengupta`), the interval Newton set lies in `X'`, and the
interval Newton test `ConvexAnalysis.exists_eq_zero_of_intervalNewton_subset` gives the zero.
Neither `x₀ ∈ X` nor uniqueness is claimed; with slopes between all points of `X`, the zero is
unique (`ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta`). -/
theorem exists_eq_zero_of_hansenSengupta {M : ι → ι → NonemptyInterval ℝ}
    (hf : ContinuousOn f (box X))
    (h𝒜 : IsSlopeEnclosureAt {A | ∀ k j, A k j ∈ M k j} f x₀ (box X))
    (hGM : ∀ A : Matrix ι ι ℝ, (∀ k j, A k j ∈ M k j) → ∀ i j, (Y * A) i j ∈ G i j)
    (hb : ∀ i, (Y *ᵥ f x₀) i ∈ b i) (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) :
    ∃ x ∈ box X', f x = 0 := by
  have hunit : ∀ A ∈ {A : Matrix ι ι ℝ | ∀ k j, A k j ∈ M k j}, IsUnit A :=
    fun A hA ↦ isUnit_of_mul_isUnit_right (isUnit_of_hansenSengupta hl hH hX' (hGM A hA))
  have hN : intervalNewton f {A | ∀ k j, A k j ∈ M k j} x₀ ⊆ box X := by
    intro z hz
    obtain ⟨A, hA, hAz⟩ := mem_intervalNewton.1 hz
    have hz' : (Y * A) *ᵥ (z - x₀) = -(Y *ᵥ f x₀) := by
      rw [← mulVec_mulVec, ← neg_sub x₀ z, mulVec_neg, hAz, mulVec_neg]
    exact box_mono (fun i ↦ NonemptyInterval.le_def.2 ⟨(hX' i).1.le, (hX' i).2.le⟩)
      (mem_box_of_hansenSengupta_of_mulVec_eq hl hH hX' (hGM A hA) hb hz')
  obtain ⟨x, hx, hfx⟩ := exists_eq_zero_of_intervalNewton_subset (fun i ↦ (X i).fst_le_snd) hf
    (isCompact_matrixBox (Matrix.of M)) (convex_matrixBox (Matrix.of M)) hunit h𝒜 hN
  obtain ⟨X'', hX'', hxX''⟩ := mem_hansenSengupta_of_eq_zero h𝒜 (fun A hA ↦ hGM A hA) hb l hx hfx
  rw [hH, Option.some_inj] at hX''
  exact ⟨x, hX'' ▸ hxX'', hfx⟩

/-- **The Hansen–Sengupta existence test** ([Neumaier, Theorem 5.1.8 (iii)][Neumaier1990], due
to [Moore–Qi][MooreQi1982]; compare [Moore–Kearfott–Cloud, Theorem 8.4][MooreKearfottCloud2009]):
let the interval matrix `M` enclose the slopes of `f` on the box `X`, let `G` enclose the matrices
`Y A` for all `A` with entries in `M` (for example the interval products `∑ k, Yᵢₖ Mₖⱼ`,
`ConvexAnalysis.IntervalArith.mul_apply_mem_sum_mul_pure`), let `x₀ ∈ X`, let `b` enclose
`Y f(x₀)`, and let the Hansen–Sengupta operator through the rows of `l`, without repetitions, give
`X'` with every side `X' i` in the interior of `X i`. Then `f` has exactly one zero in `X`, and it
lies in `X'` (`ConvexAnalysis.exists_eq_zero_of_hansenSengupta`). No regularity and no continuity
is assumed: every matrix with entries in `M` is invertible
(`ConvexAnalysis.isUnit_of_hansenSengupta`), and `f` is continuous since its slopes are bounded
(`ConvexAnalysis.IsSlopeEnclosure.continuousOn`). Neumaier assumes a Lipschitz matrix,
`x₀ ∈ interior X` and the natural order of the rows. -/
theorem existsUnique_eq_zero_of_hansenSengupta {M : ι → ι → NonemptyInterval ℝ}
    (h𝒜 : IsSlopeEnclosure {A | ∀ k j, A k j ∈ M k j} f (box X))
    (hGM : ∀ A : Matrix ι ι ℝ, (∀ k j, A k j ∈ M k j) → ∀ i j, (Y * A) i j ∈ G i j)
    (hx₀ : x₀ ∈ box X) (hb : ∀ i, (Y *ᵥ f x₀) i ∈ b i) (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) :
    ∃! x, x ∈ box X ∧ f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := exists_eq_zero_of_hansenSengupta
    (h𝒜.continuousOn (isCompact_matrixBox (Matrix.of M))) (h𝒜.isSlopeEnclosureAt hx₀) hGM hb hl
    hH hX'
  have hxX : x ∈ box X :=
    box_mono (fun i ↦ NonemptyInterval.le_def.2 ⟨(hX' i).1.le, (hX' i).2.le⟩) hx
  exact ⟨x, ⟨hxX, hfx⟩, fun y hy ↦ h𝒜.injOn (fun A hA ↦ isUnit_of_mul_isUnit_right
    (isUnit_of_hansenSengupta hl hH hX' (hGM A hA))) hy.1 hxX (hy.2.trans hfx.symm)⟩

/-- **The Hansen–Sengupta test with automatic derivatives**: for a system `F : ι → ArithExpr ι`
with rounded evaluations `M k j` of the partial derivatives `ArithExpr.pderiv j (F k)` on the box
`X` (as in `ConvexAnalysis.existsUnique_eq_zero_of_intervalKrawczyk_pderiv`), an enclosure `G` of
the matrices `Y A` with entries of `A` in `M`, a point `x₀ ∈ X`, an enclosure `b` of `Y F(x₀)`,
and a sweep through the rows of `l` without repetitions whose result `X'` lies in the interior of
`X`, side by side, the system `F x = 0` has exactly one solution in `X`. This is
`ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta` with the slope enclosure
`ConvexAnalysis.isSlopeEnclosure_of_isRoundedEval_pderiv`; the dyadic test
`ConvexAnalysis.RatArithExpr.hansenSenguptaTest` computes all inputs. -/
theorem existsUnique_eq_zero_of_hansenSengupta_pderiv {F : ι → ArithExpr ι}
    {M : ι → ι → NonemptyInterval ℝ}
    (hM : ∀ k j, ArithExpr.IsRoundedEval X (ArithExpr.pderiv j (F k)) (M k j))
    (hGM : ∀ A : Matrix ι ι ℝ, (∀ k j, A k j ∈ M k j) → ∀ i j, (Y * A) i j ∈ G i j)
    (hx₀ : x₀ ∈ box X) (hb : ∀ i, (Y *ᵥ fun k ↦ (F k).eval x₀) i ∈ b i) (hl : l.Nodup)
    (hH : hansenSengupta G b x₀ l X = some X')
    (hX' : ∀ i, (X i).fst < (X' i).fst ∧ (X' i).snd < (X i).snd) :
    ∃! x, x ∈ box X ∧ (fun k ↦ (F k).eval x) = 0 :=
  existsUnique_eq_zero_of_hansenSengupta (isSlopeEnclosure_of_isRoundedEval_pderiv hM) hGM hx₀ hb
    hl hH hX'

end HansenSengupta

/-! ### The Hansen–Sengupta operator computed with dyadic intervals -/

namespace DyadicInterval

variable {n : ℕ}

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

/-- `isWithin I a b`: the interval `I` of the `inclusion` tactic is bounded, and its dyadic
endpoints lie between the rationals `a` and `b`. -/
def isWithin (I : Inclusion.Interval Dyadic) (a b : ℚ) : Bool :=
  match I with
  | ⟨some l, some u⟩ => decide (a ≤ l.toRat ∧ u.toRat ≤ b)
  | _ => false

/-- The points of an interval `I` with `isWithin I a b` lie in `[a, b]`. -/
theorem mem_Icc_of_isWithin {I : Inclusion.Interval Dyadic} {a b : ℚ}
    (h : isWithin I a b = true) {x : ℝ} (hx : x ∈ I) : x ∈ Icc (a : ℝ) b := by
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hx
  rcases I with ⟨_ | l, _ | u⟩ <;> simp only [isWithin, Bool.false_eq_true] at h
  rw [decide_eq_true_eq] at h
  have hl := hx.1 l rfl
  have hu := hx.2 u rfl
  simp only [Dyadic.toReal] at hl hu
  exact ⟨(Rat.cast_le.2 h.1).trans hl, hu.trans (Rat.cast_le.2 h.2)⟩

/-- The dyadic box `ConvexAnalysis.DyadicInterval.ofRat a b prec` around `[a, b]` is never
strictly inside `(a, b)`: its lower endpoint is at most `a`. -/
theorem isInside_toInterval_ofRat (a b : ℚ) (prec : ℕ) :
    isInside (toInterval (ofRat a b prec)) a b = false := by
  simp only [isInside, toInterval, ofRat, decide_eq_false_iff_not, not_and, not_lt]
  intro h
  exact absurd (Rat.toRat_toDyadic_le (x := a) (prec := prec)) (not_le.2 h)

/-- The real points of an interval of the `inclusion` tactic form an order-connected set. -/
theorem ordConnected_setOf_mem (I : Inclusion.Interval Dyadic) :
    {y : ℝ | y ∈ I}.OrdConnected :=
  ⟨fun a ha b hb y hy ↦ by
    simp only [mem_ofPred_eq, mem_iff_mem_map, Interval.mem_map_iff] at ha hb ⊢
    exact ⟨fun l hl ↦ (ha.1 l hl).trans hy.1, fun u hu ↦ hy.2.trans (hb.2 u hu)⟩⟩

/-- The real points of Mathlib's intersection `Inclusion.Interval.inter I J` are the common
points of `I` and `J`. -/
theorem mem_inter_iff {I J : Inclusion.Interval Dyadic} {x : ℝ} :
    x ∈ I.inter J ↔ x ∈ I ∧ x ∈ J := by
  simp only [mem_iff_mem_map]
  change x ∈ (I.inter J).map Dyadic.toRealOrderEmbedding ↔
    x ∈ I.map Dyadic.toRealOrderEmbedding ∧ x ∈ J.map Dyadic.toRealOrderEmbedding
  rw [Interval.map_inter]
  simp only [Interval.mem_def, Interval.inter, max_le_iff, le_min_iff]
  tauto

/-- The **intersection** of two intervals of the `inclusion` tactic: Mathlib's
`Inclusion.Interval.inter I J`, or `none` if it is bounded with its upper endpoint below its
lower one, that is, empty. -/
def inter (I J : Inclusion.Interval Dyadic) : Option (Inclusion.Interval Dyadic) :=
  match I.inter J with
  | ⟨some l, some u⟩ => if u < l then none else some ⟨some l, some u⟩
  | K => some K

/-- A nonempty intersection is Mathlib's `Inclusion.Interval.inter`. -/
theorem eq_inter_of_inter_eq_some {I J K : Inclusion.Interval Dyadic} (h : inter I J = some K) :
    K = I.inter J := by
  unfold inter at h
  split at h
  · rename_i l u hlu
    split_ifs at h
    rw [hlu]
    exact (Option.some_inj.1 h).symm
  · exact (Option.some_inj.1 h).symm

/-- A common point of `I` and `J` shows that their intersection is not empty. -/
theorem inter_eq_some_of_mem {I J : Inclusion.Interval Dyadic} {x : ℝ} (hI : x ∈ I)
    (hJ : x ∈ J) : inter I J = some (I.inter J) := by
  have hx := mem_inter_iff.2 ⟨hI, hJ⟩
  unfold inter
  split
  · rename_i l u hlu
    rw [hlu] at hx ⊢
    rw [mem_iff_mem_map, Interval.mem_map_iff] at hx
    have hle : Dyadic.toReal l ≤ Dyadic.toReal u := (hx.1 l rfl).trans (hx.2 u rfl)
    rw [ite_eq_right (not_lt.2 (Dyadic.toReal_le_toReal.1 hle))]
  · rfl

/-- A nonempty intersection has a real point. -/
theorem exists_mem_of_inter_eq_some {I J K : Inclusion.Interval Dyadic}
    (h : inter I J = some K) : ∃ x : ℝ, x ∈ K := by
  rw [eq_inter_of_inter_eq_some h]
  unfold inter at h
  split at h
  · rename_i l u hlu
    split_ifs at h with hul
    rw [hlu]
    refine ⟨Dyadic.toReal l, mem_iff_mem_map.2 ((Interval.mem_map_iff _).2
      ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩)⟩ <;> cases ha
    · exact le_rfl
    · exact Dyadic.toReal_le_toReal.2 (not_lt.1 hul)
  · rcases hK : I.inter J with ⟨_ | l, _ | u⟩
    · exact ⟨0, mem_iff_mem_map.2 ((Interval.mem_map_iff _).2
        ⟨(fun a ha ↦ by cases ha), (fun a ha ↦ by cases ha)⟩)⟩
    · exact ⟨Dyadic.toReal u, mem_iff_mem_map.2 ((Interval.mem_map_iff _).2
        ⟨(fun a ha ↦ by cases ha), (fun a ha ↦ by cases ha; exact le_rfl)⟩)⟩
    · exact ⟨Dyadic.toReal l, mem_iff_mem_map.2 ((Interval.mem_map_iff _).2
        ⟨(fun a ha ↦ by cases ha; exact le_rfl), (fun a ha ↦ by cases ha)⟩)⟩
    · rename_i hne
      exact absurd hK (hne l u)

/-- The new side `x₀ i - (b i + ∑_{j ≠ i} G i j (X j - x₀ j)) / G i i` of the Hansen–Sengupta
step in the row `i`, computed with the intervals of the `inclusion` tactic: the rational point
`x₀` is enclosed by `Inclusion.IntervalDyadicReal.rat`, products are rounded outward to multiples
of `2⁻ᵖʳᵉᶜ`, and the inverse is `Inclusion.IntervalDyadicReal.inv`. It encloses the interval of
`ConvexAnalysis.hansenSenguptaStep`
(`ConvexAnalysis.DyadicInterval.forall_mem_hansenSenguptaSide`). -/
def hansenSenguptaSide (prec : ℕ) (G : Fin n → Fin n → Inclusion.Interval Dyadic)
    (b : Fin n → Inclusion.Interval Dyadic) (x₀ : Fin n → ℚ)
    (X : Fin n → Inclusion.Interval Dyadic) (i : Fin n) : Inclusion.Interval Dyadic :=
  (rat (x₀ i) prec).sub (roundOut (((b i).add (DyadicInterval.sum fun j ↦
    if j = i then Interval.singleton 0
    else roundOut ((G i j).mul ((X j).sub (rat (x₀ j) prec))) prec)).mul
      (IntervalDyadicReal.inv (G i i) prec)) prec)

/-- One step of the **Hansen–Sengupta operator in dyadic arithmetic** in the row `i`: if the
diagonal entry `G i i` excludes `0`, the side `X i` is replaced by its intersection with the new
side `ConvexAnalysis.DyadicInterval.hansenSenguptaSide`, and the step is `none` if the
intersection is empty; otherwise the box is left unchanged. -/
def hansenSenguptaStep (prec : ℕ) (G : Fin n → Fin n → Inclusion.Interval Dyadic)
    (b : Fin n → Inclusion.Interval Dyadic) (x₀ : Fin n → ℚ)
    (X : Fin n → Inclusion.Interval Dyadic) (i : Fin n) :
    Option (Fin n → Inclusion.Interval Dyadic) :=
  if excludesZero (G i i) then
    (inter (X i) (hansenSenguptaSide prec G b x₀ X i)).map fun Z k ↦ if k = i then Z else X k
  else some X

/-- The **Hansen–Sengupta sweep** in dyadic arithmetic through the rows of `l`: the steps
`ConvexAnalysis.DyadicInterval.hansenSenguptaStep` one after the other; `none` if some
intersection is empty, which excludes the zeros
(`ConvexAnalysis.RatArithExpr.exists_ne_zero_of_hansenSenguptaBox_eq_none`). -/
def hansenSenguptaSweep (prec : ℕ) (G : Fin n → Fin n → Inclusion.Interval Dyadic)
    (b : Fin n → Inclusion.Interval Dyadic) (x₀ : Fin n → ℚ) (l : List (Fin n))
    (X : Fin n → Inclusion.Interval Dyadic) : Option (Fin n → Inclusion.Interval Dyadic) :=
  l.foldlM (hansenSenguptaStep prec G b x₀) X

variable {prec : ℕ} {G : Fin n → Fin n → Inclusion.Interval Dyadic}
  {b : Fin n → Inclusion.Interval Dyadic} {x₀ : Fin n → ℚ}
  {X X' : Fin n → Inclusion.Interval Dyadic}

/-- The dyadic sweep through `i :: l`: the step in the row `i`, then the sweep through `l`. -/
theorem hansenSenguptaSweep_cons (i : Fin n) (l : List (Fin n)) :
    hansenSenguptaSweep prec G b x₀ (i :: l) X =
      (hansenSenguptaStep prec G b x₀ X i).bind (hansenSenguptaSweep prec G b x₀ l) :=
  rfl

/-- A step of the dyadic sweep changes only the side of its row. -/
theorem hansenSenguptaStep_apply_of_ne {i : Fin n}
    (h : hansenSenguptaStep prec G b x₀ X i = some X') {k : Fin n} (hk : k ≠ i) : X' k = X k := by
  unfold hansenSenguptaStep at h
  split_ifs at h
  · obtain ⟨Z, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [hk]
  · rw [Option.some_inj] at h
    rw [h]

/-- Interval inverses, compared with `Inclusion.IntervalDyadicReal.inv`. -/
theorem forall_mem_inv {R : NonemptyInterval ℝ} (h : (0 : ℝ) ∉ R)
    {I : Inclusion.Interval Dyadic} (hRI : ∀ y ∈ R, y ∈ I) (prec : ℕ) :
    ∀ y ∈ IntervalArith.inv R h, y ∈ IntervalDyadicReal.inv I prec := by
  intro y hy
  rw [← SetLike.mem_coe, IntervalArith.coe_inv] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact IntervalDyadicReal.inv_mem (hRI r hr) prec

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
`br i` and `S j` lie in the dyadic intervals `G i j`, `b i` and `X j`, and `0 ∉ Gr i i`, then the
interval that the real step `ConvexAnalysis.hansenSenguptaStep` intersects with `S i` lies in
`ConvexAnalysis.DyadicInterval.hansenSenguptaSide`. -/
theorem forall_mem_hansenSenguptaSide {Gr : Fin n → Fin n → NonemptyInterval ℝ}
    {br S : Fin n → NonemptyInterval ℝ} (hG : ∀ i j, ∀ y ∈ Gr i j, y ∈ G i j)
    (hb : ∀ i, ∀ y ∈ br i, y ∈ b i) (hSX : ∀ j, ∀ y ∈ S j, y ∈ X j) (i : Fin n)
    (hG0 : (0 : ℝ) ∉ Gr i i) :
    ∀ y ∈ NonemptyInterval.pure ((x₀ i : ℚ) : ℝ) - IntervalArith.mul (br i +
      ∑ j ∈ Finset.univ.erase i, IntervalArith.mul (Gr i j)
        (S j - NonemptyInterval.pure ((x₀ j : ℚ) : ℝ))) (IntervalArith.inv (Gr i i) hG0),
      y ∈ hansenSenguptaSide prec G b x₀ X i :=
  forall_mem_sub (forall_mem_pure prec) (forall_mem_roundOut_mul prec (forall_mem_add (hb i)
    (forall_mem_sum_erase i fun j _ ↦ forall_mem_roundOut_mul prec (hG i j)
      (forall_mem_sub (hSX j) (forall_mem_pure prec)))) (forall_mem_inv hG0 (hG i i) prec))

/-- **The point step lies in the dyadic side**: for a real matrix `B` and a vector `c` whose
entries lie in the dyadic `G` and `b`, a point `x` of the dyadic box `X` and a row with
`B i i ≠ 0`, the new coordinate of the real Gauss–Seidel step for `B (x - x₀) = -c` lies in the
dyadic side `ConvexAnalysis.DyadicInterval.hansenSenguptaSide`. -/
theorem gaussSeidelStep_apply_mem_hansenSenguptaSide {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, B i j ∈ G i j) {c : Fin n → ℝ} (hc : ∀ i, c i ∈ b i) {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ X j) (i : Fin n) (hBi : B i i ≠ 0) :
    gaussSeidelStep B c (fun j ↦ (x₀ j : ℝ)) x i i ∈ hansenSenguptaSide prec G b x₀ X i := by
  have h0 : (0 : ℝ) ∉ NonemptyInterval.pure (B i i) := fun h ↦
    hBi (NonemptyInterval.mem_pure.1 h).symm
  exact forall_mem_hansenSenguptaSide (Gr := fun i j ↦ NonemptyInterval.pure (B i j))
    (br := fun i ↦ NonemptyInterval.pure (c i)) (S := fun j ↦ NonemptyInterval.pure (x j))
    (fun i j y hy ↦ NonemptyInterval.mem_pure.1 hy ▸ hB i j)
    (fun i y hy ↦ NonemptyInterval.mem_pure.1 hy ▸ hc i)
    (fun j y hy ↦ NonemptyInterval.mem_pure.1 hy ▸ hx j) i h0 _
    (gaussSeidelStep_apply_mem (x₀ := fun j ↦ ((x₀ j : ℚ) : ℝ))
      (G := fun i j ↦ NonemptyInterval.pure (B i j))
      (b := fun i ↦ NonemptyInterval.pure (c i)) (X := fun j ↦ NonemptyInterval.pure (x j))
      (fun i j ↦ NonemptyInterval.mem_pure_self _) (fun i ↦ NonemptyInterval.mem_pure_self _)
      (IntervalArith.mem_box.2 fun j ↦ NonemptyInterval.mem_pure_self _) i h0)

/-- **The dyadic sweep contains the solutions**: if `B (x - x₀) = -c` for a real matrix `B` and
a vector `c` whose entries lie in the dyadic `G` and `b`, and `x` lies in the dyadic box `X`,
then the dyadic sweep through the rows of `l` is not `none`, and its result contains `x`. This is
the dyadic form of `ConvexAnalysis.exists_hansenSengupta_eq_some_of_mulVec_eq`. -/
theorem exists_hansenSenguptaSweep_eq_some_of_mulVec_eq {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, B i j ∈ G i j) {c : Fin n → ℝ} (hc : ∀ i, c i ∈ b i) {x : Fin n → ℝ}
    (hx : B *ᵥ (x - fun j ↦ (x₀ j : ℝ)) = -c) (l : List (Fin n)) (hxX : ∀ j, x j ∈ X j) :
    ∃ X', hansenSenguptaSweep prec G b x₀ l X = some X' ∧ ∀ j, x j ∈ X' j := by
  induction l generalizing X with
  | nil => exact ⟨X, rfl, hxX⟩
  | cons i l ih =>
    have hstep : ∃ X₁, hansenSenguptaStep prec G b x₀ X i = some X₁ ∧ ∀ j, x j ∈ X₁ j := by
      by_cases hz : excludesZero (G i i) = true
      · have hBi : B i i ≠ 0 := ne_zero_of_excludesZero hz (hB i i)
        have hxi := gaussSeidelStep_apply_mem_hansenSenguptaSide (prec := prec) (x₀ := x₀) hB hc
          hxX i hBi
        rw [gaussSeidelStep_eq_self hBi hx] at hxi
        refine ⟨_, by rw [hansenSenguptaStep, ite_eq_left hz,
          inter_eq_some_of_mem (hxX i) hxi]; rfl, fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj
          simpa using mem_inter_iff.2 ⟨hxX j, hxi⟩
        · simpa [hj] using hxX j
      · exact ⟨X, by rw [hansenSenguptaStep, ite_eq_right hz], hxX⟩
    obtain ⟨X₁, hX₁, hxX₁⟩ := hstep
    obtain ⟨X', hX', hxX'⟩ := ih hxX₁
    exact ⟨X', by rw [hansenSenguptaSweep_cons, hX₁, Option.bind_some, hX'], hxX'⟩

/-- **A dyadic sweep inside the box gives a real sweep inside the box**: let the real interval
matrix `Gr` and vector `br` lie in the dyadic `G` and `b`, point by point, let the real box `S`
lie in the dyadic box `X`, and let the sides `S k`, `k ∈ l`, be `[lo k, hi k]`. If the dyadic
sweep through the rows of `l`, without repetitions, gives `X'` with every side `X' k`, `k ∈ l`,
strictly inside `(lo k, hi k)`, then the real Hansen–Sengupta operator
`ConvexAnalysis.hansenSengupta` with `Gr` and `br` is not empty, and its sides `k ∈ l` lie in the
open intervals `(lo k, hi k)`. The new dyadic side of each row lies in `(lo k, hi k)` itself,
since its intersection with the side, which contains `[lo k, hi k]`, does
(`ConvexAnalysis.IntervalArith.subset_Ioo_of_inter_subset_Ioo`). -/
theorem hansenSengupta_eq_some_of_hansenSenguptaSweep_eq_some {lo hi : Fin n → ℚ}
    {Gr : Fin n → Fin n → NonemptyInterval ℝ} {br : Fin n → NonemptyInterval ℝ}
    (hG : ∀ i j, ∀ y ∈ Gr i j, y ∈ G i j) (hb : ∀ i, ∀ y ∈ br i, y ∈ b i) {l : List (Fin n)}
    (hl : l.Nodup) {S : Fin n → NonemptyInterval ℝ} (hSX : ∀ j, ∀ y ∈ S j, y ∈ X j)
    (hS : ∀ k ∈ l, (S k).fst = lo k ∧ (S k).snd = hi k)
    (h : hansenSenguptaSweep prec G b x₀ l X = some X')
    (hin : ∀ k ∈ l, isInside (X' k) (lo k) (hi k) = true) :
    ∃ S', hansenSengupta Gr br (fun j ↦ (x₀ j : ℝ)) l S = some S' ∧
      ∀ k ∈ l, (lo k : ℝ) < (S' k).fst ∧ (S' k).snd < hi k := by
  induction l generalizing S X with
  | nil => exact ⟨S, rfl, by simp⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨X₁, hX₁, hrest⟩ := Option.bind_eq_some_iff.1 h
    have hX'i : X' i = X₁ i := foldlM_apply_of_notMem
      (fun _ _ _ h _ hk ↦ hansenSenguptaStep_apply_of_ne h hk) hrest hl.1
    have hini := hin i List.mem_cons_self
    have hSi := hS i List.mem_cons_self
    by_cases hz : excludesZero (G i i) = true
    swap
    · rw [hansenSenguptaStep, ite_eq_right hz, Option.some_inj] at hX₁
      subst hX₁
      have h' := mem_Ioo_of_isInside (hX'i ▸ hini) (hSX i _ (IntervalArith.fst_mem (S i)))
      rw [hSi.1] at h'
      exact absurd h'.1 (lt_irrefl _)
    have h0 : (0 : ℝ) ∉ Gr i i := fun h0 ↦ ne_zero_of_excludesZero hz (hG i i 0 h0) rfl
    rw [hansenSenguptaStep, ite_eq_left hz] at hX₁
    obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.1 hX₁
    set Qr := NonemptyInterval.pure ((x₀ i : ℚ) : ℝ) - IntervalArith.mul (br i +
      ∑ j ∈ Finset.univ.erase i, IntervalArith.mul (Gr i j)
        (S j - NonemptyInterval.pure ((x₀ j : ℚ) : ℝ))) (IntervalArith.inv (Gr i i) h0)
      with hQr
    have hQ := forall_mem_hansenSenguptaSide (prec := prec) (x₀ := x₀) hG hb hSX i h0
    have hKi : X' i = K := by simp [hX'i]
    have hKX : ∀ y : ℝ, y ∈ K ↔ y ∈ X i ∧ y ∈ hansenSenguptaSide prec G b x₀ X i := fun y ↦ by
      rw [eq_inter_of_inter_eq_some hK, mem_inter_iff]
    have hD : {y : ℝ | y ∈ hansenSenguptaSide prec G b x₀ X i} ⊆ Ioo (lo i : ℝ) (hi i) := by
      refine IntervalArith.subset_Ioo_of_inter_subset_Ioo (s := {y : ℝ | y ∈ X i})
        (ordConnected_setOf_mem _) (fun y hy ↦ hSX i y ?_)
        (fun y hy ↦ mem_Ioo_of_isInside (hKi ▸ hini) ((hKX y).2 hy)) ?_
      · rw [NonemptyInterval.mem_def, hSi.1, hSi.2]
        exact hy
      · obtain ⟨y, hy⟩ := exists_mem_of_inter_eq_some hK
        exact ⟨y, (hKX y).1 hy⟩
    have hIoo : ∀ y ∈ Qr, y ∈ Ioo (lo i : ℝ) (hi i) := fun y hy ↦ hD (hQ y hy)
    have hle : Qr ≤ S i := by
      rw [NonemptyInterval.le_def, hSi.1, hSi.2]
      exact ⟨(hIoo _ (IntervalArith.fst_mem _)).1.le, (hIoo _ (IntervalArith.snd_mem _)).2.le⟩
    have hstep : ConvexAnalysis.hansenSenguptaStep Gr br (fun j ↦ (x₀ j : ℝ)) S i =
        some (update S i Qr) := by
      rw [hansenSenguptaStep_of_zero_notMem h0, inf_eq_right.2 (Interval.coe_le_coe.2 hle)]
      rfl
    have hSX₁ : ∀ j, ∀ y ∈ update S i Qr j, y ∈ (fun k ↦ if k = i then K else X k) j := by
      intro j y hy
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self] at hy
        simpa using (hKX y).2 ⟨hSX j y (IntervalArith.mem_of_le_of_mem hle hy), hQ y hy⟩
      · rw [update_of_ne hj] at hy
        simpa [hj] using hSX j y hy
    have hS₁ : ∀ k ∈ l, (update S i Qr k).fst = lo k ∧ (update S i Qr k).snd = hi k := by
      intro k hk
      rw [update_of_ne (show k ≠ i from fun h ↦ hl.1 (h ▸ hk))]
      exact hS k (List.mem_cons_of_mem _ hk)
    obtain ⟨S', hS', hlt⟩ := ih hl.2 hSX₁ hS₁ hrest fun k hk ↦ hin k (List.mem_cons_of_mem _ hk)
    refine ⟨S', by rw [hansenSengupta_cons, hstep, Option.bind_some, hS'], fun k hk ↦ ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · rw [foldlM_apply_of_notMem
        (fun _ _ _ h _ hk ↦ ConvexAnalysis.hansenSenguptaStep_apply_of_ne h hk) hS' hl.1,
        update_self]
      exact ⟨(hIoo _ (IntervalArith.fst_mem _)).1, (hIoo _ (IntervalArith.snd_mem _)).2⟩
    · exact hlt k hk

end DyadicInterval

namespace RatArithExpr

open DyadicInterval

variable {n prec : ℕ} {F : Fin n → RatArithExpr (Fin n)} {x₀ : Fin n → ℚ}
  {Y : Matrix (Fin n) (Fin n) ℚ}

/-- The **Hansen–Sengupta operator computed with dyadic intervals** for the system
`F : Fin n → RatArithExpr (Fin n)` on the dyadic box `X`, with the rational point `x₀` and the
rational preconditioner `Y` (an approximate inverse of the Jacobian at `x₀`), at the precision
`2⁻ᵖʳᵉᶜ`. It evaluates `F` at `x₀` and the symbolic partial derivatives on `X` with
`ConvexAnalysis.RatArithExpr.dyadicEval`, computes the interval products `G = Y M` and
`b = Y F(x₀)`, and runs the sweep `ConvexAnalysis.DyadicInterval.hansenSenguptaSweep` through the
rows `0, 1, …, n - 1`. If `x₀ ∉ X` or an evaluation is undefined, it returns the box `X`
itself. Every zero of `F` in `X` lies in the result
(`ConvexAnalysis.RatArithExpr.mem_hansenSenguptaBox_of_eq_zero`), so `none` excludes the zeros
(`ConvexAnalysis.RatArithExpr.exists_ne_zero_of_hansenSenguptaBox_eq_none`). -/
def hansenSenguptaBox (prec : ℕ) (F : Fin n → RatArithExpr (Fin n)) (x₀ : Fin n → ℚ)
    (Y : Matrix (Fin n) (Fin n) ℚ) (X : Fin n → NonemptyInterval Dyadic) :
    Option (Fin n → Inclusion.Interval Dyadic) :=
  let P := fun i ↦ ofRat (x₀ i) (x₀ i) prec
  let Fx₀ := fun k ↦ (F k).dyadicEval prec P
  let M := fun k j ↦ ((F k).pderiv j).dyadicEval prec X
  let G := fun i j ↦ DyadicInterval.sum fun k ↦
    roundOut ((rat (Y i k) prec).mul ((M k j).elim (Interval.univ Dyadic) toInterval)) prec
  let b := fun i ↦ DyadicInterval.sum fun k ↦
    roundOut ((rat (Y i k) prec).mul ((Fx₀ k).elim (Interval.univ Dyadic) toInterval)) prec
  if (List.finRange n).all (fun i ↦ decide ((X i).fst.toRat ≤ x₀ i ∧ x₀ i ≤ (X i).snd.toRat) &&
      (Fx₀ i).isSome && (List.finRange n).all fun j ↦ (M i j).isSome) then
    hansenSenguptaSweep prec G b x₀ (List.finRange n) fun j ↦ toInterval (X j)
  else some fun j ↦ toInterval (X j)

/-- The two cases of `ConvexAnalysis.RatArithExpr.hansenSenguptaBox`: either a check fails (so
`n ≠ 0`) and the result is the box itself, or the result is the dyadic sweep with enclosures `G`
of `Y M` and `b` of `Y F(x₀)`, for an interval matrix `Mr` of rounded evaluations of the partial
derivatives on the box and enclosures `Fr` of `F(x₀)`, with `x₀` in the box. -/
private theorem hansenSenguptaBox_cases (prec : ℕ) (F : Fin n → RatArithExpr (Fin n))
    (x₀ : Fin n → ℚ) (Y : Matrix (Fin n) (Fin n) ℚ) (X : Fin n → NonemptyInterval Dyadic) :
    (Nonempty (Fin n) ∧ hansenSenguptaBox prec F x₀ Y X = some fun j ↦ toInterval (X j)) ∨
    ∃ (Mr : Fin n → Fin n → NonemptyInterval ℝ) (Fr : Fin n → NonemptyInterval ℝ)
      (G : Fin n → Fin n → Inclusion.Interval Dyadic) (b : Fin n → Inclusion.Interval Dyadic),
      hansenSenguptaBox prec F x₀ Y X =
        hansenSenguptaSweep prec G b x₀ (List.finRange n) (fun j ↦ toInterval (X j)) ∧
      (fun i ↦ (x₀ i : ℝ)) ∈ IntervalArith.box (fun i ↦ toReal (X i)) ∧
      (∀ k j, ArithExpr.IsRoundedEval (fun i ↦ toReal (X i))
        (ArithExpr.pderiv j (F k).toArithExpr) (Mr k j)) ∧
      (∀ k, (F k).toArithExpr.eval (fun i ↦ (x₀ i : ℝ)) ∈ Fr k) ∧
      (∀ i j, ∀ y ∈ ∑ k, IntervalArith.mul (NonemptyInterval.pure ((Y i k : ℚ) : ℝ)) (Mr k j),
        y ∈ G i j) ∧
      (∀ i, ∀ y ∈ ∑ k, IntervalArith.mul (NonemptyInterval.pure ((Y i k : ℚ) : ℝ)) (Fr k),
        y ∈ b i) := by
  dsimp only [hansenSenguptaBox]
  split_ifs with hchk
  · right
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
      decide_eq_true_eq] at hchk
    have hF₀ : ∀ k, ∃ D, (F k).dyadicEval prec (fun i ↦ ofRat (x₀ i) (x₀ i) prec) = some D :=
      fun k ↦ Option.isSome_iff_exists.1 (hchk k).1.2
    have hM : ∀ k j, ∃ D, ((F k).pderiv j).dyadicEval prec X = some D :=
      fun k j ↦ Option.isSome_iff_exists.1 ((hchk k).2 j)
    choose DF hDF using hF₀
    choose DM hDM using hM
    refine ⟨fun k j ↦ toReal (DM k j), fun k ↦ toReal (DF k), _, _, rfl,
      IntervalArith.mem_box.2 fun i ↦ ?_, fun k j ↦ ?_, fun k ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · have h := (hchk i).1.1
      exact ⟨Rat.cast_le.2 h.1, Rat.cast_le.2 h.2⟩
    · rw [← toArithExpr_pderiv]
      exact isRoundedEval_dyadicEval_toReal (hDM k j)
    · exact eval_mem_of_dyadicEval (fun _ ↦ le_rfl) (hDF k)
        (IntervalArith.mem_box.2 fun i ↦ mem_toReal_ofRat prec le_rfl le_rfl)
    · refine forall_mem_sum fun k ↦ ?_
      rw [hDM k j]
      exact forall_mem_roundOut_mul prec (forall_mem_pure prec) fun _ hy ↦ mem_toReal_iff.1 hy
    · refine forall_mem_sum fun k ↦ ?_
      rw [hDF k]
      exact forall_mem_roundOut_mul prec (forall_mem_pure prec) fun _ hy ↦ mem_toReal_iff.1 hy
  · left
    refine ⟨?_, rfl⟩
    rcases n with _ | n
    · simp at hchk
    · exact ⟨0⟩

/-- **The zeros lie in the dyadic Hansen–Sengupta operator**: every zero `x` of the system
`(F k).toArithExpr.eval x = 0` in the dyadic box `X` lies in the result of
`ConvexAnalysis.RatArithExpr.hansenSenguptaBox`, which is therefore not `none`
([Neumaier, Corollary 5.4.3 (i)][Neumaier1990] with computed enclosures). -/
theorem mem_hansenSenguptaBox_of_eq_zero {X : Fin n → NonemptyInterval Dyadic} {x : Fin n → ℝ}
    (hx : x ∈ IntervalArith.box fun i ↦ toReal (X i))
    (hFx : (fun k ↦ (F k).toArithExpr.eval x) = 0) :
    ∃ X', hansenSenguptaBox prec F x₀ Y X = some X' ∧ ∀ i, x i ∈ X' i := by
  rcases hansenSenguptaBox_cases prec F x₀ Y X with
    ⟨-, h⟩ | ⟨Mr, Fr, G, b, h, hx₀, hMr, hFr, hG, hb⟩
  · exact ⟨_, h, fun i ↦ mem_toReal_iff.1 (IntervalArith.mem_box.1 hx i)⟩
  rw [h]
  obtain ⟨A, hA, hAx⟩ := isSlopeEnclosureAt_iff.1 ((isSlopeEnclosure_of_isRoundedEval_pderiv
    (F := fun k ↦ (F k).toArithExpr) hMr).isSlopeEnclosureAt hx₀) x hx
  have hB : ∀ i j, (Y.map (Rat.cast : ℚ → ℝ) * A) i j ∈ G i j := fun i j ↦
    hG i j _ (IntervalArith.mul_apply_mem_sum_mul_pure (Y := Y.map (Rat.cast : ℚ → ℝ)) (M := Mr)
      hA i j)
  have hc : ∀ i, (Y.map (Rat.cast : ℚ → ℝ) *ᵥ fun k ↦ (F k).toArithExpr.eval fun i ↦ (x₀ i : ℝ)) i
      ∈ b i := fun i ↦ hb i _ (IntervalArith.mulVec_apply_mem_sum_mul_pure
        (Y := Y.map (Rat.cast : ℚ → ℝ)) (F := Fr) hFr i)
  have hBx : (Y.map (Rat.cast : ℚ → ℝ) * A) *ᵥ (x - fun j ↦ (x₀ j : ℝ)) =
      -(Y.map (Rat.cast : ℚ → ℝ) *ᵥ fun k ↦ (F k).toArithExpr.eval fun i ↦ (x₀ i : ℝ)) := by
    rw [← mulVec_mulVec, ← hAx, hFx, zero_sub, mulVec_neg]
  exact exists_hansenSenguptaSweep_eq_some_of_mulVec_eq hB hc hBx _
    fun j ↦ mem_toReal_iff.1 (IntervalArith.mem_box.1 hx j)

/-- **The dyadic Hansen–Sengupta exclusion test**: if
`ConvexAnalysis.RatArithExpr.hansenSenguptaBox` returns `none`, the system has no zero in the
dyadic box `X`: at every point some equation fails
([Neumaier, Corollary 5.4.3 (ii)][Neumaier1990] with computed enclosures). -/
theorem exists_ne_zero_of_hansenSenguptaBox_eq_none {X : Fin n → NonemptyInterval Dyadic}
    (h : hansenSenguptaBox prec F x₀ Y X = none) {x : Fin n → ℝ}
    (hx : x ∈ IntervalArith.box fun i ↦ toReal (X i)) :
    ∃ k, (F k).toArithExpr.eval x ≠ 0 := by
  by_contra hne
  simp only [not_exists, ne_eq, not_not] at hne
  obtain ⟨X', hX', -⟩ := mem_hansenSenguptaBox_of_eq_zero (prec := prec) (x₀ := x₀) (Y := Y) hx
    (funext hne)
  rw [h] at hX'
  cases hX'

/-- The **Hansen–Sengupta test computed with dyadic intervals** for the system
`F : Fin n → RatArithExpr (Fin n)` on the rational box `[lo, hi]`, with the rational point `x₀`
and the rational preconditioner `Y`, at the precision `2⁻ᵖʳᵉᶜ`: it checks `lo ≤ x₀ ≤ hi` and that
the dyadic operator `ConvexAnalysis.RatArithExpr.hansenSenguptaBox` on a dyadic box containing
`[lo, hi]` has every side strictly inside `(lo i, hi i)`. If it returns `true`, the system has
exactly one zero in the box
(`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`). -/
def hansenSenguptaTest (prec : ℕ) (F : Fin n → RatArithExpr (Fin n)) (lo hi x₀ : Fin n → ℚ)
    (Y : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  (List.finRange n).all (fun i ↦ decide (lo i ≤ x₀ i ∧ x₀ i ≤ hi i)) &&
    (hansenSenguptaBox prec F x₀ Y fun i ↦ ofRat (lo i) (hi i) prec).any fun X' ↦
      (List.finRange n).all fun i ↦ isInside (X' i) (lo i) (hi i)

/-- **A verified computation of a unique zero by the Hansen–Sengupta test**: if the dyadic test
`ConvexAnalysis.RatArithExpr.hansenSenguptaTest` succeeds, the system of equations
`(F k).toArithExpr.eval x = 0` has exactly one solution `x` in the box `[lo, hi]`. Nothing else is
assumed, and the hypothesis can be proved by `decide +kernel`. The proof goes through the real
interval statement `ConvexAnalysis.existsUnique_eq_zero_of_hansenSengupta_pderiv`
([Neumaier, Theorem 5.1.8 (iii)][Neumaier1990]) with slopes from interval differentiation and the
real enclosures `Y M` and `Y F(x₀)` of the computed intervals
(`ConvexAnalysis.DyadicInterval.hansenSengupta_eq_some_of_hansenSenguptaSweep_eq_some`). -/
theorem existsUnique_eq_zero_of_hansenSenguptaTest {lo hi : Fin n → ℚ}
    (h : hansenSenguptaTest prec F lo hi x₀ Y = true) :
    ∃! x, x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) ∧
      (fun k ↦ (F k).toArithExpr.eval x) = 0 := by
  simp only [hansenSenguptaTest, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨hx₀, X', hX', hin⟩ := h
  rcases hansenSenguptaBox_cases prec F x₀ Y (fun i ↦ ofRat (lo i) (hi i) prec) with
    ⟨⟨i⟩, hc⟩ | ⟨Mr, Fr, G, b, hc, -, hMr, hFr, hG, hb⟩
  · rw [hc, Option.some_inj] at hX'
    have := hin i
    rw [← hX', isInside_toInterval_ofRat] at this
    exact absurd this Bool.false_ne_true
  rw [hc] at hX'
  have hab : (fun i ↦ (lo i : ℝ)) ≤ fun i ↦ (hi i : ℝ) := fun i ↦
    Rat.cast_le.2 ((hx₀ i).1.trans (hx₀ i).2)
  let Xr : Fin n → NonemptyInterval ℝ := fun i ↦ ⟨((lo i : ℝ), (hi i : ℝ)), hab i⟩
  have hXd : ∀ i, ∀ x ∈ Xr i, x ∈ toReal (ofRat (lo i) (hi i) prec) := fun i _ hx ↦
    mem_toReal_ofRat prec hx.1 hx.2
  obtain ⟨S', hS', hlt⟩ := hansenSengupta_eq_some_of_hansenSenguptaSweep_eq_some
    (Gr := fun i j ↦ ∑ k, IntervalArith.mul (NonemptyInterval.pure ((Y i k : ℚ) : ℝ)) (Mr k j))
    (br := fun i ↦ ∑ k, IntervalArith.mul (NonemptyInterval.pure ((Y i k : ℚ) : ℝ)) (Fr k))
    hG hb (List.nodup_finRange n) (S := Xr) (fun j y hy ↦ mem_toReal_iff.1 (hXd j y hy))
    (fun _ _ ↦ ⟨rfl, rfl⟩) hX' fun k _ ↦ hin k
  exact existsUnique_eq_zero_of_hansenSengupta_pderiv (Y := Y.map (Rat.cast : ℚ → ℝ))
    (fun k j ↦ (hMr k j).of_box_le fun i ↦ IntervalArith.le_of_forall_mem (hXd i))
    (fun A hA i j ↦ IntervalArith.mul_apply_mem_sum_mul_pure hA i j)
    ⟨fun i ↦ Rat.cast_le.2 (hx₀ i).1, fun i ↦ Rat.cast_le.2 (hx₀ i).2⟩
    (fun i ↦ IntervalArith.mulVec_apply_mem_sum_mul_pure hFr i) (List.nodup_finRange n)
    hS' fun i ↦ hlt i (List.mem_finRange i)

/-- **The dyadic Hansen–Sengupta test for one equation** `e(x) = 0` in one real variable (the
case `n = 1` of `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`, stated
on `ℝ` by `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_real_of_hasUniqueZero`): if the test
succeeds with the rational interval `[lo, hi]`, the point `x₀` and the approximate inverse `y` of
`e'(x₀)`, then `e(x) = 0` has exactly one solution in `[lo, hi]`. -/
theorem existsUnique_eq_zero_of_hansenSenguptaTest_real {e : RatArithExpr (Fin 1)}
    {lo hi x₀ y : ℚ} (h : hansenSenguptaTest prec (fun _ ↦ e) (fun _ ↦ lo) (fun _ ↦ hi)
      (fun _ ↦ x₀) (fun _ _ ↦ y) = true) :
    ∃! x : ℝ, x ∈ Icc (lo : ℝ) hi ∧ e.toArithExpr.eval (fun _ ↦ x) = 0 :=
  existsUnique_eq_zero_real_of_hasUniqueZero (existsUnique_eq_zero_of_hansenSenguptaTest h)

/-- The **Hansen–Sengupta enclosure test**: every side of the dyadic operator
`ConvexAnalysis.RatArithExpr.hansenSenguptaBox` on a dyadic box containing `[lo, hi]` lies in
`[lo' i, hi' i]` (or the operator is `none`). If it returns `true`, every zero of the system in
`[lo, hi]` lies in `[lo', hi']`
(`ConvexAnalysis.RatArithExpr.mem_Icc_of_hansenSenguptaEnclosureTest`). -/
def hansenSenguptaEnclosureTest (prec : ℕ) (F : Fin n → RatArithExpr (Fin n))
    (lo hi x₀ : Fin n → ℚ) (Y : Matrix (Fin n) (Fin n) ℚ) (lo' hi' : Fin n → ℚ) : Bool :=
  (hansenSenguptaBox prec F x₀ Y fun i ↦ ofRat (lo i) (hi i) prec).all fun X' ↦
    (List.finRange n).all fun i ↦ isWithin (X' i) (lo' i) (hi' i)

/-- **A verified enclosure of the zeros by the Hansen–Sengupta operator**: if the enclosure test
`ConvexAnalysis.RatArithExpr.hansenSenguptaEnclosureTest` succeeds, every solution `x ∈ [lo, hi]`
of the system `(F k).toArithExpr.eval x = 0` lies in `[lo', hi']`
([Neumaier, Corollary 5.4.3 (i)][Neumaier1990] with computed enclosures). With
`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest` it gives a tighter box
for the unique zero. -/
theorem mem_Icc_of_hansenSenguptaEnclosureTest {lo hi lo' hi' : Fin n → ℚ}
    (h : hansenSenguptaEnclosureTest prec F lo hi x₀ Y lo' hi' = true) {x : Fin n → ℝ}
    (hx : x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)))
    (hFx : (fun k ↦ (F k).toArithExpr.eval x) = 0) :
    x ∈ Icc (fun i ↦ (lo' i : ℝ)) (fun i ↦ (hi' i : ℝ)) := by
  obtain ⟨X', hX', hxX'⟩ := mem_hansenSenguptaBox_of_eq_zero (prec := prec) (x₀ := x₀) (Y := Y)
    (IntervalArith.mem_box.2 fun i ↦ mem_toReal_ofRat prec (hx.1 i) (hx.2 i)) hFx
  simp only [hansenSenguptaEnclosureTest, hX', Option.all_some, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  exact ⟨fun i ↦ (mem_Icc_of_isWithin (h i) (hxX' i)).1,
    fun i ↦ (mem_Icc_of_isWithin (h i) (hxX' i)).2⟩

end RatArithExpr

end ConvexAnalysis
