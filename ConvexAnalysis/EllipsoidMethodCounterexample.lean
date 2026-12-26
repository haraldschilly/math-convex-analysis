/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.EllipsoidMethod

/-!
# Counterexamples to the constant in the rate of the ellipsoid method

[Nesterov, Theorem 3.2.11][Nesterov] states for the ellipsoid method on `Q ⊆ B(y 0, R)`: if `f` is
Lipschitz on `B(x*, R)` with the constant `M`, then the best feasible test point satisfies
`f - f* ≤ M R (1 - 1 / (n + 1)²)^(k/2) (vol B(y 0, R) / vol Q)^(1/n)`. This file shows that the
bound can fail in early steps, since `B(x*, R)` need not contain `Q`, and that the constant is too
small for the best of the first `k` test points if `k = 1`. The corrected statement, with `2 M R`
and `f` Lipschitz on `Q`, is `ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_subset_closedBall`.

## Main statements

* `ConvexAnalysis.EllipsoidMethodCounterexample.exists_forall_le`: **no bound for early steps with
  the Lipschitz condition on `B(x*, R)`**. In the plane there are a compact convex `Q` with interior
  points in the unit disk and `x* ∈ Q` such that for every `K` some convex `f` with the unique
  minimizer `x*`, `1`-Lipschitz on `B(x*, 1)`, and some run have `f ≥ f x* + K` at `y 2` and `y 7`,
  the only feasible points among `y 0, …, y 7`.
* `ConvexAnalysis.EllipsoidMethodCounterexample.exists_lt_sub`: **`M R` is too small for `k = 1`**,
  for the best of the first `k` test points, in every dimension `n ≥ 2`, for a linear `f` and a ball
  `Q`.

## Implementation notes

* The book's `f*_{i(k)}` is a minimum over `i(k) + 1` feasible points, one more than there are among
  the first `k` test points. The first counterexample covers this reading: for `3 ≤ k ≤ 7` these two
  points are `y 2` and `y 7`. The second one does not: it is about the points computed before step
  `k`.
* The failures are limited to early steps. `ConvexAnalysis.EllipsoidMethod` proves that the printed
  Lipschitz condition suffices once the bound is small, and the constant `M R` for large `k`.
* In the first counterexample, `f = max (N (⟪c, x - x*⟫ - 1)) ‖x - x*‖` is the distance to `x*` on
  `B(x*, 1)`, and the two feasible test points `y 2` and `y 7` lie outside this ball in the
  direction `c`. The infeasible steps `0`, `1`, `3`–`6` use separators chosen for this purpose; `Q`
  is the part of the disk that they separate from the test points with a margin. The run was found
  by a numerical search; its data are exact numbers in `ℚ(√3)`, and all inequalities follow from
  rational bounds of `√3`.

## References

* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section
  3.2.8.

## Tags

ellipsoid method, counterexample, Lipschitz function, nonsmooth optimization
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped InnerProductSpace

namespace ConvexAnalysis

namespace EllipsoidMethodCounterexample

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local notation "τ" => √(3 : ℝ)

/-! ### Operators and vectors of the plane -/

/-- The symmetric operator of the plane with the matrix `!![a, b; b, d]`. -/
noncomputable def symOp (a b d : ℝ) : ℝ² →L[ℝ] ℝ² :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ !₂[a * v 0 + b * v 1, b * v 0 + d * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- The action of `symOp`. -/
theorem symOp_apply (a b d : ℝ) (v : ℝ²) :
    symOp a b d v = !₂[a * v 0 + b * v 1, b * v 0 + d * v 1] := rfl

/-- The inner product of the plane in coordinates. -/
theorem inner_vec (p q a b : ℝ) : ⟪(!₂[p, q] : ℝ²), !₂[a, b]⟫_ℝ = p * a + q * b := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- One step of the ellipsoid method in the plane, for `H = symOp a b d`, `g = (p, q)` scaled to
`⟪H g, g⟫ = 1`, and `(s, s') = H g`. -/
theorem step_eq {a b d p q y₀ y₁ s s' : ℝ} {H : ℝ² →L[ℝ] ℝ²} {g y : ℝ²} (hH : H = symOp a b d)
    (hg : g = !₂[p, q]) (hy : y = !₂[y₀, y₁]) (h1 : a * p + b * q = s) (h2 : b * p + d * q = s')
    (h : p * s + q * s' = 1) :
    ellipsoidCenter 2 H g y = !₂[y₀ - s / 3, y₁ - s' / 3] ∧
      ellipsoidShape 2 H g = symOp (4 / 3 * (a - 2 / 3 * s ^ 2)) (4 / 3 * (b - 2 / 3 * (s * s')))
        (4 / 3 * (d - 2 / 3 * s' ^ 2)) := by
  have e1 : H g = !₂[s, s'] := by rw [hH, hg, symOp_apply, ← h1, ← h2]; rfl
  have e2 : ⟪H g, g⟫_ℝ = 1 := by rw [e1, hg, inner_vec]; linarith
  constructor
  · rw [ellipsoidCenter, e2, e1, hy]
    ext i
    fin_cases i <;> simp <;> ring
  · ext v i
    rw [ellipsoidShape_apply, e2, e1, hH, symOp_apply, symOp_apply]
    have e3 : ⟪(!₂[s, s'] : ℝ²), v⟫_ℝ = s * v 0 + s' * v 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [e3]
    fin_cases i <;> simp <;> ring

/-- A vector of the plane with `a² + b² ≤ r²` has norm at most `r`. -/
theorem norm_le_of_sq_le {a b r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    ‖(!₂[a, b] : ℝ²)‖ ≤ r := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hr]
  simpa [Fin.sum_univ_two] using h

/-- A vector of the plane with `a² + b² < 1` has norm less than `1`. -/
theorem mem_ball_of_sq_lt {a b : ℝ} (h : a ^ 2 + b ^ 2 < 1) : ‖(!₂[a, b] : ℝ²)‖ < 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
  simpa [Fin.sum_univ_two] using h

/-- A lower bound for an inner product in coordinates. -/
theorem lt_inner_of_lt {r p q a b c d : ℝ} (h : r < p * (a - c) + q * (b - d)) :
    r < ⟪(!₂[p, q] : ℝ²), !₂[a, b] - !₂[c, d]⟫_ℝ := by
  have e : (!₂[a, b] - !₂[c, d] : ℝ²) = !₂[a - c, b - d] := by
    ext i
    fin_cases i <;> simp
  rwa [e, inner_vec]

/-- A lower bound for `√3`. -/
theorem lt_sqrt_three : (17320508 / 10000000 : ℝ) < τ := Real.lt_sqrt_of_sq_lt (by norm_num)

/-- An upper bound for `√3`. -/
theorem sqrt_three_lt : τ < 17320509 / 10000000 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-! ### The data of the run -/

/-- The test points `y 0, …, y 7`. -/
noncomputable def point : ℕ → ℝ²
  | 0 => !₂[0, 0]
  | 1 => !₂[-1 / 3,
    0]
  | 2 => !₂[-7 / 51,
    16 / 153 * τ]
  | 3 => !₂[-237 / 1445 + 13312 / 195075 * τ,
    -1664 / 4335 + 5872 / 65025 * τ]
  | 4 => !₂[-303049 / 1625625 - 386048 / 14630625 * τ,
    -720512 / 1625625 + 703952 / 4876875 * τ]
  | 5 => !₂[-2381971 / 12679875 + 1456384 / 38039625 * τ,
    -193104 / 469625 + 6994672 / 38039625 * τ]
  | 6 => !₂[-1349753323 / 7417726875 + 219874592 / 2472575625 * τ,
    -1326573008 / 2472575625 + 531307376 / 2472575625 * τ]
  | 7 => !₂[-8167561609 / 42033785625 + 755510432 / 14011261875 * τ,
    -59056514416 / 126101356875 + 12964375408 / 42033785625 * τ]
  | _ => 0

/-- The cutting vectors `g 0, …, g 6` up to positive factors. -/
noncomputable def cutVec : ℕ → ℝ²
  | 0 => !₂[1,
    0]
  | 1 => !₂[-45 / 34,
    -(4 / 17) * τ]
  | 2 => !₂[2349 / 5780 - 2496 / 7225 * τ,
    936 / 1445 + 522 / 7225 * τ]
  | 3 => !₂[-96309 / 1445000 + 194688 / 180625 * τ,
    40716 / 180625 - 17226 / 180625 * τ]
  | 4 => !₂[2088261 / 9392500 - 3782349 / 2348125 * τ,
    -13570173 / 37570000 - 176652 / 2348125 * τ]
  | 5 => !₂[6898689 / 61051250 - 2230040889 / 976820000 * τ,
    -44292177 / 244205000 - 26013393 / 244205000 * τ]
  | 6 => !₂[-1487018331 / 2075742500 + 105008552037 / 33211880000 * τ,
    1771918173 / 8302970000 - 731018601 / 8302970000 * τ]
  | _ => 0

/-- The shapes `H 0, …, H 7`. -/
noncomputable def shape : ℕ → ℝ² →L[ℝ] ℝ²
  | 0 => symOp (1)
    (0)
    (1)
  | 1 => symOp (4 / 9)
    (0)
    (4 / 3)
  | 2 => symOp (2224 / 7803)
    (-(1280 / 7803) * τ)
    (11824 / 7803)
  | 3 => symOp (3330182848 / 12684751875 + 24707072 / 845650125 * τ)
    (-248614912 / 4228250625 - 3444736 / 281883375 * τ)
    (3538158784 / 4228250625 - 24707072 / 281883375 * τ)
  | 4 => symOp (9356232362752 / 71351729296875 + 119681056768 / 23783909765625 * τ)
    (801275052032 / 23783909765625 - 1226068729856 / 23783909765625 * τ)
    (8066170118912 / 7927969921875 - 519540310016 / 7927969921875 * τ)
  | 5 => symOp (2692936394116096 / 36175326753515625 + 32934321717248 / 4019480750390625 * τ)
    (-193830400139264 / 12058442251171875 - 113689331433472 / 1339826916796875 * τ)
    (15806890157206528 / 12058442251171875 - 144218227736576 / 1339826916796875 * τ)
  | 6 => symOp (2059668068392087552 / 55022671992097265625 +
    37608805199773696 / 6113630221344140625 * τ)
    (-975794797693370368 / 18340890664032421875 - 390218409413804032 / 6113630221344140625 * τ)
    (9776231671199117312 / 6113630221344140625 - 165789330343985152 / 2037876740448046875 * τ)
  | _ + 7 => ellipsoidShape 2 (symOp (2059668068392087552 / 55022671992097265625 +
    37608805199773696 / 6113630221344140625 * τ)
    (-975794797693370368 / 18340890664032421875 - 390218409413804032 / 6113630221344140625 * τ)
    (9776231671199117312 / 6113630221344140625 -
      165789330343985152 / 2037876740448046875 * τ)) (cutVec 6)

/-- The minimizer `x* = (-1/40, -39/40)`. -/
noncomputable def minPoint : ℝ² := !₂[-1 / 40, -39 / 40]

/-- The feasible set `Q`: the points of the unit disk that the cuts `j = 0, 1, 3, 4, 5, 6` separate
from `y j` by a small margin. -/
def feasibleSet : Set ℝ² :=
  {x | ‖x‖ ≤ 1 ∧ ∀ j ∈ ({0, 1, 3, 4, 5, 6} : Finset ℕ), 1 / 200 ≤ ⟪cutVec j, point j - x⟫_ℝ}

/-- An open part of the feasible set. -/
def feasibleInterior : Set ℝ² :=
  {x | ‖x‖ < 1 ∧ ∀ j ∈ ({0, 1, 3, 4, 5, 6} : Finset ℕ), 1 / 200 < ⟪cutVec j, point j - x⟫_ℝ}

/-! ### Verification of the data -/

/-- The first seven steps follow the formulas of the ellipsoid method. -/
theorem point_succ_and_shape_succ : ∀ k < 7,
    point (k + 1) = ellipsoidCenter 2 (shape k) (cutVec k) (point k) ∧
      shape (k + 1) = ellipsoidShape 2 (shape k) (cutVec k) := by
  have h3 : τ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro k hk
  interval_cases k
  · have hs := step_eq (s := 1)
      (s' := 0)
      (H := shape 0) (g := cutVec 0) (y := point 0) rfl rfl rfl
      (by linear_combination (0) * h3)
      (by linear_combination (0) * h3)
      (by linear_combination (0) * h3)
    refine ⟨?_, ?_⟩
    · rw [hs.1, point]
      congr 1; congr 1 <;> [skip; congr 1] <;> ring
    · rw [hs.2, shape]
      congr 1
      · linear_combination (0) * h3
      · linear_combination (0) * h3
      · linear_combination (0) * h3
  · have hs := step_eq (s := -10 / 17)
      (s' := -(16 / 51) * τ)
      (H := shape 1) (g := cutVec 1) (y := point 1) rfl rfl rfl
      (by linear_combination (0) * h3)
      (by linear_combination (0) * h3)
      (by linear_combination (64 / 867) * h3)
    refine ⟨?_, ?_⟩
    · rw [hs.1, point]
      congr 1; congr 1 <;> [skip; congr 1] <;> ring
    · rw [hs.2, shape]
      congr 1
      · linear_combination (0) * h3
      · linear_combination (0) * h3
      · linear_combination (2048 / 23409) * h3
  · have hs := step_eq (s := 116 / 1445 - 13312 / 65025 * τ)
      (s' := 1664 / 1445 + 928 / 21675 * τ)
      (H := shape 2) (g := cutVec 2) (y := point 2) rfl rfl rfl
      (by linear_combination (-14848 / 1252815) * h3)
      (by linear_combination (212992 / 3758445) * h3)
      (by linear_combination (64 / 867) * h3)
    refine ⟨?_, ?_⟩
    · rw [hs.1, point]
      congr 1; congr 1 <;> [skip; congr 1] <;> ring
    · rw [hs.2, shape]
      congr 1
      · linear_combination (1417674752 / 38054255625) * h3
      · linear_combination (-98828288 / 12684751875) * h3
      · linear_combination (6889472 / 4228250625) * h3
  · have hs := step_eq (s := 36424 / 541875 + 1384448 / 4876875 * τ)
      (s' := 96512 / 541875 - 263552 / 1625625 * τ)
      (H := shape 3) (g := cutVec 3) (y := point 3) rfl rfl rfl
      (by linear_combination (554243055616 / 16971728203125) * h3)
      (by linear_combination (-27227193344 / 5657242734375) * h3)
      (by linear_combination (6292338944 / 19575234375) * h3)
    refine ⟨?_, ?_⟩
    · rw [hs.1, point]
      congr 1; congr 1 <;> [skip; congr 1] <;> ring
    · rw [hs.2, shape]
      congr 1
      · linear_combination (15333570117632 / 214055187890625) * h3
      · linear_combination (-2918992314368 / 71351729296875) * h3
      · linear_combination (555677253632 / 23783909765625) * h3
  · have hs := step_eq (s := 90944 / 21133125 - 12300544 / 63399375 * τ)
      (s' := -676976 / 7044375 - 7519232 / 63399375 * τ)
      (H := shape 4) (g := cutVec 4) (y := point 4) rfl rfl rfl
      (by linear_combination (-308611806691328 / 73003389697265625) * h3)
      (by linear_combination (36390765472866304 / 413685874951171875) * h3)
      (by linear_combination (6292338944 / 19575234375) * h3)
    refine ⟨?_, ?_⟩
    · rw [hs.1, point]
      congr 1; congr 1 <;> [skip; congr 1] <;> ring
    · rw [hs.2, shape]
      congr 1
      · linear_combination (1210427061567488 / 36175326753515625) * h3
      · linear_combination (739925152497664 / 36175326753515625) * h3
      · linear_combination (452310798958592 / 36175326753515625) * h3
  · have hs := step_eq (s := -43699712 / 2472575625 - 41736544 / 274730625 * τ)
      (s' := 309880448 / 824191875 - 25551232 / 274730625 * τ)
      (H := shape 5) (g := cutVec 5) (y := point 5) rfl rfl rfl
      (by linear_combination (-25031352866881536 / 2589367143212890625) * h3)
      (by linear_combination (6906848752140322816 / 33661772861767578125) * h3)
      (by linear_combination (66481178225103 / 186362756328125) * h3)
    refine ⟨?_, ?_⟩
    · rw [hs.1, point]
      congr 1; congr 1 <;> [skip; congr 1] <;> ring
    · rw [hs.2, shape]
      congr 1
      · linear_combination (13935512840511488 / 679292246816015625) * h3
      · linear_combination (8531360948977664 / 679292246816015625) * h3
      · linear_combination (5222923653742592 / 679292246816015625) * h3
  · have hs := step_eq (s := 119759872 / 3233368125 + 1471336768 / 14011261875 * τ)
      (s' := -8598708992 / 42033785625 - 1310716672 / 4670420625 * τ)
      (H := shape 6) (g := cutVec 6) (y := point 6) rfl rfl rfl
      (by linear_combination (21820446848449628563456 / 870392460886724267578125) * h3)
      (by linear_combination (-169418420519458885740032 / 870392460886724267578125) * h3)
      (by linear_combination (66481178225103 / 186362756328125) * h3)
    refine ⟨?_, rfl⟩
    rw [hs.1, point]
    congr 1; congr 1 <;> [skip; congr 1] <;> ring

/-- The point `minPoint` lies strictly inside `feasibleSet`. -/
theorem minPoint_mem : minPoint ∈ feasibleInterior := by
  have h3 : τ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := lt_sqrt_three
  have h5 := sqrt_three_lt
  refine ⟨?_, fun j hj ↦ ?_⟩
  · refine mem_ball_of_sq_lt ?_
    have h : (-1 / 40) ^ 2 +
        (-39 / 40) ^ 2 =
        (761 / 800 : ℝ) := by
      linear_combination (0) * h3
    rw [h]
    linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · refine lt_inner_of_lt ?_
      have h : (1) *
          (0 - (-1 / 40)) +
          (0) *
          (0 - (-39 / 40)) =
          (1 / 40 : ℝ) := by
        linear_combination (0) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (-45 / 34) *
          (-1 / 3 - (-1 / 40)) +
          (-(4 / 17) * τ) *
          (0 - (-39 / 40)) =
          111 / 272 - 39 / 170 * τ := by
        linear_combination (0) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (-96309 / 1445000 + 194688 / 180625 * τ) *
          (-237 / 1445 + 13312 / 195075 * τ - (-1 / 40)) +
          (40716 / 180625 - 17226 / 180625 * τ) *
          (-1664 / 4335 + 5872 / 65025 * τ - (-39 / 40)) =
          19498483 / 57800000 - 687843 / 3612500 * τ := by
        linear_combination (50849632 / 783009375) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (2088261 / 9392500 - 3782349 / 2348125 * τ) *
          (-303049 / 1625625 - 386048 / 14630625 * τ - (-1 / 40)) +
          (-13570173 / 37570000 - 176652 / 2348125 * τ) *
          (-720512 / 1625625 + 703952 / 4876875 * τ - (-39 / 40)) =
          -199924503 / 1502800000 + 15216303 / 93925000 * τ := by
        linear_combination (2684209088 / 84826015625) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (6898689 / 61051250 - 2230040889 / 976820000 * τ) *
          (-2381971 / 12679875 + 1456384 / 38039625 * τ - (-1 / 40)) +
          (-44292177 / 244205000 - 26013393 / 244205000 * τ) *
          (-193104 / 469625 + 6994672 / 38039625 * τ - (-39 / 40)) =
          -4314031347 / 9768200000 + 11046153683 / 39072800000 * τ := by
        linear_combination (-306760530606 / 2867119328125) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (-1487018331 / 2075742500 + 105008552037 / 33211880000 * τ) *
          (-1349753323 / 7417726875 + 219874592 / 2472575625 * τ - (-1 / 40)) +
          (1771918173 / 8302970000 - 731018601 / 8302970000 * τ) *
          (-1326573008 / 2472575625 + 531307376 / 2472575625 * τ - (-39 / 40)) =
          329711377503 / 332118800000 - 734295185119 / 1328475200000 * τ := by
        linear_combination (13293290269647 / 50690669721250) * h3
      rw [h]
      linarith

/-- The point `point 2` lies strictly inside `feasibleSet`. -/
theorem point_two_mem : (point 2) ∈ feasibleInterior := by
  have h3 : τ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := lt_sqrt_three
  have h5 := sqrt_three_lt
  refine ⟨?_, fun j hj ↦ ?_⟩
  · refine mem_ball_of_sq_lt ?_
    have h : (-7 / 51) ^ 2 +
        (16 / 153 * τ) ^ 2 =
        (403 / 7803 : ℝ) := by
      linear_combination (256 / 23409) * h3
    rw [h]
    linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · refine lt_inner_of_lt ?_
      have h : (1) *
          (0 - (-7 / 51)) +
          (0) *
          (0 - (16 / 153 * τ)) =
          (7 / 51 : ℝ) := by
        linear_combination (0) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (-45 / 34) *
          (-1 / 3 - (-7 / 51)) +
          (-(4 / 17) * τ) *
          (0 - (16 / 153 * τ)) =
          (1 / 3 : ℝ) := by
        linear_combination (64 / 2601) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (-96309 / 1445000 + 194688 / 180625 * τ) *
          (-237 / 1445 + 13312 / 195075 * τ - (-7 / 51)) +
          (40716 / 180625 - 17226 / 180625 * τ) *
          (-1664 / 4335 + 5872 / 65025 * τ - (16 / 153 * τ)) =
          (7 / 50 : ℝ) := by
        linear_combination (58658752 / 783009375) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (2088261 / 9392500 - 3782349 / 2348125 * τ) *
          (-303049 / 1625625 - 386048 / 14630625 * τ - (-7 / 51)) +
          (-13570173 / 37570000 - 176652 / 2348125 * τ) *
          (-720512 / 1625625 + 703952 / 4876875 * τ - (16 / 153 * τ)) =
          87 / 325 + 6 / 65 * τ := by
        linear_combination (3351561088 / 84826015625) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (6898689 / 61051250 - 2230040889 / 976820000 * τ) *
          (-2381971 / 12679875 + 1456384 / 38039625 * τ - (-7 / 51)) +
          (-44292177 / 244205000 - 26013393 / 244205000 * τ) *
          (-193104 / 469625 + 6994672 / 38039625 * τ - (16 / 153 * τ)) =
          -924 / 4225 + 1009 / 6760 * τ := by
        linear_combination (-274821864756 / 2867119328125) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (-1487018331 / 2075742500 + 105008552037 / 33211880000 * τ) *
          (-1349753323 / 7417726875 + 219874592 / 2472575625 * τ - (-7 / 51)) +
          (1771918173 / 8302970000 - 731018601 / 8302970000 * τ) *
          (-1326573008 / 2472575625 + 531307376 / 2472575625 * τ - (16 / 153 * τ)) =
          21027 / 28730 - 154321 / 1149200 * τ := by
        linear_combination (13760005034241 / 50690669721250) * h3
      rw [h]
      linarith

/-- The point `point 7` lies strictly inside `feasibleSet`. -/
theorem point_seven_mem : (point 7) ∈ feasibleInterior := by
  have h3 : τ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := lt_sqrt_three
  have h5 := sqrt_three_lt
  refine ⟨?_, fun j hj ↦ ?_⟩
  · refine mem_ball_of_sq_lt ?_
    have h : (-8167561609 / 42033785625 + 755510432 / 14011261875 * τ) ^ 2 +
        (-59056514416 / 126101356875 + 12964375408 / 42033785625 * τ) ^ 2 =
        1752956538450336441029 / 3180310441143221953125 -
          328466770069363091008 / 1060103480381073984375 * τ := by
      linear_combination (34642438767060521216 / 353367826793691328125) * h3
    rw [h]
    linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · refine lt_inner_of_lt ?_
      have h : (1) *
          (0 - (-8167561609 / 42033785625 + 755510432 / 14011261875 * τ)) +
          (0) *
          (0 - (-59056514416 / 126101356875 + 12964375408 / 42033785625 * τ)) =
          8167561609 / 42033785625 - 755510432 / 14011261875 * τ := by
        linear_combination (0) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (-45 / 34) *
          (-1 / 3 - (-8167561609 / 42033785625 + 755510432 / 14011261875 * τ)) +
          (-(4 / 17) * τ) *
          (0 - (-59056514416 / 126101356875 + 12964375408 / 42033785625 * τ)) =
          331090843 / 824191875 - 288011056 / 7417726875 * τ := by
        linear_combination (51857501632 / 714574355625) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (-96309 / 1445000 + 194688 / 180625 * τ) *
          (-237 / 1445 + 13312 / 195075 * τ - (-8167561609 / 42033785625 +
            755510432 / 14011261875 * τ)) +
          (40716 / 180625 - 17226 / 180625 * τ) *
          (-1664 / 4335 + 5872 / 65025 * τ - (-59056514416 / 126101356875 +
            12964375408 / 42033785625 * τ)) =
          3251 / 25857 - 220 / 8619 * τ := by
        linear_combination (2037888787456 / 56239648359375) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (2088261 / 9392500 - 3782349 / 2348125 * τ) *
          (-303049 / 1625625 - 386048 / 14630625 * τ - (-8167561609 / 42033785625 +
            755510432 / 14011261875 * τ)) +
          (-13570173 / 37570000 - 176652 / 2348125 * τ) *
          (-720512 / 1625625 + 703952 / 4876875 * τ - (-59056514416 / 126101356875 +
            12964375408 / 42033785625 * τ)) =
          277 / 663 + 160 / 5967 * τ := by
        linear_combination (310805488287712 / 2193346286015625) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (6898689 / 61051250 - 2230040889 / 976820000 * τ) *
          (-2381971 / 12679875 + 1456384 / 38039625 * τ - (-8167561609 / 42033785625 +
            755510432 / 14011261875 * τ)) +
          (-44292177 / 244205000 - 26013393 / 244205000 * τ) *
          (-193104 / 469625 + 6994672 / 38039625 * τ - (-59056514416 / 126101356875 +
            12964375408 / 42033785625 * τ)) =
          (7 / 51 : ℝ) := by
        linear_combination (155122749191907 / 3168166857578125) * h3
      rw [h]
      linarith
    · refine lt_inner_of_lt ?_
      have h : (-1487018331 / 2075742500 + 105008552037 / 33211880000 * τ) *
          (-1349753323 / 7417726875 + 219874592 / 2472575625 * τ - (-8167561609 / 42033785625 +
            755510432 / 14011261875 * τ)) +
          (1771918173 / 8302970000 - 731018601 / 8302970000 * τ) *
          (-1326573008 / 2472575625 + 531307376 / 2472575625 * τ -
            (-59056514416 / 126101356875 + 12964375408 / 42033785625 * τ)) =
          (1 / 3 : ℝ) := by
        linear_combination (22160392741701 / 186362756328125) * h3
      rw [h]
      linarith

/-- The test point `y 2` lies far outside the ball `B(x*, 1)` in the direction `cutVec 2`. -/
theorem lt_inner_point_two : 408 / 500 < ⟪cutVec 2, point 2 - minPoint⟫_ℝ := by
  have h3 : τ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := lt_sqrt_three
  have h5 := sqrt_three_lt
  refine lt_inner_of_lt ?_
  have h : (2349 / 5780 - 2496 / 7225 * τ) *
      (-7 / 51 - (-1 / 40)) +
      (936 / 1445 + 522 / 7225 * τ) *
      (16 / 153 * τ - (-39 / 40)) =
      8277 / 13600 + 25571 / 144500 * τ := by
    linear_combination (928 / 122825) * h3
  rw [h]
  linarith

/-- The test point `y 7` lies far outside the ball `B(x*, 1)` in the direction `cutVec 2`. -/
theorem lt_inner_point_seven : 408 / 500 < ⟪cutVec 2, point 7 - minPoint⟫_ℝ := by
  have h3 : τ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := lt_sqrt_three
  have h5 := sqrt_three_lt
  refine lt_inner_of_lt ?_
  have h : (2349 / 5780 - 2496 / 7225 * τ) *
      (-8167561609 / 42033785625 + 755510432 / 14011261875 * τ - (-1 / 40)) +
      (936 / 1445 + 522 / 7225 * τ) *
      (-59056514416 / 126101356875 + 12964375408 / 42033785625 * τ - (-39 / 40)) =
      16777519 / 62056800 + 69626771 / 219784500 * τ := by
    linear_combination (24669818848 / 6748757803125) * h3
  rw [h]
  linarith

/-- `‖cutVec 2‖ ≤ 4 / 5`. -/
theorem norm_cutVec_two_le : ‖cutVec 2‖ ≤ 4 / 5 := by
  have h3 : τ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 := lt_sqrt_three
  have h5 := sqrt_three_lt
  have h : (2349 / 5780 - 2496 / 7225 * τ) ^ 2 +
      (936 / 1445 + 522 / 7225 * τ) ^ 2 =
      32020137 / 33408400 - 1954368 / 10440125 * τ := by
    linear_combination (36 / 289) * h3
  refine norm_le_of_sq_le (by norm_num) ?_
  rw [h]
  linarith

/-- The open part lies in the feasible set. -/
theorem feasibleInterior_subset : feasibleInterior ⊆ feasibleSet := fun _ h ↦
  ⟨h.1.le, fun j hj ↦ (h.2 j hj).le⟩

/-- The feasible set is convex. -/
theorem convex_feasibleSet : Convex ℝ feasibleSet := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have := convex_closedBall (0 : ℝ²) 1 (mem_closedBall_zero_iff.2 hx.1)
      (mem_closedBall_zero_iff.2 hy.1) ha hb hab
    exact mem_closedBall_zero_iff.1 this
  · have e : point j - (a • x + b • y) = a • (point j - x) + b • (point j - y) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 j hj) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 j hj) hb
    calc (1 / 200 : ℝ) = a * (1 / 200) + b * (1 / 200) := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add h1 h2

/-- The feasible set is closed. -/
theorem isClosed_feasibleSet : IsClosed feasibleSet := by
  simp only [feasibleSet, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_biInter fun j _ ↦ isClosed_le continuous_const (by fun_prop))

/-- The feasible set has interior points. -/
theorem nonempty_interior_feasibleSet : (interior feasibleSet).Nonempty := by
  have ho : IsOpen feasibleInterior := by
    simp only [feasibleInterior, ofPred_and, ofPred_forall]
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_biInter_finset fun j _ ↦ isOpen_lt continuous_const (by fun_prop))
  exact ⟨minPoint, interior_maximal feasibleInterior_subset ho minPoint_mem⟩

/-- The test points `y j`, `j = 0, 1, 3, 4, 5, 6`, are infeasible. -/
theorem point_notMem {j : ℕ} (hj : j ∈ ({0, 1, 3, 4, 5, 6} : Finset ℕ)) :
    point j ∉ feasibleSet := fun h ↦ by
  have := h.2 j hj
  rw [sub_self, inner_zero_right] at this
  norm_num at this

/-! ### The objective and the counterexample -/

/-- The objective `f x = max (N (⟪c, x - x*⟫ - 1)) ‖x - x*‖` with `c = (5 / 4) cutVec 2`,
`‖c‖ ≤ 1`. -/
noncomputable def objective (N : ℝ) (x : ℝ²) : ℝ :=
  max (N * (⟪(5 / 4 : ℝ) • cutVec 2, x - minPoint⟫_ℝ - 1)) ‖x - minPoint‖

/-- The objective is convex. -/
theorem convexOn_objective (N : ℝ) : ConvexOn ℝ univ (objective N) := by
  refine ConvexOn.sup ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩ ?_
  · simp only [inner_sub_right, inner_add_right, real_inner_smul_right, smul_eq_mul]
    linear_combination (N * (⟪(5 / 4 : ℝ) • cutVec 2, minPoint⟫_ℝ + 1)) * hab
  · simpa [dist_eq_norm] using convexOn_univ_dist minPoint

/-- On the ball `B(x*, 1)` the objective is the distance to `x*`. -/
theorem objective_eq_norm {N : ℝ} (hN : 0 ≤ N) {x : ℝ²} (hx : x ∈ closedBall minPoint 1) :
    objective N x = ‖x - minPoint‖ := by
  have h1 : ‖(5 / 4 : ℝ) • cutVec 2‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_cutVec_two_le]
  have h2 := (real_inner_le_norm ((5 / 4 : ℝ) • cutVec 2) (x - minPoint)).trans
    (mul_le_mul h1 (mem_closedBall_iff_norm.1 hx) (norm_nonneg _) zero_le_one)
  exact max_eq_right ((mul_nonpos_of_nonneg_of_nonpos hN (by linarith)).trans (norm_nonneg _))

/-- **The Lipschitz condition of [Nesterov, Theorem 3.2.11][Nesterov] gives no bound for early
steps.** In the plane there are a compact convex `Q` with interior points in the unit disk and
`x* ∈ Q` such that for every `K` there are a convex `f` with the unique minimizer `x*`,
`1`-Lipschitz on `B(x*, 1)`, and a run of the ellipsoid method from the unit disk (`y 0 = 0`,
`R = 1`, `H 0 = I`) whose feasible points among `y 0, …, y 7` are exactly `y 2` and `y 7`, with
`f ≥ f x* + K` at both. So for `3 ≤ k ≤ 7`, no bound `f - f* ≤ C M R` can hold for the best of the
feasible points among the first `k` test points, whatever `C` depends on (`k`, `n`, `Q`, `R`), even
if the next feasible point is counted. For small volume ratios the condition does suffice
(`ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_two_mul_le_one`). -/
theorem exists_forall_le : ∃ (Q : Set ℝ²) (xs : ℝ²), Convex ℝ Q ∧ IsClosed Q ∧
    (interior Q).Nonempty ∧ Q ⊆ closedBall 0 1 ∧ xs ∈ Q ∧
    ∀ K : ℝ, ∃ (f : ℝ² → ℝ) (y g : ℕ → ℝ²) (H : ℕ → ℝ² →L[ℝ] ℝ²), ConvexOn ℝ univ f ∧
      (∀ x ≠ xs, f xs < f x) ∧ LipschitzOnWith 1 f (closedBall xs 1) ∧ y 0 = 0 ∧
      H 0 = (1 : ℝ) ^ 2 • 1 ∧ IsEllipsoidRun f Q y g H ∧
      (∀ j ≤ 7, y j ∈ Q ↔ j = 2 ∨ j = 7) ∧ ∀ j ≤ 7, y j ∈ Q → f xs + K ≤ f (y j) := by
  refine ⟨feasibleSet, minPoint, convex_feasibleSet, isClosed_feasibleSet,
    nonempty_interior_feasibleSet, fun x hx ↦ mem_closedBall_zero_iff.2 hx.1,
    feasibleInterior_subset minPoint_mem, fun K ↦ ?_⟩
  set N : ℝ := 50 * |K| + 100 with hN
  have hN0 : 0 < N := by positivity
  have hmin : objective N minPoint = 0 := by
    rw [objective_eq_norm hN0.le (mem_closedBall_self zero_le_one), sub_self, norm_zero]
  have hval : ∀ {x : ℝ²}, 408 / 500 < ⟪cutVec 2, x - minPoint⟫_ℝ →
      |K| + 2 ≤ N * (⟪(5 / 4 : ℝ) • cutVec 2, x - minPoint⟫_ℝ - 1) := fun {x} hx ↦ by
    have h1 : 1 / 50 < ⟪(5 / 4 : ℝ) • cutVec 2, x - minPoint⟫_ℝ - 1 := by
      rw [real_inner_smul_left]
      linarith
    linarith [mul_le_mul_of_nonneg_left h1.le hN0.le]
  have hle : ∀ {x : ℝ²}, 408 / 500 < ⟪cutVec 2, x - minPoint⟫_ℝ → K ≤ objective N x := fun hx ↦
    (by linarith [le_abs_self K, hval hx] : K ≤ _).trans (le_max_left _ _)
  -- the cutting vectors, with the subgradient of the objective at `y 2`
  set g' : ℕ → ℝ² := fun k ↦ if k = 2 then (N * (5 / 4)) • cutVec 2 else cutVec k with hg'
  have hstep : ∀ k < 7, point (k + 1) = ellipsoidCenter 2 (shape k) (g' k) (point k) ∧
      shape (k + 1) = ellipsoidShape 2 (shape k) (g' k) := fun k hk ↦ by
    by_cases h2 : k = 2
    · subst h2
      have e : g' 2 = (N * (5 / 4)) • cutVec 2 := by simp [hg']
      rw [e, ellipsoidCenter_smul _ _ _ _ (by positivity),
        ellipsoidShape_smul _ _ _ (by positivity)]
      exact point_succ_and_shape_succ 2 hk
    · have e : g' k = cutVec k := by simp [hg', h2]
      rw [e]
      exact point_succ_and_shape_succ k hk
  have hcases : ∀ k < 7, k ≠ 2 → k ∈ ({0, 1, 3, 4, 5, 6} : Finset ℕ) := by decide
  have hne : ∀ k < 7, point k ∉ feasibleSet → k ≠ 2 := by
    rintro k - hk rfl
    exact hk (feasibleInterior_subset point_two_mem)
  have hfin : ((Module.finrank ℝ ℝ² : ℕ) : ℝ) = 2 := by simp
  have hex : ∃ y g H, IsEllipsoidRun (objective N) feasibleSet y g H ∧
      (∀ k ≤ 7, y k = point k ∧ H k = shape k) ∧ ∀ k < 7, g k = g' k := by
    refine exists_isEllipsoidRun (K := 7) (y' := point) (g' := g')
      (H' := shape) (convexOn_objective N) convex_feasibleSet isClosed_feasibleSet
      ⟨_, feasibleInterior_subset minPoint_mem⟩ (fun k hk hkQ ↦ ?_) (fun k hk hkQ ↦ ?_)
      (fun k hk hkQ x hx ↦ ?_) (fun k hk ↦ by rw [hfin]; exact (hstep k hk).1)
      (fun k hk ↦ by rw [hfin]; exact (hstep k hk).2)
    · -- the subgradient at `y 2`
      have h2 : k = 2 := by
        by_contra h2
        exact point_notMem (hcases k hk h2) hkQ
      subst h2
      have e : g' 2 = N • (5 / 4 : ℝ) • cutVec 2 := by simp [hg', smul_smul]
      rw [e, hasSubgradientAt_coe_iff]
      intro x
      have h1 := hval lt_inner_point_two
      have h5 : ‖point 2 - minPoint‖ ≤ 2 := (norm_sub_le _ _).trans (by
        linarith [(feasibleInterior_subset point_two_mem).1,
          (feasibleInterior_subset minPoint_mem).1])
      have h3 : ⟪x - point 2, N • (5 / 4 : ℝ) • cutVec 2⟫_ℝ =
          N * (⟪(5 / 4 : ℝ) • cutVec 2, x - minPoint⟫_ℝ -
            ⟪(5 / 4 : ℝ) • cutVec 2, point 2 - minPoint⟫_ℝ) := by
        rw [real_inner_comm, real_inner_smul_left, ← inner_sub_right, sub_sub_sub_cancel_right]
      rw [h3, objective, max_eq_left (by linarith [abs_nonneg K])]
      exact le_trans (by linarith) (le_max_left _ _)
    · have h2 := hne k hk hkQ
      have e : g' k = cutVec k := by simp [hg', h2]
      intro h0
      have := (feasibleInterior_subset minPoint_mem).2 k (hcases k hk h2)
      rw [← e, h0, inner_zero_left] at this
      norm_num at this
    · have h2 := hne k hk hkQ
      have e : g' k = cutVec k := by simp [hg', h2]
      rw [e]
      exact le_trans (by norm_num) (hx.2 k (hcases k hk h2))
  obtain ⟨y, g, H, hrun, hyH, -⟩ := hex
  have hiff : ∀ j ≤ 7, y j ∈ feasibleSet ↔ j = 2 ∨ j = 7 := fun j hj ↦ by
    rw [(hyH j hj).1]
    refine ⟨fun hjQ ↦ ?_, ?_⟩
    · by_contra! hne'
      exact point_notMem (hcases j (lt_of_le_of_ne hj hne'.2) hne'.1) hjQ
    · rintro (rfl | rfl)
      · exact feasibleInterior_subset point_two_mem
      · exact feasibleInterior_subset point_seven_mem
  refine ⟨objective N, y, g, H, convexOn_objective N, fun x hx ↦ ?_, ?_, ?_, ?_, hrun, hiff,
    fun j hj hjQ ↦ ?_⟩
  · rw [hmin]
    exact (norm_pos_iff.2 (sub_ne_zero.2 hx)).trans_le (le_max_right _ _)
  · refine LipschitzOnWith.of_le_add fun x hx z hz ↦ ?_
    rw [objective_eq_norm hN0.le hx, objective_eq_norm hN0.le hz, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub x z minPoint]
  · rw [(hyH 0 (by norm_num)).1, point]
    ext i
    fin_cases i <;> simp
  · rw [(hyH 0 (by norm_num)).2, shape]
    ext v i
    rw [symOp_apply]
    fin_cases i <;> simp
  · rw [(hyH j hj).1, hmin, zero_add]
    rcases (hiff j hj).1 hjQ with rfl | rfl
    · exact hle lt_inner_point_two
    · exact hle lt_inner_point_seven

/-- **The constant `M R` is too small for the best of the test points computed so far** (a
counterexample to [Nesterov, Theorem 3.2.11][Nesterov] as printed), even for a linear `f` (which is
Lipschitz everywhere) on a ball: in dimension `n ≥ 2`, for `Q = B(0, R)`, `f x = M ⟪e, x⟫` with a
unit vector `e` and the minimizer `x* = -R e`, the first test point `y 0 = 0` has
`f (y 0) - f x* = M R`, which exceeds the right-hand side
`M R (1 - 1 / (n + 1)²)^(k/2) (vol B(y 0, R) / vol Q)^(1/n)` of the theorem for `k = 1`. -/
theorem exists_lt_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Module.finrank ℝ E) {M : NNReal} (hM : 0 < M) {R : ℝ}
    (hR : 0 < R) : ∃ (f : E → ℝ) (xs : E) (y g : ℕ → E) (H : ℕ → E →L[ℝ] E),
      ConvexOn ℝ univ f ∧ LipschitzWith M f ∧ xs ∈ closedBall 0 R ∧
      IsMinOn f (closedBall 0 R) xs ∧ y 0 = 0 ∧ H 0 = R ^ 2 • 1 ∧
      IsEllipsoidRun f (closedBall 0 R) y g H ∧ y 0 ∈ closedBall 0 R ∧
      ∀ j < 1, M * R * ((1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ (((1 : ℕ) : ℝ) / 2) *
        (μ.real (closedBall (y 0) R) / μ.real (closedBall 0 R)) ^
          (1 / (Module.finrank ℝ E : ℝ))) < f (y j) - f xs := by
  have hM' : (0 : ℝ) < M := hM
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hconv : ConvexOn ℝ univ fun x : E ↦ M * ⟪e, x⟫_ℝ := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
    ring
  obtain ⟨y, g, H, hrun, hyH, -⟩ := exists_isEllipsoidRun (K := 0) (y' := fun _ ↦ (0 : E))
    (g' := fun _ ↦ 0) (H' := fun _ ↦ R ^ 2 • 1) hconv (convex_closedBall (0 : E) R)
    isClosed_closedBall ⟨0, mem_closedBall_self hR.le⟩ (by simp) (by simp) (by simp) (by simp)
    (by simp)
  have hy0 : y 0 = 0 := (hyH 0 le_rfl).1
  refine ⟨fun x ↦ M * ⟪e, x⟫_ℝ, -(R • e), y, g, H, hconv, ?_, ?_, fun x hx ↦ ?_, hy0,
    (hyH 0 le_rfl).2, hrun, ?_, fun j hj ↦ ?_⟩
  · refine LipschitzWith.of_le_add_mul M fun x z ↦ ?_
    have h := real_inner_le_norm e (x - z)
    rw [he, one_mul, inner_sub_right] at h
    rw [dist_eq_norm]
    linarith [mul_le_mul_of_nonneg_left h hM'.le]
  · simp [norm_smul, he, abs_of_pos hR]
  · have h := (abs_le.1 (abs_real_inner_le_norm e x)).1
    rw [he, one_mul] at h
    have h1 : -R ≤ ⟪e, x⟫_ℝ := by linarith [mem_closedBall_zero_iff.1 hx]
    simp only [mem_ofPred_eq, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      he]
    exact mul_le_mul_of_nonneg_left (by linarith) hM'.le
  · rw [hy0]
    exact mem_closedBall_self hR.le
  · obtain rfl : j = 0 := by omega
    have hB : 0 < μ.real (closedBall (0 : E) R) :=
      ENNReal.toReal_pos (measure_closedBall_pos μ 0 hR).ne' measure_closedBall_lt_top.ne
    rw [hy0, div_self hB.ne', Real.one_rpow, mul_one]
    simp only [inner_zero_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he]
    have h1 : (1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ (((1 : ℕ) : ℝ) / 2) < 1 :=
      Real.rpow_lt_one (one_sub_one_div_sq_nonneg _) (sub_lt_self _ (by positivity)) (by norm_num)
    nlinarith [mul_pos hM' hR]

end EllipsoidMethodCounterexample

end ConvexAnalysis
