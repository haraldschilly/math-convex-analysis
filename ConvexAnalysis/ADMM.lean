/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Splitting

/-!
# The alternating direction method of multipliers

The **alternating direction method of multipliers** (ADMM) for
`min f x + g z` subject to `A x + B z = c`, with proper convex `f : H → EReal`, `g : G → EReal`,
bounded linear `A : H →L[ℝ] K`, `B : G →L[ℝ] K` between real Hilbert spaces, `c : K` and a
penalty `ρ > 0`, in the form of [Beck, Section 15.2][Beck]:
* `x (k + 1) ∈ argmin f + (ρ / 2) ‖A · + B z k - c + y k / ρ‖²`,
* `z (k + 1) ∈ argmin g + (ρ / 2) ‖A x (k + 1) + B · - c + y k / ρ‖²`,
* `y (k + 1) = y k + ρ (A x (k + 1) + B z (k + 1) - c)`.

The iterates are given as minimizers of the subproblems, so no uniqueness is needed; the
subproblems are assumed solvable for every right-hand side ([Beck, Assumption 15.2 (D)][Beck]).
The convergence proof is Gabay's: ADMM is the Douglas–Rachford method applied to the dual
problem, a sum of two maximal monotone operators on `K`.

## Main definitions

* `ConvexAnalysis.admmDualOp f A c`: the dual operator `y ↦ {c - A x | -A† y ∈ ∂f x}`.

## Main statements

* `ConvexAnalysis.ConvexFun.hasSubgradientAt_of_isMinOn_add_norm_sq`: at a minimizer `p` of
  `f + (ρ / 2) ‖A · + w‖²`, `-ρ A† (A p + w) ∈ ∂f p` (no sum rule needed).
* `ConvexAnalysis.ConvexFun.isMaximalMonotone_admmDualOp`: the dual operator is maximal monotone
  when the subproblems are solvable; for `B = -id` they are proximal steps and always solvable
  (`ConvexAnalysis.ConvexFun.exists_isMinOn_add_norm_neg_id_add_sq`);
  `ConvexAnalysis.zero_mem_admmDualOp_add_iff`: the zeros of the sum of the two dual operators
  are the Lagrange multipliers. A Kuhn–Tucker point
  `(x, z, y)` gives a primal solution (`ConvexAnalysis.isMinOn_add_of_kkt`) and a dual solution
  of the dual problem `max -f* (-A† y) - g* (-B† y) - ⟪c, y⟫` of [Beck, (15.2)][Beck] with zero
  gap (`ConvexAnalysis.isMaxOn_admmDual_of_kkt`).
* `ConvexAnalysis.admm_douglasRachfordStep`: **ADMM is the Douglas–Rachford method for the dual
  problem** ([Gabay][Gabay1983]; [BC, Exercise 26.7][BC]): with
  `w k = y (k + 1) + ρ (c - B z (k + 1))`, `w (k + 1)` is the Douglas–Rachford step
  `ConvexAnalysis.douglasRachfordStep` of the two dual operators at `w k`, and the shadow
  sequence is `y (k + 1)`.
* `ConvexAnalysis.admm_exists_tendsto_toWeakSpace`: **convergence of ADMM**: if a Kuhn–Tucker
  point exists, the multipliers `y k` converge weakly to a Lagrange multiplier (in finite
  dimension in norm, `ConvexAnalysis.admm_exists_tendsto`), the residuals `A x k + B z k - c` and
  `B z (k + 1) - B z k` tend to `0`, and `f (x k) + g (z k)` tends to the optimal value.

## Implementation notes

The dual operators are `T_f y = {-A x | -A† y ∈ ∂f x}` and `T_g y = {c - B z | -B† y ∈ ∂g z}`,
contained in the subdifferentials of `y ↦ f* (-A† y)` and `y ↦ g* (-B† y) + ⟪c, y⟫`; their
maximal monotonicity comes from the solvability of the subproblems through Minty's theorem, so
no qualification condition for the subdifferential of `f* ∘ (-A†)` is needed. The case
`min f x + g (L x)` is `A = L`, `B = -id`, `c = 0`. The primal iterates need not converge without
further assumptions (for example injectivity of `A` and `B` in finite dimension). Relaxed and
linearized variants, dual step sizes other than `ρ`, and the ergodic `O(1 / k)` rate of
[Beck, Theorem 15.4][Beck] are not formalized. ADMM goes back to
[Gabay–Mercier][GabayMercier1976] (see the notes to [Beck, Chapter 15][Beck]). optlib formalizes
ADMM in finite dimension for real-valued `f`, `g`, with a dual step size `τ ρ`,
`τ ∈ (0, (1 + √5) / 2)`; the proof here is independent of it.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 15.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapter 26.
* [D. Gabay, B. Mercier, *A dual algorithm for the solution of nonlinear variational problems via
  finite element approximation*][GabayMercier1976], Comput. Math. Appl. 2 (1976), 17–40.
* [D. Gabay, *Applications of the method of multipliers to variational inequalities*][Gabay1983],
  in M. Fortin, R. Glowinski (eds.), *Augmented Lagrangian Methods*, North-Holland, 1983,
  299–331.
* [J. Eckstein, D. P. Bertsekas, *On the Douglas–Rachford splitting method and the proximal point
  algorithm for maximal monotone operators*][EcksteinBertsekas1992], Math. Program. 55 (1992),
  293–318.
* [S. Boyd, N. Parikh, E. Chu, B. Peleato, J. Eckstein, *Distributed optimization and statistical
  learning via the alternating direction method of multipliers*][BoydParikhChuPeleatoEckstein2011],
  Found. Trends Mach. Learn. 3 (2011), 1–122.

## Tags

alternating direction method of multipliers, ADMM, Douglas–Rachford splitting, dual problem,
Lagrange multiplier, augmented Lagrangian, maximal monotone operator
-/

@[expose] public section

open Set Filter Topology Bornology Finset
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

variable {H G K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : G → EReal}

section Subproblem

/-- **Optimality condition of the ADMM subproblems**: at a minimizer `p` of
`f + (ρ / 2) ‖A · + w‖²` for a proper convex `f`, `-ρ A† (A p + w) ∈ ∂f p`. No lower
semicontinuity or sum rule is needed: the proof compares `p` with the points of the segment to
any `y`, as for proximal points (`ConvexAnalysis.IsProxAt.hasSubgradientAt`). -/
theorem ConvexFun.hasSubgradientAt_of_isMinOn_add_norm_sq [CompleteSpace H] [CompleteSpace K]
    (hf : ConvexFun f) (hp : IsProper f) (A : H →L[ℝ] K) {ρ : ℝ} {w : K} {p : H}
    (h : IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 : ℝ) : EReal)) univ p) :
    HasSubgradientAt f (-(ρ • (A†) (A p + w))) p := by
  have hmin : ∀ u, f p + ((ρ / 2 * ‖A p + w‖ ^ 2 : ℝ) : EReal) ≤
      f u + ((ρ / 2 * ‖A u + w‖ ^ 2 : ℝ) : EReal) := fun u ↦ h (mem_univ u)
  have hlt : f p < ⊤ := by
    obtain ⟨u, hu⟩ := hp.nonempty_effectiveDomain
    by_contra hne
    rw [not_lt, top_le_iff] at hne
    have := hmin u
    rw [hne, EReal.top_add_coe, top_le_iff] at this
    exact (EReal.add_lt_top hu.ne (EReal.coe_ne_top _)).ne this
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f p = r := ⟨_, (EReal.coe_toReal hlt.ne (hp.ne_bot p)).symm⟩
  rw [hasSubgradientAt_iff_of_eq_coe hr]
  intro y
  rcases eq_or_ne (f y) ⊤ with hy | hy
  · rw [hy]
    exact le_top
  obtain ⟨s, hs⟩ : ∃ s : ℝ, f y = s := ⟨_, (EReal.coe_toReal hy (hp.ne_bot y)).symm⟩
  rw [hs, EReal.coe_le_coe_iff, inner_neg_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  set D := A (y - p)
  set v := A p + w
  set a := (s - r) + ρ * ⟪D, v⟫_ℝ
  set b := ρ / 2 * ‖D‖ ^ 2
  -- comparison with `p + t (y - p)`
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + t * b := by
    intro t ht0 ht1
    have hconv := hf.apply_smul_add_smul_le (x := p) (y := y) hr.le hs.le (sub_nonneg.2 ht1)
      ht0.le (sub_add_cancel 1 t)
    have h1 := hmin ((1 - t) • p + t • y)
    rw [hr] at h1
    have h2 : ((r + ρ / 2 * ‖v‖ ^ 2 : ℝ) : EReal) ≤
        (((1 - t) * r + t * s + ρ / 2 * ‖A ((1 - t) • p + t • y) + w‖ ^ 2 : ℝ) : EReal) := by
      rw [EReal.coe_add, EReal.coe_add]
      exact h1.trans (add_le_add hconv le_rfl)
    rw [EReal.coe_le_coe_iff] at h2
    have e : A ((1 - t) • p + t • y) + w = v + t • D := by
      simp only [D, v, map_add, map_smul, map_sub]
      module
    rw [e, norm_add_sq_real v (t • D), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht0.le, mul_pow] at h2
    have h3 : 0 ≤ t * (a + t * b) := by
      simp only [a, b]
      rw [real_inner_comm] at h2
      nlinarith
    exact (mul_nonneg_iff_of_pos_left ht0).1 h3
  -- let `t → 0`
  have ha : 0 ≤ a := by
    refine ge_of_tendsto (f := fun t : ℝ ↦ a + t * b) (x := 𝓝[>] 0) ?_ ?_
    · have : Continuous (fun t : ℝ ↦ a + t * b) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using key t ht.1 ht.2
  simp only [a] at ha
  linarith

/-- The ADMM subproblem `min f + (ρ / 2) ‖v - w‖²` is a proximal step: it has a solution, the
proximal point `prox_{f / ρ} w`, for a lower semicontinuous convex `f` on a Hilbert space. -/
theorem ConvexFun.exists_isMinOn_add_norm_sub_sq [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {ρ : ℝ} (hρ : 0 < ρ) (w : H) :
    ∃ v, IsMinOn (fun v ↦ f v + ((ρ / 2 * ‖v - w‖ ^ 2 : ℝ) : EReal)) univ v := by
  have h := ((isProxAt_const_mul_iff_forall (inv_pos.2 hρ)).1
    ((hf.const_mul (inv_pos.2 hρ).le).isProxAt_prox
      (lowerSemicontinuous_const_mul hlsc (inv_pos.2 hρ).le) w))
  refine ⟨prox (fun x ↦ ((ρ⁻¹ : ℝ) : EReal) * f x) w, isMinOn_iff.2 fun v _ ↦ ?_⟩
  have e : ∀ u : H, ‖u - w‖ ^ 2 / (2 * ρ⁻¹) = ρ / 2 * ‖u - w‖ ^ 2 := fun u ↦ by
    field_simp
  simpa only [e] using h v

/-- The solvability hypothesis of ADMM for `B = -id` (the problem `min f x + g (A x)` with the
constraint `A x - z = 0`): the `z`-subproblems are proximal steps. -/
theorem ConvexFun.exists_isMinOn_add_norm_neg_id_add_sq [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {ρ : ℝ} (hρ : 0 < ρ) (w : H) :
    ∃ v, IsMinOn (fun v ↦ f v +
      ((ρ / 2 * ‖(-ContinuousLinearMap.id ℝ H) v + w‖ ^ 2 : ℝ) : EReal)) univ v := by
  obtain ⟨v, hv⟩ := hf.exists_isMinOn_add_norm_sub_sq hlsc hρ w
  have e : ∀ u : H, ‖(-ContinuousLinearMap.id ℝ H) u + w‖ = ‖u - w‖ := fun u ↦ by
    rw [neg_apply, ContinuousLinearMap.id_apply, neg_add_eq_sub, norm_sub_rev]
  exact ⟨v, by simpa only [e] using hv⟩

end Subproblem

section DualOperator

variable [CompleteSpace H] [CompleteSpace K]

/-- The **dual operator** of ADMM, `T y = {c - A x | -A† y ∈ ∂f x}`, that is
`c - A ∘ (∂f)⁻¹ ∘ (-A†)` (the operator `-L ∘ A⁻¹ ∘ (-L*)` of [BC, Proposition 26.5 (ii)][BC],
shifted by `c`). It is monotone for every `f` (`ConvexAnalysis.isMonotoneOp_admmDualOp`) and
contained in the subdifferential of `y ↦ f* (-A† y) + ⟪c, y⟫`. The zeros of the sum of the two
dual operators of `min f x + g z` subject to `A x + B z = c` are the Lagrange multipliers
(`ConvexAnalysis.zero_mem_admmDualOp_add_iff`). -/
def admmDualOp (f : H → EReal) (A : H →L[ℝ] K) (c : K) (y : K) : Set K :=
  {u | ∃ x, HasSubgradientAt f (-((A†) y)) x ∧ c - A x = u}

/-- The dual operator of ADMM is monotone, for every `f`. -/
theorem isMonotoneOp_admmDualOp (f : H → EReal) (A : H →L[ℝ] K) (c : K) :
    IsMonotoneOp (admmDualOp f A c) := by
  rintro y y' _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
  have h := isMonotoneOp_subdifferential f hx hx'
  rw [neg_sub_neg, ← map_sub, ContinuousLinearMap.adjoint_inner_right] at h
  rw [sub_sub_sub_cancel_left, ← map_sub, real_inner_comm, ← neg_sub x x', map_neg,
    ← neg_sub y' y, inner_neg_neg]
  exact h

/-- If `-A† y ∈ ∂f x`, then `J_{ρ T} (y + ρ (c - A x)) = y` for the dual operator `T` of ADMM and
`ρ > 0`. -/
theorem resolventMap_admmDualOp {A : H →L[ℝ] K} {c : K} {ρ : ℝ} (hρ : 0 < ρ) {x : H} {y : K}
    (h : HasSubgradientAt f (-((A†) y)) x) :
    resolventMap (fun v ↦ ρ • admmDualOp f A c v) (y + ρ • (c - A x)) = y :=
  ((isMonotoneOp_admmDualOp f A c).const_smul hρ.le).resolventMap_eq (by
    rw [add_sub_cancel_left]
    exact smul_mem_smul_set ⟨x, h, rfl⟩)

/-- The dual operator of ADMM is **maximal monotone** if `f` is proper and convex and the ADMM
subproblems `min f + (ρ / 2) ‖A · + w‖²` have solutions for every `w` ([Beck, Assumption 15.2
(D)][Beck] with `G = 0`): `id + ρ T` is then surjective (Minty's theorem). -/
theorem ConvexFun.isMaximalMonotone_admmDualOp (hf : ConvexFun f) (hp : IsProper f)
    (A : H →L[ℝ] K) (c : K) {ρ : ℝ} (hρ : 0 < ρ)
    (hsol : ∀ w, ∃ x, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 : ℝ) : EReal)) univ x) :
    IsMaximalMonotone (admmDualOp f A c) := by
  refine ((isMonotoneOp_admmDualOp f A c).isMaximalMonotone_iff_forall_resolvent_const_smul_nonempty
    hρ).2 fun v ↦ ?_
  obtain ⟨x, hx⟩ := hsol (ρ⁻¹ • v - c)
  have h := hf.hasSubgradientAt_of_isMinOn_add_norm_sq hp A hx
  rw [← map_smul] at h
  refine ⟨ρ • (A x + (ρ⁻¹ • v - c)), ?_⟩
  rw [mem_resolvent]
  have e : v - ρ • (A x + (ρ⁻¹ • v - c)) = ρ • (c - A x) := by
    rw [smul_add, smul_sub, smul_inv_smul₀ hρ.ne']
    module
  rw [e]
  exact smul_mem_smul_set ⟨x, h, rfl⟩

/-- The zeros of the sum of the dual operators of ADMM are the **Lagrange multipliers** of
`min f x + g z` subject to `A x + B z = c`: `0 ∈ T_g y + T_f y` iff there are `x`, `z` with
`-A† y ∈ ∂f x`, `-B† y ∈ ∂g z` and `A x + B z = c` (the Kuhn–Tucker conditions). -/
theorem zero_mem_admmDualOp_add_iff [CompleteSpace G] {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c y : K} :
    0 ∈ admmDualOp g B c y + admmDualOp f A 0 y ↔
      ∃ x z, HasSubgradientAt f (-((A†) y)) x ∧ HasSubgradientAt g (-((B†) y)) z ∧
        A x + B z = c := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, _, ⟨x, hx, rfl⟩, h⟩
    refine ⟨x, z, hx, hz, ?_⟩
    have h' : c - B z + (0 - A x) = 0 := h
    calc A x + B z = c - (c - B z + (0 - A x)) := by abel
      _ = c := by rw [h', sub_zero]
  · rintro ⟨x, z, hx, hz, h⟩
    refine ⟨_, ⟨z, hz, rfl⟩, _, ⟨x, hx, rfl⟩, ?_⟩
    change c - B z + (0 - A x) = 0
    rw [← h]
    abel

/-- A **Kuhn–Tucker point** `(x, z, y)` of `min f x + g z` subject to `A x + B z = c` gives a
minimizer `(x, z)`: no convexity or qualification is needed. -/
theorem isMinOn_add_of_kkt [CompleteSpace G] {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c y : K} {x : H}
    {z : G} (hx : HasSubgradientAt f (-((A†) y)) x) (hz : HasSubgradientAt g (-((B†) y)) z)
    (hc : A x + B z = c) :
    IsMinOn (fun p : H × G ↦ f p.1 + g p.2) {p | A p.1 + B p.2 = c} (x, z) := by
  rintro ⟨x', z'⟩ (hc' : A x' + B z' = c)
  obtain ⟨a, ha⟩ := hx.exists_coe
  obtain ⟨b, hb⟩ := hz.exists_coe
  have h1 := hx.le x'
  have h2 := hz.le z'
  rw [ha] at h1
  rw [hb] at h2
  change f x + g z ≤ f x' + g z'
  rw [ha, hb]
  have e : ⟪x' - x, -((A†) y)⟫_ℝ + ⟪z' - z, -((B†) y)⟫_ℝ = 0 := by
    rw [inner_neg_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, ← neg_add, ← inner_add_left, map_sub, map_sub,
      show A x' - A x + (B z' - B z) = (A x' + B z') - (A x + B z) by abel, hc', hc, sub_self,
      inner_zero_left, neg_zero]
  calc ((a : EReal) + b) = ((a + ⟪x' - x, -((A†) y)⟫_ℝ : ℝ) : EReal) +
        ((b + ⟪z' - z, -((B†) y)⟫_ℝ : ℝ) : EReal) := by
          rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
          linarith
    _ ≤ f x' + g z' := by
      rw [EReal.coe_add a, EReal.coe_add b]
      exact add_le_add h1 h2

/-- A **Kuhn–Tucker point** `(x, z, y)` of `min f x + g z` subject to `A x + B z = c` gives a
solution `y` of the dual problem [Beck, (15.2)][Beck]: `y` maximizes the dual function
`q v = -f* (-A† v) - g* (-B† v) - ⟪c, v⟫`, and `q y = f x + g z` (zero duality gap). No convexity
is needed. -/
theorem isMaxOn_admmDual_of_kkt [CompleteSpace G] {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c y : K}
    {x : H} {z : G} (hx : HasSubgradientAt f (-((A†) y)) x)
    (hz : HasSubgradientAt g (-((B†) y)) z) (hc : A x + B z = c) :
    IsMaxOn (fun v ↦ -fenchelConjugate f (-((A†) v)) - fenchelConjugate g (-((B†) v)) -
        ((⟪c, v⟫_ℝ : ℝ) : EReal)) univ y ∧
      -fenchelConjugate f (-((A†) y)) - fenchelConjugate g (-((B†) y)) -
        ((⟪c, y⟫_ℝ : ℝ) : EReal) = f x + g z := by
  obtain ⟨a, ha⟩ := hx.exists_coe
  obtain ⟨b, hb⟩ := hz.exists_coe
  have hval : ∀ v, (-(⟪x, -((A†) v)⟫_ℝ - a) + -(⟪z, -((B†) v)⟫_ℝ - b) + -⟪c, v⟫_ℝ : ℝ) =
      a + b := fun v ↦ by
    rw [inner_neg_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, ← hc, inner_add_left]
    ring
  have e : ∀ v (s t : EReal), -s - t - ((⟪c, v⟫_ℝ : ℝ) : EReal) =
      -s + -t + ((-⟪c, v⟫_ℝ : ℝ) : EReal) := fun v s t ↦ by
    rw [sub_eq_add_neg, sub_eq_add_neg, EReal.coe_neg]
  have heq : -fenchelConjugate f (-((A†) y)) - fenchelConjugate g (-((B†) y)) -
      ((⟪c, y⟫_ℝ : ℝ) : EReal) = ((a + b : ℝ) : EReal) := by
    rw [e, (hasSubgradientAt_iff_fenchelConjugate_eq ha).1 hx,
      (hasSubgradientAt_iff_fenchelConjugate_eq hb).1 hz, ← EReal.coe_neg, ← EReal.coe_neg,
      ← EReal.coe_add, ← EReal.coe_add, hval]
  refine ⟨fun v _ ↦ ?_, by rw [heq, ha, hb, EReal.coe_add]⟩
  have h1 := EReal.neg_le_neg_iff.2 (inner_sub_le_fenchelConjugate f x (-((A†) v)))
  have h2 := EReal.neg_le_neg_iff.2 (inner_sub_le_fenchelConjugate g z (-((B†) v)))
  rw [ha, ← EReal.coe_sub, ← EReal.coe_neg] at h1
  rw [hb, ← EReal.coe_sub, ← EReal.coe_neg] at h2
  change -fenchelConjugate f (-((A†) v)) - fenchelConjugate g (-((B†) v)) -
    ((⟪c, v⟫_ℝ : ℝ) : EReal) ≤ -fenchelConjugate f (-((A†) y)) - fenchelConjugate g (-((B†) y)) -
    ((⟪c, y⟫_ℝ : ℝ) : EReal)
  rw [heq, e, ← hval v, EReal.coe_add, EReal.coe_add]
  exact add_le_add (add_le_add h1 h2) le_rfl

end DualOperator

section ADMM

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace K] {x : ℕ → H} {z : ℕ → G}
  {y : ℕ → K} {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c : K} {ρ : ℝ}

omit [CompleteSpace G] in
/-- The optimality condition of the `x`-step of ADMM:
`-A† (y (k + 1) + ρ (B z k - B z (k + 1))) ∈ ∂f (x (k + 1))` ([Beck, (15.15)][Beck] with `G = 0`,
written with `y (k + 1)`). -/
theorem admm_hasSubgradientAt_fst (hf : ConvexFun f) (hfp : IsProper f) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (k : ℕ) :
    HasSubgradientAt f (-((A†) (y (k + 1) + ρ • (B (z k) - B (z (k + 1)))))) (x (k + 1)) := by
  have h := hf.hasSubgradientAt_of_isMinOn_add_norm_sq hfp A (w := B (z k) - c + ρ⁻¹ • y k)
    (by simpa only [add_sub_assoc, add_assoc] using hx k)
  have e : y (k + 1) + ρ • (B (z k) - B (z (k + 1))) =
      ρ • (A (x (k + 1)) + (B (z k) - c + ρ⁻¹ • y k)) := by
    rw [hy k, smul_add, smul_add, smul_inv_smul₀ hρ.ne']
    module
  rwa [e, map_smul]

omit [CompleteSpace H] in
/-- The optimality condition of the `z`-step of ADMM: `-B† y (k + 1) ∈ ∂g (z (k + 1))`
([Beck, (15.16)][Beck] with `Q = 0`). -/
theorem admm_hasSubgradientAt_snd (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (k : ℕ) :
    HasSubgradientAt g (-((B†) (y (k + 1)))) (z (k + 1)) := by
  have e' : ∀ v, A (x (k + 1)) + B v - c + ρ⁻¹ • y k =
      B v + (A (x (k + 1)) - c + ρ⁻¹ • y k) := fun v ↦ by abel
  have h := hg.hasSubgradientAt_of_isMinOn_add_norm_sq hgp B (w := A (x (k + 1)) - c + ρ⁻¹ • y k)
    (by simpa only [e'] using hz k)
  have e : y (k + 1) = ρ • (B (z (k + 1)) + (A (x (k + 1)) - c + ρ⁻¹ • y k)) := by
    rw [hy k, smul_add, smul_add, smul_inv_smul₀ hρ.ne']
    module
  rwa [e, map_smul]

/-- **ADMM is the Douglas–Rachford method for the dual problem** ([Gabay][Gabay1983],
[Eckstein–Bertsekas][EcksteinBertsekas1992], [BC, Exercise 26.7][BC]): for the dual operators
`T_g = admmDualOp g B c` and `T_f = admmDualOp f A 0` and the governing sequence
`w k = y (k + 1) + ρ (c - B z (k + 1))`, `J_{ρ T_g} (w k) = y (k + 1)`,
`J_{ρ T_f} (2 y (k + 1) - w k) = y (k + 2) + ρ (B z (k + 1) - B z (k + 2))`, and `w (k + 1)` is
the Douglas–Rachford step `ConvexAnalysis.douglasRachfordStep T_g T_f ρ` at `w k`. -/
theorem admm_douglasRachfordStep (hf : ConvexFun f) (hfp : IsProper f) (hg : ConvexFun g)
    (hgp : IsProper g) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (k : ℕ) :
    resolventMap (fun v ↦ ρ • admmDualOp g B c v) (y (k + 1) + ρ • (c - B (z (k + 1)))) =
        y (k + 1) ∧
      resolventMap (fun v ↦ ρ • admmDualOp f A 0 v)
          ((2 : ℝ) • y (k + 1) - (y (k + 1) + ρ • (c - B (z (k + 1))))) =
        y (k + 2) + ρ • (B (z (k + 1)) - B (z (k + 2))) ∧
      douglasRachfordStep (admmDualOp g B c) (admmDualOp f A 0) ρ
          (y (k + 1) + ρ • (c - B (z (k + 1)))) =
        y (k + 2) + ρ • (c - B (z (k + 2))) := by
  have h1 := resolventMap_admmDualOp (c := c) hρ (admm_hasSubgradientAt_snd hg hgp hρ hz hy k)
  have h2 := resolventMap_admmDualOp (c := 0) hρ (admm_hasSubgradientAt_fst hf hfp hρ hx hy (k + 1))
  have e : (2 : ℝ) • y (k + 1) - (y (k + 1) + ρ • (c - B (z (k + 1)))) =
      y (k + 2) + ρ • (B (z (k + 1)) - B (z (k + 2))) + ρ • (0 - A (x (k + 2))) := by
    rw [hy (k + 1)]
    module
  rw [show k + 1 + 1 = k + 2 from rfl] at h2
  refine ⟨h1, by rw [e, h2], ?_⟩
  rw [douglasRachfordStep, h1, e, h2]
  module

/-- **Convergence of ADMM** for `min f x + g z` subject to `A x + B z = c`, in the form of
[Beck, Section 15.2][Beck] (unscaled multipliers `y k`), with proper convex `f : H → EReal`,
`g : G → EReal`, bounded linear `A : H →L[ℝ] K`, `B : G →L[ℝ] K` between real Hilbert spaces and
`ρ > 0`: if the subproblems `min f + (ρ / 2) ‖A · + w‖²` and `min g + (ρ / 2) ‖B · + w‖²` have
solutions for every `w` ([Beck, Assumption 15.2 (D)][Beck] with `G = Q = 0`), the iterates
satisfy
`x (k + 1) ∈ argmin f + (ρ / 2) ‖A · + B z k - c + y k / ρ‖²`,
`z (k + 1) ∈ argmin g + (ρ / 2) ‖A x (k + 1) + B · - c + y k / ρ‖²`,
`y (k + 1) = y k + ρ (A x (k + 1) + B z (k + 1) - c)`,
and a Kuhn–Tucker point `(x⋆, z⋆, y⋆)` exists, then
* the multipliers `y k` converge weakly to a Lagrange multiplier `y'`: there are `x'`, `z'` with
  `-A† y' ∈ ∂f x'`, `-B† y' ∈ ∂g z'` and `A x' + B z' = c`, so `(x', z')` is a solution
  (`ConvexAnalysis.isMinOn_add_of_kkt`) and `y'` solves the dual problem
  (`ConvexAnalysis.isMaxOn_admmDual_of_kkt`);
* the residual `A x k + B z k - c` and `B z (k + 1) - B z k` tend to `0`;
* the objective values `f (x k) + g (z k)` converge to the optimal value `f x⋆ + g z⋆`.
The proof identifies ADMM with the Douglas–Rachford method for the dual operators
(`ConvexAnalysis.admm_douglasRachfordStep`, [Gabay][Gabay1983]), which are maximal monotone by the
solvability of the subproblems (`ConvexAnalysis.ConvexFun.isMaximalMonotone_admmDualOp`), and
uses the convergence of the Douglas–Rachford method
(`ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`); the objective
values are squeezed between the bounds of
[Boyd–Parikh–Chu–Peleato–Eckstein][BoydParikhChuPeleatoEckstein2011].
The primal iterates `x k`, `z k` need not converge. -/
theorem admm_exists_tendsto_toWeakSpace (hf : ConvexFun f) (hfp : IsProper f) (hg : ConvexFun g)
    (hgp : IsProper g) (hρ : 0 < ρ)
    (hfsol : ∀ w, ∃ u, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 : ℝ) : EReal)) univ u)
    (hgsol : ∀ w, ∃ v, IsMinOn (fun v ↦ g v + ((ρ / 2 * ‖B v + w‖ ^ 2 : ℝ) : EReal)) univ v)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ y', (∃ x' z', HasSubgradientAt f (-((A†) y')) x' ∧ HasSubgradientAt g (-((B†) y')) z' ∧
        A x' + B z' = c) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (y k)) atTop (𝓝 (toWeakSpace ℝ K y')) ∧
      Tendsto (fun k ↦ A (x k) + B (z k) - c) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ B (z (k + 1)) - B (z k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x k) + g (z k)) atTop (𝓝 (f xs + g zs)) := by
  set Tf := admmDualOp f A 0
  set Tg := admmDualOp g B c
  have hTf : IsMaximalMonotone Tf := hf.isMaximalMonotone_admmDualOp hfp A 0 hρ hfsol
  have hTg : IsMaximalMonotone Tg := hg.isMaximalMonotone_admmDualOp hgp B c hρ hgsol
  set W : ℕ → K := fun k ↦ y (k + 1) + ρ • (c - B (z (k + 1))) with hWdef
  have hgab := admm_douglasRachfordStep hf hfp hg hgp hρ hx hz hy
  -- the Douglas–Rachford method with relaxation `1`
  have hW : ∀ k, W (k + 1) =
      W k + (fun _ : ℕ ↦ (1 : ℝ)) k • (douglasRachfordStep Tg Tf ρ (W k) - W k) := fun k ↦ by
    simp only [one_smul, add_sub_cancel]
    exact ((hgab k).2.2).symm
  have hρ1 : ∀ k, (fun _ : ℕ ↦ (1 : ℝ)) k ∈ Icc (0 : ℝ) 2 := fun _ ↦ ⟨zero_le_one, one_le_two⟩
  have hsum1 : Tendsto (fun N ↦ ∑ k ∈ range N,
      (fun _ : ℕ ↦ (1 : ℝ)) k * (2 - (fun _ : ℕ ↦ (1 : ℝ)) k)) atTop atTop := by
    norm_num
    exact tendsto_natCast_atTop_atTop
  have hzero : 0 ∈ Tg ys + Tf ys := zero_mem_admmDualOp_add_iff.2 ⟨xs, zs, hxs, hzs, hcs⟩
  obtain ⟨zf, -, h0, hWz, hsh, -, -⟩ :=
    hTg.douglasRachford_exists_tendsto_toWeakSpace hTf hρ hρ1 hsum1 hW hzero
  have hres := hTg.douglasRachford_tendsto_sub hTf hρ hρ1 hsum1 hW hzero
  set y' := resolventMap (fun v ↦ ρ • Tg v) zf
  -- the multipliers
  have hy1 : Tendsto (fun k ↦ toWeakSpace ℝ K (y (k + 1))) atTop (𝓝 (toWeakSpace ℝ K y')) :=
    hsh.congr fun k ↦ by rw [(hgab k).1]
  -- `ρ (A x (k + 2) + B z (k + 1) - c) → 0`
  have hres' : Tendsto (fun k ↦ y (k + 2) + ρ • (B (z (k + 1)) - B (z (k + 2))) - y (k + 1))
      atTop (𝓝 0) := hres.congr fun k ↦ by rw [(hgab k).1, (hgab k).2.1]
  -- `y (k + 2) - y (k + 1) → 0`
  have hdy : Tendsto (fun k ↦ y (k + 2) - y (k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_norm_zero.comp hres')
    have h := (hTg.const_smul hρ).norm_resolventMap_sub_resolventMap_le (W (k + 1)) (W k)
    rw [(hgab k).1, (hgab (k + 1)).1, hW k, one_smul, add_sub_cancel_left,
      douglasRachfordStep_sub_self, (hgab k).1, (hgab k).2.1] at h
    exact h
  -- the residual
  have hr2 : Tendsto (fun k ↦ A (x (k + 2)) + B (z (k + 2)) - c) atTop (𝓝 0) := by
    have h := hdy.const_smul ρ⁻¹
    rw [smul_zero] at h
    refine h.congr fun k ↦ ?_
    rw [hy (k + 1), add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
  have hr : Tendsto (fun k ↦ A (x k) + B (z k) - c) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun k ↦ A (x k) + B (z k) - c) 2).1 hr2
  have hr1 : Tendsto (fun k ↦ A (x (k + 1)) + B (z (k + 1)) - c) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun k ↦ A (x k) + B (z k) - c) 1).2 hr
  -- `B z (k + 1) - B z k → 0`
  have hdz2 : Tendsto (fun k ↦ B (z (k + 2)) - B (z (k + 1))) atTop (𝓝 0) := by
    have h := hr2.sub (hres'.const_smul ρ⁻¹)
    rw [smul_zero, sub_zero] at h
    refine h.congr fun k ↦ ?_
    rw [hy (k + 1)]
    simp only [smul_sub, smul_add, inv_smul_smul₀ hρ.ne']
    abel
  have hdz : Tendsto (fun k ↦ B (z (k + 1)) - B (z k)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun k ↦ B (z (k + 1)) - B (z k)) 1).1 hdz2
  -- the objective values: bounds
  obtain ⟨My, hMy⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace hy1)
  obtain ⟨MW, hMW⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace hWz)
  have hBz : ∀ k, ‖B (z (k + 1)) - B zs‖ ≤ ‖c‖ + ρ⁻¹ * (MW + My) + ‖B zs‖ := fun k ↦ by
    have e : B (z (k + 1)) = c - ρ⁻¹ • (W k - y (k + 1)) := by
      simp only [hWdef, add_sub_cancel_left, inv_smul_smul₀ hρ.ne', sub_sub_cancel]
    have h1 : ‖W k - y (k + 1)‖ ≤ MW + My :=
      (norm_sub_le _ _).trans (add_le_add (hMW _ ⟨k, rfl⟩) (hMy _ ⟨k, rfl⟩))
    calc ‖B (z (k + 1)) - B zs‖ ≤ ‖B (z (k + 1))‖ + ‖B zs‖ := norm_sub_le _ _
      _ ≤ ‖c‖ + ‖ρ⁻¹ • (W k - y (k + 1))‖ + ‖B zs‖ := by rw [e]; gcongr; exact norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
        gcongr
  have sfx := admm_hasSubgradientAt_fst hf hfp hρ hx hy
  have sgz := admm_hasSubgradientAt_snd hg hgp hρ hz hy
  choose a ha using fun k ↦ (sfx k).exists_coe
  choose b hb using fun k ↦ (sgz k).exists_coe
  obtain ⟨p, hp⟩ := hxs.exists_coe
  obtain ⟨q, hq⟩ := hzs.exists_coe
  set r1 : ℕ → K := fun k ↦ A (x (k + 1)) + B (z (k + 1)) - c
  set d : ℕ → K := fun k ↦ B (z k) - B (z (k + 1))
  have hlow : ∀ k, p + q - ⟪r1 k, ys⟫_ℝ ≤ a k + b k := fun k ↦ by
    have h1 := (hasSubgradientAt_iff_of_eq_coe hp).1 hxs (x (k + 1))
    have h2 := (hasSubgradientAt_iff_of_eq_coe hq).1 hzs (z (k + 1))
    rw [ha, EReal.coe_le_coe_iff, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at h1
    rw [hb, EReal.coe_le_coe_iff, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at h2
    have e : r1 k = A (x (k + 1) - xs) + B (z (k + 1) - zs) := by
      simp only [r1, map_sub, ← hcs]
      abel
    rw [e, inner_add_left]
    linarith
  have hup : ∀ k, a k + b k ≤
      p + q - ⟪r1 k, y (k + 1)⟫_ℝ - ρ * ⟪r1 k, d k⟫_ℝ + ρ * ⟪B (z (k + 1)) - B zs, d k⟫_ℝ :=
    fun k ↦ by
    have h1 := (hasSubgradientAt_iff_of_eq_coe (ha k)).1 (sfx k) xs
    have h2 := (hasSubgradientAt_iff_of_eq_coe (hb k)).1 (sgz k) zs
    rw [hp, EReal.coe_le_coe_iff, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at h1
    rw [hq, EReal.coe_le_coe_iff, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at h2
    have e1 : A (xs - x (k + 1)) = -r1 k + (B (z (k + 1)) - B zs) := by
      simp only [r1, map_sub, ← hcs]
      abel
    have e2 : B (zs - z (k + 1)) = -(B (z (k + 1)) - B zs) := by rw [map_sub, neg_sub]
    rw [e1, inner_add_right, inner_add_left, inner_add_left, inner_smul_right, inner_smul_right,
      inner_neg_left, inner_neg_left] at h1
    rw [e2, inner_neg_left] at h2
    simp only [d] at h1 ⊢
    linarith
  -- the objective values: limits
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := hdz.neg
    rw [neg_zero] at h
    exact h.congr fun k ↦ by simp only [d, neg_sub]
  have hL : Tendsto (fun k ↦ p + q - ⟪r1 k, ys⟫_ℝ) atTop (𝓝 (p + q)) := by
    have h := (hr1.inner (tendsto_const_nhds (x := ys))).const_sub (p + q)
    rwa [inner_zero_left, sub_zero] at h
  have hU : Tendsto (fun k ↦ p + q - ⟪r1 k, y (k + 1)⟫_ℝ - ρ * ⟪r1 k, d k⟫_ℝ +
      ρ * ⟪B (z (k + 1)) - B zs, d k⟫_ℝ) atTop (𝓝 (p + q)) := by
    have h1 : Tendsto (fun k ↦ ⟪r1 k, y (k + 1)⟫_ℝ) atTop (𝓝 0) := by
      have h := tendsto_inner_zero_of_norm_le (fun k ↦ hMy _ ⟨k, rfl⟩) hr1
      exact h.congr fun k ↦ real_inner_comm _ _
    have h2 : Tendsto (fun k ↦ ⟪r1 k, d k⟫_ℝ) atTop (𝓝 0) := by
      have h := Filter.Tendsto.inner (𝕜 := ℝ) hr1 hd
      rwa [inner_zero_left] at h
    have h3 : Tendsto (fun k ↦ ⟪B (z (k + 1)) - B zs, d k⟫_ℝ) atTop (𝓝 0) :=
      tendsto_inner_zero_of_norm_le hBz hd
    have h := (((h1.const_sub (p + q)).sub (h2.const_mul ρ)).add (h3.const_mul ρ))
    simpa using h
  have hab : Tendsto (fun k ↦ a k + b k) atTop (𝓝 (p + q)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU hlow hup
  have hobj : Tendsto (fun k ↦ f (x (k + 1)) + g (z (k + 1))) atTop (𝓝 (f xs + g zs)) := by
    have h := (continuous_coe_real_ereal.tendsto _).comp hab
    rw [hp, hq, ← EReal.coe_add]
    exact h.congr fun k ↦ by simp only [Function.comp_apply, EReal.coe_add, ha, hb]
  -- the Lagrange multiplier
  obtain ⟨x', z', hx', hz', hc'⟩ := zero_mem_admmDualOp_add_iff.1 h0
  exact ⟨y', ⟨x', z', hx', hz', hc'⟩, (tendsto_add_atTop_iff_nat (f := fun k ↦
    toWeakSpace ℝ K (y k)) 1).1 hy1, hr, hdz,
    (tendsto_add_atTop_iff_nat (f := fun k ↦ f (x k) + g (z k)) 1).1 hobj⟩

end ADMM

section ADMMFinite

variable [CompleteSpace H] [CompleteSpace G] [FiniteDimensional ℝ K] {x : ℕ → H} {z : ℕ → G}
  {y : ℕ → K} {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c : K} {ρ : ℝ}

/-- **Convergence of ADMM** in finite dimension (from
`ConvexAnalysis.admm_exists_tendsto_toWeakSpace`): the multipliers `y k` converge in norm to a
Lagrange multiplier. -/
theorem admm_exists_tendsto (hf : ConvexFun f) (hfp : IsProper f)
    (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hfsol : ∀ w, ∃ u, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 : ℝ) : EReal)) univ u)
    (hgsol : ∀ w, ∃ v, IsMinOn (fun v ↦ g v + ((ρ / 2 * ‖B v + w‖ ^ 2 : ℝ) : EReal)) univ v)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ y', (∃ x' z', HasSubgradientAt f (-((A†) y')) x' ∧ HasSubgradientAt g (-((B†) y')) z' ∧
        A x' + B z' = c) ∧
      Tendsto y atTop (𝓝 y') ∧
      Tendsto (fun k ↦ A (x k) + B (z k) - c) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ B (z (k + 1)) - B (z k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x k) + g (z k)) atTop (𝓝 (f xs + g zs)) := by
  obtain ⟨y', hkkt, h1, h2, h3, h4⟩ := admm_exists_tendsto_toWeakSpace hf hfp hg hgp hρ hfsol
    hgsol hx hz hy hxs hzs hcs
  exact ⟨y', hkkt, tendsto_of_tendsto_toWeakSpace h1, h2, h3, h4⟩

end ADMMFinite

end ConvexAnalysis
