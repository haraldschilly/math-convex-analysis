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
`min f x + g z` subject to `A x + B z = c`, with convex `f : H → EReal`, `g : G → EReal`,
bounded linear `A : H →L[ℝ] K`, `B : G →L[ℝ] K` between real Hilbert spaces, `c : K` and a
penalty `ρ > 0`, in the form of [Beck, Section 15.2][Beck]:
* `x (k + 1) ∈ argmin f + (ρ / 2) ‖A · + B z k - c + y k / ρ‖²`,
* `z (k + 1) ∈ argmin g + (ρ / 2) ‖A x (k + 1) + B · - c + y k / ρ‖²`,
* `y (k + 1) = y k + ρ (A x (k + 1) + B z (k + 1) - c)`.

The iterates are given as minimizers of the subproblems, so neither uniqueness nor the solvability
of the subproblems for other right-hand sides is assumed. The convergence proof is Gabay's
([Gabay][Gabay1983], [Eckstein–Bertsekas][EcksteinBertsekas1992]): ADMM is the Douglas–Rachford
method applied to the dual problem `0 ∈ ∂φ_g y + ∂φ_f y`, with the convex functions
`φ_f y = f* (-A† y)` and `φ_g y = g* (-B† y) + ⟪c, y⟫`.

## Main definitions

* `ConvexAnalysis.admmDualOp f A c`: the dual operator `y ↦ {c - A x | -A† y ∈ ∂f x}`.
* `ConvexAnalysis.admmDualTerm f A c`: the convex function `φ y = f* (-A† y) + ⟪c, y⟫`, whose
  subdifferential contains the dual operator.
* `ConvexAnalysis.admmDual f g A B c`: the dual function
  `q y = -f* (-A† y) - g* (-B† y) - ⟪c, y⟫` of [Beck, (15.2)][Beck].

## Main statements

* `ConvexAnalysis.ConvexFun.hasSubgradientAt_neg_of_isMinOn_add`: at a minimizer `p` of `f + h` for
  a real `h` with a gradient at `p`, `-∇h p ∈ ∂f p` (no sum rule needed);
  `ConvexAnalysis.ConvexFun.hasSubgradientAt_of_isMinOn_add_norm_sq` for `h = (ρ / 2) ‖A · + w‖²`.
* `ConvexAnalysis.IsProper.isMaximalMonotone_subdifferential_admmDualTerm`: `∂φ` is maximal
  monotone for a proper `f` if `φ` is finite somewhere, for example at a Lagrange multiplier.
  `ConvexAnalysis.ConvexFun.isMaximalMonotone_admmDualOp`: the dual operator itself is maximal
  monotone if the subproblems are solvable for every right-hand side, and then it is `∂φ`
  (`ConvexAnalysis.IsMaximalMonotone.admmDualOp_eq_subdifferential`); for `B = -id` and a lower
  semicontinuous `g` the `z`-subproblems are proximal steps and always solvable
  (`ConvexAnalysis.ConvexFun.exists_isMinOn_add_norm_sq_neg_id`).
* `ConvexAnalysis.zero_mem_admmDualOp_add_iff`: the zeros of the sum of the two dual operators
  are the Lagrange multipliers. A Kuhn–Tucker point `(x, z, y)` gives a primal solution
  (`ConvexAnalysis.isMinOn_add_of_eq_of_kkt`, from the Lagrangian bound
  `ConvexAnalysis.add_sub_inner_le_of_kkt`) and a solution of the dual problem
  `max ConvexAnalysis.admmDual f g A B c` with zero gap (`ConvexAnalysis.isMaxOn_admmDual_of_kkt`).
  Conversely a feasible `(x, z)` and a `y'` with `f x + g z ≤ q y'` form a Kuhn–Tucker point
  (`ConvexAnalysis.hasSubgradientAt_and_hasSubgradientAt_of_le_admmDual`, from
  `ConvexAnalysis.admmDual_le_add_inner` and
  `ConvexAnalysis.hasSubgradientAt_and_hasSubgradientAt_of_le_lagrangian`), and every `y'` with
  `0 ∈ ∂φ_g y' + ∂φ_f y'` is a Lagrange multiplier for the primal part `(x, z)` of every Kuhn–Tucker
  point
  (`ConvexAnalysis.hasSubgradientAt_and_hasSubgradientAt_of_mem_subdifferential_admmDualTerm`).
* `ConvexAnalysis.admm_douglasRachfordStep_subdifferential`: **ADMM is the Douglas–Rachford
  method for the dual problem** ([Gabay][Gabay1983]): with
  `w k = y (k + 1) + ρ (c - B z (k + 1))`, `w (k + 1)` is the Douglas–Rachford step
  `ConvexAnalysis.douglasRachfordStep` of `∂φ_g` and `∂φ_f` at `w k`, and the shadow sequence is
  `y (k + 1)`; `ConvexAnalysis.admm_douglasRachfordStep` is the same for the dual operators.
* `ConvexAnalysis.admm_exists_tendsto_toWeakSpace`: **convergence of ADMM**: if a Kuhn–Tucker
  point `(x⋆, z⋆, y⋆)` exists, the multipliers `y k` converge weakly to a Lagrange multiplier `y'`
  of `(x⋆, z⋆)`, `A x k` and `c - B z k` converge weakly to the same `u` with
  `u ∈ ∂φ_g y'`, `-u ∈ ∂φ_f y'`, the residuals `A x k + B z k - c` and `B z (k + 1) - B z k` tend
  to `0`, and `f (x k) + g (z k)` tends to the optimal value (squeezed by
  `ConvexAnalysis.tendsto_add_of_hasSubgradientAt_of_kkt`); if `K` is finite-dimensional, in
  norm (`ConvexAnalysis.admm_exists_tendsto`). If the subproblems are solvable for every
  right-hand side, there is a Kuhn–Tucker point `(x', z', y')` with `A x k ⇀ A x'` and
  `B z k ⇀ B z'` (`ConvexAnalysis.admm_exists_tendsto_toWeakSpace_of_solvable`).

## Implementation notes

The dual operators `T_f y = {-A x | -A† y ∈ ∂f x}` and `T_g y = {c - B z | -B† y ∈ ∂g z}` are
contained in the subdifferentials of `φ_f = ConvexAnalysis.admmDualTerm f A 0` and
`φ_g = ConvexAnalysis.admmDualTerm g B c`. These are lower semicontinuous convex functions, proper
once a Kuhn–Tucker point exists, so `∂φ_f` and `∂φ_g` are maximal monotone (Rockafellar's
theorem); no qualification condition for the subdifferential of `f* ∘ (-A†)` is needed. Resolvents
of monotone operators are unique, so the resolvents of `ρ T` computed by the ADMM steps are those
of `ρ ∂φ`, and the sequence `w k` is the Douglas–Rachford sequence of `(∂φ_g, ∂φ_f)`. Its dual
sequence is `c - B z (k + 1)` ([BC, Theorem 26.11 (iv)][BC]).

Without solvability of the subproblems, the weak limit `u` of `A x k` need not be of the form
`A x'` for a Kuhn–Tucker point, even in finite dimension and for lower semicontinuous `f`, `g`:
for `H = K = ℝ²`, `G = ℝ³`, `A = id`, `B z = -(z₁, z₂)`, `c = 0`, `f x = x₂² / 2 + max x₁ 0` and the
indicator `g` of the closed convex cone `{z | z₁² ≤ z₂ z₃, z₂ ≥ 0, z₃ ≥ 0}`, the iterates with
`z 0 = (-1, 1, 1)`, `y 0 = 0` are `x k = (-1, s ^ k)`, `z k = (-1, s ^ k, s ^ (-k))`, `y k = 0`
with `s = ρ / (1 + ρ)` (for `k ≥ 1`), a Kuhn–Tucker point is `(0, 0, 0)`, and `B z k → (1, 0)`,
which is not `B z` for any `z` in the cone.

The case `min f x + g (L x)` is `A = L`, `B = -id`, `c = 0`. The primal iterates need not converge
without further assumptions; for injective `A` and `B` on finite-dimensional `H` and `G` they do
(`ConvexAnalysis.admm_exists_tendsto_of_injective` in `ConvexAnalysis/ADMMStep.lean`, which also
treats dual steps `τ ρ`, `0 < τ < (1 + √5) / 2`). The proximal and the linearized variants and the
ergodic `O(1 / N)` rate of [Beck, Theorem 15.4][Beck] are in `ConvexAnalysis/ADMMErgodic.lean`;
over-relaxed variants are not formalized. ADMM goes back to
[Glowinski–Marrocco][GlowinskiMarrocco1975] and [Gabay–Mercier][GabayMercier1976] (see the notes to
[Beck, Chapter 15][Beck]); its identification with the Douglas–Rachford method on the dual is due
to [Gabay][Gabay1983] (see also [Eckstein–Bertsekas][EcksteinBertsekas1992], and
[BC, Exercise 26.7][BC] for a primal form). optlib formalizes ADMM in finite dimension for
real-valued `f`, `g`, with a dual step size `τ ρ`, `τ ∈ (0, (1 + √5) / 2)` (see
`ConvexAnalysis/ADMMStep.lean`); the proof here is independent of it.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 15.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapter 26.
* [R. Glowinski, A. Marroco, *Sur l'approximation, par éléments finis d'ordre un, et la
  résolution, par pénalisation-dualité d'une classe de problèmes de Dirichlet non
  linéaires*][GlowinskiMarrocco1975], RAIRO Anal. Numér. 9 (R2) (1975), 41–76.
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

/-- **Fermat's rule for a convex plus a differentiable function**, necessary half: if `p` minimizes
`f + h` for a proper convex `f` and a real function `h` with gradient `v` at `p`, then
`-v ∈ ∂f p`. No convexity of `h`, no lower semicontinuity and no sum rule is needed: the proof
compares `p` with the points of the segment to any `y`. -/
theorem ConvexFun.hasSubgradientAt_neg_of_isMinOn_add [CompleteSpace H] (hf : ConvexFun f)
    (hp : IsProper f) {h : H → ℝ} {v p : H} (hv : HasGradientAt h v p)
    (hmin : IsMinOn (fun u ↦ f u + ((h u : ℝ) : EReal)) univ p) :
    HasSubgradientAt f (-v) p := by
  have hlt : f p < ⊤ := by
    obtain ⟨u, hu⟩ := hp.nonempty_effectiveDomain
    by_contra hne
    rw [not_lt, top_le_iff] at hne
    have : f p + ((h p : ℝ) : EReal) ≤ f u + ((h u : ℝ) : EReal) := hmin (mem_univ u)
    rw [hne, EReal.top_add_coe, top_le_iff] at this
    exact (EReal.add_lt_top hu.ne (EReal.coe_ne_top _)).ne this
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f p = r := ⟨_, (EReal.coe_toReal hlt.ne (hp.ne_bot p)).symm⟩
  rw [hasSubgradientAt_iff_of_eq_coe hr]
  intro y
  rcases eq_or_ne (f y) ⊤ with hy | hy
  · rw [hy]
    exact le_top
  obtain ⟨s, hs⟩ : ∃ s : ℝ, f y = s := ⟨_, (EReal.coe_toReal hy (hp.ne_bot y)).symm⟩
  rw [hs, EReal.coe_le_coe_iff, inner_neg_right, real_inner_comm]
  -- the difference quotients of `h` along the segment to `y` are at least `r - s`
  have hd : HasDerivAt (fun t : ℝ ↦ h (p + t • (y - p))) ⟪v, y - p⟫_ℝ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ p + t • (y - p)) (y - p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - p)).const_add p
    have h2 : HasFDerivAt h (InnerProductSpace.toDual ℝ H v) (p + (0 : ℝ) • (y - p)) := by
      simpa using hv.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    rwa [InnerProductSpace.toDual_apply_apply] at h3
  have hlim := hd.tendsto_slope_zero_right
  suffices hle : r - s ≤ ⟪v, y - p⟫_ℝ by linarith
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  have hconv := hf.apply_smul_add_smul_le (x := p) (y := y) hr.le hs.le (sub_nonneg.2 ht.2)
    ht.1.le (sub_add_cancel 1 t)
  have e : (1 - t) • p + t • y = p + t • (y - p) := by module
  rw [e] at hconv
  have h1 : f p + ((h p : ℝ) : EReal) ≤ f (p + t • (y - p)) + ((h (p + t • (y - p)) : ℝ) : EReal) :=
    hmin (mem_univ _)
  rw [hr] at h1
  have h2 := h1.trans (add_le_add hconv le_rfl)
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_eq_div, le_div_iff₀ ht.1]
  linarith

/-- **Optimality condition of the ADMM subproblems**: at a minimizer `p` of
`f + (ρ / 2) ‖A · + w‖²` for a proper convex `f`, `-ρ A† (A p + w) ∈ ∂f p`. No lower
semicontinuity or sum rule is needed
(`ConvexAnalysis.ConvexFun.hasSubgradientAt_neg_of_isMinOn_add`). -/
theorem ConvexFun.hasSubgradientAt_of_isMinOn_add_norm_sq [CompleteSpace H] [CompleteSpace K]
    (hf : ConvexFun f) (hp : IsProper f) (A : H →L[ℝ] K) {ρ : ℝ} {w : K} {p : H}
    (h : IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 : ℝ) : EReal)) univ p) :
    HasSubgradientAt f (-(ρ • (A†) (A p + w))) p := by
  refine hf.hasSubgradientAt_neg_of_isMinOn_add hp ?_ h
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (((A.hasFDerivAt (x := p)).add_const w).norm_sq).const_mul (ρ / 2)
  convert h using 1
  ext v
  simp [ContinuousLinearMap.adjoint_inner_left]
  ring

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
constraint `A x - z = 0`) and a lower semicontinuous convex `g` (here `f`): the `z`-subproblems
are proximal steps. -/
theorem ConvexFun.exists_isMinOn_add_norm_sq_neg_id [CompleteSpace H] (hf : ConvexFun f)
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
contained in the subdifferential of `ConvexAnalysis.admmDualTerm f A c`,
`y ↦ f* (-A† y) + ⟪c, y⟫`. The zeros of the sum of the two dual operators of
`min f x + g z` subject to `A x + B z = c` are the Lagrange multipliers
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

/-- If `-A† y ∈ ∂f x`, then `J_{ρ S} (y + ρ (c - A x)) = y` for every monotone `S` that contains
the dual operator of ADMM, and `ρ > 0`. -/
private theorem resolventMap_eq_of_admmDualOp_subset {S : K → Set K} (hS : IsMonotoneOp S)
    {A : H →L[ℝ] K} {c : K} (hT : ∀ v, admmDualOp f A c v ⊆ S v) {ρ : ℝ} (hρ : 0 < ρ) {x : H}
    {y : K} (h : HasSubgradientAt f (-((A†) y)) x) :
    resolventMap (fun v ↦ ρ • S v) (y + ρ • (c - A x)) = y :=
  (hS.const_smul hρ.le).resolventMap_eq (by
    rw [add_sub_cancel_left]
    exact smul_mem_smul_set (hT y ⟨x, h, rfl⟩))

/-- If `-A† y ∈ ∂f x`, then `J_{ρ T} (y + ρ (c - A x)) = y` for the dual operator `T` of ADMM and
`ρ > 0`. -/
theorem resolventMap_admmDualOp {A : H →L[ℝ] K} {c : K} {ρ : ℝ} (hρ : 0 < ρ) {x : H} {y : K}
    (h : HasSubgradientAt f (-((A†) y)) x) :
    resolventMap (fun v ↦ ρ • admmDualOp f A c v) (y + ρ • (c - A x)) = y :=
  resolventMap_eq_of_admmDualOp_subset (isMonotoneOp_admmDualOp f A c) (fun _ ↦ subset_rfl) hρ h

/-- The convex function `φ y = f* (-A† y) + ⟪c, y⟫` of the dual problem of ADMM: the dual
function is `ConvexAnalysis.admmDual f g A B c = -(φ_f + φ_g)` with `φ_f = admmDualTerm f A 0`
and `φ_g = admmDualTerm g B c`, and the dual operator `ConvexAnalysis.admmDualOp f A c` is
contained in `∂φ` (`ConvexAnalysis.admmDualOp_subset_subdifferential`). -/
noncomputable def admmDualTerm (f : H → EReal) (A : H →L[ℝ] K) (c : K) (y : K) : EReal :=
  fenchelConjugate f (-((A†) y)) + ((⟪c, y⟫_ℝ : ℝ) : EReal)

/-- The dual operator of ADMM is contained in the subdifferential of
`φ = ConvexAnalysis.admmDualTerm f A c`, for every `f`: if `-A† y ∈ ∂f x`, then
`c - A x ∈ ∂φ y` (Fenchel–Young). -/
theorem admmDualOp_subset_subdifferential (A : H →L[ℝ] K) (c y : K) :
    admmDualOp f A c y ⊆ subdifferential (admmDualTerm f A c) y := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr⟩ := hx.exists_coe
  have hy : admmDualTerm f A c y = ((⟪x, -((A†) y)⟫_ℝ - r + ⟪c, y⟫_ℝ : ℝ) : EReal) := by
    rw [admmDualTerm, hx.fenchelConjugate_eq, hr, ← EReal.coe_sub, ← EReal.coe_add]
  show HasSubgradientAt (admmDualTerm f A c) (c - A x) y
  rw [hasSubgradientAt_iff_of_eq_coe hy]
  intro v
  have h := inner_sub_le_fenchelConjugate f x (-((A†) v))
  rw [hr, ← EReal.coe_sub] at h
  calc ((⟪x, -((A†) y)⟫_ℝ - r + ⟪c, y⟫_ℝ + ⟪v - y, c - A x⟫_ℝ : ℝ) : EReal)
      = ((⟪x, -((A†) v)⟫_ℝ - r : ℝ) : EReal) + ((⟪c, v⟫_ℝ : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
        simp only [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, inner_sub_left,
          inner_sub_right]
        rw [real_inner_comm v (A x), real_inner_comm y (A x), real_inner_comm v c,
          real_inner_comm y c]
        ring
    _ ≤ admmDualTerm f A c v := add_le_add h le_rfl

/-- The dual function piece `φ = ConvexAnalysis.admmDualTerm f A c` is finite at `y` if
`-A† y ∈ ∂f x` for some `x`. -/
theorem admmDualTerm_lt_top {A : H →L[ℝ] K} {c y : K} {x : H}
    (h : HasSubgradientAt f (-((A†) y)) x) : admmDualTerm f A c y < ⊤ := by
  obtain ⟨r, hr⟩ := h.exists_coe
  rw [admmDualTerm, (hasSubgradientAt_iff_fenchelConjugate_eq hr).1 h, ← EReal.coe_add]
  exact EReal.coe_lt_top _

/-- The subdifferential of `φ = ConvexAnalysis.admmDualTerm f A c` is **maximal monotone** if `f`
is proper and `φ` is finite somewhere (for example at a Lagrange multiplier,
`ConvexAnalysis.admmDualTerm_lt_top`): `φ` is convex and lower semicontinuous as a conjugate
composed with a bounded linear map plus a linear function, and proper, so Rockafellar's theorem
applies. No convexity or lower semicontinuity of `f` is needed. -/
theorem IsProper.isMaximalMonotone_subdifferential_admmDualTerm (hfp : IsProper f)
    (A : H →L[ℝ] K) (c : K) {y₀ : K} (h₀ : admmDualTerm f A c y₀ < ⊤) :
    IsMaximalMonotone (subdifferential (admmDualTerm f A c)) := by
  obtain ⟨x₀, hx₀⟩ := hfp.nonempty_effectiveDomain
  have hbot : ∀ v : K, ⊥ < fenchelConjugate f (-((A†) v)) := fun v ↦ bot_lt_fenchelConjugate hx₀ _
  have h1 : ConvexFun (fun v : K ↦ fenchelConjugate f (-((A†) v))) :=
    (convexFun_fenchelConjugate f).comp_linearMap (-(A† : K →L[ℝ] H)).toLinearMap
  have h2 : ConvexFun (fun v : K ↦ ((⟪c, v⟫_ℝ : ℝ) : EReal)) :=
    convexFun_coe_iff.2 ((innerSL ℝ c).toLinearMap.convexOn convex_univ)
  have hconv : ConvexFun (admmDualTerm f A c) := h1.add h2 hbot
  have hcont : Continuous fun v : K ↦ ((⟪c, v⟫_ℝ : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (continuous_const.inner continuous_id)
  have hlsc1 : LowerSemicontinuous (fun v : K ↦ fenchelConjugate f (-((A†) v))) :=
    (lowerSemicontinuous_fenchelConjugate f).comp (-(A† : K →L[ℝ] H)).continuous
  have hlsc : LowerSemicontinuous (admmDualTerm f A c) :=
    LowerSemicontinuous.add_ereal hlsc1 hcont.lowerSemicontinuous
  refine hconv.isMaximalMonotone_subdifferential hlsc ⟨fun v ↦ ?_, ⟨y₀, h₀⟩⟩
  exact EReal.bot_lt_add_iff.2 ⟨hbot v, EReal.bot_lt_coe _⟩

/-- The dual operator of ADMM is **maximal monotone** if `f` is proper and convex and the ADMM
subproblems `min f + (ρ / 2) ‖A · + w‖²` have solutions for every `w`: `id + ρ T` is then
surjective (Minty's theorem). The hypothesis is weaker than (implied by)
[Beck, Assumption 15.2 (D)][Beck] with `G = 0`, and no lower semicontinuity of `f` is needed.
The convergence of ADMM does not need this (`ConvexAnalysis.admm_exists_tendsto_toWeakSpace`); it
identifies the limits of the primal iterates
(`ConvexAnalysis.admm_exists_tendsto_toWeakSpace_of_solvable`). -/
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

/-- A maximal monotone dual operator of ADMM is the subdifferential of
`ConvexAnalysis.admmDualTerm f A c`, which contains it and is monotone. -/
theorem IsMaximalMonotone.admmDualOp_eq_subdifferential {A : H →L[ℝ] K} {c : K}
    (hT : IsMaximalMonotone (admmDualOp f A c)) :
    admmDualOp f A c = subdifferential (admmDualTerm f A c) := by
  funext y
  refine (admmDualOp_subset_subdifferential A c y).antisymm fun u hu ↦ hT.2 y u fun y' v hv ↦ ?_
  exact isMonotoneOp_subdifferential _ hu (admmDualOp_subset_subdifferential A c y' hv)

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

/-- **The subgradient inequalities of `f` and `g`, added**: if `-A† p ∈ ∂f x₀` and
`-B† q ∈ ∂g z₀`, then `f x₀ + g z₀ - ⟪A u - A x₀, p⟫ - ⟪B v - B z₀, q⟫ ≤ f u + g v` for all `u`,
`v`. -/
theorem add_sub_inner_le_of_hasSubgradientAt [CompleteSpace G] {A : H →L[ℝ] K} {B : G →L[ℝ] K}
    {x₀ : H} {z₀ : G} {p q : K} (hp : HasSubgradientAt f (-((A†) p)) x₀)
    (hq : HasSubgradientAt g (-((B†) q)) z₀) (u : H) (v : G) :
    f x₀ + g z₀ + ((-⟪A u - A x₀, p⟫_ℝ - ⟪B v - B z₀, q⟫_ℝ : ℝ) : EReal) ≤ f u + g v := by
  obtain ⟨s, hs⟩ := hp.exists_coe
  obtain ⟨t, ht⟩ := hq.exists_coe
  have h1 := (hasSubgradientAt_iff_of_eq_coe hs).1 hp u
  have h2 := (hasSubgradientAt_iff_of_eq_coe ht).1 hq v
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub] at h1
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub] at h2
  rw [hs, ht]
  calc ((s : ℝ) : EReal) + t + ((-⟪A u - A x₀, p⟫_ℝ - ⟪B v - B z₀, q⟫_ℝ : ℝ) : EReal) =
      ((s + -⟪A u - A x₀, p⟫_ℝ : ℝ) : EReal) + ((t + -⟪B v - B z₀, q⟫_ℝ : ℝ) : EReal) := by
        norm_cast
        ring_nf
    _ ≤ f u + g v := add_le_add h1 h2

/-- **The Lagrangian bound of a Kuhn–Tucker point** `(x, z, y)` of `min f x + g z` subject to
`A x + B z = c`: `f x + g z - ⟪A u + B v - c, y⟫ ≤ f u + g v` for all `u`, `v`, that is,
`(x, z)` minimizes the Lagrangian `f u + g v + ⟪A u + B v - c, y⟫`. No convexity is needed. -/
theorem add_sub_inner_le_of_kkt [CompleteSpace G] {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c y : K}
    {x : H} {z : G} (hx : HasSubgradientAt f (-((A†) y)) x)
    (hz : HasSubgradientAt g (-((B†) y)) z) (hc : A x + B z = c) (u : H) (v : G) :
    f x + g z + ((-⟪A u + B v - c, y⟫_ℝ : ℝ) : EReal) ≤ f u + g v := by
  have h := add_sub_inner_le_of_hasSubgradientAt hx hz u v
  have e : -⟪A u - A x, y⟫_ℝ - ⟪B v - B z, y⟫_ℝ = -⟪A u + B v - c, y⟫_ℝ := by
    have e' : A u + B v - c = (A u - A x) + (B v - B z) := by
      rw [← hc]
      abel
    rw [e', inner_add_left]
    ring
  rwa [e] at h

/-- A **Kuhn–Tucker point** `(x, z, y)` of `min f x + g z` subject to `A x + B z = c` gives a
minimizer `(x, z)`: no convexity or qualification is needed. -/
theorem isMinOn_add_of_eq_of_kkt [CompleteSpace G] {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c y : K}
    {x : H} {z : G} (hx : HasSubgradientAt f (-((A†) y)) x)
    (hz : HasSubgradientAt g (-((B†) y)) z) (hc : A x + B z = c) :
    IsMinOn (fun p : H × G ↦ f p.1 + g p.2) {p | A p.1 + B p.2 = c} (x, z) := by
  rintro ⟨x', z'⟩ (hc' : A x' + B z' = c)
  have h := add_sub_inner_le_of_kkt hx hz hc x' z'
  rwa [hc', sub_self, inner_zero_left, neg_zero, EReal.coe_zero, add_zero] at h

/-- **A minimizer of the Lagrangian is a Kuhn–Tucker point**: if `(x₀, z₀)` is feasible, `f x₀`,
`g z₀` are finite and `f x₀ + g z₀ - ⟪A u + B v - c, y'⟫ ≤ f u + g v` for all `u`, `v`, then
`-A† y' ∈ ∂f x₀` and `-B† y' ∈ ∂g z₀`. -/
theorem hasSubgradientAt_and_hasSubgradientAt_of_le_lagrangian [CompleteSpace G]
    {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c : K} (hfp : IsProper f) (hgp : IsProper g)
    {x₀ : H} {z₀ : G} {y' : K} (hfx : f x₀ ≠ ⊤) (hgz : g z₀ ≠ ⊤) (hc : A x₀ + B z₀ = c)
    (hL : ∀ u v, f x₀ + g z₀ + ((-⟪A u + B v - c, y'⟫_ℝ : ℝ) : EReal) ≤ f u + g v) :
    HasSubgradientAt f (-((A†) y')) x₀ ∧ HasSubgradientAt g (-((B†) y')) z₀ := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, f x₀ = s := ⟨_, (EReal.coe_toReal hfx (hfp.ne_bot x₀)).symm⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, g z₀ = t := ⟨_, (EReal.coe_toReal hgz (hgp.ne_bot z₀)).symm⟩
  constructor
  · refine (hasSubgradientAt_iff_of_eq_coe hs).2 fun u ↦ ?_
    rcases eq_or_ne (f u) ⊤ with hu | hu
    · rw [hu]
      exact le_top
    obtain ⟨s', hs'⟩ : ∃ s' : ℝ, f u = s' := ⟨_, (EReal.coe_toReal hu (hfp.ne_bot u)).symm⟩
    have h := hL u z₀
    rw [hs, ht, hs'] at h
    have h' : s + t + -⟪A u + B z₀ - c, y'⟫_ℝ ≤ s' + t := by exact_mod_cast h
    rw [hs', EReal.coe_le_coe_iff, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      map_sub]
    have e : A u + B z₀ - c = A u - A x₀ := by
      rw [← hc]
      abel
    rw [e] at h'
    linarith
  · refine (hasSubgradientAt_iff_of_eq_coe ht).2 fun v ↦ ?_
    rcases eq_or_ne (g v) ⊤ with hv | hv
    · rw [hv]
      exact le_top
    obtain ⟨t', ht'⟩ : ∃ t' : ℝ, g v = t' := ⟨_, (EReal.coe_toReal hv (hgp.ne_bot v)).symm⟩
    have h := hL x₀ v
    rw [hs, ht, ht'] at h
    have h' : s + t + -⟪A x₀ + B v - c, y'⟫_ℝ ≤ s + t' := by exact_mod_cast h
    rw [ht', EReal.coe_le_coe_iff, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      map_sub]
    have e : A x₀ + B v - c = B v - B z₀ := by
      rw [← hc]
      abel
    rw [e] at h'
    linarith

/-- The **dual function** of `min f x + g z` subject to `A x + B z = c`,
`q y = -f* (-A† y) - g* (-B† y) - ⟪c, y⟫` [Beck, (15.2)][Beck], the infimum over `x`, `z` of the
Lagrangian `f x + g z + ⟪y, A x + B z - c⟫`. For proper `f` and `g` it is
`-(φ_f + φ_g)` with `φ_f = ConvexAnalysis.admmDualTerm f A 0` and
`φ_g = ConvexAnalysis.admmDualTerm g B c`. -/
noncomputable def admmDual [CompleteSpace G] (f : H → EReal) (g : G → EReal) (A : H →L[ℝ] K)
    (B : G →L[ℝ] K) (c y : K) : EReal :=
  -fenchelConjugate f (-((A†) y)) - fenchelConjugate g (-((B†) y)) - ((⟪c, y⟫_ℝ : ℝ) : EReal)

/-- A **Kuhn–Tucker point** `(x, z, y)` of `min f x + g z` subject to `A x + B z = c` gives a
solution `y` of the dual problem [Beck, (15.2)][Beck]: `y` maximizes the dual function
`ConvexAnalysis.admmDual f g A B c`, `q v = -f* (-A† v) - g* (-B† v) - ⟪c, v⟫`, and
`q y = f x + g z` (zero duality gap). No convexity is needed. -/
theorem isMaxOn_admmDual_of_kkt [CompleteSpace G] {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c y : K}
    {x : H} {z : G} (hx : HasSubgradientAt f (-((A†) y)) x)
    (hz : HasSubgradientAt g (-((B†) y)) z) (hc : A x + B z = c) :
    IsMaxOn (admmDual f g A B c) univ y ∧ admmDual f g A B c y = f x + g z := by
  unfold admmDual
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

/-- **The dual function is below the Lagrangian**: `q y ≤ f u + g v + ⟪A u + B v - c, y⟫` for all
`u`, `v`, for the dual function `q = ConvexAnalysis.admmDual f g A B c`; weak duality is the case
`A u + B v = c`. No hypothesis on `f` and `g` is needed. -/
theorem admmDual_le_add_inner [CompleteSpace G] (f : H → EReal) (g : G → EReal) (A : H →L[ℝ] K)
    (B : G →L[ℝ] K) (c y : K) (u : H) (v : G) :
    admmDual f g A B c y ≤ f u + g v + ((⟪A u + B v - c, y⟫_ℝ : ℝ) : EReal) := by
  have key : ∀ (a : ℝ) (s F : EReal), (a : EReal) - s ≤ F → -F ≤ s + ((-a : ℝ) : EReal) := by
    intro a s F h
    refine (EReal.neg_le_neg_iff.2 h).trans (le_of_eq ?_)
    induction s with
    | bot => rfl
    | top => rfl
    | coe r => norm_cast; ring
  have h1 := key _ _ _ (inner_sub_le_fenchelConjugate f u (-((A†) y)))
  have h2 := key _ _ _ (inner_sub_le_fenchelConjugate g v (-((B†) y)))
  have h3 := add_le_add (add_le_add h1 h2) (le_refl ((-⟪c, y⟫_ℝ : ℝ) : EReal))
  unfold admmDual
  rw [sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg]
  refine h3.trans (le_of_eq ?_)
  rw [add_add_add_comm, add_assoc, ← EReal.coe_add, ← EReal.coe_add]
  congr 2
  rw [inner_neg_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, inner_sub_left, inner_add_left]
  ring

/-- **A primal and a dual point with equal values form a Kuhn–Tucker point**, the converse of
`ConvexAnalysis.isMaxOn_admmDual_of_kkt`: let `f`, `g` be proper, `A xs + B zs = c` and
`f xs + g zs ≤ q ys` for the dual function `q = ConvexAnalysis.admmDual f g A B c`. Then
`-A† ys ∈ ∂f xs` and `-B† ys ∈ ∂g zs`. No convexity is needed. -/
theorem hasSubgradientAt_and_hasSubgradientAt_of_le_admmDual [CompleteSpace G] {A : H →L[ℝ] K}
    {B : G →L[ℝ] K} {c : K} (hfp : IsProper f) (hgp : IsProper g) {xs : H} {zs : G} {ys : K}
    (hcs : A xs + B zs = c) (h : f xs + g zs ≤ admmDual f g A B c ys) :
    HasSubgradientAt f (-((A†) ys)) xs ∧ HasSubgradientAt g (-((B†) ys)) zs := by
  have hL := fun u v ↦ h.trans (admmDual_le_add_inner f g A B c ys u v)
  obtain ⟨u₀, hu₀⟩ := hfp.nonempty_effectiveDomain
  obtain ⟨v₀, hv₀⟩ := hgp.nonempty_effectiveDomain
  have hlt : f xs + g zs < ⊤ := (hL u₀ v₀).trans_lt
    (EReal.add_lt_top (EReal.add_lt_top hu₀.ne hv₀.ne).ne (EReal.coe_ne_top _))
  refine hasSubgradientAt_and_hasSubgradientAt_of_le_lagrangian hfp hgp (fun h0 ↦ ?_)
    (fun h0 ↦ ?_) hcs fun u v ↦ ?_
  · rw [h0, EReal.top_add_of_ne_bot (hgp.ne_bot _)] at hlt
    exact hlt.false
  · rw [h0, EReal.add_top_of_ne_bot (hfp.ne_bot _)] at hlt
    exact hlt.false
  · refine (add_le_add (hL u v) le_rfl).trans (le_of_eq ?_)
    rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

/-- **Dual solutions are Lagrange multipliers for every primal solution** (cf.
[BC, Corollary 19.2][BC]): if `(x, z, y)` is a Kuhn–Tucker point of `min f x + g z` subject to
`A x + B z = c` and `0 ∈ ∂φ_g y' + ∂φ_f y'`, that is `u ∈ ∂φ_g y'` and `-u ∈ ∂φ_f y'` for
`φ_f = ConvexAnalysis.admmDualTerm f A 0` and `φ_g = ConvexAnalysis.admmDualTerm g B c`, then
`(x, z, y')` is a Kuhn–Tucker point: `-A† y' ∈ ∂f x` and `-B† y' ∈ ∂g z`. The proof: `y'`
minimizes `φ_f + φ_g`, whose value at `y` is `-(f x + g z)` (zero gap), so
`ConvexAnalysis.hasSubgradientAt_and_hasSubgradientAt_of_le_admmDual` applies. No
convexity is needed. -/
theorem hasSubgradientAt_and_hasSubgradientAt_of_mem_subdifferential_admmDualTerm
    [CompleteSpace G] {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c y y' u : K} {x : H} {z : G}
    (hx : HasSubgradientAt f (-((A†) y)) x) (hz : HasSubgradientAt g (-((B†) y)) z)
    (hc : A x + B z = c) (hu : u ∈ subdifferential (admmDualTerm g B c) y')
    (hu' : -u ∈ subdifferential (admmDualTerm f A 0) y') :
    HasSubgradientAt f (-((A†) y')) x ∧ HasSubgradientAt g (-((B†) y')) z := by
  refine hasSubgradientAt_and_hasSubgradientAt_of_le_admmDual hx.isProper hz.isProper hc ?_
  obtain ⟨p, hp⟩ := hx.exists_coe
  obtain ⟨q, hq⟩ := hz.exists_coe
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu
  obtain ⟨s, hs⟩ := HasSubgradientAt.exists_coe hu'
  -- the subgradient inequalities of `φ_g` and `φ_f` at `y`
  have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 hu y
  have h2 := (hasSubgradientAt_iff_of_eq_coe hs).1 hu' y
  rw [admmDualTerm, (hasSubgradientAt_iff_fenchelConjugate_eq hq).1 hz, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h1
  rw [admmDualTerm, (hasSubgradientAt_iff_fenchelConjugate_eq hp).1 hx, ← EReal.coe_add,
    EReal.coe_le_coe_iff, inner_zero_left, add_zero, inner_neg_right] at h2
  have hid : ⟪x, -((A†) y)⟫_ℝ + ⟪z, -((B†) y)⟫_ℝ + ⟪c, y⟫_ℝ = 0 := by
    rw [inner_neg_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, ← hc, inner_add_left]
    ring
  -- the value of the dual function at `y'`
  have hF : fenchelConjugate f (-((A†) y')) = s := by
    rw [← hs, admmDualTerm, inner_zero_left, EReal.coe_zero, add_zero]
  have hG : -fenchelConjugate g (-((B†) y')) - ((⟪c, y'⟫_ℝ : ℝ) : EReal) = ((-r : ℝ) : EReal) := by
    rw [EReal.coe_neg, ← hr, admmDualTerm, EReal.neg_add (Or.inr (EReal.coe_ne_top _))
      (Or.inr (EReal.coe_ne_bot _))]
  unfold admmDual
  rw [hF, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, hG, hp, hq,
    ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

end DualOperator

section ADMM

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace K] {x : ℕ → H} {z : ℕ → G}
  {y : ℕ → K} {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c : K} {ρ : ℝ}

omit [CompleteSpace G] in
/-- The optimality condition of the `x`-step of ADMM, written with `y k` and for any update of the
multipliers: `-A† (y k + ρ (A x (k + 1) + B z k - c)) ∈ ∂f (x (k + 1))`. -/
theorem admm_hasSubgradientAt_fst_of_isMinOn (hf : ConvexFun f) (hfp : IsProper f) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1))) (k : ℕ) :
    HasSubgradientAt f (-((A†) (y k + ρ • (A (x (k + 1)) + B (z k) - c)))) (x (k + 1)) := by
  have h := hf.hasSubgradientAt_of_isMinOn_add_norm_sq hfp A (w := B (z k) - c + ρ⁻¹ • y k)
    (by simpa only [add_sub_assoc, add_assoc] using hx k)
  have e : y k + ρ • (A (x (k + 1)) + B (z k) - c) =
      ρ • (A (x (k + 1)) + (B (z k) - c + ρ⁻¹ • y k)) := by
    rw [smul_add, smul_add, smul_inv_smul₀ hρ.ne']
    module
  rwa [e, map_smul]

omit [CompleteSpace H] in
/-- The optimality condition of the `z`-step of ADMM, written with `y k` and for any update of the
multipliers: `-B† (y k + ρ (A x (k + 1) + B z (k + 1) - c)) ∈ ∂g (z (k + 1))`. -/
theorem admm_hasSubgradientAt_snd_of_isMinOn (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (k : ℕ) :
    HasSubgradientAt g (-((B†) (y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)))) (z (k + 1)) := by
  have e' : ∀ v, A (x (k + 1)) + B v - c + ρ⁻¹ • y k =
      B v + (A (x (k + 1)) - c + ρ⁻¹ • y k) := fun v ↦ by abel
  have h := hg.hasSubgradientAt_of_isMinOn_add_norm_sq hgp B (w := A (x (k + 1)) - c + ρ⁻¹ • y k)
    (by simpa only [e'] using hz k)
  have e : y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) =
      ρ • (B (z (k + 1)) + (A (x (k + 1)) - c + ρ⁻¹ • y k)) := by
    rw [smul_add, smul_add, smul_inv_smul₀ hρ.ne']
    module
  rwa [e, map_smul]

omit [CompleteSpace G] in
/-- The optimality condition of the `x`-step of ADMM:
`-A† (y (k + 1) + ρ (B z k - B z (k + 1))) ∈ ∂f (x (k + 1))` ([Beck, (15.15)][Beck] with `G = 0`,
written with `y (k + 1)`). -/
theorem admm_hasSubgradientAt_fst (hf : ConvexFun f) (hfp : IsProper f) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (k : ℕ) :
    HasSubgradientAt f (-((A†) (y (k + 1) + ρ • (B (z k) - B (z (k + 1)))))) (x (k + 1)) := by
  have e : y (k + 1) + ρ • (B (z k) - B (z (k + 1))) = y k + ρ • (A (x (k + 1)) + B (z k) - c) := by
    rw [hy k]
    module
  rw [e]
  exact admm_hasSubgradientAt_fst_of_isMinOn hf hfp hρ hx k

omit [CompleteSpace H] in
/-- The optimality condition of the `z`-step of ADMM: `-B† y (k + 1) ∈ ∂g (z (k + 1))`
([Beck, (15.16)][Beck] with `Q = 0`). -/
theorem admm_hasSubgradientAt_snd (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (k : ℕ) :
    HasSubgradientAt g (-((B†) (y (k + 1)))) (z (k + 1)) := by
  rw [hy k]
  exact admm_hasSubgradientAt_snd_of_isMinOn hg hgp hρ hz k

/-- **Convergence of the values along subgradient pairs**: if `(x⋆, z⋆, y⋆)` is a Kuhn–Tucker
point, `-A† p k ∈ ∂f (x' k)`, `-B† q k ∈ ∂g (z' k)`, the residuals `A x' k + B z' k - c` and
`p k - q k` tend to `0`, and `q k` and `B z' k` are bounded, then `f (x' k) + g (z' k)` tends to
the optimal value `f x⋆ + g z⋆`. The values are squeezed between the Lagrangian bound of the
Kuhn–Tucker point (`ConvexAnalysis.add_sub_inner_le_of_kkt`) and the subgradient inequalities at
`(x' k, z' k)` (`ConvexAnalysis.add_sub_inner_le_of_hasSubgradientAt`), as in
[Boyd–Parikh–Chu–Peleato–Eckstein][BoydParikhChuPeleatoEckstein2011]. -/
theorem tendsto_add_of_hasSubgradientAt_of_kkt {x' : ℕ → H} {z' : ℕ → G} {p q : ℕ → K}
    {Mq MB : ℝ} (hp : ∀ k, HasSubgradientAt f (-((A†) (p k))) (x' k))
    (hq : ∀ k, HasSubgradientAt g (-((B†) (q k))) (z' k))
    (hr : Tendsto (fun k ↦ A (x' k) + B (z' k) - c) atTop (𝓝 0))
    (hpq : Tendsto (fun k ↦ p k - q k) atTop (𝓝 0)) (hqM : ∀ k, ‖q k‖ ≤ Mq)
    {xs : H} {zs : G} {ys : K} (hBM : ∀ k, ‖B (z' k) - B zs‖ ≤ MB)
    (hxs : HasSubgradientAt f (-((A†) ys)) xs) (hzs : HasSubgradientAt g (-((B†) ys)) zs)
    (hcs : A xs + B zs = c) :
    Tendsto (fun k ↦ f (x' k) + g (z' k)) atTop (𝓝 (f xs + g zs)) := by
  choose a ha using fun k ↦ (hp k).exists_coe
  choose b hb using fun k ↦ (hq k).exists_coe
  obtain ⟨s, hs⟩ := hxs.exists_coe
  obtain ⟨t, ht⟩ := hzs.exists_coe
  obtain ⟨Mr, hMr⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hr)
  have hAM : ∀ k, ‖A xs - A (x' k)‖ ≤ Mr + MB := fun k ↦ by
    have e : A xs - A (x' k) = -(A (x' k) + B (z' k) - c) + (B (z' k) - B zs) := by
      rw [← hcs]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hMr _ ⟨k, rfl⟩) (hBM k))
  have hlow : ∀ k, s + t + -⟪A (x' k) + B (z' k) - c, ys⟫_ℝ ≤ a k + b k := fun k ↦ by
    have h := add_sub_inner_le_of_kkt hxs hzs hcs (x' k) (z' k)
    rw [hs, ht, ha, hb] at h
    exact_mod_cast h
  have hup : ∀ k, a k + b k ≤ s + t - (⟪q k, A (x' k) + B (z' k) - c⟫_ℝ -
      ⟪A xs - A (x' k), p k - q k⟫_ℝ) := fun k ↦ by
    have h := add_sub_inner_le_of_hasSubgradientAt (hp k) (hq k) xs zs
    rw [hs, ht, ha, hb] at h
    have h' : a k + b k + (-⟪A xs - A (x' k), p k⟫_ℝ - ⟪B zs - B (z' k), q k⟫_ℝ) ≤ s + t := by
      exact_mod_cast h
    have e : -⟪A xs - A (x' k), p k⟫_ℝ - ⟪B zs - B (z' k), q k⟫_ℝ =
        ⟪q k, A (x' k) + B (z' k) - c⟫_ℝ - ⟪A xs - A (x' k), p k - q k⟫_ℝ := by
      have e' : A (x' k) + B (z' k) - c = -((A xs - A (x' k)) + (B zs - B (z' k))) := by
        rw [← hcs]
        abel
      have alg : ∀ a b p q : K, -⟪a, p⟫_ℝ - ⟪b, q⟫_ℝ = ⟪q, -(a + b)⟫_ℝ - ⟪a, p - q⟫_ℝ := by
        intro a b p q
        rw [inner_neg_right, inner_add_right, inner_sub_right, real_inner_comm q a,
          real_inner_comm q b]
        ring
      rw [e']
      exact alg _ _ _ _
    linarith
  have hL : Tendsto (fun k ↦ s + t + -⟪A (x' k) + B (z' k) - c, ys⟫_ℝ) atTop (𝓝 (s + t)) := by
    have h := ((hr.inner (tendsto_const_nhds (x := ys))).neg).const_add (s + t)
    rwa [inner_zero_left, neg_zero, add_zero] at h
  have hU : Tendsto (fun k ↦ s + t - (⟪q k, A (x' k) + B (z' k) - c⟫_ℝ -
      ⟪A xs - A (x' k), p k - q k⟫_ℝ)) atTop (𝓝 (s + t)) := by
    have h := ((tendsto_inner_zero_of_norm_le hqM hr).sub
      (tendsto_inner_zero_of_norm_le hAM hpq)).const_sub (s + t)
    rwa [sub_zero, sub_zero] at h
  have hab := tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU hlow hup
  have h := (continuous_coe_real_ereal.tendsto _).comp hab
  rw [hs, ht, ← EReal.coe_add]
  exact h.congr fun k ↦ by simp only [Function.comp_apply, EReal.coe_add, ha, hb]

/-- The common core of `ConvexAnalysis.admm_douglasRachfordStep` and
`ConvexAnalysis.admm_douglasRachfordStep_subdifferential`: the Douglas–Rachford step of monotone
operators `S_g ⊇ T_g` and `S_f ⊇ T_f` along the ADMM iterates. -/
private theorem admm_douglasRachfordStep_of_subset {Sg Sf : K → Set K} (hSg : IsMonotoneOp Sg)
    (hSf : IsMonotoneOp Sf) (hTg : ∀ v, admmDualOp g B c v ⊆ Sg v)
    (hTf : ∀ v, admmDualOp f A 0 v ⊆ Sf v) (hf : ConvexFun f) (hfp : IsProper f)
    (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (k : ℕ) :
    resolventMap (fun v ↦ ρ • Sg v) (y (k + 1) + ρ • (c - B (z (k + 1)))) = y (k + 1) ∧
      resolventMap (fun v ↦ ρ • Sf v)
          ((2 : ℝ) • y (k + 1) - (y (k + 1) + ρ • (c - B (z (k + 1))))) =
        y (k + 2) + ρ • (B (z (k + 1)) - B (z (k + 2))) ∧
      douglasRachfordStep Sg Sf ρ (y (k + 1) + ρ • (c - B (z (k + 1)))) =
        y (k + 2) + ρ • (c - B (z (k + 2))) := by
  have h1 := resolventMap_eq_of_admmDualOp_subset hSg hTg hρ
    (admm_hasSubgradientAt_snd hg hgp hρ hz hy k)
  have h2 := resolventMap_eq_of_admmDualOp_subset hSf hTf hρ
    (admm_hasSubgradientAt_fst hf hfp hρ hx hy (k + 1))
  have e : (2 : ℝ) • y (k + 1) - (y (k + 1) + ρ • (c - B (z (k + 1)))) =
      y (k + 2) + ρ • (B (z (k + 1)) - B (z (k + 2))) + ρ • (0 - A (x (k + 2))) := by
    rw [hy (k + 1)]
    module
  rw [show k + 1 + 1 = k + 2 from rfl] at h2
  refine ⟨h1, by rw [e, h2], ?_⟩
  rw [douglasRachfordStep, h1, e, h2]
  module

/-- **ADMM is the Douglas–Rachford method for the dual operators** ([Gabay][Gabay1983],
[Eckstein–Bertsekas][EcksteinBertsekas1992]): for `T_g = admmDualOp g B c` and
`T_f = admmDualOp f A 0` and the governing sequence `w k = y (k + 1) + ρ (c - B z (k + 1))`,
`J_{ρ T_g} (w k) = y (k + 1)`,
`J_{ρ T_f} (2 y (k + 1) - w k) = y (k + 2) + ρ (B z (k + 1) - B z (k + 2))`, and `w (k + 1)` is
the Douglas–Rachford step `ConvexAnalysis.douglasRachfordStep T_g T_f ρ` at `w k`. The same holds
for the maximal monotone `∂φ_g ⊇ T_g` and `∂φ_f ⊇ T_f`
(`ConvexAnalysis.admm_douglasRachfordStep_subdifferential`). -/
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
        y (k + 2) + ρ • (c - B (z (k + 2))) :=
  admm_douglasRachfordStep_of_subset (isMonotoneOp_admmDualOp g B c) (isMonotoneOp_admmDualOp f A 0)
    (fun _ ↦ subset_rfl) (fun _ ↦ subset_rfl) hf hfp hg hgp hρ hx hz hy k

/-- **ADMM is the Douglas–Rachford method for the dual problem** ([Gabay][Gabay1983],
[Eckstein–Bertsekas][EcksteinBertsekas1992]): for the subdifferentials of
`φ_g = ConvexAnalysis.admmDualTerm g B c` and `φ_f = ConvexAnalysis.admmDualTerm f A 0` and the
governing sequence `w k = y (k + 1) + ρ (c - B z (k + 1))`, `J_{ρ ∂φ_g} (w k) = y (k + 1)`,
`J_{ρ ∂φ_f} (2 y (k + 1) - w k) = y (k + 2) + ρ (B z (k + 1) - B z (k + 2))`, and `w (k + 1)` is
the Douglas–Rachford step `ConvexAnalysis.douglasRachfordStep ∂φ_g ∂φ_f ρ` at `w k`. The dual
problem is `0 ∈ ∂φ_g y + ∂φ_f y`; `∂φ_g` and `∂φ_f` are maximal monotone as soon as a
Kuhn–Tucker point exists (`ConvexAnalysis.IsProper.isMaximalMonotone_subdifferential_admmDualTerm`).
-/
theorem admm_douglasRachfordStep_subdifferential (hf : ConvexFun f) (hfp : IsProper f)
    (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (k : ℕ) :
    resolventMap (fun v ↦ ρ • subdifferential (admmDualTerm g B c) v)
        (y (k + 1) + ρ • (c - B (z (k + 1)))) = y (k + 1) ∧
      resolventMap (fun v ↦ ρ • subdifferential (admmDualTerm f A 0) v)
          ((2 : ℝ) • y (k + 1) - (y (k + 1) + ρ • (c - B (z (k + 1))))) =
        y (k + 2) + ρ • (B (z (k + 1)) - B (z (k + 2))) ∧
      douglasRachfordStep (subdifferential (admmDualTerm g B c))
          (subdifferential (admmDualTerm f A 0)) ρ (y (k + 1) + ρ • (c - B (z (k + 1)))) =
        y (k + 2) + ρ • (c - B (z (k + 2))) :=
  admm_douglasRachfordStep_of_subset (isMonotoneOp_subdifferential _)
    (isMonotoneOp_subdifferential _) (admmDualOp_subset_subdifferential B c)
    (admmDualOp_subset_subdifferential A 0) hf hfp hg hgp hρ hx hz hy k

/-- **Convergence of ADMM** for `min f x + g z` subject to `A x + B z = c`, in the form of
[Beck, Section 15.2][Beck] (unscaled multipliers `y k`), with convex `f : H → EReal`,
`g : G → EReal`, bounded linear `A : H →L[ℝ] K`, `B : G →L[ℝ] K` between real Hilbert spaces and
`ρ > 0`: if the iterates satisfy
`x (k + 1) ∈ argmin f + (ρ / 2) ‖A · + B z k - c + y k / ρ‖²`,
`z (k + 1) ∈ argmin g + (ρ / 2) ‖A x (k + 1) + B · - c + y k / ρ‖²`,
`y (k + 1) = y k + ρ (A x (k + 1) + B z (k + 1) - c)`,
and a Kuhn–Tucker point `(x⋆, z⋆, y⋆)` exists (which makes `f` and `g` proper), then
* the multipliers `y k` converge weakly to a Lagrange multiplier `y'` of `(x⋆, z⋆)`:
  `-A† y' ∈ ∂f x⋆`, `-B† y' ∈ ∂g z⋆`, so `(x⋆, z⋆, y')` is a Kuhn–Tucker point and `y'` solves
  the dual problem (`ConvexAnalysis.isMaxOn_admmDual_of_kkt`);
* `A x k` and `c - B z k` converge weakly to the same `u`, with `u ∈ ∂φ_g y'` and
  `-u ∈ ∂φ_f y'` for `φ_g = ConvexAnalysis.admmDualTerm g B c` and
  `φ_f = ConvexAnalysis.admmDualTerm f A 0` (the dual part of the Douglas–Rachford limit,
  [BC, Theorem 26.11 (iv)][BC]); `u = A x'` and `c - u = B z'` for a Kuhn–Tucker point
  `(x', z', y')` if the subproblems are solvable for every right-hand side
  (`ConvexAnalysis.admm_exists_tendsto_toWeakSpace_of_solvable`), but not in general (see the
  module docstring);
* the residual `A x k + B z k - c` and `B z (k + 1) - B z k` tend to `0`;
* the objective values `f (x k) + g (z k)` converge to the optimal value `f x⋆ + g z⋆`.
No lower semicontinuity of `f`, `g` and no solvability of the subproblems for other right-hand
sides is needed. The proof identifies ADMM with the Douglas–Rachford method for `∂φ_g` and `∂φ_f`
(`ConvexAnalysis.admm_douglasRachfordStep_subdifferential`, [Gabay][Gabay1983],
[Eckstein–Bertsekas][EcksteinBertsekas1992]), which are maximal monotone
(`ConvexAnalysis.IsProper.isMaximalMonotone_subdifferential_admmDualTerm`), and uses the
convergence of the Douglas–Rachford method
(`ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`); the objective
values are squeezed between the bounds of
[Boyd–Parikh–Chu–Peleato–Eckstein][BoydParikhChuPeleatoEckstein2011]. -/
theorem admm_exists_tendsto_toWeakSpace (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ y' u, HasSubgradientAt f (-((A†) y')) xs ∧ HasSubgradientAt g (-((B†) y')) zs ∧
      u ∈ subdifferential (admmDualTerm g B c) y' ∧
      -u ∈ subdifferential (admmDualTerm f A 0) y' ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (y k)) atTop (𝓝 (toWeakSpace ℝ K y')) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (A (x k))) atTop (𝓝 (toWeakSpace ℝ K u)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (c - B (z k))) atTop (𝓝 (toWeakSpace ℝ K u)) ∧
      Tendsto (fun k ↦ A (x k) + B (z k) - c) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ B (z (k + 1)) - B (z k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x k) + g (z k)) atTop (𝓝 (f xs + g zs)) := by
  have hfp : IsProper f := hxs.isProper
  have hgp : IsProper g := hzs.isProper
  set Sf := subdifferential (admmDualTerm f A 0)
  set Sg := subdifferential (admmDualTerm g B c)
  have hSf : IsMaximalMonotone Sf :=
    hfp.isMaximalMonotone_subdifferential_admmDualTerm A 0 (admmDualTerm_lt_top hxs)
  have hSg : IsMaximalMonotone Sg :=
    hgp.isMaximalMonotone_subdifferential_admmDualTerm B c (admmDualTerm_lt_top hzs)
  set W : ℕ → K := fun k ↦ y (k + 1) + ρ • (c - B (z (k + 1))) with hWdef
  have hgab := admm_douglasRachfordStep_subdifferential hf hfp hg hgp hρ hx hz hy
  -- the Douglas–Rachford method with relaxation `1`
  have hW : ∀ k, W (k + 1) =
      W k + (fun _ : ℕ ↦ (1 : ℝ)) k • (douglasRachfordStep Sg Sf ρ (W k) - W k) := fun k ↦ by
    simp only [one_smul, add_sub_cancel]
    exact ((hgab k).2.2).symm
  have hρ1 : ∀ k, (fun _ : ℕ ↦ (1 : ℝ)) k ∈ Icc (0 : ℝ) 2 := fun _ ↦ ⟨zero_le_one, one_le_two⟩
  have hsum1 : Tendsto (fun N ↦ ∑ k ∈ range N,
      (fun _ : ℕ ↦ (1 : ℝ)) k * (2 - (fun _ : ℕ ↦ (1 : ℝ)) k)) atTop atTop := by
    norm_num
    exact tendsto_natCast_atTop_atTop
  have hzero : 0 ∈ Sg ys + Sf ys :=
    ⟨c - B zs, admmDualOp_subset_subdifferential B c ys ⟨zs, hzs, rfl⟩, 0 - A xs,
      admmDualOp_subset_subdifferential A 0 ys ⟨xs, hxs, rfl⟩, by
        change c - B zs + (0 - A xs) = 0
        rw [← hcs]
        abel⟩
  obtain ⟨zf, hfix, -, hWz, hsh, -, hdual⟩ :=
    hSg.douglasRachford_exists_tendsto_toWeakSpace hSf hρ hρ1 hsum1 hW hzero
  have hres := hSg.douglasRachford_tendsto_sub hSf hρ hρ1 hsum1 hW hzero
  have hu := hSg.mem_and_neg_mem_of_douglasRachfordStep_eq hSf hρ hfix
  set y' := resolventMap (fun v ↦ ρ • Sg v) zf
  set u := ρ⁻¹ • (zf - y')
  -- the multipliers
  have hy1 : Tendsto (fun k ↦ toWeakSpace ℝ K (y (k + 1))) atTop (𝓝 (toWeakSpace ℝ K y')) :=
    hsh.congr fun k ↦ by rw [(hgab k).1]
  -- the dual sequence `c - B z (k + 1)`
  have hcB : Tendsto (fun k ↦ toWeakSpace ℝ K (c - B (z (k + 1)))) atTop
      (𝓝 (toWeakSpace ℝ K u)) :=
    hdual.congr fun k ↦ by
      rw [(hgab k).1]
      simp only [hWdef, add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
  -- `ρ (A x (k + 2) + B z (k + 1) - c) → 0`
  have hres' : Tendsto (fun k ↦ y (k + 2) + ρ • (B (z (k + 1)) - B (z (k + 2))) - y (k + 1))
      atTop (𝓝 0) := hres.congr fun k ↦ by rw [(hgab k).1, (hgab k).2.1]
  -- `y (k + 2) - y (k + 1) → 0`
  have hdy : Tendsto (fun k ↦ y (k + 2) - y (k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_norm_zero.comp hres')
    have h := (hSg.const_smul hρ).norm_resolventMap_sub_resolventMap_le (W (k + 1)) (W k)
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
  -- `A x (k + 1) ⇀ u`
  have hAx : Tendsto (fun k ↦ toWeakSpace ℝ K (A (x (k + 1)))) atTop (𝓝 (toWeakSpace ℝ K u)) :=
    tendsto_toWeakSpace_of_tendsto_sub hcB (hr1.congr fun k ↦ by abel)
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
  -- bounds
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
  have hpq : Tendsto (fun k ↦ y (k + 1) + ρ • (B (z k) - B (z (k + 1))) - y (k + 1)) atTop
      (𝓝 0) := by
    have h := hdz.const_smul (-ρ)
    rw [smul_zero] at h
    exact h.congr fun k ↦ by rw [add_sub_cancel_left, neg_smul, ← smul_neg, neg_sub]
  have hobj : Tendsto (fun k ↦ f (x (k + 1)) + g (z (k + 1))) atTop (𝓝 (f xs + g zs)) :=
    tendsto_add_of_hasSubgradientAt_of_kkt (admm_hasSubgradientAt_fst hf hfp hρ hx hy)
      (admm_hasSubgradientAt_snd hg hgp hρ hz hy) hr1 hpq (fun k ↦ hMy _ ⟨k, rfl⟩) hBz hxs hzs hcs
  -- the Lagrange multiplier
  have hkkt :=
    hasSubgradientAt_and_hasSubgradientAt_of_mem_subdifferential_admmDualTerm hxs hzs hcs hu.1 hu.2
  exact ⟨y', u, hkkt.1, hkkt.2, hu.1, hu.2,
    (tendsto_add_atTop_iff_nat (f := fun k ↦ toWeakSpace ℝ K (y k)) 1).1 hy1,
    (tendsto_add_atTop_iff_nat (f := fun k ↦ toWeakSpace ℝ K (A (x k))) 1).1 hAx,
    (tendsto_add_atTop_iff_nat (f := fun k ↦ toWeakSpace ℝ K (c - B (z k))) 1).1 hcB, hr, hdz,
    (tendsto_add_atTop_iff_nat (f := fun k ↦ f (x k) + g (z k)) 1).1 hobj⟩

/-- **Convergence of ADMM with solvable subproblems**: under the hypotheses of
`ConvexAnalysis.admm_exists_tendsto_toWeakSpace`, if moreover the subproblems
`min f + (ρ / 2) ‖A · + w‖²` and `min g + (ρ / 2) ‖B · + w‖²` have solutions for every `w`
([Beck, Assumption 15.2 (D)][Beck] with `G = Q = 0` implies this), then there is a Kuhn–Tucker
point `(x', z', y')` with `y k ⇀ y'`, `A x k ⇀ A x'` and `B z k ⇀ B z'`: the dual operators are
then maximal monotone (`ConvexAnalysis.ConvexFun.isMaximalMonotone_admmDualOp`), hence equal to
`∂φ_f` and `∂φ_g`. Without solvability `A x k` still converges weakly, but its limit need not be
`A x'` for any Kuhn–Tucker point (see the module docstring). -/
theorem admm_exists_tendsto_toWeakSpace_of_solvable (hf : ConvexFun f) (hg : ConvexFun g)
    (hρ : 0 < ρ)
    (hfsol : ∀ w, ∃ u, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 : ℝ) : EReal)) univ u)
    (hgsol : ∀ w, ∃ v, IsMinOn (fun v ↦ g v + ((ρ / 2 * ‖B v + w‖ ^ 2 : ℝ) : EReal)) univ v)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ y' x' z', HasSubgradientAt f (-((A†) y')) x' ∧ HasSubgradientAt g (-((B†) y')) z' ∧
      A x' + B z' = c ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (y k)) atTop (𝓝 (toWeakSpace ℝ K y')) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (A (x k))) atTop (𝓝 (toWeakSpace ℝ K (A x'))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (B (z k))) atTop (𝓝 (toWeakSpace ℝ K (B z'))) := by
  obtain ⟨y', u, -, -, hu, hu', hyw, hAw, hBw, -⟩ :=
    admm_exists_tendsto_toWeakSpace hf hg hρ hx hz hy hxs hzs hcs
  rw [← (hg.isMaximalMonotone_admmDualOp hzs.isProper B c hρ
    hgsol).admmDualOp_eq_subdifferential] at hu
  rw [← (hf.isMaximalMonotone_admmDualOp hxs.isProper A 0 hρ
    hfsol).admmDualOp_eq_subdifferential] at hu'
  obtain ⟨z', hz', hzu⟩ := hu
  obtain ⟨x', hx', hxu⟩ := hu'
  have hAx : A x' = u := by rwa [zero_sub, neg_inj] at hxu
  have hBz : B z' = c - u := by rw [← hzu, sub_sub_cancel]
  have h := (tendsto_const_nhds (x := toWeakSpace ℝ K c)).sub hBw
  simp only [← map_sub, sub_sub_cancel] at h
  refine ⟨y', x', z', hx', hz', by rw [hAx, ← hzu, sub_add_cancel], hyw, ?_, ?_⟩
  · rw [hAx]
    exact hAw
  · rw [hBz]
    exact h

end ADMM

section ADMMFinite

variable [CompleteSpace H] [CompleteSpace G] [ProperSpace K] {x : ℕ → H} {z : ℕ → G}
  {y : ℕ → K} {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c : K} {ρ : ℝ}

/-- **Convergence of ADMM** if `K` is finite-dimensional (from
`ConvexAnalysis.admm_exists_tendsto_toWeakSpace`; `H` and `G` may be infinite-dimensional): the
multipliers `y k` converge in norm to a Lagrange multiplier `y'` of the Kuhn–Tucker point
`(x⋆, z⋆)`, and `A x k` and `c - B z k` converge in norm to the same `u`, with `u ∈ ∂φ_g y'` and
`-u ∈ ∂φ_f y'`. -/
theorem admm_exists_tendsto (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ y' u, HasSubgradientAt f (-((A†) y')) xs ∧ HasSubgradientAt g (-((B†) y')) zs ∧
      u ∈ subdifferential (admmDualTerm g B c) y' ∧
      -u ∈ subdifferential (admmDualTerm f A 0) y' ∧
      Tendsto y atTop (𝓝 y') ∧ Tendsto (fun k ↦ A (x k)) atTop (𝓝 u) ∧
      Tendsto (fun k ↦ c - B (z k)) atTop (𝓝 u) ∧
      Tendsto (fun k ↦ A (x k) + B (z k) - c) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ B (z (k + 1)) - B (z k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x k) + g (z k)) atTop (𝓝 (f xs + g zs)) := by
  obtain ⟨y', u, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    admm_exists_tendsto_toWeakSpace hf hg hρ hx hz hy hxs hzs hcs
  exact ⟨y', u, h1, h2, h3, h4, tendsto_of_tendsto_toWeakSpace h5,
    tendsto_of_tendsto_toWeakSpace h6, tendsto_of_tendsto_toWeakSpace h7, h8⟩

/-- **Convergence of ADMM with solvable subproblems** if `K` is finite-dimensional (from
`ConvexAnalysis.admm_exists_tendsto_toWeakSpace_of_solvable`): there is a Kuhn–Tucker point
`(x', z', y')` with `y k → y'`, `A x k → A x'` and `B z k → B z'`. -/
theorem admm_exists_tendsto_of_solvable (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ)
    (hfsol : ∀ w, ∃ u, IsMinOn (fun u ↦ f u + ((ρ / 2 * ‖A u + w‖ ^ 2 : ℝ) : EReal)) univ u)
    (hgsol : ∀ w, ∃ v, IsMinOn (fun v ↦ g v + ((ρ / 2 * ‖B v + w‖ ^ 2 : ℝ) : EReal)) univ v)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ y' x' z', HasSubgradientAt f (-((A†) y')) x' ∧ HasSubgradientAt g (-((B†) y')) z' ∧
      A x' + B z' = c ∧ Tendsto y atTop (𝓝 y') ∧ Tendsto (fun k ↦ A (x k)) atTop (𝓝 (A x')) ∧
      Tendsto (fun k ↦ B (z k)) atTop (𝓝 (B z')) := by
  obtain ⟨y', x', z', h1, h2, h3, h4, h5, h6⟩ :=
    admm_exists_tendsto_toWeakSpace_of_solvable hf hg hρ hfsol hgsol hx hz hy hxs hzs hcs
  exact ⟨y', x', z', h1, h2, h3, tendsto_of_tendsto_toWeakSpace h4,
    tendsto_of_tendsto_toWeakSpace h5, tendsto_of_tendsto_toWeakSpace h6⟩

end ADMMFinite

end ConvexAnalysis
