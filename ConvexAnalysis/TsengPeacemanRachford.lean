/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BestApproximation
public import ConvexAnalysis.Splitting
public import ConvexAnalysis.MonotoneSum
public import ConvexAnalysis.SmoothConvex
public import ConvexAnalysis.SumRule

/-!
# Tseng's forward–backward–forward method and the Peaceman–Rachford method

Two more splitting methods for a zero of `A + B`, `0 ∈ A x + B x`, with maximal monotone
`A, B : H → Set H` on a real Hilbert space, next to forward–backward and Douglas–Rachford in
`Splitting.lean`.

* **Tseng's method** ([Tseng][Tseng2000], [BC, Section 26.6][BC]) needs a single-valued `B` that
  is only monotone and `L`-Lipschitz, where forward–backward needs a cocoercive `B`. A second
  forward step corrects the forward–backward step `z = J_{γ A} (x - γ B x)`:
  `x⁺ = P_C (z - γ (B z - B x))`, where the projection onto a closed convex set `C` containing a
  zero is optional (`C = H`). The proof uses no averaged operator: the iteration is Fejér
  monotone with respect to the zeros in `C`, and its weak cluster points are zeros because
  `A + B` is maximal monotone.
* The **Peaceman–Rachford method** ([Peaceman–Rachford][PeacemanRachford1955] for linear
  equations, [Lions–Mercier][LionsMercier1979] for maximal monotone operators,
  [BC, Section 26.4][BC]) iterates the composition `R_{γ B} R_{γ A}` of the reflected
  resolvents `R = 2 J - id`. It is the Douglas–Rachford method with relaxation `ρ k = 2`, the
  limiting case excluded by the condition `∑ ρ k (2 - ρ k) = ∞` of the Douglas–Rachford theorem.
  The composition is only nonexpansive, and the iteration need not converge (for `A = 0` and the
  normal cone `B = N_{{0}}` it is `x ↦ -x`), but its shadow sequence converges in norm if one of
  the operators is uniformly monotone.

## Main definitions

* `ConvexAnalysis.tsengStep A B γ`: Tseng's operator `x ↦ z - γ (B z - B x)` with the
  forward–backward point `z = J_{γ A} (x - γ B x)`, `ConvexAnalysis.forwardBackwardStep A B γ x`.
* `ConvexAnalysis.peacemanRachfordStep A B γ`: the Peaceman–Rachford operator
  `R_{γ B} R_{γ A}`; it equals `x + 2 (T x - x)` for the Douglas–Rachford operator `T`
  (`ConvexAnalysis.peacemanRachfordStep_eq_add_two_smul`).

## Main statements

* `ConvexAnalysis.IsMaximalMonotone.norm_tsengStep_sub_sq_le`: the basic inequality
  `‖x⁺ - s‖² ≤ ‖x - s‖² - ‖x - z‖² + γ² ‖B z - B x‖²` for a zero `s` of `A + B`
  ([BC, (26.71)][BC]).
* `ConvexAnalysis.IsMaximalMonotone.projectedTseng_exists_tendsto_toWeakSpace`: **Tseng's method**
  with a projection onto `C` [BC, Theorem 26.17 (ii)][BC]: if `A + B` is maximal monotone and has a
  zero in `C`, `B` is monotone on `dom A` and `L`-Lipschitz on `C ∪ dom A`, and the steps satisfy
  `ε ≤ γ k` and `γ k L ≤ 1 - ε`, then `x k` and `z k` converge weakly to a zero of `A + B` in `C`;
  `x k - z k → 0` (`ConvexAnalysis.IsMaximalMonotone.projectedTseng_tendsto_sub`, (i)); if `A + B`
  is uniformly monotone on bounded sets, both converge in norm to the unique zero
  (`ConvexAnalysis.IsMaximalMonotone.projectedTseng_tendsto_of_uniformlyMonotone`, (iii)).
* `ConvexAnalysis.IsMaximalMonotone.tseng_exists_tendsto_toWeakSpace`,
  `ConvexAnalysis.IsMaximalMonotone.tseng_tendsto_sub`,
  `ConvexAnalysis.IsMaximalMonotone.tseng_tendsto_of_uniformlyMonotone`: the
  **forward–backward–forward method** `x (k + 1) = tsengStep A B (γ k) (x k)` without projection,
  for a monotone `L`-Lipschitz `B : H → H` ([BC, Remark 26.18 (iv)][BC]).
* `ConvexAnalysis.projectedTseng_exists_tendsto_toWeakSpace`,
  `ConvexAnalysis.projectedTseng_tendsto_sub`,
  `ConvexAnalysis.projectedTseng_tendsto_of_uniformlyMonotone`: Tseng's method for `min f + g`
  with a convex differentiable `f` whose gradient is Lipschitz on `C ∪ dom ∂g`
  [BC, Proposition 28.14][BC].
* `ConvexAnalysis.IsMaximalMonotone.peacemanRachford_tendsto_of_uniformlyMonotone`: the
  **Peaceman–Rachford method** [BC, Proposition 26.13][BC] (with `A` and `B` exchanged): if `A`
  is uniformly monotone on bounded sets and `A + B` has a zero, the shadow sequence
  `J_{γ A} x k` converges in norm to the unique zero; if `B` is uniformly monotone on bounded sets,
  `J_{γ B} (2 J_{γ A} x k - x k)` does
  (`ConvexAnalysis.IsMaximalMonotone.peacemanRachford_tendsto_of_uniformlyMonotone_right`). For
  `f + g`: `ConvexAnalysis.peacemanRachford_tendsto_of_uniformlyMonotone` and
  `ConvexAnalysis.peacemanRachford_tendsto_of_uniformlyMonotone_right`
  ([BC, Proposition 28.8][BC]).

## Implementation notes

Tseng's method is stated with variable steps `γ k ∈ [ε, (1 - ε) / L]`, written `ε ≤ γ k` and
`γ k * L ≤ 1 - ε` so that `L = 0` is allowed; [BC] takes a constant step `γ ∈ ]0, 1 / L[`, the
case `ε = min γ (1 - γ L)`. [BC, Theorem 26.17][BC] takes `B : H → 2^H` single-valued on a set
`D ⊇ dom A ∪ C`; here `B : H → H`, and only its values on `dom A ∪ C` matter. The hypothesis of
[BC, Theorem 26.17 (iii)][BC] that `A` or `B` is uniformly monotone on bounded subsets of `dom A`
is used in the form that `A + B` is uniformly monotone on bounded sets, which follows from it. The
projection onto `C` is `prox (convexIndicator C)`, as everywhere in the library.

As in `Splitting.lean`, `ConvexAnalysis.peacemanRachfordStep A B γ` applies the resolvent of `A`
first, while [BC, (26.51)][BC] applies that of `B` first; the results of [BC] are used with `A`
and `B` exchanged. The Peaceman–Rachford theorems need uniform monotonicity only on bounded sets,
where [BC, Proposition 26.13][BC] assumes it on `H`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Sections 26.4, 26.6, 28.4 and 28.6.
* [P. Tseng, *A modified forward-backward splitting method for maximal monotone
  mappings*][Tseng2000], SIAM J. Control Optim. 38 (2000), 431–446.
* [D. W. Peaceman, H. H. Rachford, Jr., *The numerical solution of parabolic and elliptic
  differential equations*][PeacemanRachford1955], J. Soc. Indust. Appl. Math. 3 (1955), 28–41.
* [P.-L. Lions, B. Mercier, *Splitting algorithms for the sum of two nonlinear
  operators*][LionsMercier1979], SIAM J. Numer. Anal. 16 (1979), 964–979.

## Tags

operator splitting, Tseng's method, forward–backward–forward splitting, Peaceman–Rachford
splitting, maximal monotone operator, Lipschitz operator, resolvent, reflected resolvent,
Fejér monotone sequence, weak convergence, uniformly monotone operator
-/

@[expose] public section

open Set Filter Topology Bornology Finset Function
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H → Set H}

section Auxiliary

/-- If `‖a k‖ ≤ M` for all `k` and `b k → 0`, then `⟪a k, b k⟫ → 0`. -/
private theorem tendsto_inner_zero_of_norm_le {a b : ℕ → H} {M : ℝ} (ha : ∀ k, ‖a k‖ ≤ M)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto (fun k ↦ ⟪a k, b k⟫_ℝ) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hb.norm.const_mul M)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _))

omit [InnerProductSpace ℝ H] in
/-- A sequence within distance `M` of `p`, together with `p`, is a bounded set. -/
private theorem isBounded_insert_range {s : ℕ → H} {p : H} {M : ℝ} (h : ∀ k, ‖s k - p‖ ≤ M) :
    IsBounded (insert p (range s)) := by
  refine (isBounded_iff_forall_norm_le.2 ⟨M + ‖p‖, ?_⟩).insert p
  rintro _ ⟨k, rfl⟩
  have h1 := norm_le_norm_add_norm_sub' (s k) p
  have h2 := h k
  linarith

omit [InnerProductSpace ℝ H] in
/-- If `‖x k - y‖ → a` and `c φ (t k) ≤ ‖x k - y‖² - ‖x (k + 1) - y‖²` with `c > 0` and a
modulus `φ`, then `t k → 0`. -/
private theorem tendsto_zero_of_mul_le_sq_sub {x : ℕ → H} {y : H} {a c : ℝ} {t : ℕ → ℝ}
    {φ : ℝ → ℝ} (hc : 0 < c) (hφ : IsModulus φ) (ht : ∀ k, 0 ≤ t k)
    (hlim : Tendsto (fun k ↦ ‖x k - y‖) atTop (𝓝 a))
    (h : ∀ k, c * φ (t k) ≤ ‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2) : Tendsto t atTop (𝓝 0) := by
  refine hφ.tendsto_zero ht (r := fun k ↦ (‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2) / c)
    (fun k ↦ (le_div_iff₀' hc).2 (h k)) ?_
  have h1 := hlim.pow 2
  have h2 := h1.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using (h1.sub h2).div_const c

end Auxiliary

section Tseng

variable {B : H → H} {γ : ℝ}

/-- **Tseng's forward–backward–forward operator** of `A` and a single-valued `B` with step `γ`
([Tseng][Tseng2000], [BC, (26.77)][BC]): with the forward–backward point
`z = J_{γ A} (x - γ B x)`, the second forward step gives `z - γ (B z - B x)`. In the notation of
[BC, (26.65)][BC], `y = x - γ B x`, `z = J_{γ A} y`, `r = z - γ B z`, and this is `x - y + r`. -/
noncomputable def tsengStep (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) : H :=
  forwardBackwardStep A B γ x - γ • (B (forwardBackwardStep A B γ x) - B x)

/-- The forward–backward point `J_{γ A} (x - γ B x)` lies in the domain of `A`, for a maximal
monotone `A` and `γ > 0`. -/
theorem IsMaximalMonotone.nonempty_apply_forwardBackwardStep [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hγ : 0 < γ) (x : H) :
    (A (forwardBackwardStep A B γ x)).Nonempty := by
  obtain ⟨a, ha, -⟩ := mem_smul_set.1 ((hA.const_smul hγ).sub_resolventMap_mem (x - γ • B x))
  exact ⟨a, ha⟩

/-- At the forward–backward point `z = J_{γ A} (x - γ B x)`, `(x - z) / γ - B x ∈ A z`. -/
theorem IsMaximalMonotone.inv_smul_sub_sub_mem_forwardBackwardStep [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hγ : 0 < γ) (x : H) :
    γ⁻¹ • (x - forwardBackwardStep A B γ x) - B x ∈ A (forwardBackwardStep A B γ x) := by
  have h := (mem_smul_set_iff_inv_smul_mem₀ hγ.ne' _ _).1
    ((hA.const_smul hγ).sub_resolventMap_mem (x - γ • B x))
  rwa [show x - γ • B x - resolventMap (fun y ↦ γ • A y) (x - γ • B x) =
      (x - resolventMap (fun y ↦ γ • A y) (x - γ • B x)) - γ • B x by abel, smul_sub,
    inv_smul_smul₀ hγ.ne'] at h

/-- The vector `u = (x - z) / γ + B z - B x` of [BC, (26.66)][BC], with the forward–backward
point `z = J_{γ A} (x - γ B x)`, lies in `(A + B) z` ([BC, (26.67)][BC]). -/
theorem IsMaximalMonotone.mem_add_forwardBackwardStep [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hγ : 0 < γ) (x : H) :
    γ⁻¹ • (x - forwardBackwardStep A B γ x) + (B (forwardBackwardStep A B γ x) - B x) ∈
      A (forwardBackwardStep A B γ x) + {B (forwardBackwardStep A B γ x)} := by
  refine ⟨_, hA.inv_smul_sub_sub_mem_forwardBackwardStep hγ x, _, mem_singleton _, ?_⟩
  simp only
  abel

/-- **The basic inequality of Tseng's method** [BC, (26.71)][BC]: for a maximal monotone `A`,
`γ > 0`, a zero `s` of `A + B` and the forward–backward point `z = J_{γ A} (x - γ B x)`, if
`⟪z - s, B z - B s⟫ ≥ 0` (monotonicity of `B` at `z` and `s`), then
`‖tsengStep A B γ x - s‖² ≤ ‖x - s‖² - ‖x - z‖² + γ² ‖B z - B x‖²`. -/
theorem IsMaximalMonotone.norm_tsengStep_sub_sq_le [CompleteSpace H] (hA : IsMaximalMonotone A)
    (hγ : 0 < γ) {x s : H} (hs : 0 ∈ A s + {B s})
    (hBm : 0 ≤ ⟪forwardBackwardStep A B γ x - s, B (forwardBackwardStep A B γ x) - B s⟫_ℝ) :
    ‖tsengStep A B γ x - s‖ ^ 2 ≤ ‖x - s‖ ^ 2 - ‖x - forwardBackwardStep A B γ x‖ ^ 2 +
      γ ^ 2 * ‖B (forwardBackwardStep A B γ x) - B x‖ ^ 2 := by
  have ha := hA.inv_smul_sub_sub_mem_forwardBackwardStep (B := B) hγ x
  have hs' : -B s ∈ A s := by
    obtain ⟨a, ha, b, hb, hab⟩ := hs
    rw [mem_singleton_iff] at hb
    subst hb
    rwa [eq_neg_of_add_eq_zero_left hab] at ha
  set z := forwardBackwardStep A B γ x
  -- `γ ⟪z - s, B x - B s⟫ ≤ ⟪z - s, x - z⟫`, from the monotonicity of `A`
  have h1 : γ * ⟪z - s, B x - B s⟫_ℝ ≤ ⟪z - s, x - z⟫_ℝ := by
    have h := mul_nonneg hγ.le (hA.1 ha hs')
    rw [show γ⁻¹ • (x - z) - B x - -B s = γ⁻¹ • (x - z) - (B x - B s) by abel, inner_sub_right,
      real_inner_smul_right, mul_sub, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at h
    linarith
  have e1 : tsengStep A B γ x - s = (z - s) - γ • (B z - B x) := by
    simp only [tsengStep, z]
    abel
  have e2 : B z - B x = (B z - B s) - (B x - B s) := by abel
  rw [e1, norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_of_nonneg hγ.le,
    e2, inner_sub_right, show x - s = (x - z) + (z - s) by abel, norm_add_sq_real]
  linarith [real_inner_comm (x - z) (z - s), mul_nonneg hγ.le hBm]

variable [CompleteSpace H] {C : Set H} {L ε : ℝ} {γ : ℕ → ℝ} {x : ℕ → H}

/-- The common core of the theorems on Tseng's method. -/
private theorem IsMaximalMonotone.projectedTseng_aux (hA : IsMaximalMonotone A)
    (hAB : IsMaximalMonotone fun x ↦ A x + {B x})
    (hBm : ∀ x y, (A x).Nonempty → (A y).Nonempty → 0 ≤ ⟪x - y, B x - B y⟫_ℝ)
    (hC : Convex ℝ C) (hCcl : IsClosed C) (hL0 : 0 ≤ L)
    (hBL : ∀ x ∈ C ∪ {x | (A x).Nonempty}, ∀ y ∈ C ∪ {x | (A x).Nonempty},
      ‖B x - B y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε) (hx0 : x 0 ∈ C)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (tsengStep A B (γ k) (x k)))
    {xs : H} (hxsC : xs ∈ C) (hxs : 0 ∈ A xs + {B xs}) :
    ∃ z ∈ C, 0 ∈ A z + {B z} ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (forwardBackwardStep A B (γ k) (x k))) atTop
        (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ x k - forwardBackwardStep A B (γ k) (x k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (γ k)⁻¹ • (x k - forwardBackwardStep A B (γ k) (x k)) +
        (B (forwardBackwardStep A B (γ k) (x k)) - B (x k))) atTop (𝓝 0) := by
  have hγ : ∀ k, 0 < γ k := fun k ↦ hε.trans_le (hγε k)
  have hxC : ∀ k, x k ∈ C := by
    intro k
    cases k with
    | zero => exact hx0
    | succ k =>
      rw [hx k]
      exact Convex.prox_convexIndicator_mem hC hCcl ⟨xs, hxsC⟩ _
  set zk := fun k ↦ forwardBackwardStep A B (γ k) (x k) with hzk
  have hzdom : ∀ k, (A (zk k)).Nonempty := fun k ↦
    hA.nonempty_apply_forwardBackwardStep (hγ k) (x k)
  have hLip : ∀ k, ‖B (zk k) - B (x k)‖ ≤ L * ‖x k - zk k‖ := fun k ↦ by
    rw [norm_sub_rev (x k)]
    exact hBL _ (Or.inr (hzdom k)) _ (Or.inl (hxC k))
  set S := C ∩ {z | 0 ∈ A z + {B z}} with hS_def
  have hS : xs ∈ S := ⟨hxsC, hxs⟩
  -- the Fejér inequality `‖x (k + 1) - s‖² + ε ‖x k - z k‖² ≤ ‖x k - s‖²` [BC, (26.71)]
  have hstep : ∀ s ∈ S, ∀ k, ‖x (k + 1) - s‖ ^ 2 + ε * ‖x k - zk k‖ ^ 2 ≤ ‖x k - s‖ ^ 2 := by
    rintro s ⟨hsC, hs⟩ k
    have hsdom : (A s).Nonempty := by
      obtain ⟨a, ha, -⟩ := hs
      exact ⟨a, ha⟩
    -- the projection is firmly quasinonexpansive [BC, Proposition 4.16]
    have h1 : ‖x (k + 1) - s‖ ^ 2 ≤ ‖tsengStep A B (γ k) (x k) - s‖ ^ 2 := by
      rw [hx k]
      linarith [Convex.norm_prox_convexIndicator_sub_sq_add_le hC hCcl ⟨s, hsC⟩
        (tsengStep A B (γ k) (x k)) hsC, sq_nonneg ‖prox (convexIndicator C)
          (tsengStep A B (γ k) (x k)) - tsengStep A B (γ k) (x k)‖]
    have h2 := hA.norm_tsengStep_sub_sq_le (hγ k) hs (hBm _ _ (hzdom k) hsdom)
    have hγL0 : 0 ≤ γ k * L := mul_nonneg (hγ k).le hL0
    have h3 : γ k * ‖B (zk k) - B (x k)‖ ≤ (γ k * L) * ‖x k - zk k‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLip k) (hγ k).le
    have h4 : (γ k * ‖B (zk k) - B (x k)‖) ^ 2 ≤ (1 - ε) * ‖x k - zk k‖ ^ 2 :=
      calc (γ k * ‖B (zk k) - B (x k)‖) ^ 2 ≤ ((γ k * L) * ‖x k - zk k‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (hγ k).le (norm_nonneg _)) h3 2
        _ = (γ k * L) ^ 2 * ‖x k - zk k‖ ^ 2 := by ring
        _ ≤ (1 - ε) * ‖x k - zk k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith [hγL k]) (sq_nonneg _)
    rw [mul_pow] at h4
    linarith
  have hfejer : FejerMonotone x S := fun s hs k ↦ by
    have h := hstep s hs k
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by nlinarith [mul_nonneg hε.le (sq_nonneg ‖x k - zk k‖)])
  -- `x k - z k → 0`, `B (z k) - B (x k) → 0` and `u k → 0` [BC, (26.73)]
  have hres : Tendsto (fun k ↦ x k - zk k) atTop (𝓝 0) := by
    refine tendsto_zero_of_summable_norm_sq (summable_of_mul_le_sub hε (fun k ↦ sq_nonneg _)
      (a := fun k ↦ ‖x k - xs‖ ^ 2) (fun k ↦ sq_nonneg _) fun k ↦ ?_)
    linarith [hstep xs hS k]
  have hBres : Tendsto (fun k ↦ B (zk k) - B (x k)) atTop (𝓝 0) :=
    squeeze_zero_norm hLip (by simpa using hres.norm.const_mul L)
  have hu : Tendsto (fun k ↦ (γ k)⁻¹ • (x k - zk k) + (B (zk k) - B (x k))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (γ k)⁻¹ • (x k - zk k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦ ε⁻¹ * ‖x k - zk k‖) (fun k ↦ ?_)
        (by simpa using hres.norm.const_mul ε⁻¹)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hγ k).le)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (hγε k)) (norm_nonneg _)
    simpa using h1.add hBres
  have hmem : ∀ k, (γ k)⁻¹ • (x k - zk k) + (B (zk k) - B (x k)) ∈ A (zk k) + {B (zk k)} :=
    fun k ↦ hA.mem_add_forwardBackwardStep (hγ k) (x k)
  -- `z k ⇀ w` along every subsequence with `x k ⇀ w`
  have hzw : ∀ (φ : ℕ → ℕ) (w : H), Tendsto φ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (zk (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) := by
    intro φ w hφ hw
    have h := hw.sub (tendsto_toWeakSpace_of_tendsto (hres.comp hφ))
    rw [map_zero, sub_zero] at h
    exact h.congr fun k ↦ by simp only [Function.comp_apply, ← map_sub, sub_sub_cancel]
  -- the weak cluster points of `x` are zeros of `A + B` in `C`
  have hclus : ∀ w (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) → w ∈ S := by
    intro w φ hφ hw
    refine ⟨Convex.mem_of_tendsto_toWeakSpace hC hCcl hw (Eventually.of_forall fun k ↦ hxC _), ?_⟩
    exact hAB.mem_of_tendsto_toWeakSpace (hzw φ w hφ.tendsto_atTop hw)
      (hu.comp hφ.tendsto_atTop) fun k ↦ hmem (φ k)
  obtain ⟨z, hzS, hxz⟩ := hfejer.exists_tendsto_toWeakSpace ⟨xs, hS⟩ hclus
  exact ⟨z, hzS.1, hzS.2, hxz, hzw id z tendsto_id hxz, hres, hu⟩

/-- **The residual of Tseng's method tends to `0`** [BC, Theorem 26.17 (i)][BC]: under the
hypotheses of `ConvexAnalysis.IsMaximalMonotone.projectedTseng_exists_tendsto_toWeakSpace`,
`x k - J_{γ k A} (x k - γ k B (x k)) → 0` in norm. -/
theorem IsMaximalMonotone.projectedTseng_tendsto_sub (hA : IsMaximalMonotone A)
    (hAB : IsMaximalMonotone fun x ↦ A x + {B x})
    (hBm : ∀ x y, (A x).Nonempty → (A y).Nonempty → 0 ≤ ⟪x - y, B x - B y⟫_ℝ)
    (hC : Convex ℝ C) (hCcl : IsClosed C) (hL0 : 0 ≤ L)
    (hBL : ∀ x ∈ C ∪ {x | (A x).Nonempty}, ∀ y ∈ C ∪ {x | (A x).Nonempty},
      ‖B x - B y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε) (hx0 : x 0 ∈ C)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (tsengStep A B (γ k) (x k)))
    {xs : H} (hxsC : xs ∈ C) (hxs : 0 ∈ A xs + {B xs}) :
    Tendsto (fun k ↦ x k - forwardBackwardStep A B (γ k) (x k)) atTop (𝓝 0) :=
  let ⟨_, _, _, _, _, h, _⟩ :=
    hA.projectedTseng_aux hAB hBm hC hCcl hL0 hBL hε hγε hγL hx0 hx hxsC hxs
  h

/-- **Convergence of Tseng's method** [BC, Theorem 26.17 (ii)][BC]: let `A` be maximal monotone,
`B : H → H` monotone on `dom A` and `L`-Lipschitz on `C ∪ dom A` for a closed convex set `C`,
and suppose that `A + B` is maximal monotone and has a zero in `C`. With steps
`ε ≤ γ k ≤ (1 - ε) / L` and `x 0 ∈ C`, the iteration
`x (k + 1) = P_C (z k - γ k (B (z k) - B (x k)))`, `z k = J_{γ k A} (x k - γ k B (x k))`,
is Fejér monotone with respect to the zeros in `C`, and `x k` and `z k` converge weakly to a zero
of `A + B` in `C`. [BC] takes a constant step `γ ∈ ]0, 1 / L[`. The maximal monotonicity of
`A + B` holds for example if `B` is monotone and continuous on `H`
(`ConvexAnalysis.IsMaximalMonotone.add_continuous`); for `C = H` see
`ConvexAnalysis.IsMaximalMonotone.tseng_exists_tendsto_toWeakSpace`. -/
theorem IsMaximalMonotone.projectedTseng_exists_tendsto_toWeakSpace (hA : IsMaximalMonotone A)
    (hAB : IsMaximalMonotone fun x ↦ A x + {B x})
    (hBm : ∀ x y, (A x).Nonempty → (A y).Nonempty → 0 ≤ ⟪x - y, B x - B y⟫_ℝ)
    (hC : Convex ℝ C) (hCcl : IsClosed C) (hL0 : 0 ≤ L)
    (hBL : ∀ x ∈ C ∪ {x | (A x).Nonempty}, ∀ y ∈ C ∪ {x | (A x).Nonempty},
      ‖B x - B y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε) (hx0 : x 0 ∈ C)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (tsengStep A B (γ k) (x k)))
    {xs : H} (hxsC : xs ∈ C) (hxs : 0 ∈ A xs + {B xs}) :
    ∃ z ∈ C, 0 ∈ A z + {B z} ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (forwardBackwardStep A B (γ k) (x k))) atTop
        (𝓝 (toWeakSpace ℝ H z)) :=
  let ⟨z, hzC, hz, h1, h2, _⟩ :=
    hA.projectedTseng_aux hAB hBm hC hCcl hL0 hBL hε hγε hγL hx0 hx hxsC hxs
  ⟨z, hzC, hz, h1, h2⟩

/-- **Strong convergence of Tseng's method for uniformly monotone operators**
[BC, Theorem 26.17 (iii)][BC]: under the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.projectedTseng_exists_tendsto_toWeakSpace`, if `A + B` is
uniformly monotone on bounded sets, then `A + B` has exactly one zero `z`, it lies in `C`, and
`x k` and `z k = J_{γ k A} (x k - γ k B (x k))` converge to it in norm. [BC] assumes that `A` or
`B` is uniformly monotone on bounded subsets of `dom A`, which implies the hypothesis here; for a
monotone `B : H → H` this is `ConvexAnalysis.IsUniformlyMonotoneOnBounded.add` and
`ConvexAnalysis.IsUniformlyMonotoneOnBounded.add_left`. -/
theorem IsMaximalMonotone.projectedTseng_tendsto_of_uniformlyMonotone (hA : IsMaximalMonotone A)
    (hAB : IsMaximalMonotone fun x ↦ A x + {B x})
    (hBm : ∀ x y, (A x).Nonempty → (A y).Nonempty → 0 ≤ ⟪x - y, B x - B y⟫_ℝ)
    (hC : Convex ℝ C) (hCcl : IsClosed C) (hL0 : 0 ≤ L)
    (hBL : ∀ x ∈ C ∪ {x | (A x).Nonempty}, ∀ y ∈ C ∪ {x | (A x).Nonempty},
      ‖B x - B y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε) (hx0 : x 0 ∈ C)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (tsengStep A B (γ k) (x k)))
    {xs : H} (hxsC : xs ∈ C) (hxs : 0 ∈ A xs + {B xs})
    (hunif : IsUniformlyMonotoneOnBounded fun x ↦ A x + {B x}) :
    ∃ z, {z' | 0 ∈ A z' + {B z'}} = {z} ∧ z ∈ C ∧ Tendsto x atTop (𝓝 z) ∧
      Tendsto (fun k ↦ forwardBackwardStep A B (γ k) (x k)) atTop (𝓝 z) := by
  obtain ⟨z, hzC, hz, -, hzz, hres, hu⟩ :=
    hA.projectedTseng_aux hAB hBm hC hCcl hL0 hBL hε hγε hγL hx0 hx hxsC hxs
  refine ⟨z, (hunif.subsingleton_setOf_mem 0).eq_singleton_of_mem hz, hzC, ?_⟩
  set zk := fun k ↦ forwardBackwardStep A B (γ k) (x k) with hzk
  have hγ : ∀ k, 0 < γ k := fun k ↦ hε.trans_le (hγε k)
  -- `φ ‖z k - z‖ ≤ ⟪z k - z, u k⟫ → 0` [BC, (26.76)]
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace hzz)
  have hzb : ∀ k, ‖zk k - z‖ ≤ R + ‖z‖ := fun k ↦
    (norm_sub_le _ _).trans (by linarith [hR (zk k) ⟨k, rfl⟩])
  obtain ⟨φ, hφ, hU⟩ := hunif _ (isBounded_insert_range hzb)
  have hle : ∀ k, φ ‖zk k - z‖ ≤
      ⟪zk k - z, (γ k)⁻¹ • (x k - zk k) + (B (zk k) - B (x k)) - 0⟫_ℝ := fun k ↦
    hU (mem_insert_of_mem _ ⟨k, rfl⟩) (mem_insert z _)
      (hA.mem_add_forwardBackwardStep (hγ k) (x k)) hz
  have hz0 := hφ.tendsto_zero (fun k ↦ norm_nonneg _) hle
    (tendsto_inner_zero_of_norm_le hzb (by simpa using hu))
  have hzt : Tendsto zk atTop (𝓝 z) := tendsto_iff_norm_sub_tendsto_zero.2 hz0
  refine ⟨?_, hzt⟩
  have h := hres.add hzt
  rw [zero_add] at h
  exact h.congr fun k ↦ sub_add_cancel (x k) (zk k)

/-- The forward–backward–forward method with a monotone `L`-Lipschitz `B : H → H` is Tseng's
method with `C = H`: `A + B` is maximal monotone, and the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.projectedTseng_aux` hold. -/
private theorem IsMaximalMonotone.tseng_aux (hA : IsMaximalMonotone A)
    (hBm : IsMonotoneOp fun x ↦ {B x}) (hBL : ∀ x y, ‖B x - B y‖ ≤ L * ‖x - y‖)
    (hx : ∀ k, x (k + 1) = tsengStep A B (γ k) (x k)) :
    IsMaximalMonotone (fun x ↦ A x + {B x}) ∧
      (∀ x y, (A x).Nonempty → (A y).Nonempty → 0 ≤ ⟪x - y, B x - B y⟫_ℝ) ∧
      (∀ x ∈ univ ∪ {x | (A x).Nonempty}, ∀ y ∈ univ ∪ {x | (A x).Nonempty},
        ‖B x - B y‖ ≤ L * ‖x - y‖) ∧
      ∀ k, x (k + 1) = prox (convexIndicator univ) (tsengStep A B (γ k) (x k)) := by
  have hc : Continuous B := (LipschitzWith.of_dist_le' (K := L) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hBL x y).continuous
  refine ⟨hA.add_continuous hBm hc, fun x y _ _ ↦ isMonotoneOp_singleton_iff.1 hBm x y,
    fun x _ y _ ↦ hBL x y, fun k ↦ ?_⟩
  have e : prox (convexIndicator (univ : Set H)) (tsengStep A B (γ k) (x k)) =
      tsengStep A B (γ k) (x k) :=
    prox_convexIndicator_eq_of_inner_le (mem_univ _) fun z _ ↦ by simp
  rw [e]
  exact hx k

/-- **The residual of the forward–backward–forward method tends to `0`**
([BC, Theorem 26.17 (i)][BC] with `C = H`, [BC, Remark 26.18 (iv)][BC]): under the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.tseng_exists_tendsto_toWeakSpace`,
`x k - J_{γ k A} (x k - γ k B (x k)) → 0`. -/
theorem IsMaximalMonotone.tseng_tendsto_sub (hA : IsMaximalMonotone A)
    (hBm : IsMonotoneOp fun x ↦ {B x}) (hL0 : 0 ≤ L) (hBL : ∀ x y, ‖B x - B y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε)
    (hx : ∀ k, x (k + 1) = tsengStep A B (γ k) (x k)) {xs : H} (hxs : 0 ∈ A xs + {B xs}) :
    Tendsto (fun k ↦ x k - forwardBackwardStep A B (γ k) (x k)) atTop (𝓝 0) :=
  let ⟨hAB, hBm', hBL', hx'⟩ := hA.tseng_aux hBm hBL hx
  hA.projectedTseng_tendsto_sub hAB hBm' convex_univ isClosed_univ hL0 hBL' hε hγε hγL
    (mem_univ _) hx' (mem_univ xs) hxs

/-- **Convergence of the forward–backward–forward method** ([BC, Theorem 26.17 (ii)][BC] with
`C = H`, [BC, Remark 26.18 (iv)][BC]; [Tseng][Tseng2000]): for a maximal monotone `A`, a monotone
`L`-Lipschitz `B : H → H` such that `A + B` has a zero, and steps `ε ≤ γ k ≤ (1 - ε) / L`, the
iteration `x (k + 1) = z k - γ k (B (z k) - B (x k))`, `z k = J_{γ k A} (x k - γ k B (x k))`,
converges weakly to a zero of `A + B`, and so does `z k`. Unlike the forward–backward method,
`B` need not be cocoercive. -/
theorem IsMaximalMonotone.tseng_exists_tendsto_toWeakSpace (hA : IsMaximalMonotone A)
    (hBm : IsMonotoneOp fun x ↦ {B x}) (hL0 : 0 ≤ L) (hBL : ∀ x y, ‖B x - B y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε)
    (hx : ∀ k, x (k + 1) = tsengStep A B (γ k) (x k)) {xs : H} (hxs : 0 ∈ A xs + {B xs}) :
    ∃ z, 0 ∈ A z + {B z} ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (forwardBackwardStep A B (γ k) (x k))) atTop
        (𝓝 (toWeakSpace ℝ H z)) :=
  let ⟨hAB, hBm', hBL', hx'⟩ := hA.tseng_aux hBm hBL hx
  let ⟨z, _, hz, h1, h2⟩ := hA.projectedTseng_exists_tendsto_toWeakSpace hAB hBm' convex_univ
    isClosed_univ hL0 hBL' hε hγε hγL (mem_univ _) hx' (mem_univ xs) hxs
  ⟨z, hz, h1, h2⟩

/-- **Strong convergence of the forward–backward–forward method for uniformly monotone
operators** ([BC, Theorem 26.17 (iii)][BC] with `C = H`): under the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.tseng_exists_tendsto_toWeakSpace`, if `A` or `B` is uniformly
monotone on bounded sets, then `A + B` has exactly one zero `z`, and `x k` and
`J_{γ k A} (x k - γ k B (x k))` converge to it in norm. -/
theorem IsMaximalMonotone.tseng_tendsto_of_uniformlyMonotone (hA : IsMaximalMonotone A)
    (hBm : IsMonotoneOp fun x ↦ {B x}) (hL0 : 0 ≤ L) (hBL : ∀ x y, ‖B x - B y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε)
    (hx : ∀ k, x (k + 1) = tsengStep A B (γ k) (x k)) {xs : H} (hxs : 0 ∈ A xs + {B xs})
    (hunif : IsUniformlyMonotoneOnBounded A ∨ IsUniformlyMonotoneOnBounded fun x ↦ {B x}) :
    ∃ z, {z' | 0 ∈ A z' + {B z'}} = {z} ∧ Tendsto x atTop (𝓝 z) ∧
      Tendsto (fun k ↦ forwardBackwardStep A B (γ k) (x k)) atTop (𝓝 z) := by
  obtain ⟨hAB, hBm', hBL', hx'⟩ := hA.tseng_aux hBm hBL hx
  obtain ⟨z, hz, -, h1, h2⟩ := hA.projectedTseng_tendsto_of_uniformlyMonotone hAB hBm'
    convex_univ isClosed_univ hL0 hBL' hε hγε hγL (mem_univ _) hx' (mem_univ xs) hxs
    (hunif.elim (fun h ↦ h.add hBm) fun h ↦ h.add_left hA.1)
  exact ⟨z, hz, h1, h2⟩

end Tseng

section TsengMin

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {g : H → EReal} {C : Set H} {L ε : ℝ}
  {γ : ℕ → ℝ} {x : ℕ → H}

/-- For a convex differentiable `f : H → ℝ` and a proper lower semicontinuous convex `g`, the
operator `∂g + ∇f` is maximal monotone: it is `∂(g + f)` by the sum rule. -/
theorem ConvexFun.isMaximalMonotone_subdifferential_add_gradient (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) : IsMaximalMonotone fun x ↦ subdifferential g x + {f' x} := by
  have hfc : Continuous f :=
    continuous_iff_continuousAt.2 fun x ↦ (hf' x).differentiableAt.continuousAt
  have hfE : Continuous fun y ↦ (f y : EReal) := continuous_coe_real_ereal.comp hfc
  obtain ⟨x₀, hx₀⟩ := hgp.nonempty_effectiveDomain
  have hsum : (fun x ↦ subdifferential g x + {f' x}) =
      subdifferential (g + fun y ↦ (f y : EReal)) := funext fun x ↦ by
    rw [subdifferential_add_of_continuousAt_right hg (convexFun_coe_iff.2 hf) hx₀
      (EReal.coe_lt_top _) hfE.continuousAt x, subdifferential_coe_eq_singleton_of_hasGradientAt hf
      (hf' x)]
  rw [hsum]
  refine (hg.add (convexFun_coe_iff.2 hf) hgp.bot_lt).isMaximalMonotone_subdifferential ?_ ?_
  · exact hglsc.add' hfE.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  · exact ⟨fun x ↦ EReal.bot_lt_add_iff.2 ⟨hgp.bot_lt x, EReal.bot_lt_coe _⟩,
      ⟨x₀, EReal.add_lt_top hx₀.ne (EReal.coe_ne_top _)⟩⟩

/-- Tseng's operator of `∂g` and `∇f` in terms of the proximal gradient step
`z = prox_{γ g} (x - γ ∇f x)`: it is `z - γ (∇f z - ∇f x)`. -/
theorem tsengStep_subdifferential (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    tsengStep (subdifferential g) f' γ x =
      proxGradStep f' g γ x - γ • (f' (proxGradStep f' g γ x) - f' x) := by
  rw [tsengStep, proxGradStep_eq_forwardBackwardStep hg hglsc hgp hγ]

/-- The common core of the theorems on Tseng's method for `f + g`: the hypotheses of the operator
form hold for `A = ∂g` and `B = ∇f`. -/
private theorem projectedTseng_min_aux (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (proxGradStep f' g (γ k) (x k) -
      γ k • (f' (proxGradStep f' g (γ k) (x k)) - f' (x k)))) :
    (∀ x y, (subdifferential g x).Nonempty → (subdifferential g y).Nonempty →
      0 ≤ ⟪x - y, f' x - f' y⟫_ℝ) ∧
    (∀ k, x (k + 1) = prox (convexIndicator C) (tsengStep (subdifferential g) f' (γ k) (x k))) ∧
    ∀ k, forwardBackwardStep (subdifferential g) f' (γ k) (x k) = proxGradStep f' g (γ k) (x k) :=
  ⟨fun x y _ _ ↦ isMonotoneOp_singleton_iff.1 (ConvexOn.isMonotoneOp_gradient hf hf') x y,
    fun k ↦ by rw [tsengStep_subdifferential hg hglsc hgp (hε.trans_le (hγε k))]; exact hx k,
    fun k ↦ by rw [proxGradStep_eq_forwardBackwardStep hg hglsc hgp (hε.trans_le (hγε k))]⟩

/-- **The residual of Tseng's method for `f + g` tends to `0`** [BC, Proposition 28.14 (i)][BC]
(with `f` and `g` exchanged): under the hypotheses of
`ConvexAnalysis.projectedTseng_exists_tendsto_toWeakSpace`,
`x k - prox_{γ k g} (x k - γ k ∇f (x k)) → 0`. -/
theorem projectedTseng_tendsto_sub (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hC : Convex ℝ C) (hCcl : IsClosed C) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ C ∪ {x | (subdifferential g x).Nonempty},
      ∀ y ∈ C ∪ {x | (subdifferential g x).Nonempty}, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε) (hx0 : x 0 ∈ C)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (proxGradStep f' g (γ k) (x k) -
      γ k • (f' (proxGradStep f' g (γ k) (x k)) - f' (x k))))
    {xs : H} (hxsC : xs ∈ C) (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    Tendsto (fun k ↦ x k - proxGradStep f' g (γ k) (x k)) atTop (𝓝 0) := by
  obtain ⟨hBm, hx', hfb⟩ := projectedTseng_min_aux hf hf' hg hglsc hgp hε hγε hx
  have h := (hg.isMaximalMonotone_subdifferential hglsc hgp).projectedTseng_tendsto_sub
    (hg.isMaximalMonotone_subdifferential_add_gradient hf hf' hglsc hgp) hBm hC hCcl hL0 hL hε
    hγε hγL hx0 hx' hxsC ((zero_mem_subdifferential_add_singleton_iff hf (hf' xs) hg hgp).2 hxs)
  simpa only [hfb] using h

/-- **Convergence of Tseng's method for `f + g`** [BC, Proposition 28.14 (ii)][BC] (with `f` and
`g` exchanged): let `f : H → ℝ` be convex and differentiable with a gradient `∇f` that is
`L`-Lipschitz on `C ∪ dom ∂g` for a closed convex set `C`, and let `g` be proper, lower
semicontinuous and convex, such that `f + g` has a minimizer in `C`. With steps
`ε ≤ γ k ≤ (1 - ε) / L` and `x 0 ∈ C`, the iteration
`x (k + 1) = P_C (z k - γ k (∇f (z k) - ∇f (x k)))`, `z k = prox_{γ k g} (x k - γ k ∇f (x k))`,
and `z k` converge weakly to a minimizer of `f + g` in `C`. [BC] takes `f` Gâteaux differentiable
on a set containing `C ∪ dom ∂g`, with values in `]-∞, +∞]`, and a constant step. -/
theorem projectedTseng_exists_tendsto_toWeakSpace (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hC : Convex ℝ C) (hCcl : IsClosed C) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ C ∪ {x | (subdifferential g x).Nonempty},
      ∀ y ∈ C ∪ {x | (subdifferential g x).Nonempty}, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε) (hx0 : x 0 ∈ C)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (proxGradStep f' g (γ k) (x k) -
      γ k • (f' (proxGradStep f' g (γ k) (x k)) - f' (x k))))
    {xs : H} (hxsC : xs ∈ C) (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z ∈ C, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (proxGradStep f' g (γ k) (x k))) atTop
        (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨hBm, hx', hfb⟩ := projectedTseng_min_aux hf hf' hg hglsc hgp hε hγε hx
  obtain ⟨z, hzC, hz, h1, h2⟩ :=
    (hg.isMaximalMonotone_subdifferential hglsc hgp).projectedTseng_exists_tendsto_toWeakSpace
      (hg.isMaximalMonotone_subdifferential_add_gradient hf hf' hglsc hgp) hBm hC hCcl hL0 hL hε
      hγε hγL hx0 hx' hxsC ((zero_mem_subdifferential_add_singleton_iff hf (hf' xs) hg hgp).2 hxs)
  simp only [hfb] at h2
  exact ⟨z, hzC, (zero_mem_subdifferential_add_singleton_iff hf (hf' z) hg hgp).1 hz, h1, h2⟩

/-- **Strong convergence of Tseng's method for `f + g`** [BC, Proposition 28.14 (iii)][BC] (with
`f` and `g` exchanged): under the hypotheses of
`ConvexAnalysis.projectedTseng_exists_tendsto_toWeakSpace`, if `∂g` or `∇f` is uniformly monotone
on bounded sets, then `f + g` has exactly one minimizer `z`, it lies in `C`, and `x k` and
`prox_{γ k g} (x k - γ k ∇f (x k))` converge to it in norm. [BC] assumes uniform convexity of `f`
or `g` on bounded subsets of `dom ∂g`; for a global modulus,
`ConvexAnalysis.UniformConvexFun.isUniformlyMonotoneOnBounded_subdifferential` gives the
hypothesis here. -/
theorem projectedTseng_tendsto_of_uniformlyMonotone (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hC : Convex ℝ C) (hCcl : IsClosed C) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ C ∪ {x | (subdifferential g x).Nonempty},
      ∀ y ∈ C ∪ {x | (subdifferential g x).Nonempty}, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hε : 0 < ε) (hγε : ∀ k, ε ≤ γ k) (hγL : ∀ k, γ k * L ≤ 1 - ε) (hx0 : x 0 ∈ C)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (proxGradStep f' g (γ k) (x k) -
      γ k • (f' (proxGradStep f' g (γ k) (x k)) - f' (x k))))
    {xs : H} (hxsC : xs ∈ C) (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (hunif : IsUniformlyMonotoneOnBounded (subdifferential g) ∨
      IsUniformlyMonotoneOnBounded fun x ↦ {f' x}) :
    ∃ z, {z' | IsMinOn (fun w ↦ (f w : EReal) + g w) univ z'} = {z} ∧ z ∈ C ∧
      Tendsto x atTop (𝓝 z) ∧ Tendsto (fun k ↦ proxGradStep f' g (γ k) (x k)) atTop (𝓝 z) := by
  obtain ⟨hBm, hx', hfb⟩ := projectedTseng_min_aux hf hf' hg hglsc hgp hε hγε hx
  obtain ⟨z, hz, hzC, h1, h2⟩ :=
    (hg.isMaximalMonotone_subdifferential hglsc hgp).projectedTseng_tendsto_of_uniformlyMonotone
      (hg.isMaximalMonotone_subdifferential_add_gradient hf hf' hglsc hgp) hBm hC hCcl hL0 hL hε
      hγε hγL hx0 hx' hxsC ((zero_mem_subdifferential_add_singleton_iff hf (hf' xs) hg hgp).2 hxs)
      (hunif.elim (fun h ↦ h.add (ConvexOn.isMonotoneOp_gradient hf hf'))
        fun h ↦ h.add_left (isMonotoneOp_subdifferential g))
  simp only [hfb] at h2
  refine ⟨z, ?_, hzC, h1, h2⟩
  rw [← hz]
  ext w
  exact (zero_mem_subdifferential_add_singleton_iff hf (hf' w) hg hgp).symm

end TsengMin

section PeacemanRachford

variable {B : H → Set H} {γ : ℝ}

/-- The **Peaceman–Rachford operator** `R_{γ B} R_{γ A}` of `A` and `B` with step `γ`, with the
reflected resolvents `R = 2 J - id`; it applies `J_{γ A}` first. [BC, (26.51)][BC] iterates
`R_{γ A} R_{γ B}`. -/
noncomputable def peacemanRachfordStep (A B : H → Set H) (γ : ℝ) (x : H) : H :=
  (2 : ℝ) • resolventMap (fun y ↦ γ • B y) ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x) -
    ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x)

/-- The Peaceman–Rachford operator is the **Douglas–Rachford operator with relaxation `2`**:
`R_{γ B} R_{γ A} x = x + 2 (T x - x)` for the Douglas–Rachford operator
`T = (id + R_{γ B} R_{γ A}) / 2`. The Douglas–Rachford theorems
(`ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`) allow
relaxations `ρ k ∈ [0, 2]` with `∑ ρ k (2 - ρ k) = ∞`, which excludes `ρ k = 2`. -/
theorem peacemanRachfordStep_eq_add_two_smul (x : H) :
    peacemanRachfordStep A B γ x = x + (2 : ℝ) • (douglasRachfordStep A B γ x - x) := by
  rw [douglasRachfordStep_sub_self, peacemanRachfordStep]
  module

/-- The Peaceman–Rachford and the Douglas–Rachford operators have the same fixed points. -/
theorem peacemanRachfordStep_eq_self_iff {x : H} :
    peacemanRachfordStep A B γ x = x ↔ douglasRachfordStep A B γ x = x := by
  rw [peacemanRachfordStep_eq_add_two_smul, add_eq_left, smul_eq_zero, sub_eq_zero]
  simp

/-- The Peaceman–Rachford operator of maximal monotone `A` and `B` is nonexpansive
[BC, Corollary 23.11 (ii)][BC]. -/
theorem IsMaximalMonotone.lipschitzWith_peacemanRachfordStep [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (hγ : 0 < γ) :
    LipschitzWith 1 (peacemanRachfordStep A B γ) :=
  hA.lipschitzWith_reflection_comp_reflection hB hγ

/-- `J_{γ A}` maps the fixed points of the Peaceman–Rachford operator onto the zeros of `A + B`
([BC, Proposition 26.1 (iii)(b)][BC], with `A` and `B` exchanged). -/
theorem IsMaximalMonotone.image_fixedPoints_peacemanRachfordStep [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (hγ : 0 < γ) :
    resolventMap (fun y ↦ γ • A y) '' fixedPoints (peacemanRachfordStep A B γ) =
      {z | 0 ∈ A z + B z} := by
  rw [← hA.image_fixedPoints_douglasRachfordStep hB hγ]
  congr 1
  ext x
  exact peacemanRachfordStep_eq_self_iff

/-- **The reflected resolvent of a uniformly monotone operator** ([BC, (26.52)][BC]): for a
maximal monotone `T` that is uniformly monotone on a set `S` with modulus `φ`, `γ > 0`, and points
`u`, `v` with `J_{γ T} u, J_{γ T} v ∈ S`,
`‖R_{γ T} u - R_{γ T} v‖² + 4 γ φ ‖J_{γ T} u - J_{γ T} v‖ ≤ ‖u - v‖²` with `R = 2 J - id`. -/
theorem IsMaximalMonotone.norm_reflection_sub_sq_add_le [CompleteSpace H] {T : H → Set H}
    (hT : IsMaximalMonotone T) (hγ : 0 < γ) {S : Set H} {φ : ℝ → ℝ}
    (hU : IsUniformlyMonotoneOn T S φ) {u v : H} (hu : resolventMap (fun y ↦ γ • T y) u ∈ S)
    (hv : resolventMap (fun y ↦ γ • T y) v ∈ S) :
    ‖((2 : ℝ) • resolventMap (fun y ↦ γ • T y) u - u) -
        ((2 : ℝ) • resolventMap (fun y ↦ γ • T y) v - v)‖ ^ 2 +
      4 * γ * φ ‖resolventMap (fun y ↦ γ • T y) u - resolventMap (fun y ↦ γ • T y) v‖ ≤
      ‖u - v‖ ^ 2 := by
  set J := resolventMap (fun y ↦ γ • T y)
  have ha := (mem_smul_set_iff_inv_smul_mem₀ hγ.ne' _ _).1
    ((hT.const_smul hγ).sub_resolventMap_mem u)
  have hb := (mem_smul_set_iff_inv_smul_mem₀ hγ.ne' _ _).1
    ((hT.const_smul hγ).sub_resolventMap_mem v)
  have h := hU hu hv ha hb
  rw [← smul_sub, real_inner_smul_right,
    show u - J u - (v - J v) = (u - v) - (J u - J v) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq] at h
  have h' : γ * φ ‖J u - J v‖ ≤ ⟪J u - J v, u - v⟫_ℝ - ‖J u - J v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h hγ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at this
  rw [show (2 : ℝ) • J u - u - ((2 : ℝ) • J v - v) = (2 : ℝ) • (J u - J v) - (u - v) by module,
    norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_of_nonneg zero_le_two]
  nlinarith

variable [CompleteSpace H] {x : ℕ → H}

/-- The common setting of the Peaceman–Rachford theorems: a fixed point `y` of the operator with
`J_{γ A} y = J_{γ B} (R_{γ A} y) = p`, a zero `p` of `A + B`, and the Fejér property
`‖x k - y‖ → a`. -/
private theorem IsMaximalMonotone.peacemanRachford_aux (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = peacemanRachfordStep A B γ (x k)) {xs : H} (hxs : 0 ∈ A xs + B xs) :
    ∃ y p a, peacemanRachfordStep A B γ y = y ∧ resolventMap (fun y ↦ γ • A y) y = p ∧
      resolventMap (fun y ↦ γ • B y) ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) y - y) = p ∧
      0 ∈ A p + B p ∧ (∀ k, ‖x k - y‖ ≤ ‖x 0 - y‖) ∧
      Tendsto (fun k ↦ ‖x k - y‖) atTop (𝓝 a) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hxs
  rw [add_eq_zero_iff_eq_neg'] at hab
  subst hab
  have hy := hA.douglasRachfordStep_add_smul_eq_self hB hγ ha hb
  have hJ := hA.resolventMap_const_smul_add_smul hγ ha
  have hyPR : peacemanRachfordStep A B γ (xs + γ • a) = xs + γ • a :=
    peacemanRachfordStep_eq_self_iff.2 hy
  have hfej := picard_fejerMonotone (hA.lipschitzWith_peacemanRachfordStep hB hγ) hx
  exact ⟨xs + γ • a, xs, _, hyPR, hJ, (douglasRachfordStep_eq_self_iff.1 hy).trans hJ,
    ⟨a, ha, -a, hb, add_neg_cancel a⟩, fun k ↦ hfej.norm_sub_le hyPR (Nat.zero_le k),
    hfej.tendsto_norm_sub hyPR⟩

/-- **Convergence of the Peaceman–Rachford method** [BC, Proposition 26.13][BC] (with `A` and `B`
exchanged): for maximal monotone `A` and `B` such that `A + B` has a zero, `γ > 0`, and the
iteration `x (k + 1) = R_{γ B} R_{γ A} x k`, if `A` is uniformly monotone on bounded sets, then
`A + B` has exactly one zero `p`, and the shadow sequence `J_{γ A} x k` converges to `p` in norm.
[BC] assumes uniform monotonicity on `H`. -/
theorem IsMaximalMonotone.peacemanRachford_tendsto_of_uniformlyMonotone (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = peacemanRachfordStep A B γ (x k)) {xs : H} (hxs : 0 ∈ A xs + B xs)
    (hunif : IsUniformlyMonotoneOnBounded A) :
    ∃ p, {z | 0 ∈ A z + B z} = {p} ∧
      Tendsto (fun k ↦ resolventMap (fun y ↦ γ • A y) (x k)) atTop (𝓝 p) := by
  obtain ⟨y, p, c, hy, hJA, -, hp, hbd, hlim⟩ := hA.peacemanRachford_aux hB hγ hx hxs
  refine ⟨p, ((hunif.add hB.1).subsingleton_setOf_mem 0).eq_singleton_of_mem hp, ?_⟩
  have hPb : ∀ k, ‖resolventMap (fun y ↦ γ • A y) (x k) - p‖ ≤ ‖x 0 - y‖ := fun k ↦ by
    rw [← hJA]
    exact ((hA.const_smul hγ).norm_resolventMap_sub_resolventMap_le _ _).trans (hbd k)
  obtain ⟨φ, hφ, hU⟩ := hunif _ (isBounded_insert_range hPb)
  have hkey : ∀ k, 4 * γ * φ ‖resolventMap (fun y ↦ γ • A y) (x k) - p‖ ≤
      ‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2 := by
    intro k
    rw [← hJA]
    have h1 := hA.norm_reflection_sub_sq_add_le hγ hU (u := x k) (v := y)
      (mem_insert_of_mem _ ⟨k, rfl⟩) (by rw [hJA]; exact mem_insert p _)
    have h := (hB.const_smul hγ).lipschitzWith_two_smul_resolventMap_sub.norm_sub_le
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) y - y)
    rw [NNReal.coe_one, one_mul] at h
    have e : x (k + 1) - y = peacemanRachfordStep A B γ (x k) - peacemanRachfordStep A B γ y := by
      rw [hy, hx k]
    rw [e]
    unfold peacemanRachfordStep
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  exact tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_zero_of_mul_le_sq_sub (by positivity) hφ
    (fun k ↦ norm_nonneg _) hlim hkey)

/-- **Convergence of the Peaceman–Rachford method** for a uniformly monotone `B` ([BC,
Proposition 26.13][BC] for the operator applied first in [BC]'s order): for maximal monotone `A`
and `B` such that `A + B` has a zero, `γ > 0`, and the iteration
`x (k + 1) = R_{γ B} R_{γ A} x k`, if `B` is uniformly monotone on bounded sets, then `A + B` has
exactly one zero `p`, and `J_{γ B} (2 J_{γ A} x k - x k)` converges to `p` in norm. -/
theorem IsMaximalMonotone.peacemanRachford_tendsto_of_uniformlyMonotone_right
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = peacemanRachfordStep A B γ (x k)) {xs : H} (hxs : 0 ∈ A xs + B xs)
    (hunif : IsUniformlyMonotoneOnBounded B) :
    ∃ p, {z | 0 ∈ A z + B z} = {p} ∧
      Tendsto (fun k ↦ resolventMap (fun y ↦ γ • B y)
        ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k)) atTop (𝓝 p) := by
  obtain ⟨y, p, c, hy, -, hJB, hp, hbd, hlim⟩ := hA.peacemanRachford_aux hB hγ hx hxs
  refine ⟨p, ((hunif.add_left hA.1).subsingleton_setOf_mem 0).eq_singleton_of_mem hp, ?_⟩
  have hRA : ∀ k, ‖((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) -
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) y - y)‖ ≤ ‖x k - y‖ := fun k ↦ by
    have h := (hA.const_smul hγ).lipschitzWith_two_smul_resolventMap_sub.norm_sub_le (x k) y
    rwa [NNReal.coe_one, one_mul] at h
  have hQb : ∀ k, ‖resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) - p‖ ≤ ‖x 0 - y‖ := fun k ↦ by
    rw [← hJB]
    exact ((hB.const_smul hγ).norm_resolventMap_sub_resolventMap_le _ _).trans
      ((hRA k).trans (hbd k))
  obtain ⟨φ, hφ, hU⟩ := hunif _ (isBounded_insert_range hQb)
  have hkey : ∀ k, 4 * γ * φ ‖resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) - p‖ ≤
      ‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2 := by
    intro k
    rw [← hJB]
    have h1 := hB.norm_reflection_sub_sq_add_le hγ hU
      (u := (2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k)
      (v := (2 : ℝ) • resolventMap (fun y ↦ γ • A y) y - y) (mem_insert_of_mem _ ⟨k, rfl⟩)
      (by rw [hJB]; exact mem_insert p _)
    have e : x (k + 1) - y = peacemanRachfordStep A B γ (x k) - peacemanRachfordStep A B γ y := by
      rw [hy, hx k]
    rw [e]
    unfold peacemanRachfordStep
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hRA k) 2]
  exact tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_zero_of_mul_le_sq_sub (by positivity) hφ
    (fun k ↦ norm_nonneg _) hlim hkey)

end PeacemanRachford

section PeacemanRachfordMin

variable [CompleteSpace H] {f g : H → EReal} {γ : ℝ} {x : ℕ → H}

/-- The Peaceman–Rachford iteration for `f + g` in terms of proximal maps is the iteration of
the Peaceman–Rachford operator of `∂f` and `∂g`. -/
theorem peacemanRachfordStep_subdifferential (hf : ConvexFun f) (hflsc : LowerSemicontinuous f)
    (hfp : IsProper f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hγ : 0 < γ) (x : H) :
    peacemanRachfordStep (subdifferential f) (subdifferential g) γ x =
      (2 : ℝ) • prox (fun y ↦ (γ : EReal) * g y)
        ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) x - x) -
        ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) x - x) := by
  rw [peacemanRachfordStep, hf.resolventMap_const_smul_subdifferential hflsc hfp hγ,
    hg.resolventMap_const_smul_subdifferential hglsc hgp hγ]

/-- **Convergence of the Peaceman–Rachford method for `f + g`** [BC, Proposition 28.8][BC] (with
`f` and `g` exchanged): for proper lower semicontinuous convex `f` and `g` with
`0 ∈ ∂f x⋆ + ∂g x⋆` for some `x⋆`, `γ > 0` and the iteration
`x (k + 1) = 2 prox_{γ g} (2 prox_{γ f} x k - x k) - (2 prox_{γ f} x k - x k)`, if `∂f` is
uniformly monotone on bounded sets, then `0 ∈ ∂f p + ∂g p` for exactly one `p`, `p` minimizes
`f + g`, and `prox_{γ f} x k → p` in norm. [BC] assumes uniform convexity, which gives the
hypothesis here (`ConvexAnalysis.UniformConvexFun.isUniformlyMonotoneOnBounded_subdifferential`,
[BC, Example 22.4 (iii)][BC]). -/
theorem peacemanRachford_tendsto_of_uniformlyMonotone (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = (2 : ℝ) • prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k))
    {xs : H} (hxs : 0 ∈ subdifferential f xs + subdifferential g xs)
    (hunif : IsUniformlyMonotoneOnBounded (subdifferential f)) :
    ∃ p, {z | 0 ∈ subdifferential f z + subdifferential g z} = {p} ∧
      IsMinOn (fun w ↦ f w + g w) univ p ∧
      Tendsto (fun k ↦ prox (fun y ↦ (γ : EReal) * f y) (x k)) atTop (𝓝 p) := by
  have hx' : ∀ k, x (k + 1) =
      peacemanRachfordStep (subdifferential f) (subdifferential g) γ (x k) := fun k ↦ by
    rw [peacemanRachfordStep_subdifferential hf hflsc hfp hg hglsc hgp hγ]
    exact hx k
  obtain ⟨p, hP, h⟩ := (hf.isMaximalMonotone_subdifferential hflsc
    hfp).peacemanRachford_tendsto_of_uniformlyMonotone
    (hg.isMaximalMonotone_subdifferential hglsc hgp) hγ hx' hxs hunif
  rw [hf.resolventMap_const_smul_subdifferential hflsc hfp hγ] at h
  have hp : p ∈ {z | 0 ∈ subdifferential f z + subdifferential g z} := hP ▸ mem_singleton p
  exact ⟨p, hP, isMinOn_add_of_zero_mem_subdifferential_add hp, h⟩

/-- **Convergence of the Peaceman–Rachford method for `f + g` with uniformly monotone `∂g`**
([BC, Proposition 28.8][BC] for the function whose proximal map is applied first in [BC]'s
order): under the hypotheses of `ConvexAnalysis.peacemanRachford_tendsto_of_uniformlyMonotone`
with `∂g` in place of `∂f` uniformly monotone on bounded sets,
`prox_{γ g} (2 prox_{γ f} x k - x k)` converges in norm to the unique minimizer of `f + g`. -/
theorem peacemanRachford_tendsto_of_uniformlyMonotone_right (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = (2 : ℝ) • prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k))
    {xs : H} (hxs : 0 ∈ subdifferential f xs + subdifferential g xs)
    (hunif : IsUniformlyMonotoneOnBounded (subdifferential g)) :
    ∃ p, {z | 0 ∈ subdifferential f z + subdifferential g z} = {p} ∧
      IsMinOn (fun w ↦ f w + g w) univ p ∧
      Tendsto (fun k ↦ prox (fun y ↦ (γ : EReal) * g y)
        ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k)) atTop (𝓝 p) := by
  have hx' : ∀ k, x (k + 1) =
      peacemanRachfordStep (subdifferential f) (subdifferential g) γ (x k) := fun k ↦ by
    rw [peacemanRachfordStep_subdifferential hf hflsc hfp hg hglsc hgp hγ]
    exact hx k
  obtain ⟨p, hP, h⟩ := (hf.isMaximalMonotone_subdifferential hflsc
    hfp).peacemanRachford_tendsto_of_uniformlyMonotone_right
    (hg.isMaximalMonotone_subdifferential hglsc hgp) hγ hx' hxs hunif
  rw [hf.resolventMap_const_smul_subdifferential hflsc hfp hγ,
    hg.resolventMap_const_smul_subdifferential hglsc hgp hγ] at h
  have hp : p ∈ {z | 0 ∈ subdifferential f z + subdifferential g z} := hP ▸ mem_singleton p
  exact ⟨p, hP, isMinOn_add_of_zero_mem_subdifferential_add hp, h⟩

end PeacemanRachfordMin

end ConvexAnalysis
