/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.KurdykaLojasiewicz
public import ConvexAnalysis.Algorithms

/-!
# PALM and the proximal gradient method for nonconvex functions

**PALM** (proximal alternating linearized minimization) of Bolte, Sabach and Teboulle
[BST][BolteSabachTeboulle2014] minimizes `Ψ (x, y) = f x + g y + Φ (x, y)` on the Hilbert product
`WithLp 2 (H × K)`, for proper lower semicontinuous, possibly nonconvex `f : H → EReal`,
`g : K → EReal` (for example indicators of nonconvex sets) and a `C¹` coupling `Φ`, by alternating
proximal gradient steps in the two blocks; it is the two-block coordinate descent method of
[BST][BolteSabachTeboulle2014]. Its iterates decrease `Ψ` sufficiently, a limiting subgradient
of `Ψ` at each iterate is bounded by the last step, and the steps tend to `0` if `Ψ` is bounded
below along the iterates or the iterates have a cluster point; for bounded iterates in finite
dimension the cluster points form a nonempty compact connected set of critical points on which
`Ψ` is constant. If `Ψ` is a Kurdyka–Łojasiewicz function, bounded iterates have finite length and
converge to a critical point. The **proximal gradient method** `x (k + 1) ∈ prox_{γ k g}
(x k - γ k ∇f (x k))` for `f` with a Lipschitz gradient and nonconvex `g` has the same properties
[ABS, Section 5][AttouchBolteSvaiter2013]. Both convergence theorems are instances of the abstract
convergence theorem of Attouch, Bolte and Svaiter
(`ConvexAnalysis.IsKLFunction.exists_tendsto_of_descent`).

## Main definitions

* `ConvexAnalysis.IsPALMSeq f g Φ' s t z`: `z : ℕ → WithLp 2 (H × K)` is a sequence of PALM
  iterates with the gradient `Φ'` of `Φ` and the step sizes `s k`, `t k`.

## Main statements

* `ConvexAnalysis.IsProxAt.add_coe_add_mul_norm_sub_sq_le`: **sufficient decrease of a proximal
  gradient step** for every `σ : H → EReal` and every step [BST, Lemma 3.2 and
  Remark 3.2 (i)][BolteSabachTeboulle2014].
* PALM: `ConvexAnalysis.palm_add_mul_norm_sub_sq_le` (**sufficient decrease**,
  [BST, Lemma 3.3 (i)][BolteSabachTeboulle2014]), `ConvexAnalysis.palm_summable_norm_sub_sq`,
  `ConvexAnalysis.palm_tendsto_norm_sub` and `ConvexAnalysis.palm_tendsto_norm_sub_of_mapClusterPt`
  ([BST, Lemma 3.3 (ii)][BolteSabachTeboulle2014]),
  `ConvexAnalysis.palm_exists_hasFrechetSubgradientAt` (**subgradient bound**,
  [BST, Lemma 3.4][BolteSabachTeboulle2014]); **the limit set**
  [BST, Lemma 3.5][BolteSabachTeboulle2014]: `ConvexAnalysis.palm_tendsto_apply_of_tendsto`,
  `ConvexAnalysis.palm_isCriticalPoint_of_mapClusterPt`,
  `ConvexAnalysis.palm_exists_eq_of_mapClusterPt` and
  `ConvexAnalysis.palm_isConnected_setOf_mapClusterPt`, with the results of `ClusterPoints.lean`
  for every bounded sequence; `ConvexAnalysis.palm_exists_tendsto_of_isKLFunction`
  (**convergence of bounded PALM iterates for KL functions**,
  [BST, Theorem 3.1][BolteSabachTeboulle2014]), its form at a KL cluster point in Hilbert spaces
  `ConvexAnalysis.palm_tendsto_of_hasKLPropertyAt`, its form with a Lipschitz gradient and
  constant steps `ConvexAnalysis.palm_const_exists_tendsto_of_isKLFunction`, and the existence of
  PALM iterates `ConvexAnalysis.exists_isPALMSeq`, also with steps that depend on the iterates
  (`ConvexAnalysis.exists_isPALMSeq_of_adaptive`).
* The proximal gradient method for nonconvex `g`, with the same results:
  `ConvexAnalysis.proxGrad_add_mul_norm_sub_sq_le`, `ConvexAnalysis.proxGrad_summable_norm_sub_sq`,
  `ConvexAnalysis.proxGrad_tendsto_norm_sub_of_mapClusterPt`,
  `ConvexAnalysis.proxGrad_exists_hasFrechetSubgradientAt`,
  `ConvexAnalysis.proxGrad_tendsto_apply_of_tendsto`,
  `ConvexAnalysis.proxGrad_isCriticalPoint_of_mapClusterPt`,
  `ConvexAnalysis.proxGrad_exists_eq_of_mapClusterPt`,
  `ConvexAnalysis.proxGrad_isConnected_setOf_mapClusterPt`,
  `ConvexAnalysis.proxGrad_exists_tendsto_of_isKLFunction` (**convergence of bounded iterates for
  KL functions**, [ABS, Theorem 5.1 and Remark 5.2 (a)][AttouchBolteSvaiter2013],
  [BST, Proposition 3.1][BolteSabachTeboulle2014]),
  `ConvexAnalysis.proxGrad_tendsto_of_hasKLPropertyAt` and `ConvexAnalysis.exists_proxGrad_seq`.
  A limit is a fixed point of the method: `ConvexAnalysis.proxGrad_exists_isProxAt_of_tendsto`.
  Projected gradient iterates exist on every nonempty closed set:
  `ConvexAnalysis.exists_projectedGradient_seq`.

## Implementation notes

The step sizes are `s k = 1 / c k` and `t k = 1 / d k` in the notation of
[BST][BolteSabachTeboulle2014], as in the library's `ConvexAnalysis.proxGradStep`; the iterates
are a predicate on sequences through `ConvexAnalysis.IsProxAt`, since the proximal points of
nonconvex functions need not be unique. The partial gradients are the blocks `(Φ' z).fst`,
`(Φ' z).snd` of the gradient (`ConvexAnalysis.gradient_comp_toLp_fst`). The hypotheses keep the
generality of [BST, Assumption B][BolteSabachTeboulle2014]: block Lipschitz moduli `L₁ y`, `L₂ x`
of the partial gradients, steps adapted to them (`γ s k L₁ (y k) ≤ 1`, `γ t k L₂ (x (k + 1)) ≤ 1`
with `γ > 1`, which [BST] takes with equality), and `Φ'` Lipschitz on bounded sets. The bounds
`λᵢ⁻ ≤ L₁ (y k), L₂ (x (k + 1)) ≤ λᵢ⁺` of [BST, Assumption B (iii)][BolteSabachTeboulle2014]
become bounds `τ₀ ≤ s k, t k ≤ τ₁` on the steps.
`ConvexAnalysis.palm_const_exists_tendsto_of_isKLFunction` is the special case of a global
Lipschitz constant and constant steps. Each lemma takes the weakest form of the hypotheses its proof
needs: the sufficient decrease needs the step bounds only for positivity and for the constant, the
subgradient bound needs `Φ'` Lipschitz only on the iterates and `t k L₂ (x (k + 1)) ≤ 1`, the
convergence of the values needs `Φ'` only continuous and `f`, `g` lower semicontinuous only at the
cluster point; the main theorems take the form of [BST, Assumption B][BolteSabachTeboulle2014].

The general parts of the argument are proved once, in `KurdykaLojasiewicz.lean` and
`ClusterPoints.lean`: the proximal inequality of a linearized step
(`ConvexAnalysis.IsProxAt.add_inner_add_norm_sq_le`), the convergence of the values along proximal
steps (`ConvexAnalysis.tendsto_apply_of_isProxAt`), criticality of cluster points
(`ConvexAnalysis.isCriticalPoint_of_tendsto_of_descent`), constancy on the cluster points
(`ConvexAnalysis.exists_forall_mapClusterPt_eq_of_descent`) and the structure of the set of
cluster points. The nonconvex proximal gradient method has the prefix `proxGrad_`, to distinguish
it from the `forwardBackward_` results for convex `g` with single-valued steps.

The convergence theorems do not assume `f`, `g` or `Ψ` bounded below, which [BST] and [ABS]
assume: along iterates with a cluster point the values are bounded below by lower
semicontinuity. Boundedness from below is needed for the existence of the iterates
(`ConvexAnalysis.exists_isPALMSeq`) and for square-summable steps without a cluster point. The
subgradient of `Ψ` at `z (k + 1)` is a Fréchet subgradient, with the constant `M + 3 / τ₀` in
place of `2 M + 3 ρ₂`. The connectedness of the limit set holds for every bounded sequence with
vanishing steps in a proper metric space and follows the proof of
[BST, Lemma 3.5 (iii)][BolteSabachTeboulle2014]; Mathlib's `omegaLimit` has no connectedness
result. The theorems at a KL cluster point need neither finite dimension nor the KL property
elsewhere.

The convergence rates of both methods under a Łojasiewicz exponent
[BST, Remark 3.4][BolteSabachTeboulle2014] are in `KLRates.lean`.

Not formalized: PALM with `p > 2` blocks [BST, Section 3.6][BolteSabachTeboulle2014]; the inexact
forward–backward method of [ABS, Section 5][AttouchBolteSvaiter2013] (`g` continuous on its domain).
The projected gradient method [ABS, Theorem 5.3][AttouchBolteSvaiter2013] for semialgebraic data is
`ConvexAnalysis.projectedGradient_exists_tendsto_of_isSemialgebraic`.

optlib (`Optlib/Algorithm/BCD`, by Chenyi Li, Bowen Yang and Yifan Bai) proves the convergence of
its block coordinate descent method for real valued `f`, `g`, a coupling with a globally Lipschitz
gradient and constant steps, with the properties of the limit set; here `f`, `g` take values in
`EReal`, the steps follow [BST], and the proofs are written anew, through the abstract theorem of
`KurdykaLojasiewicz.lean`. Mathlib has no PALM, block coordinate descent, alternating minimization
or nonconvex proximal gradient method, and no open Mathlib pull request proposes one (searched for
"PALM", "block coordinate", "coordinate descent", "alternating minimization", "proximal
alternating", "proximal gradient", "forward-backward", "Kurdyka" and "Lojasiewicz").

## References

* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex
  and nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494; results
  are cited with the numbers of the authors' public version (Section 3.1, Assumption B,
  Lemmas 3.2–3.5, Remarks 3.1, 3.3, 3.4, Theorem 3.1, Section 3.6, Proposition 3.1).
* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and
  tame problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129; results are cited with
  the numbers of the authors' public version (HAL hal-00790042): Section 5, Theorems 2.9, 5.1,
  5.3, Remark 5.2.
* [A. Beck, Y. C. Eldar, *Sparsity constrained nonlinear optimization: optimality conditions and
  algorithms*][BeckEldar2013], SIAM J. Optim. 23 (2013), 1480–1509.

## Tags

PALM, proximal alternating linearized minimization, block coordinate descent, proximal gradient
method, forward–backward splitting, nonconvex optimization, Kurdyka–Łojasiewicz property, finite
length, limit set, critical point
-/

@[expose] public section

open Set Filter Topology Metric WithLp
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

/-! ### Proximal steps on a linearization -/

section ProxLinearized

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal}

/-- **Sufficient decrease of a proximal gradient step** [BST, Lemma 3.2][BolteSabachTeboulle2014],
for every step `s > 0` as in [BST, Remark 3.2 (i)][BolteSabachTeboulle2014]: for `h` with an
`L`-Lipschitz gradient `h'` and a proximal point `p` of `s σ` at `x - s h' x`,
`σ p + h p + (1 / (2 s) - L / 2) ‖p - x‖² ≤ σ x + h x`, for every `σ : H → EReal` (there for
proper lsc `σ` bounded below and `1 / s > L`, on `ℝᵈ`). -/
theorem IsProxAt.add_coe_add_mul_norm_sub_sq_le [CompleteSpace H] {h : H → ℝ} {h' : H → H}
    {L s : ℝ} (hh : ∀ x, HasGradientAt h (h' x) x) (hL : ∀ x y, ‖h' x - h' y‖ ≤ L * ‖x - y‖)
    (hs : 0 < s) {p x : H} (hp : IsProxAt (fun y ↦ (s : EReal) * f y) p (x - s • h' x)) :
    f p + ((h p + (1 / (2 * s) - L / 2) * ‖p - x‖ ^ 2 : ℝ) : EReal) ≤ f x + h x := by
  have h1 := hp.add_inner_add_norm_sq_le hs x
  simp only [sub_self, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, EReal.coe_zero] at h1
  have h2 := descent_lemma hh hL x p
  rw [real_inner_comm] at h2
  calc f p + ((h p + (1 / (2 * s) - L / 2) * ‖p - x‖ ^ 2 : ℝ) : EReal)
      ≤ f p + (((⟪p - x, h' x⟫_ℝ + ‖p - x‖ ^ 2 / (2 * s)) + h x : ℝ) : EReal) := by
        refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
        have e : (1 / (2 * s) - L / 2) * ‖p - x‖ ^ 2 =
            ‖p - x‖ ^ 2 / (2 * s) - L / 2 * ‖p - x‖ ^ 2 := by
          ring
        linarith
    _ = f p + ((⟪p - x, h' x⟫_ℝ + ‖p - x‖ ^ 2 / (2 * s) : ℝ) : EReal) + (h x : EReal) := by
        rw [EReal.coe_add _ (h x), add_assoc]
    _ ≤ f x + h x := add_le_add h1 le_rfl

end ProxLinearized

/-- A map between pseudometric spaces that is Lipschitz on bounded sets is continuous. -/
theorem continuous_of_lipschitzOnWith_isBounded {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {F : X → Y}
    (hF : ∀ S, Bornology.IsBounded S → ∃ M, LipschitzOnWith M F S) : Continuous F :=
  continuous_iff_continuousAt.2 fun w ↦
    let ⟨_, hM⟩ := hF (ball w 1) isBounded_ball
    hM.continuousOn.continuousAt (ball_mem_nhds w one_pos)

/-! ### PALM -/

section PALM

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] {f : H → EReal} {g : K → EReal} {Φ : WithLp 2 (H × K) → ℝ}
  {Φ' : WithLp 2 (H × K) → WithLp 2 (H × K)} {s t : ℕ → ℝ} {z : ℕ → WithLp 2 (H × K)}

/-- `z` is a sequence of **PALM iterates** (proximal alternating linearized minimization)
[BST, Section 3.1][BolteSabachTeboulle2014] for `Ψ (x, y) = f x + g y + Φ (x, y)` on
`WithLp 2 (H × K)`, with the gradient `Φ'` of `Φ` and the step sizes `s k`, `t k`:
* `x (k + 1)` is a proximal point of `s k f` at `x k - s k ∇ₓΦ (x k, y k)`,
* `y (k + 1)` is a proximal point of `t k g` at `y k - t k ∇_y Φ (x (k + 1), y k)`,

where `x k = (z k).fst`, `y k = (z k).snd`, and the partial gradients are the blocks of `Φ'`
(`ConvexAnalysis.gradient_comp_toLp_fst`). [BST] writes the steps with `c k = 1 / s k` and
`d k = 1 / t k`. The proximal points of nonconvex functions need not be unique, so this is a
predicate on sequences. -/
def IsPALMSeq (f : H → EReal) (g : K → EReal) (Φ' : WithLp 2 (H × K) → WithLp 2 (H × K))
    (s t : ℕ → ℝ) (z : ℕ → WithLp 2 (H × K)) : Prop :=
  ∀ k, IsProxAt (fun x ↦ (s k : EReal) * f x) (z (k + 1)).fst
      ((z k).fst - s k • (Φ' (z k)).fst) ∧
    IsProxAt (fun y ↦ (t k : EReal) * g y) (z (k + 1)).snd
      ((z k).snd - t k • (Φ' (toLp 2 ((z (k + 1)).fst, (z k).snd))).snd)

/-- The PALM iterates lie in `dom Ψ` from the first step on, if `f` and `g` are finite somewhere. -/
theorem palm_lt_top (hfdom : (effectiveDomain f).Nonempty) (hgdom : (effectiveDomain g).Nonempty)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (hz : IsPALMSeq f g Φ' s t z) (k : ℕ) :
    f (z (k + 1)).fst + g (z (k + 1)).snd + Φ (z (k + 1)) < ⊤ :=
  EReal.add_lt_top (EReal.add_lt_top (IsProxAt.lt_top_of_const_mul (hs k) hfdom (hz k).1).ne
    (IsProxAt.lt_top_of_const_mul (ht k) hgdom (hz k).2).ne).ne (EReal.coe_ne_top _)

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] in
/-- The norm on the Hilbert product is at most the sum of the norms of the blocks. -/
private theorem norm_le_norm_fst_add_norm_snd (w : WithLp 2 (H × K)) :
    ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
  have := prod_norm_sq_eq_of_L2 w
  nlinarith [norm_nonneg w, norm_nonneg w.fst, norm_nonneg w.snd,
    mul_nonneg (norm_nonneg w.fst) (norm_nonneg w.snd)]

/-- `γ r L ≤ 1` with `γ ≥ 1` gives `r L ≤ 1`. -/
private theorem mul_le_one_of_mul_mul_le_one {γ r L : ℝ} (hγ : 1 ≤ γ) (h : γ * r * L ≤ 1) :
    r * L ≤ 1 := by
  rcases le_or_gt (r * L) 0 with hL | hL
  · linarith
  · nlinarith

/-- The decrease constant of PALM is positive. -/
private theorem palm_const_pos {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀)
    (hs : ∀ k, s k ∈ Icc τ₀ τ₁) : 0 < (1 - γ⁻¹) / (2 * τ₁) := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((hs 0).1.trans (hs 0).2)
  have : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  exact div_pos (by linarith) (by positivity)

variable [CompleteSpace H] [CompleteSpace K]

/-- **Sufficient decrease in one step of PALM**, with hypotheses only on this step: if `Φ` has the
gradient `Φ'` with block Lipschitz moduli `L₁ y`, `L₂ x`, and `0 < s k, t k ≤ τ₁`,
`γ s k L₁ (y k) ≤ 1`, `γ t k L₂ (x (k + 1)) ≤ 1` with `γ ≥ 1`, then
`Ψ (z (k + 1)) + (1 - 1 / γ) / (2 τ₁) ‖z (k + 1) - z k‖² ≤ Ψ (z k)`. For steps that depend on the
iterates this comes before any bound on the iterates, hence before a positive lower bound of the
steps; `ConvexAnalysis.palm_add_mul_norm_sub_sq_le` is the form for the whole sequence. -/
theorem palm_add_mul_norm_sub_sq_le_of_step (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) {L₁ : K → ℝ}
    {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₁ : ℝ} (hγ : 1 ≤ γ) {k : ℕ} (hsk : 0 < s k) (htk : 0 < t k) (hs : s k ≤ τ₁)
    (ht : t k ≤ τ₁) (hsL : γ * s k * L₁ (z k).snd ≤ 1)
    (htL : γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hz : IsPALMSeq f g Φ' s t z) :
    f (z (k + 1)).fst + g (z (k + 1)).snd + Φ (z (k + 1)) +
        (((1 - γ⁻¹) / (2 * τ₁) * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤
      f (z k).fst + g (z k).snd + Φ (z k) := by
  set x := (z k).fst
  set y := (z k).snd
  set x' := (z (k + 1)).fst
  set y' := (z (k + 1)).snd
  have hγ0 : 0 < γ := one_pos.trans_le hγ
  -- the two blocks, by the sufficient decrease of a proximal gradient step
  have hb1 := (hz k).1.add_coe_add_mul_norm_sub_sq_le (h := fun u ↦ Φ (toLp 2 (u, y)))
    (h' := fun u ↦ (Φ' (toLp 2 (u, y))).fst)
    (fun u ↦ HasGradientAt.comp_toLp_fst (hΦ (toLp 2 (u, y)))) (hL₁ y) hsk
  have hb2 := (hz k).2.add_coe_add_mul_norm_sub_sq_le (h := fun u ↦ Φ (toLp 2 (x', u)))
    (h' := fun u ↦ (Φ' (toLp 2 (x', u))).snd)
    (fun u ↦ HasGradientAt.comp_toLp_snd (hΦ (toLp 2 (x', u)))) (hL₂ x') htk
  have ez : toLp 2 (x', y') = z (k + 1) := rfl
  have ez0 : toLp 2 (x, y) = z k := rfl
  rw [ez] at hb2
  rw [ez0] at hb1
  set P := Φ (toLp 2 (x', y))
  set c₁ := 1 / (2 * s k) - L₁ y / 2
  set c₂ := 1 / (2 * t k) - L₂ x' / 2
  set a := (1 - γ⁻¹) / (2 * τ₁)
  -- the real constants: `c₁, c₂ ≥ a`
  have hτ₁ : 0 < τ₁ := hsk.trans_le hs
  have hc : ∀ {r L : ℝ}, 0 < r → r ≤ τ₁ → γ * r * L ≤ 1 → a ≤ 1 / (2 * r) - L / 2 := by
    intro r L hr hrτ hrL
    have h1 : a ≤ (1 - γ⁻¹) / (2 * r) :=
      div_le_div_of_nonneg_left (sub_nonneg.2 (inv_le_one_of_one_le₀ hγ)) (by positivity)
        (by linarith)
    have h2 : (1 - γ⁻¹) / (2 * r) ≤ 1 / (2 * r) - L / 2 := by
      rw [sub_div, one_div]
      have : γ⁻¹ / (2 * r) ≥ L / 2 := by
        rw [ge_iff_le, div_le_div_iff₀ two_pos (by positivity)]
        have := mul_le_mul_of_nonneg_left hrL (inv_nonneg.2 hγ0.le)
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hγ0.ne', one_mul, mul_one] at this
        nlinarith
      linarith
    exact h1.trans h2
  have hc₁ : a ≤ c₁ := hc hsk hs hsL
  have hc₂ : a ≤ c₂ := hc htk ht htL
  have hnorm : ‖z (k + 1) - z k‖ ^ 2 = ‖x' - x‖ ^ 2 + ‖y' - y‖ ^ 2 := prod_norm_sq_eq_of_L2 _
  have key : f x' + g y' + ((Φ (z (k + 1)) + c₁ * ‖x' - x‖ ^ 2 + c₂ * ‖y' - y‖ ^ 2 : ℝ) : EReal) +
      (P : EReal) ≤ f x + g y + (Φ (z k) : EReal) + (P : EReal) :=
    calc _ = (f x' + ((P + c₁ * ‖x' - x‖ ^ 2 : ℝ) : EReal)) +
          (g y' + ((Φ (z (k + 1)) + c₂ * ‖y' - y‖ ^ 2 : ℝ) : EReal)) := by
            simp only [EReal.coe_add]
            abel
      _ ≤ (f x + (Φ (z k) : EReal)) + (g y + (P : EReal)) := add_le_add hb1 hb2
      _ = _ := by abel
  have key' := (EReal.addLECancellable_coe P).add_le_add_iff_right.1 key
  refine le_trans ?_ key'
  rw [add_assoc (f x' + g y'), ← EReal.coe_add]
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
  rw [hnorm]
  nlinarith [sq_nonneg ‖x' - x‖, sq_nonneg ‖y' - y‖]

/-- **Sufficient decrease of PALM** [BST, Lemma 3.3 (i)][BolteSabachTeboulle2014]: if `Φ` has the
gradient `Φ'`, `x ↦ ∇ₓΦ (x, y)` is `L₁ y`-Lipschitz and `y ↦ ∇_y Φ (x, y)` is `L₂ x`-Lipschitz,
and the steps satisfy `γ s k L₁ (y k) ≤ 1`, `γ t k L₂ (x (k + 1)) ≤ 1` with `γ > 1` and
`s k, t k ≤ τ₁`, then `Ψ (z (k + 1)) + (1 - 1 / γ) / (2 τ₁) ‖z (k + 1) - z k‖² ≤ Ψ (z k)`, for
every `f`, `g`. [BST] takes `s k = 1 / (γ₁ L₁ (y k))`, `t k = 1 / (γ₂ L₂ (x (k + 1)))` with
`L₁ (y k) ≥ λ₁⁻ > 0`, `L₂ (x (k + 1)) ≥ λ₂⁻ > 0`, which is the case `γ = min γ₁ γ₂`,
`τ₁ = max (1 / (γ₁ λ₁⁻)) (1 / (γ₂ λ₂⁻))`. The lower bound `τ₀` serves only to make the steps
positive. -/
theorem palm_add_mul_norm_sub_sq_le (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) {L₁ : K → ℝ}
    {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hz : IsPALMSeq f g Φ' s t z) (k : ℕ) :
    f (z (k + 1)).fst + g (z (k + 1)).snd + Φ (z (k + 1)) +
        (((1 - γ⁻¹) / (2 * τ₁) * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤
      f (z k).fst + g (z k).snd + Φ (z k) :=
  palm_add_mul_norm_sub_sq_le_of_step hΦ hL₁ hL₂ hγ.le (hτ₀.trans_le (hs k).1)
    (hτ₀.trans_le (ht k).1) (hs k).2 (ht k).2 (hsL k) (htL k) hz

/-- **Square-summable steps of PALM** [BST, Lemma 3.3 (ii)][BolteSabachTeboulle2014]: under the
hypotheses of `ConvexAnalysis.palm_add_mul_norm_sub_sq_le`, if `f` and `g` are finite somewhere and
the values `Ψ (z k)` are bounded below, then `∑ ‖z (k + 1) - z k‖² < ∞` ([BST] assumes
`inf Ψ > -∞`). The lower bound `τ₀` serves only to make the steps positive. -/
theorem palm_summable_norm_sub_sq (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) {L₁ : K → ℝ}
    {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hz : IsPALMSeq f g Φ' s t z) {m : ℝ}
    (hm : ∀ k, (m : EReal) ≤ f (z k).fst + g (z k).snd + Φ (z k)) :
    Summable fun k ↦ ‖z (k + 1) - z k‖ ^ 2 :=
  summable_norm_sub_sq_of_descent (f := fun w : WithLp 2 (H × K) ↦ f w.fst + g w.snd + Φ w)
    (palm_const_pos hγ hτ₀ hs)
    (palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz)
    (palm_lt_top hfdom hgdom (fun k ↦ hτ₀.trans_le (hs k).1) (fun k ↦ hτ₀.trans_le (ht k).1) hz 0)
    hm

/-- **The steps of PALM tend to `0`** [BST, Lemma 3.3 (ii)][BolteSabachTeboulle2014], under the
hypotheses of `ConvexAnalysis.palm_summable_norm_sub_sq`; without a lower bound of `Ψ`, see
`ConvexAnalysis.palm_tendsto_norm_sub_of_mapClusterPt`. -/
theorem palm_tendsto_norm_sub (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) {L₁ : K → ℝ}
    {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hz : IsPALMSeq f g Φ' s t z) {m : ℝ}
    (hm : ∀ k, (m : EReal) ≤ f (z k).fst + g (z k).snd + Φ (z k)) :
    Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) :=
  tendsto_norm_sub_of_descent (f := fun w : WithLp 2 (H × K) ↦ f w.fst + g w.snd + Φ w)
    (palm_const_pos hγ hτ₀ hs)
    (palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz)
    (palm_lt_top hfdom hgdom (fun k ↦ hτ₀.trans_le (hs k).1) (fun k ↦ hτ₀.trans_le (ht k).1) hz 0)
    hm

/-- **Subgradient bound for PALM** [BST, Lemma 3.4][BolteSabachTeboulle2014]: if `Φ` has the
gradient `Φ'`, `Φ'` is `M`-Lipschitz on the iterates, `y ↦ ∇_y Φ (x, y)` is `L₂ x`-Lipschitz,
`s k, t k ≥ τ₀ > 0` and `t k L₂ (x (k + 1)) ≤ 1`, and `f`, `g` never take the value `⊥` and are
finite somewhere, then
`w = ((x k - x (k + 1)) / s k + ∇ₓΦ (z (k + 1)) - ∇ₓΦ (z k),
  (y k - y (k + 1)) / t k + ∇_y Φ (z (k + 1)) - ∇_y Φ (x (k + 1), y k))`
is a Fréchet (hence limiting) subgradient of `Ψ` at `z (k + 1)` with
`‖w‖ ≤ (M + 3 / τ₀) ‖z (k + 1) - z k‖`. [BST] proves `w ∈ ∂_L Ψ (z (k + 1))` with the constant
`2 M + 3 ρ₂`, for bounded iterates and `∇Φ` Lipschitz on bounded sets. -/
theorem palm_exists_hasFrechetSubgradientAt (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) {L₂ : H → ℝ}
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {M : ℝ≥0} (hM : LipschitzOnWith M Φ' (range z)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hs : ∀ k, τ₀ ≤ s k) (ht : ∀ k, τ₀ ≤ t k) (htL : ∀ k, t k * L₂ (z (k + 1)).fst ≤ 1)
    (hfbot : ∀ x, ⊥ < f x) (hgbot : ∀ y, ⊥ < g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hz : IsPALMSeq f g Φ' s t z) (k : ℕ) :
    ∃ w, HasFrechetSubgradientAt (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w
      (z (k + 1)) ∧ ‖w‖ ≤ (M + 3 / τ₀) * ‖z (k + 1) - z k‖ := by
  set x := (z k).fst
  set y := (z k).snd
  set x' := (z (k + 1)).fst
  set y' := (z (k + 1)).snd
  have hsk : 0 < s k := hτ₀.trans_le (hs k)
  have htk : 0 < t k := hτ₀.trans_le (ht k)
  have hfx := (hz k).1.hasFrechetSubgradientAt_const_mul hfdom (hfbot _) hsk
  have hgy := (hz k).2.hasFrechetSubgradientAt_const_mul hgdom (hgbot _) htk
  set u := (s k)⁻¹ • ((x - s k • (Φ' (z k)).fst) - x')
  set v := (t k)⁻¹ • ((y - t k • (Φ' (toLp 2 (x', y))).snd) - y')
  refine ⟨toLp 2 (u + (Φ' (z (k + 1))).fst, v + (Φ' (z (k + 1))).snd), ?_, ?_⟩
  · rw [hasFrechetSubgradientAt_prod_add_iff (hΦ (z (k + 1)))]
    simpa using ⟨hfx, hgy⟩
  -- the blocks of `w`
  have e₁ : u + (Φ' (z (k + 1))).fst = (s k)⁻¹ • (x - x') + (Φ' (z (k + 1)) - Φ' (z k)).fst := by
    simp only [u, smul_sub, smul_smul, inv_mul_cancel₀ hsk.ne', one_smul, sub_fst]
    abel
  have e₂ : v + (Φ' (z (k + 1))).snd = (t k)⁻¹ • (y - y') +
      ((Φ' (toLp 2 (x', y'))).snd - (Φ' (toLp 2 (x', y))).snd) := by
    simp only [v, smul_sub, smul_smul, inv_mul_cancel₀ htk.ne', one_smul]
    abel
  set d := ‖z (k + 1) - z k‖
  have hdx : ‖x - x'‖ ≤ d := by
    rw [← norm_neg, neg_sub]
    exact WithLp.norm_fst_le (x := z (k + 1) - z k)
  have hdy : ‖y - y'‖ ≤ d := by
    rw [← norm_neg, neg_sub]
    exact WithLp.norm_snd_le (x := z (k + 1) - z k)
  have hdy' : ‖y' - y‖ ≤ d := WithLp.norm_snd_le (x := z (k + 1) - z k)
  have hMd : ‖(Φ' (z (k + 1)) - Φ' (z k)).fst‖ ≤ M * d := by
    refine (WithLp.norm_fst_le (x := Φ' (z (k + 1)) - Φ' (z k))).trans ?_
    have := hM.dist_le_mul (z (k + 1)) (mem_range_self _) (z k) (mem_range_self _)
    rwa [dist_eq_norm, dist_eq_norm] at this
  have hinv : ∀ r, τ₀ ≤ r → ∀ {q : ℝ}, 0 ≤ q → q ≤ d → r⁻¹ * q ≤ τ₀⁻¹ * d := fun r hr q hq hqd ↦
    mul_le_mul (inv_anti₀ hτ₀ hr) hqd hq (inv_nonneg.2 hτ₀.le)
  have hL : L₂ x' * ‖y' - y‖ ≤ τ₀⁻¹ * d := by
    rcases le_or_gt (L₂ x') 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)).trans (by positivity)
    · have hLτ : L₂ x' ≤ τ₀⁻¹ := by
        rw [← one_div, le_div_iff₀ hτ₀]
        nlinarith [htL k, ht k]
      exact mul_le_mul hLτ hdy' (norm_nonneg _) (inv_nonneg.2 hτ₀.le)
  have h1 : ‖u + (Φ' (z (k + 1))).fst‖ ≤ τ₀⁻¹ * d + M * d := by
    rw [e₁]
    refine (norm_add_le _ _).trans (add_le_add ?_ hMd)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsk]
    exact hinv _ (hs k) (norm_nonneg _) hdx
  have h2 : ‖v + (Φ' (z (k + 1))).snd‖ ≤ τ₀⁻¹ * d + τ₀⁻¹ * d := by
    rw [e₂]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hL₂ x' y' y).trans hL))
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htk]
    exact hinv _ (ht k) (norm_nonneg _) hdy
  refine (norm_le_norm_fst_add_norm_snd _).trans ?_
  simp only [toLp_fst, toLp_snd]
  have : (M + 3 / τ₀) * d = τ₀⁻¹ * d + M * d + (τ₀⁻¹ * d + τ₀⁻¹ * d) := by ring
  rw [this]
  exact add_le_add h1 h2

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K] in
/-- `Ψ = f ⊕ g + Φ` is lower semicontinuous at `w` if `f` and `g` are lower semicontinuous at
`w.fst` and `w.snd` and `Φ` is continuous at `w`. -/
theorem lowerSemicontinuousAt_prod_add {w : WithLp 2 (H × K)} (hf : LowerSemicontinuousAt f w.fst)
    (hg : LowerSemicontinuousAt g w.snd) (hΦ : ContinuousAt Φ w) :
    LowerSemicontinuousAt (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w :=
  LowerSemicontinuousAt.add_ereal
    (LowerSemicontinuousAt.add_ereal (hf.comp (WithLp.continuous_fst 2 H K).continuousAt)
      (hg.comp (WithLp.continuous_snd 2 H K).continuousAt))
    (continuous_coe_real_ereal.continuousAt.comp hΦ).lowerSemicontinuousAt

/-- **The steps of PALM tend to `0` near a cluster point** ([BST, Lemma 3.3
(ii)][BolteSabachTeboulle2014] without a lower bound of `Ψ`): under the hypotheses of
`ConvexAnalysis.palm_add_mul_norm_sub_sq_le`, with `f`, `g` finite somewhere, if `w` is a cluster
point of the iterates, `f` and `g` are lower semicontinuous at `w.fst` and `w.snd` and
`f w.fst, g w.snd > ⊥`, then `‖z (k + 1) - z k‖ → 0`, in any real Hilbert spaces. -/
theorem palm_tendsto_norm_sub_of_mapClusterPt (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) {L₁ : K → ℝ}
    {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hz : IsPALMSeq f g Φ' s t z)
    {w : WithLp 2 (H × K)} (hf : LowerSemicontinuousAt f w.fst)
    (hg : LowerSemicontinuousAt g w.snd) (hfw : ⊥ < f w.fst) (hgw : ⊥ < g w.snd)
    (hw : MapClusterPt w atTop z) : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hzψ⟩ := hw.tendsto_subseq
  exact (LowerSemicontinuousAt.exists_tendsto_of_descent
    (lowerSemicontinuousAt_prod_add hf hg (hΦ w).continuousAt)
    (EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_add_iff.2 ⟨hfw, hgw⟩, EReal.bot_lt_coe _⟩)
    (palm_const_pos hγ hτ₀ hs) (palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz)
    (palm_lt_top hfdom hgdom (fun k ↦ hτ₀.trans_le (hs k).1) (fun k ↦ hτ₀.trans_le (ht k).1) hz 0)
    hψ hzψ).choose_spec.2.2.1

/-- **The values of PALM converge to the value at a cluster point**
([BST, Lemma 3.5 (i)][BolteSabachTeboulle2014], first part): under the hypotheses of
`ConvexAnalysis.palm_add_mul_norm_sub_sq_le`, with `Φ'` continuous and `f`, `g` finite somewhere,
if a subsequence `z (ψ j)` converges to `w`, `f` and `g` are lower semicontinuous at `w.fst` and
`w.snd`, and `f w.fst, g w.snd > ⊥`, then `Ψ (z k) → Ψ w` for the whole sequence. No boundedness
from below is needed: the values are bounded below along the iterates by lower semicontinuity. -/
theorem palm_tendsto_apply_of_tendsto (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w)
    (hΦ'c : Continuous Φ') {L₁ : K → ℝ} {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hz : IsPALMSeq f g Φ' s t z)
    {w : WithLp 2 (H × K)} (hf : LowerSemicontinuousAt f w.fst)
    (hg : LowerSemicontinuousAt g w.snd) (hfw : ⊥ < f w.fst) (hgw : ⊥ < g w.snd) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hzψ : Tendsto (z ∘ ψ) atTop (𝓝 w)) :
    Tendsto (fun k ↦ f (z k).fst + g (z k).snd + Φ (z k)) atTop
      (𝓝 (f w.fst + g w.snd + Φ w)) := by
  set Ψ := fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + (Φ v : EReal) with hΨ
  have ha := palm_const_pos hγ hτ₀ hs
  have h1 := palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun v ↦ (hΦ v).continuousAt
  have hfst := (WithLp.continuous_fst 2 H K).tendsto
  have hsnd := (WithLp.continuous_snd 2 H K).tendsto
  have hd := palm_tendsto_norm_sub_of_mapClusterPt hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hfdom hgdom hz
    hf hg hfw hgw (MapClusterPt.of_comp hψ.tendsto_atTop hzψ.mapClusterPt)
  have hzψ1 := tendsto_add_one_of_tendsto_norm_sub hd hψ.tendsto_atTop hzψ
  -- the values of `f` and `g` converge along `ψ j + 1`
  have hfx : Tendsto (fun j ↦ f (z (ψ j + 1)).fst) atTop (𝓝 (f w.fst)) :=
    tendsto_apply_of_isProxAt hτ₀ (fun j ↦ (hs (ψ j)).1) hf ((hfst w).comp hzψ1)
      ((hfst w).comp hzψ) (((WithLp.continuous_fst 2 H K).comp hΦ'c).tendsto w |>.comp hzψ)
      fun j ↦ (hz (ψ j)).1
  have hpair : Tendsto (fun j ↦ toLp 2 ((z (ψ j + 1)).fst, (z (ψ j)).snd)) atTop (𝓝 w) :=
    ((prod_continuous_toLp 2 H K).tendsto (w.fst, w.snd)).comp
      (((hfst w).comp hzψ1).prodMk_nhds ((hsnd w).comp hzψ))
  have hgy : Tendsto (fun j ↦ g (z (ψ j + 1)).snd) atTop (𝓝 (g w.snd)) :=
    tendsto_apply_of_isProxAt hτ₀ (fun j ↦ (ht (ψ j)).1) hg ((hsnd w).comp hzψ1)
      ((hsnd w).comp hzψ) (((WithLp.continuous_snd 2 H K).comp hΦ'c).tendsto w |>.comp hpair)
      fun j ↦ (hz (ψ j)).2
  have hΨ1 : Tendsto (fun j ↦ Ψ (z (ψ j + 1))) atTop (𝓝 (Ψ w)) :=
    tendsto_add_coe ((EReal.continuousAt_add (.inr hgw.ne') (.inl hfw.ne')).tendsto.comp
      (hfx.prodMk_nhds hgy)) ((hΦc.tendsto w).comp hzψ1)
  have hψ1 : StrictMono fun j ↦ ψ j + 1 := fun i j hij ↦ Nat.add_lt_add_right (hψ hij) 1
  exact Antitone.tendsto_of_tendsto_comp (antitone_of_descent (f := Ψ) ha h1) hψ1 hΨ1

/-- (H2) for PALM: limiting subgradients bounded by the steps, from
`ConvexAnalysis.palm_exists_hasFrechetSubgradientAt`. -/
theorem palm_exists_norm_le (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) {L₂ : H → ℝ}
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {M : ℝ≥0} (hM : LipschitzOnWith M Φ' (range z)) {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀)
    (hs : ∀ k, s k ∈ Icc τ₀ τ₁) (ht : ∀ k, t k ∈ Icc τ₀ τ₁)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hfbot : ∀ x, ⊥ < f x) (hgbot : ∀ y, ⊥ < g y)
    (hfdom : (effectiveDomain f).Nonempty) (hgdom : (effectiveDomain g).Nonempty)
    (hz : IsPALMSeq f g Φ' s t z) (k : ℕ) :
    ∃ W ∈ limitingSubdifferential (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) (z (k + 1)),
      ‖W‖ ≤ (M + 3 / τ₀) * ‖z (k + 1) - z k‖ := by
  obtain ⟨W, hW, hWb⟩ := palm_exists_hasFrechetSubgradientAt hΦ hL₂ hM hτ₀ (fun k ↦ (hs k).1)
    (fun k ↦ (ht k).1) (fun k ↦ mul_le_one_of_mul_mul_le_one hγ.le (htL k)) hfbot hgbot hfdom
    hgdom hz k
  exact ⟨W, hW.mem_limitingSubdifferential, hWb⟩

/-- **Cluster points of PALM are critical points** [BST, Lemma 3.5 (i)][BolteSabachTeboulle2014]:
under the hypotheses of `ConvexAnalysis.palm_add_mul_norm_sub_sq_le`, with `Φ'` Lipschitz on
bounded sets [BST, Assumption B (iv)][BolteSabachTeboulle2014], bounded iterates, and `f`, `g`
finite somewhere and never `⊥`, every cluster point `w` of the iterates at which `f` and `g` are
lower semicontinuous is a critical point of `Ψ`, `0 ∈ ∂_L Ψ w`, in any real Hilbert spaces. -/
theorem palm_isCriticalPoint_of_mapClusterPt (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w)
    (hΦ' : ∀ S, Bornology.IsBounded S → ∃ M, LipschitzOnWith M Φ' S) {L₁ : K → ℝ} {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hfbot : ∀ x, ⊥ < f x) (hgbot : ∀ y, ⊥ < g y)
    (hfdom : (effectiveDomain f).Nonempty) (hgdom : (effectiveDomain g).Nonempty)
    (hz : IsPALMSeq f g Φ' s t z) (hbdd : Bornology.IsBounded (range z)) {w : WithLp 2 (H × K)}
    (hf : LowerSemicontinuousAt f w.fst) (hg : LowerSemicontinuousAt g w.snd)
    (hw : MapClusterPt w atTop z) :
    IsCriticalPoint (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w := by
  obtain ⟨ψ, hψ, hzψ⟩ := hw.tendsto_subseq
  obtain ⟨M, hM⟩ := hΦ' _ hbdd
  exact isCriticalPoint_of_tendsto_of_descent (palm_const_pos hγ hτ₀ hs)
    (palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz)
    (palm_exists_norm_le hΦ hL₂ hM hγ hτ₀ hs ht htL hfbot hgbot hfdom hgdom hz)
    (EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_add_iff.2 ⟨hfbot _, hgbot _⟩, EReal.bot_lt_coe _⟩) hψ hzψ
    ((palm_tendsto_apply_of_tendsto hΦ (continuous_of_lipschitzOnWith_isBounded hΦ') hL₁ hL₂ hγ
      hτ₀ hs ht hsL htL hfdom hgdom hz hf hg (hfbot _) (hgbot _) hψ hzψ).comp hψ.tendsto_atTop)

/-- **`Ψ` is finite and constant on the cluster points of PALM**
[BST, Lemma 3.5 (iv)][BolteSabachTeboulle2014]: under the hypotheses of
`ConvexAnalysis.palm_add_mul_norm_sub_sq_le`, with `Φ'` continuous, `f`, `g` lower semicontinuous,
finite somewhere and never `⊥`, and bounded iterates in finite dimension, the values `Ψ (z k)`
converge to a real number `ℓ`, and `Ψ w = ℓ` at every cluster point `w`. The other parts of
[BST, Lemma 3.5][BolteSabachTeboulle2014] are `ConvexAnalysis.palm_isCriticalPoint_of_mapClusterPt`,
`ConvexAnalysis.palm_isConnected_setOf_mapClusterPt`, and for every bounded sequence
`ConvexAnalysis.nonempty_setOf_mapClusterPt`, `ConvexAnalysis.isCompact_setOf_mapClusterPt` and
`ConvexAnalysis.tendsto_infDist_setOf_mapClusterPt`. -/
theorem palm_exists_eq_of_mapClusterPt [ProperSpace H] [ProperSpace K]
    (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) (hΦ'c : Continuous Φ') {L₁ : K → ℝ} {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hf : LowerSemicontinuous f)
    (hg : LowerSemicontinuous g) (hfbot : ∀ x, ⊥ < f x) (hgbot : ∀ y, ⊥ < g y)
    (hfdom : (effectiveDomain f).Nonempty) (hgdom : (effectiveDomain g).Nonempty)
    (hz : IsPALMSeq f g Φ' s t z) (hbdd : Bornology.IsBounded (range z)) :
    ∃ ℓ : ℝ, Tendsto (fun k ↦ f (z k).fst + g (z k).snd + Φ (z k)) atTop (𝓝 (ℓ : EReal)) ∧
      ∀ w, MapClusterPt w atTop z → f w.fst + g w.snd + Φ w = ℓ :=
  exists_forall_mapClusterPt_eq_of_descent
    (f := fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v)
    (palm_const_pos hγ hτ₀ hs) (palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz)
    (palm_lt_top hfdom hgdom (fun k ↦ hτ₀.trans_le (hs k).1) (fun k ↦ hτ₀.trans_le (ht k).1) hz 0)
    hbdd (fun _ _ ↦ EReal.bot_lt_add_iff.2
      ⟨EReal.bot_lt_add_iff.2 ⟨hfbot _, hgbot _⟩, EReal.bot_lt_coe _⟩)
    fun _ _ hψ hzψ ↦ (palm_tendsto_apply_of_tendsto hΦ hΦ'c hL₁ hL₂ hγ hτ₀ hs ht hsL htL hfdom
      hgdom hz (hf _) (hg _) (hfbot _) (hgbot _) hψ hzψ).comp hψ.tendsto_atTop

/-- **The cluster points of PALM form a nonempty compact connected set**
[BST, Lemma 3.5 (iii)][BolteSabachTeboulle2014]: under the hypotheses of
`ConvexAnalysis.palm_add_mul_norm_sub_sq_le`, with `f`, `g` lower semicontinuous, finite somewhere
and never `⊥`, and bounded iterates in finite dimension. The steps tend to `0` by
`ConvexAnalysis.palm_tendsto_norm_sub_of_mapClusterPt`. -/
theorem palm_isConnected_setOf_mapClusterPt [ProperSpace H] [ProperSpace K]
    (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) {L₁ : K → ℝ} {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hf : LowerSemicontinuous f)
    (hg : LowerSemicontinuous g) (hfbot : ∀ x, ⊥ < f x) (hgbot : ∀ y, ⊥ < g y)
    (hfdom : (effectiveDomain f).Nonempty) (hgdom : (effectiveDomain g).Nonempty)
    (hz : IsPALMSeq f g Φ' s t z) (hbdd : Bornology.IsBounded (range z)) :
    IsConnected {w | MapClusterPt w atTop z} := by
  obtain ⟨w, hw⟩ := nonempty_setOf_mapClusterPt hbdd
  refine isConnected_setOf_mapClusterPt hbdd ?_
  simpa [dist_eq_norm] using palm_tendsto_norm_sub_of_mapClusterPt hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL
    htL hfdom hgdom hz (hf _) (hg _) (hfbot _) (hgbot _) hw

/-- **Convergence of PALM** [BST, Theorem 3.1][BolteSabachTeboulle2014]: let `f : H → EReal`,
`g : K → EReal` be lower semicontinuous, finite somewhere and never `⊥`, let `Φ` have the gradient
`Φ'`, Lipschitz on bounded sets, with partial gradients `x ↦ ∇ₓΦ (x, y)` `L₁ y`-Lipschitz and
`y ↦ ∇_y Φ (x, y)` `L₂ x`-Lipschitz, and let the steps satisfy `s k, t k ∈ [τ₀, τ₁]`, `τ₀ > 0`,
`γ s k L₁ (y k) ≤ 1` and `γ t k L₂ (x (k + 1)) ≤ 1` with `γ > 1`. If `Ψ = f ⊕ g + Φ` is a KL
function, then bounded PALM iterates have finite length and converge to a critical point of `Ψ`,
in finite dimension. [BST] assumes moreover `f`, `g` and `Ψ` bounded below (needed for the
existence of the iterates, `ConvexAnalysis.exists_isPALMSeq`, not for their convergence) and takes
`s k = 1 / (γ₁ L₁ (y k))`, `t k = 1 / (γ₂ L₂ (x (k + 1)))` with `L₁ (y k) ∈ [λ₁⁻, λ₁⁺]` and
`L₂ (x (k + 1)) ∈ [λ₂⁻, λ₂⁺]`, `λᵢ⁻ > 0`; this is the case `γ = min γ₁ γ₂`,
`τ₀ = min (1 / (γ₁ λ₁⁺)) (1 / (γ₂ λ₂⁺))`, `τ₁ = max (1 / (γ₁ λ₁⁻)) (1 / (γ₂ λ₂⁻))`.
The proof applies the abstract theorem `ConvexAnalysis.IsKLFunction.exists_tendsto_of_descent`. -/
theorem palm_exists_tendsto_of_isKLFunction [ProperSpace H] [ProperSpace K]
    (hKL : IsKLFunction fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v)
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) (hfbot : ∀ x, ⊥ < f x)
    (hgbot : ∀ y, ⊥ < g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w)
    (hΦ' : ∀ S, Bornology.IsBounded S → ∃ M, LipschitzOnWith M Φ' S) {L₁ : K → ℝ} {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hz : IsPALMSeq f g Φ' s t z)
    (hbdd : Bornology.IsBounded (range z)) :
    ∃ w, IsCriticalPoint (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w ∧
      Tendsto z atTop (𝓝 w) ∧ Summable fun k ↦ ‖z (k + 1) - z k‖ := by
  obtain ⟨M, hM⟩ := hΦ' _ hbdd
  exact hKL.exists_tendsto_of_descent (palm_const_pos hγ hτ₀ hs)
    (palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz)
    (palm_exists_norm_le hΦ hL₂ hM hγ hτ₀ hs ht htL hfbot hgbot hfdom hgdom hz)
    (fun v ↦ EReal.bot_lt_add_iff.2
      ⟨EReal.bot_lt_add_iff.2 ⟨hfbot _, hgbot _⟩, EReal.bot_lt_coe _⟩) hbdd
    fun w ψ hψ hzψ ↦ (palm_tendsto_apply_of_tendsto hΦ (continuous_of_lipschitzOnWith_isBounded hΦ')
      hL₁ hL₂ hγ hτ₀ hs ht hsL htL hfdom hgdom hz (hf _) (hg _) (hfbot _) (hgbot _) hψ
      hzψ).comp hψ.tendsto_atTop

omit [CompleteSpace H] [CompleteSpace K] in
/-- Let `w` be a cluster point of PALM iterates with positive steps, at which `f` and `g` are lower
semicontinuous and `Ψ` has a limiting subgradient. Then `f` and `g` never take the value `⊥` and
are finite somewhere. -/
theorem IsPALMSeq.finite_of_mapClusterPt (hz : IsPALMSeq f g Φ' s t z) (hs : ∀ k, 0 < s k)
    (ht : ∀ k, 0 < t k) {w : WithLp 2 (H × K)} (hf : LowerSemicontinuousAt f w.fst)
    (hg : LowerSemicontinuousAt g w.snd)
    (hΨ : (limitingSubdifferential (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w).Nonempty)
    (hw : MapClusterPt w atTop z) :
    (∀ x, ⊥ < f x) ∧ (∀ y, ⊥ < g y) ∧ (effectiveDomain f).Nonempty ∧
      (effectiveDomain g).Nonempty := by
  obtain ⟨u, hu⟩ := hΨ
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu
  have hbot : ⊥ < f w.fst + g w.snd + Φ w := by rw [hr]; exact EReal.bot_lt_coe r
  have htop : f w.fst + g w.snd + Φ w ≠ ⊤ := by rw [hr]; exact EReal.coe_ne_top r
  obtain ⟨hfw, hgw⟩ := EReal.bot_lt_add_iff.1 (EReal.bot_lt_add_iff.1 hbot).1
  obtain ⟨hfw', hgw'⟩ := (EReal.add_ne_top_iff_ne_top₂ hfw.ne' hgw.ne').1
    (mt EReal.add_coe_eq_top_iff.2 htop)
  exact ⟨forall_bot_lt_of_isProxAt_succ hs hf hfw
      (hw.continuousAt_comp (WithLp.continuous_fst 2 H K).continuousAt) fun k ↦ (hz k).1,
    forall_bot_lt_of_isProxAt_succ ht hg hgw
      (hw.continuousAt_comp (WithLp.continuous_snd 2 H K).continuousAt) fun k ↦ (hz k).2,
    ⟨_, hfw'.lt_top⟩, ⟨_, hgw'.lt_top⟩⟩

/-- **Convergence of PALM at a KL cluster point**: under the hypotheses of
`ConvexAnalysis.palm_exists_tendsto_of_isKLFunction` on `g`, `Φ` and the steps, if the PALM
iterates are bounded, a subsequence converges to `w`, `f` and `g` are lower semicontinuous at
`w.fst` and `w.snd`, and `Ψ` has the Kurdyka–Łojasiewicz property at `w`, then the iterates have
finite length and converge to `w`, which is critical, in any real Hilbert spaces (the local form
of [BST, Theorem 3.1][BolteSabachTeboulle2014], through
[ABS, Theorem 2.9][AttouchBolteSvaiter2013]). That `f` and `g` are finite somewhere and never take
the value `⊥` follows from the KL property at `w` and the steps
(`ConvexAnalysis.IsPALMSeq.finite_of_mapClusterPt`). -/
theorem palm_tendsto_of_hasKLPropertyAt {w : WithLp 2 (H × K)}
    (hKL : HasKLPropertyAt (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w)
    (hf : LowerSemicontinuousAt f w.fst) (hg : LowerSemicontinuousAt g w.snd)
    (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w)
    (hΦ' : ∀ S, Bornology.IsBounded S → ∃ M, LipschitzOnWith M Φ' S) {L₁ : K → ℝ} {L₂ : H → ℝ}
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    {γ τ₀ τ₁ : ℝ} (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hz : IsPALMSeq f g Φ' s t z)
    (hbdd : Bornology.IsBounded (range z)) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hzψ : Tendsto (z ∘ ψ) atTop (𝓝 w)) :
    Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧ Tendsto z atTop (𝓝 w) ∧
      IsCriticalPoint (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w := by
  obtain ⟨u, hu⟩ := hKL.1
  obtain ⟨hfbot, hgbot, hfdom, hgdom⟩ := hz.finite_of_mapClusterPt (fun k ↦ hτ₀.trans_le (hs k).1)
    (fun k ↦ hτ₀.trans_le (ht k).1) hf hg ⟨u, hu⟩
    (.of_comp hψ.tendsto_atTop hzψ.mapClusterPt)
  obtain ⟨M, hM⟩ := hΦ' _ hbdd
  have ha := palm_const_pos hγ hτ₀ hs
  have h1 := palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz
  have h2 := palm_exists_norm_le hΦ hL₂ hM hγ hτ₀ hs ht htL hfbot hgbot hfdom hgdom hz
  have h3 := (palm_tendsto_apply_of_tendsto hΦ (continuous_of_lipschitzOnWith_isBounded hΦ')
      hL₁ hL₂ hγ hτ₀ hs ht hsL htL hfdom hgdom hz hf hg (hfbot _) (hgbot _) hψ hzψ).comp
    hψ.tendsto_atTop
  exact ⟨hKL.summable_norm_sub_of_descent ha h1 h2 ⟨ψ, hψ, hzψ, h3⟩,
    hKL.tendsto_of_descent ha h1 h2 ⟨ψ, hψ, hzψ, h3⟩,
    hKL.isCriticalPoint_of_descent ha h1 h2 ⟨ψ, hψ, hzψ, h3⟩⟩

/-- **Convergence of PALM with a Lipschitz gradient and constant steps** (the setting of optlib's
block coordinate descent): if `Φ'` is `L`-Lipschitz on `WithLp 2 (H × K)` and both steps are a
constant `τ > 0` with `τ L < 1`, then bounded PALM iterates converge to a critical point of the KL
function `Ψ` and have finite length, in finite dimension. This is
`ConvexAnalysis.palm_exists_tendsto_of_isKLFunction` with `L₁ = L₂ = L`; the general form allows
steps adapted to the block Lipschitz constants and `∇Φ` only Lipschitz on bounded sets. -/
theorem palm_const_exists_tendsto_of_isKLFunction [ProperSpace H] [ProperSpace K]
    (hKL : IsKLFunction fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v)
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) (hfbot : ∀ x, ⊥ < f x)
    (hgbot : ∀ y, ⊥ < g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) {L : ℝ}
    (hL : ∀ v w, ‖Φ' v - Φ' w‖ ≤ L * ‖v - w‖) {τ : ℝ} (hτ : 0 < τ) (hτL : τ * L < 1)
    (hz : IsPALMSeq f g Φ' (fun _ ↦ τ) (fun _ ↦ τ) z) (hbdd : Bornology.IsBounded (range z)) :
    ∃ w, IsCriticalPoint (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w ∧
      Tendsto z atTop (𝓝 w) ∧ Summable fun k ↦ ‖z (k + 1) - z k‖ := by
  have hLip : LipschitzWith L.toNNReal Φ' :=
    LipschitzWith.of_dist_le' fun v w ↦ by simpa only [dist_eq_norm] using hL v w
  have hL₁ : ∀ (y : K) (x x' : H),
      ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L * ‖x - x'‖ := by
    intro y x x'
    have e : toLp 2 (x, y) - toLp 2 (x', y) = toLp 2 (x - x', (0 : K)) := by
      rw [← toLp_sub, Prod.mk_sub_mk, sub_self]
    have := hL (toLp 2 (x, y)) (toLp 2 (x', y))
    rw [e, norm_toLp_fst] at this
    exact (WithLp.norm_fst_le (x := Φ' (toLp 2 (x, y)) - Φ' (toLp 2 (x', y)))).trans this
  have hL₂ : ∀ (x : H) (y y' : K),
      ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L * ‖y - y'‖ := by
    intro x y y'
    have e : toLp 2 (x, y) - toLp 2 (x, y') = toLp 2 ((0 : H), y - y') := by
      rw [← toLp_sub, Prod.mk_sub_mk, sub_self]
    have := hL (toLp 2 (x, y)) (toLp 2 (x, y'))
    rw [e, norm_toLp_snd] at this
    exact (WithLp.norm_snd_le (x := Φ' (toLp 2 (x, y)) - Φ' (toLp 2 (x, y')))).trans this
  -- `γ = 2 / (1 + max (τ L) 0)` satisfies `γ > 1` and `γ τ L ≤ 1`
  set m := max (τ * L) 0
  have hm0 : 0 ≤ m := le_max_right _ _
  have hm1 : m < 1 := max_lt hτL one_pos
  have hγ : 1 < 2 / (1 + m) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hγL : 2 / (1 + m) * τ * L ≤ 1 := by
    rw [mul_assoc, div_mul_eq_mul_div, div_le_one (by linarith)]
    linarith [le_max_left (τ * L) 0]
  exact palm_exists_tendsto_of_isKLFunction (L₁ := fun _ ↦ L) (L₂ := fun _ ↦ L) hKL hf hg hfbot
    hgbot hfdom hgdom hΦ (fun _ _ ↦ ⟨_, hLip.lipschitzOnWith⟩) (fun y x x' ↦ hL₁ y x x')
    (fun x y y' ↦ hL₂ x y y') hγ hτ (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ ↦ hγL) (fun _ ↦ hγL) hz hbdd

omit [CompleteSpace H] [CompleteSpace K] in
/-- **Existence of PALM iterates** [BST, Remark 3.1 (i)][BolteSabachTeboulle2014]: for lower
semicontinuous `f`, `g` that are finite somewhere and prox-bounded, `f ≥ a₁ - b₁ ‖·‖²` and
`g ≥ a₂ - b₂ ‖·‖²` with `2 s k b₁ < 1` and `2 t k b₂ < 1`, positive steps `s k`, `t k` and any
`Φ'`, there is a sequence of PALM iterates from every starting point, in finite dimension (through
`ConvexAnalysis.LowerSemicontinuous.exists_isProxAt_const_mul`; [BST] assumes `f`, `g` bounded
below, the case `b₁ = b₂ = 0`). -/
theorem exists_isPALMSeq [ProperSpace H] [ProperSpace K] (hf : LowerSemicontinuous f)
    (hg : LowerSemicontinuous g) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) {a₁ b₁ a₂ b₂ : ℝ}
    (hfa : ∀ x, ((a₁ - b₁ * ‖x‖ ^ 2 : ℝ) : EReal) ≤ f x)
    (hgb : ∀ y, ((a₂ - b₂ * ‖y‖ ^ 2 : ℝ) : EReal) ≤ g y) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k)
    (hsb : ∀ k, 2 * s k * b₁ < 1) (htb : ∀ k, 2 * t k * b₂ < 1)
    (Φ' : WithLp 2 (H × K) → WithLp 2 (H × K)) (z₀ : WithLp 2 (H × K)) :
    ∃ z, z 0 = z₀ ∧ IsPALMSeq f g Φ' s t z := by
  choose P hP using fun k (u : H) ↦ LowerSemicontinuous.exists_isProxAt_const_mul hf hfdom hfa
    (hs k) (hsb k) u
  choose Q hQ using fun k (u : K) ↦ LowerSemicontinuous.exists_isProxAt_const_mul hg hgdom hgb
    (ht k) (htb k) u
  let T : ℕ → WithLp 2 (H × K) → WithLp 2 (H × K) := fun k w ↦
    toLp 2 (P k (w.fst - s k • (Φ' w).fst), Q k (w.snd - t k •
      (Φ' (toLp 2 (P k (w.fst - s k • (Φ' w).fst), w.snd))).snd))
  exact ⟨fun k ↦ Nat.rec z₀ T k, rfl, fun k ↦ ⟨hP _ _, hQ _ _⟩⟩

omit [CompleteSpace H] [CompleteSpace K] in
/-- **Existence of PALM iterates with steps that depend on the iterates**, as in
[BST, Section 3.1][BolteSabachTeboulle2014]: for lower semicontinuous `f`, `g` that are finite
somewhere and bounded below, and positive functions `σ : K → ℝ`, `τ : H → ℝ`, there are PALM
iterates from every starting point with the steps `s k = σ (y k)` and `t k = τ (x (k + 1))`, in
finite dimension. The choice of [BST] is `σ y = 1 / (γ₁ L₁ y)`, `τ x = 1 / (γ₂ L₂ x)`. For steps
given in advance see `ConvexAnalysis.exists_isPALMSeq`. -/
theorem exists_isPALMSeq_of_adaptive [ProperSpace H] [ProperSpace K] (hf : LowerSemicontinuous f)
    (hg : LowerSemicontinuous g) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) {a₁ a₂ : ℝ} (hfa : ∀ x, (a₁ : EReal) ≤ f x)
    (hga : ∀ y, (a₂ : EReal) ≤ g y) {σ : K → ℝ} {τ : H → ℝ} (hσ : ∀ y, 0 < σ y)
    (hτ : ∀ x, 0 < τ x) (Φ' : WithLp 2 (H × K) → WithLp 2 (H × K)) (z₀ : WithLp 2 (H × K)) :
    ∃ z, z 0 = z₀ ∧
      IsPALMSeq f g Φ' (fun k ↦ σ (z k).snd) (fun k ↦ τ (z (k + 1)).fst) z := by
  choose P hP using fun (y : K) (u : H) ↦ LowerSemicontinuous.exists_isProxAt_const_mul
    (b := 0) hf hfdom (by simpa using hfa) (hσ y) (by simp) u
  choose Q hQ using fun (x : H) (u : K) ↦ LowerSemicontinuous.exists_isProxAt_const_mul
    (b := 0) hg hgdom (by simpa using hga) (hτ x) (by simp) u
  let X : WithLp 2 (H × K) → H := fun w ↦ P w.snd (w.fst - σ w.snd • (Φ' w).fst)
  let T : WithLp 2 (H × K) → WithLp 2 (H × K) := fun w ↦
    toLp 2 (X w, Q (X w) (w.snd - τ (X w) • (Φ' (toLp 2 (X w, w.snd))).snd))
  exact ⟨fun k ↦ Nat.rec z₀ (fun _ w ↦ T w) k, rfl, fun k ↦ ⟨hP _ _, hQ _ _⟩⟩

end PALM

/-! ### The proximal gradient method for nonconvex functions -/

section ProxGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → ℝ} {f' : H → H}
  {g : H → EReal} {L : ℝ} {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ} {x : ℕ → H}

/-- The decrease constant of the proximal gradient method is positive. -/
private theorem proxGrad_const_pos (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hγ₁L : γ₁ * L < 1) : 0 < (1 - γ₁ * L) / (2 * γ₁) := by
  have : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  exact div_pos (by linarith) (by positivity)

/-- The iterates of the proximal gradient method lie in `dom g` from the first step on. -/
private theorem proxGrad_lt_top (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ₀ ≤ γ k)
    (hgdom : (effectiveDomain g).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (k : ℕ) : (f (x (k + 1)) : EReal) + g (x (k + 1)) < ⊤ :=
  EReal.add_lt_top (EReal.coe_ne_top _)
    (IsProxAt.lt_top_of_const_mul (hγ₀.trans_le (hγ k)) hgdom (hx k)).ne

/-- **A limit of the proximal gradient method is a fixed point** for one of the steps in
`[γ₀, γ₁]`: `w ∈ prox_{s g} (w - s f' w)` for some `s ∈ [γ₀, γ₁]`, `γ₀ > 0`. Here `g` is lower
semicontinuous and `f'` is any continuous map. For nonconvex `g` this says more than that `w` is a
critical point. If `g` is the indicator of the vectors with at most `k` nonzero entries, such points
are called L-stationary, with `L = 1 / s`; compare
[Beck–Eldar, Definition 2.3 and Theorem 3.1][BeckEldar2013]. -/
theorem proxGrad_exists_isProxAt_of_tendsto (hf' : Continuous f') (hg : LowerSemicontinuous g)
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    {w : H} (hw : Tendsto x atTop (𝓝 w)) :
    ∃ s ∈ Icc γ₀ γ₁, IsProxAt (fun y ↦ (s : EReal) * g y) w (w - s • f' w) := by
  obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hγ
  have hs0 : 0 < s := hγ₀.trans_le hs.1
  refine ⟨s, hs, fun y ↦ ?_⟩
  have h1 := hw.comp hφ.tendsto_atTop
  have h2 := ((tendsto_add_atTop_iff_nat 1).2 hw).comp hφ.tendsto_atTop
  have h3 : Tendsto (fun k ↦ x (φ k) - γ (φ k) • f' (x (φ k))) atTop (𝓝 (w - s • f' w)) :=
    h1.sub (hlim.smul ((hf'.tendsto w).comp h1))
  -- the inequality for every real number below `g w` in place of `g w`
  have key (r : ℝ) (hr : (r : EReal) < g w) :
      ((s * r + ‖w - (w - s • f' w)‖ ^ 2 / 2 : ℝ) : EReal) ≤
        (s : EReal) * g y + ((‖y - (w - s • f' w)‖ ^ 2 / 2 : ℝ) : EReal) := by
    have h4 : ∀ᶠ k in atTop, ((γ (φ k) * r + ‖x (φ k + 1) -
        (x (φ k) - γ (φ k) • f' (x (φ k)))‖ ^ 2 / 2 : ℝ) : EReal) ≤ (γ (φ k) : EReal) * g y +
          ((‖y - (x (φ k) - γ (φ k) • f' (x (φ k)))‖ ^ 2 / 2 : ℝ) : EReal) := by
      filter_upwards [h2.eventually (hg w r hr)] with k hk
      refine le_trans ?_ (hx (φ k) y)
      rw [EReal.coe_add, EReal.coe_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hk.le
        (EReal.coe_nonneg.2 (hγ₀.le.trans (hγ _).1))) le_rfl
    induction hy : g y with
    | top => simp [EReal.coe_mul_top_of_pos hs0]
    | bot =>
      obtain ⟨k, hk⟩ := h4.exists
      rw [hy, EReal.coe_mul_bot_of_pos (hγ₀.trans_le (hγ _).1), EReal.bot_add, le_bot_iff] at hk
      exact absurd hk (EReal.coe_ne_bot _)
    | coe c =>
      simp only [hy, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h4 ⊢
      exact le_of_tendsto_of_tendsto ((hlim.mul_const r).add (((h2.sub h3).norm.pow 2).div_const 2))
        ((hlim.mul_const c).add (((h3.const_sub y).norm.pow 2).div_const 2)) h4
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  have hr : (((z - ‖w - (w - s • f' w)‖ ^ 2 / 2) / s : ℝ) : EReal) < g w := by
    induction hgw : g w with
    | bot => simp [hgw, EReal.coe_mul_bot_of_pos hs0] at hz
    | top => exact EReal.coe_lt_top _
    | coe c =>
      simp only [hgw, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz ⊢
      rw [div_lt_iff₀ hs0]
      linarith
  have h := key _ hr
  rwa [mul_div_cancel₀ _ hs0.ne', sub_add_cancel] at h

variable [CompleteSpace H]

/-- **Sufficient decrease of the proximal gradient method** for nonconvex `g`
[BST, Lemma 3.2][BolteSabachTeboulle2014], [ABS, Section 5.1][AttouchBolteSvaiter2013]: for `f`
with an `L`-Lipschitz gradient `f'`, iterates `x (k + 1) ∈ prox_{γ k g} (x k - γ k f' (x k))` with
`γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`, satisfy
`F (x (k + 1)) + (1 - γ₁ L) / (2 γ₁) ‖x (k + 1) - x k‖² ≤ F (x k)` for `F = f + g`, for every
`g : H → EReal`. The lower bound `γ₀` serves only to make the steps positive. -/
theorem proxGrad_add_mul_norm_sub_sq_le (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (k : ℕ) :
    (f (x (k + 1)) : EReal) + g (x (k + 1)) +
        (((1 - γ₁ * L) / (2 * γ₁) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤
      (f (x k) : EReal) + g (x k) := by
  have hγk := hγ₀.trans_le (hγ k).1
  have hγ₁ : 0 < γ₁ := hγk.trans_le (hγ k).2
  have hb := (hx k).add_coe_add_mul_norm_sub_sq_le hf' hL hγk
  have hc : (1 - γ₁ * L) / (2 * γ₁) ≤ 1 / (2 * γ k) - L / 2 := by
    have : 1 / (2 * γ₁) ≤ 1 / (2 * γ k) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [(hγ k).2])
    have e : (1 - γ₁ * L) / (2 * γ₁) = 1 / (2 * γ₁) - L / 2 := by field_simp
    linarith
  calc (f (x (k + 1)) : EReal) + g (x (k + 1)) +
        (((1 - γ₁ * L) / (2 * γ₁) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal)
      = g (x (k + 1)) + ((f (x (k + 1)) + (1 - γ₁ * L) / (2 * γ₁) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) :
          EReal) := by
        rw [EReal.coe_add]
        abel
    _ ≤ g (x (k + 1)) + ((f (x (k + 1)) + (1 / (2 * γ k) - L / 2) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) :
          EReal) :=
        add_le_add le_rfl (EReal.coe_le_coe_iff.2 (by
          nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x (k + 1) - x k‖)]))
    _ ≤ g (x k) + f (x k) := hb
    _ = (f (x k) : EReal) + g (x k) := add_comm _ _

/-- **Square-summable steps of the proximal gradient method** for nonconvex `g`: with
`γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`, `γ₁ L < 1`, `g` finite somewhere and `F = f + g` bounded below along
the iterates, `∑ ‖x (k + 1) - x k‖² < ∞`. For convex `g` and `γ < 2 / L` this is
`ConvexAnalysis.forwardBackward_summable_norm_sub_sq_of_bddBelow`. -/
theorem proxGrad_summable_norm_sub_sq (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hγ₁L : γ₁ * L < 1) (hgdom : (effectiveDomain g).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    {m : ℝ} (hm : ∀ k, (m : EReal) ≤ (f (x k) : EReal) + g (x k)) :
    Summable fun k ↦ ‖x (k + 1) - x k‖ ^ 2 :=
  summable_norm_sub_sq_of_descent (f := fun y ↦ (f y : EReal) + g y)
    (proxGrad_const_pos hγ₀ hγ hγ₁L) (proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx)
    (proxGrad_lt_top hγ₀ (fun k ↦ (hγ k).1) hgdom hx 0) hm

/-- **Subgradient bound for the proximal gradient method** for nonconvex `g`
[ABS, Section 5.1][AttouchBolteSvaiter2013]: if `g` never takes the value `⊥` and is finite
somewhere and `γ k ≥ γ₀ > 0`, then `w = (x k - x (k + 1)) / γ k + f' (x (k + 1)) - f' (x k)` is a
Fréchet (hence limiting) subgradient of `F = f + g` at `x (k + 1)` with
`‖w‖ ≤ (1 / γ₀ + L) ‖x (k + 1) - x k‖`. -/
theorem proxGrad_exists_hasFrechetSubgradientAt (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ₀ ≤ γ k)
    (hgbot : ∀ y, ⊥ < g y) (hgdom : (effectiveDomain g).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (k : ℕ) :
    ∃ w, HasFrechetSubgradientAt (fun y ↦ (f y : EReal) + g y) w (x (k + 1)) ∧
      ‖w‖ ≤ (γ₀⁻¹ + L) * ‖x (k + 1) - x k‖ := by
  have hγk := hγ₀.trans_le (hγ k)
  have hgx := (hx k).hasFrechetSubgradientAt_const_mul hgdom (hgbot _) hγk
  refine ⟨f' (x (k + 1)) + (γ k)⁻¹ • ((x k - γ k • f' (x k)) - x (k + 1)),
    (HasGradientAt.hasFrechetSubgradientAt (hf' _)).add hgx, ?_⟩
  have e : f' (x (k + 1)) + (γ k)⁻¹ • ((x k - γ k • f' (x k)) - x (k + 1)) =
      (γ k)⁻¹ • (x k - x (k + 1)) + (f' (x (k + 1)) - f' (x k)) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hγk.ne', one_smul]
    abel
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hL _ _))
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγk, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hγ₀ (hγ k)) (norm_nonneg _)

/-- (H2) for the proximal gradient method, from
`ConvexAnalysis.proxGrad_exists_hasFrechetSubgradientAt`. -/
theorem proxGrad_exists_norm_le (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hgbot : ∀ y, ⊥ < g y) (hgdom : (effectiveDomain g).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (k : ℕ) : ∃ W ∈ limitingSubdifferential (fun y ↦ (f y : EReal) + g y) (x (k + 1)),
      ‖W‖ ≤ (γ₀⁻¹ + L) * ‖x (k + 1) - x k‖ := by
  obtain ⟨W, hW, hWb⟩ := proxGrad_exists_hasFrechetSubgradientAt hf' hL hγ₀ (fun k ↦ (hγ k).1)
    hgbot hgdom hx k
  exact ⟨W, hW.mem_limitingSubdifferential, hWb⟩

/-- `F = f + g` is lower semicontinuous where `g` is, for continuous `f`. -/
private theorem proxGrad_lsc (hf' : ∀ x, HasGradientAt f (f' x) x) {w : H}
    (hg : LowerSemicontinuousAt g w) :
    LowerSemicontinuousAt (fun y ↦ (f y : EReal) + g y) w :=
  LowerSemicontinuousAt.add_ereal
    (continuous_coe_real_ereal.continuousAt.comp (hf' w).continuousAt).lowerSemicontinuousAt hg

/-- **The steps of the proximal gradient method tend to `0` near a cluster point**: under the
hypotheses of `ConvexAnalysis.proxGrad_summable_norm_sub_sq` without the lower bound, if `w` is a
cluster point of the iterates, `g` is lower semicontinuous at `w` and `g w > ⊥`, then
`‖x (k + 1) - x k‖ → 0`, in any real Hilbert space. -/
theorem proxGrad_tendsto_norm_sub_of_mapClusterPt (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hγ₁L : γ₁ * L < 1)
    (hgdom : (effectiveDomain g).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    {w : H} (hg : LowerSemicontinuousAt g w) (hgw : ⊥ < g w) (hw : MapClusterPt w atTop x) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hxψ⟩ := hw.tendsto_subseq
  exact (LowerSemicontinuousAt.exists_tendsto_of_descent (proxGrad_lsc hf' hg)
    (EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, hgw⟩) (proxGrad_const_pos hγ₀ hγ hγ₁L)
    (proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx)
    (proxGrad_lt_top hγ₀ (fun k ↦ (hγ k).1) hgdom hx 0) hψ hxψ).choose_spec.2.2.1

/-- **The values of the proximal gradient method converge to the value at a cluster point**
[ABS, Remark 5.2 (a)][AttouchBolteSvaiter2013]: under the hypotheses of
`ConvexAnalysis.proxGrad_add_mul_norm_sub_sq_le` with `γ₁ L < 1` and `g` finite somewhere, if a
subsequence `x (ψ j)` converges to `w`, `g` is lower semicontinuous at `w` and `g w > ⊥`, then
`F (x k) → F w` for the whole sequence, `F = f + g`. -/
theorem proxGrad_tendsto_apply_of_tendsto (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hγ₁L : γ₁ * L < 1)
    (hgdom : (effectiveDomain g).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    {w : H} (hg : LowerSemicontinuousAt g w) (hgw : ⊥ < g w) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hxψ : Tendsto (x ∘ ψ) atTop (𝓝 w)) :
    Tendsto (fun k ↦ (f (x k) : EReal) + g (x k)) atTop (𝓝 ((f w : EReal) + g w)) := by
  set F := fun y ↦ (f y : EReal) + g y with hF
  have hd := proxGrad_tendsto_norm_sub_of_mapClusterPt hf' hL hγ₀ hγ hγ₁L hgdom hx hg hgw
    (MapClusterPt.of_comp hψ.tendsto_atTop hxψ.mapClusterPt)
  have hxψ1 := tendsto_add_one_of_tendsto_norm_sub hd hψ.tendsto_atTop hxψ
  have hf'c : Continuous f' := continuous_of_lipschitz_gradient hL
  have hgx : Tendsto (fun j ↦ g (x (ψ j + 1))) atTop (𝓝 (g w)) :=
    tendsto_apply_of_isProxAt hγ₀ (fun j ↦ (hγ (ψ j)).1) hg hxψ1 hxψ
      ((hf'c.tendsto w).comp hxψ) fun j ↦ hx (ψ j)
  have hF1 : Tendsto (fun j ↦ F (x (ψ j + 1))) atTop (𝓝 (F w)) :=
    (EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).tendsto.comp
      (((continuous_coe_real_ereal.tendsto _).comp (((hf' w).continuousAt).tendsto.comp
        hxψ1)).prodMk_nhds hgx)
  have hψ1 : StrictMono fun j ↦ ψ j + 1 := fun i j hij ↦ Nat.add_lt_add_right (hψ hij) 1
  exact Antitone.tendsto_of_tendsto_comp (antitone_of_descent (f := F)
    (proxGrad_const_pos hγ₀ hγ hγ₁L) (proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx)) hψ1 hF1

/-- **Cluster points of the proximal gradient method are critical points**: under the hypotheses
of `ConvexAnalysis.proxGrad_tendsto_apply_of_tendsto`, with `g` never `⊥`, every cluster point `w`
at which `g` is lower semicontinuous is a critical point of `F = f + g`, in any real Hilbert
space. -/
theorem proxGrad_isCriticalPoint_of_mapClusterPt (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hγ₁L : γ₁ * L < 1)
    (hgbot : ∀ y, ⊥ < g y) (hgdom : (effectiveDomain g).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    {w : H} (hg : LowerSemicontinuousAt g w) (hw : MapClusterPt w atTop x) :
    IsCriticalPoint (fun y ↦ (f y : EReal) + g y) w := by
  obtain ⟨ψ, hψ, hxψ⟩ := hw.tendsto_subseq
  exact isCriticalPoint_of_tendsto_of_descent (proxGrad_const_pos hγ₀ hγ hγ₁L)
    (proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx)
    (proxGrad_exists_norm_le hf' hL hγ₀ hγ hgbot hgdom hx)
    (EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, hgbot w⟩) hψ hxψ
    ((proxGrad_tendsto_apply_of_tendsto hf' hL hγ₀ hγ hγ₁L hgdom hx hg (hgbot w) hψ hxψ).comp
      hψ.tendsto_atTop)

/-- **`F = f + g` is finite and constant on the cluster points of the proximal gradient method**:
under the hypotheses of `ConvexAnalysis.proxGrad_tendsto_apply_of_tendsto`, with `g` lower
semicontinuous and never `⊥` and bounded iterates in finite dimension, the values `F (x k)`
converge to a real number `ℓ`, and `F w = ℓ` at every cluster point `w`. -/
theorem proxGrad_exists_eq_of_mapClusterPt [ProperSpace H]
    (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hγ₁L : γ₁ * L < 1)
    (hg : LowerSemicontinuous g) (hgbot : ∀ y, ⊥ < g y) (hgdom : (effectiveDomain g).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hbdd : Bornology.IsBounded (range x)) :
    ∃ ℓ : ℝ, Tendsto (fun k ↦ (f (x k) : EReal) + g (x k)) atTop (𝓝 (ℓ : EReal)) ∧
      ∀ w, MapClusterPt w atTop x → (f w : EReal) + g w = ℓ :=
  exists_forall_mapClusterPt_eq_of_descent (f := fun y ↦ (f y : EReal) + g y)
    (proxGrad_const_pos hγ₀ hγ hγ₁L) (proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx)
    (proxGrad_lt_top hγ₀ (fun k ↦ (hγ k).1) hgdom hx 0) hbdd
    (fun w _ ↦ EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, hgbot w⟩)
    fun w _ hψ hxψ ↦ (proxGrad_tendsto_apply_of_tendsto hf' hL hγ₀ hγ hγ₁L hgdom hx (hg w)
      (hgbot w) hψ hxψ).comp hψ.tendsto_atTop

/-- **The cluster points of the proximal gradient method form a nonempty compact connected set**,
under the hypotheses of `ConvexAnalysis.proxGrad_exists_eq_of_mapClusterPt`. -/
theorem proxGrad_isConnected_setOf_mapClusterPt [ProperSpace H]
    (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hγ₁L : γ₁ * L < 1)
    (hg : LowerSemicontinuous g) (hgbot : ∀ y, ⊥ < g y) (hgdom : (effectiveDomain g).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hbdd : Bornology.IsBounded (range x)) : IsConnected {w | MapClusterPt w atTop x} := by
  obtain ⟨w, hw⟩ := nonempty_setOf_mapClusterPt hbdd
  refine isConnected_setOf_mapClusterPt hbdd ?_
  simpa [dist_eq_norm] using proxGrad_tendsto_norm_sub_of_mapClusterPt hf' hL hγ₀ hγ hγ₁L hgdom
    hx (hg w) (hgbot w) hw

/-- **Convergence of the proximal gradient method for nonconvex functions**
[ABS, Theorem 5.1 and Remark 5.2 (a)][AttouchBolteSvaiter2013],
[BST, Proposition 3.1][BolteSabachTeboulle2014]: let `f : H → ℝ` have an `L`-Lipschitz gradient
`f'`, let `g : H → EReal` be lower semicontinuous, finite somewhere and never `⊥` (convexity is
not needed), and let `F = f + g` be a KL function. Bounded iterates
`x (k + 1) ∈ prox_{γ k g} (x k - γ k f' (x k))` with `γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`, `γ₁ L < 1`, have
finite length and converge to a critical point of `F`, in finite dimension. [ABS] assumes moreover
`F` bounded below and, for the inexact method, `g` continuous on its domain; [BST] assumes `g`
bounded below and states the step condition as `1 / γ k > L`, of which `γ₁ L < 1` is the uniform
form the proof needs. This complements `ConvexAnalysis.forwardBackward_tendsto_sub_of_bddBelow`
(convex `g`, `γ L < 2`, no KL property and no boundedness: `x (k + 1) - x k → 0`): for nonconvex
`g`, with `γ₁ L < 1`, a KL function `F` and bounded iterates, the iterates converge. -/
theorem proxGrad_exists_tendsto_of_isKLFunction [ProperSpace H]
    (hKL : IsKLFunction fun y ↦ (f y : EReal) + g y) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : LowerSemicontinuous g)
    (hgbot : ∀ y, ⊥ < g y) (hgdom : (effectiveDomain g).Nonempty) (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hbdd : Bornology.IsBounded (range x)) :
    ∃ w, IsCriticalPoint (fun y ↦ (f y : EReal) + g y) w ∧ Tendsto x atTop (𝓝 w) ∧
      Summable fun k ↦ ‖x (k + 1) - x k‖ :=
  hKL.exists_tendsto_of_descent (proxGrad_const_pos hγ₀ hγ hγ₁L)
    (proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx)
    (proxGrad_exists_norm_le hf' hL hγ₀ hγ hgbot hgdom hx)
    (fun y ↦ EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, hgbot y⟩) hbdd
    fun w _ hψ hxψ ↦ (proxGrad_tendsto_apply_of_tendsto hf' hL hγ₀ hγ hγ₁L hgdom hx (hg w)
      (hgbot w) hψ hxψ).comp hψ.tendsto_atTop

omit [CompleteSpace H] in
/-- Let `w` be a cluster point of iterates `x (k + 1) ∈ prox_{γ k g} (x k - γ k f' (x k))`,
`γ k > 0`, at which `g` is lower semicontinuous and `f + g` has a limiting subgradient. Then `g`
never takes the value `⊥` and is finite somewhere. -/
theorem proxGrad_finite_of_mapClusterPt {w : H} (hγ : ∀ k, 0 < γ k)
    (hg : LowerSemicontinuousAt g w)
    (hF : (limitingSubdifferential (fun y ↦ (f y : EReal) + g y) w).Nonempty)
    (hw : MapClusterPt w atTop x)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k))) :
    (∀ y, ⊥ < g y) ∧ (effectiveDomain g).Nonempty := by
  obtain ⟨u, hu⟩ := hF
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu
  have hbot : ⊥ < (f w : EReal) + g w := by rw [hr]; exact EReal.bot_lt_coe r
  have htop : (f w : EReal) + g w ≠ ⊤ := by rw [hr]; exact EReal.coe_ne_top r
  have hgw := (EReal.bot_lt_add_iff.1 hbot).2
  exact ⟨forall_bot_lt_of_isProxAt_succ hγ hg hgw hw hx,
    w, ((EReal.add_ne_top_iff_ne_top₂ (EReal.coe_ne_bot _) hgw.ne').1 htop).2.lt_top⟩

/-- **Convergence of the proximal gradient method at a KL cluster point**: under the hypotheses of
`ConvexAnalysis.proxGrad_exists_tendsto_of_isKLFunction` on `f`, `g` and the steps, if a
subsequence of the iterates converges to `w`, `g` is lower semicontinuous at `w` and `F = f + g`
has the Kurdyka–Łojasiewicz property at `w`, then the iterates have finite length and converge to
`w`, which is critical, in any real Hilbert space. That `g` is finite somewhere and never takes the
value `⊥` follows from the KL property at `w` and the steps
(`ConvexAnalysis.proxGrad_finite_of_mapClusterPt`). -/
theorem proxGrad_tendsto_of_hasKLPropertyAt {w : H}
    (hKL : HasKLPropertyAt (fun y ↦ (f y : EReal) + g y) w) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : LowerSemicontinuousAt g w)
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hxψ : Tendsto (x ∘ ψ) atTop (𝓝 w)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 w) ∧
      IsCriticalPoint (fun y ↦ (f y : EReal) + g y) w := by
  obtain ⟨hgbot, hgdom⟩ := proxGrad_finite_of_mapClusterPt (fun k ↦ hγ₀.trans_le (hγ k).1) hg
    hKL.1 (.of_comp hψ.tendsto_atTop hxψ.mapClusterPt) hx
  have ha := proxGrad_const_pos hγ₀ hγ hγ₁L
  have h1 := proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx
  have h2 := proxGrad_exists_norm_le hf' hL hγ₀ hγ hgbot hgdom hx
  have h3 := (proxGrad_tendsto_apply_of_tendsto hf' hL hγ₀ hγ hγ₁L hgdom hx hg (hgbot w) hψ
    hxψ).comp hψ.tendsto_atTop
  exact ⟨hKL.summable_norm_sub_of_descent ha h1 h2 ⟨ψ, hψ, hxψ, h3⟩,
    hKL.tendsto_of_descent ha h1 h2 ⟨ψ, hψ, hxψ, h3⟩,
    hKL.isCriticalPoint_of_descent ha h1 h2 ⟨ψ, hψ, hxψ, h3⟩⟩

omit [CompleteSpace H] in
/-- **Existence of proximal gradient iterates** for nonconvex `g`: for lower semicontinuous `g`
that is finite somewhere and prox-bounded, `g ≥ a - b ‖·‖²` with `2 γ k b < 1`, positive steps
`γ k` and any `f'`, there is a sequence `x (k + 1) ∈ prox_{γ k g} (x k - γ k f' (x k))` from every
starting point, in finite dimension. -/
theorem exists_proxGrad_seq [ProperSpace H] (hg : LowerSemicontinuous g)
    (hgdom : (effectiveDomain g).Nonempty) {a b : ℝ}
    (hga : ∀ y, ((a - b * ‖y‖ ^ 2 : ℝ) : EReal) ≤ g y) (hγ : ∀ k, 0 < γ k)
    (hγb : ∀ k, 2 * γ k * b < 1) (f' : H → H) (x₀ : H) :
    ∃ x : ℕ → H, x 0 = x₀ ∧
      ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)) := by
  choose P hP using fun k (u : H) ↦ LowerSemicontinuous.exists_isProxAt_const_mul hg hgdom hga
    (hγ k) (hγb k) u
  exact ⟨fun k ↦ Nat.rec x₀ (fun k y ↦ P k (y - γ k • f' y)) k, rfl, fun k ↦ hP _ _⟩

/-- **Existence of projected gradient iterates** on a nonempty closed set, convex or not, from every
start, for all steps and any `f'`. -/
theorem exists_projectedGradient_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {C : Set E} (hCc : IsClosed C) (hC : C.Nonempty) (γ : ℕ → ℝ) (f' : E → E)
    (x₀ : E) : ∃ x : ℕ → E, x 0 = x₀ ∧ ∀ k, x (k + 1) ∈ C ∧ ∀ y ∈ C,
      ‖x (k + 1) - (x k - γ k • f' (x k))‖ ≤ ‖y - (x k - γ k • f' (x k))‖ := by
  have h (v : E) : ∃ z ∈ C, ∀ y ∈ C, ‖z - v‖ ≤ ‖y - v‖ := by
    obtain ⟨z, hz, h⟩ := hCc.exists_infDist_eq_dist hC v
    refine ⟨z, hz, fun y hy ↦ ?_⟩
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z, dist_comm y, ← h]
    exact Metric.infDist_le_dist_of_mem hy
  choose P hP hP' using h
  exact ⟨fun k ↦ Nat.rec x₀ (fun k y ↦ P (y - γ k • f' y)) k, rfl, fun k ↦ ⟨hP _, hP' _⟩⟩

end ProxGrad

end ConvexAnalysis
