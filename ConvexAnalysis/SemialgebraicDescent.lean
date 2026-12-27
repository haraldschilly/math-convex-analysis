/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.SemialgebraicKL
public import ConvexAnalysis.KLRates

/-!
# The proximal gradient method and PALM for semialgebraic problems

The convergence theorems for nonconvex descent methods assume the Kurdyka–Łojasiewicz property, and
the rates assume an exponent. Semialgebraic functions have both (`SemialgebraicKL.lean`). Here the
theorems for the proximal gradient method, the projected gradient method and PALM are stated with
semialgebraic data: bounded iterates converge to a critical point, they have finite length, and the
values and the iterates converge at least at a polynomial rate `O(k ^ (-p))` with some `p > 0`. No
number `p` is given, as the theorem on semialgebraic functions gives no exponent.

**Boundedness of the iterates is a hypothesis.** It holds if the objective has bounded sublevel sets
(`ConvexAnalysis.proxGrad_isBounded_range`, `ConvexAnalysis.projectedGradient_isBounded_range`,
`ConvexAnalysis.palm_isBounded_range`), and this follows from the data in
`ConvexAnalysis.isBounded_setOf_add_le`. For sparse least squares
problems it is not needed (`SparseLeastSquares.lean`).

## Main statements

* `ConvexAnalysis.IsDescentSeqTo.exists_hasKLExponentAt_of_isSemialgebraicEReal`: **descent
  sequences of a semialgebraic function** with a cluster point converge to it, with a polynomial
  rate.
* `ConvexAnalysis.proxGrad_exists_tendsto_of_isSemialgebraic`: **the proximal gradient method**.
* `ConvexAnalysis.projectedGradient_exists_tendsto_of_isSemialgebraic`: **the projected gradient
  method** on closed semialgebraic sets, for example sets of sparse vectors or of matrices of
  bounded rank (`ConvexAnalysis.isSemialgebraic_setOf_rank_le`,
  `ConvexAnalysis.isClosed_setOf_rank_le`). Iterates exist from every start,
  `ConvexAnalysis.exists_projectedGradient_seq`.
* `ConvexAnalysis.palm_exists_tendsto_of_isSemialgebraic`: **PALM**.
* `ConvexAnalysis.exists_palm_forall_not_isBounded_range`: bounded sublevel sets of `f` and `g`
  alone do not make the iterates of PALM bounded, against a remark in the literature.

## Implementation notes

The theorems assume `ConvexAnalysis.IsSemialgebraicFun` for the smooth part and
`ConvexAnalysis.IsSemialgebraicEReal` for the nonsmooth parts, which `fun_prop` and `semialg` prove
in concrete cases. The existence of iterates is `ConvexAnalysis.exists_proxGrad_seq`,
`ConvexAnalysis.exists_projectedGradient_seq` and `ConvexAnalysis.exists_isPALMSeq_of_adaptive`.

**A remark of Bolte, Sabach and Teboulle.** [BST, Remark 3.4 (i)][BolteSabachTeboulle2014] says that
the iterates of PALM are bounded when `f` and `g` have bounded level sets. The values of
`Ψ = f + g + Φ` decrease, but `f` and `g` can grow along the iterates if `Φ` tends to `-∞`. The
example is `f x = x² / 2`, `g y = y² / 2`, `Φ (x, y) = √(1 + x²) - x - x² / 2 + y² / 2`, for which
`Ψ (x, y) = √(1 + x²) - x + y² > 0` has no critical point. All of
[BST, Assumptions A and B][BolteSabachTeboulle2014] hold. With `Φ` bounded below the remark is
right (`ConvexAnalysis.isBounded_setOf_add_le`), as for the coupling `‖X Y - M‖² / 2` of matrix
factorization. The earlier [ABRS, Remark 5 (a)][AttouchBolteRedontSoubeyran2010] on alternating
minimization has nonnegative couplings only: `‖x - y‖² / 2` with one of `f`, `g` having compact
sublevel sets, or a convex problem with a minimizer.

PaperLib (commit a83cc06) has the abstract convergence theorem for bounded descent sequences of a
KL function (`ProximalAlternating/Basic.lean`, with variants in `BlockSurrogate/KLDescent.lean` and
`BlockCoordinateDescentExt.lean`) and the KL property of semialgebraic functions. For the proximal
gradient method with a nonconvex term it has the decrease, the subgradient bound, summable squares
of the steps and a complexity bound for stationarity
(`Optimization/FirstOrder/NonconvexProximalGradient.lean`); we did not find there the convergence of
its iterates or a theorem on PALM. Mathlib has none of this, see `PALM.lean`. Nothing is adapted.

## References

* [H. Attouch, J. Bolte, P. Redont, A. Soubeyran, *Proximal alternating minimization and projection
  methods for nonconvex problems: an approach based on the Kurdyka–Łojasiewicz
  inequality*][AttouchBolteRedontSoubeyran2010], Math. Oper. Res. 35 (2010), 438–457.
* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 5.
* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex and
  nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494, Section 3.

## Tags

semialgebraic optimization, proximal gradient method, projected gradient method, PALM, convergence
rate, nonconvex optimization
-/

@[expose] public section

open Set Filter Topology Asymptotics WithLp
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

section Descent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {F : H → EReal} {x : ℕ → H}

/-- **Descent sequences of a semialgebraic function.** Let `x` satisfy the conditions (H1)–(H3) of
Attouch, Bolte and Svaiter for `F` at a cluster point `w`. If `F` is semialgebraic, then `w` is
critical, `x` converges to `w` with finite length, `F` has a KL exponent `θ ∈ [0, 1)` at `w`, and
the values and the iterates converge at least at a rate `O(k ^ (-p))` for some `p > 0`. With a
known `θ`, `ConvexAnalysis.IsDescentSeqTo.rates` gives the regime. -/
theorem IsDescentSeqTo.exists_hasKLExponentAt_of_isSemialgebraicEReal [FiniteDimensional ℝ H]
    {a b : ℝ} {w : H} (h : IsDescentSeqTo F a b x w) (hF : IsSemialgebraicEReal F)
    (hw : ⊥ < F w) :
    IsCriticalPoint F w ∧ Tendsto x atTop (𝓝 w) ∧ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      (∃ θ ∈ Ico (0 : ℝ) 1, HasKLExponentAt F w θ) ∧ ∃ p : ℝ, 0 < p ∧
        (fun k ↦ (F (x k)).toReal - (F w).toReal) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
        (fun k ↦ ‖x k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  obtain ⟨ψ, hψ, hxψ, hFψ⟩ := h.exists_subseq
  have hc := isCriticalPoint_of_tendsto_of_descent h.pos_left h.add_mul_norm_sq_le
    h.exists_norm_le hw hψ hxψ hFψ
  obtain ⟨θ, hθ, hKL⟩ := hF.exists_hasKLExponentAt ⟨0, hc⟩
  obtain ⟨hs, hx⟩ := h.summable_and_tendsto (hKL.hasKLPropertyAt hθ.1 hθ.2)
  exact ⟨hc, hx, hs, ⟨θ, hθ, hKL⟩, h.exists_isBigO_rpow hKL hθ.2⟩

omit [InnerProductSpace ℝ H] in
/-- A sequence along which `F` does not increase is bounded if `F` has bounded sublevel sets and
`F (x 1)` is finite; the value at the start may be infinite. -/
theorem isBounded_range_of_antitone (hF : ∀ k, F (x (k + 1)) ≤ F (x k)) (h1 : F (x 1) < ⊤)
    (hb : ∀ c : ℝ, Bornology.IsBounded {y | F y ≤ c}) : Bornology.IsBounded (range x) := by
  obtain ⟨c, hc, -⟩ := EReal.lt_iff_exists_real_btwn.1 h1
  refine ((hb c).union (Bornology.isBounded_singleton (x := x 0))).subset ?_
  rintro _ ⟨k, rfl⟩
  cases k with
  | zero => exact .inr rfl
  | succ k =>
    exact .inl ((antitone_nat_of_succ_le (f := fun k ↦ F (x k)) hF (Nat.le_add_left 1 k)).trans
      hc.le)

end Descent

section ProxGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → ℝ} {f' : H → H} {g : H → EReal} {L γ₀ γ₁ : ℝ} {γ : ℕ → ℝ} {x : ℕ → H}

/-- **The proximal gradient method for semialgebraic problems**
[ABS, Theorem 5.1 and Remark 5.2 (a)][AttouchBolteSvaiter2013], with a rate. Let `f` be
semialgebraic with an `L`-Lipschitz gradient, `g` semialgebraic, lower semicontinuous and proper,
neither of them convex, and `γ k ∈ [γ₀, γ₁]` with `γ₀ > 0`, `γ₁ L < 1`. Then every **bounded**
sequence of iterates converges to a critical point of `f + g`, with finite length and at least at a
polynomial rate. For boundedness see `ConvexAnalysis.proxGrad_isBounded_range`, for the existence of
iterates `ConvexAnalysis.exists_proxGrad_seq`. -/
theorem proxGrad_exists_tendsto_of_isSemialgebraic (hf : IsSemialgebraicFun f)
    (hg : IsSemialgebraicEReal g) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hglsc : LowerSemicontinuous g)
    (hgbot : ∀ y, ⊥ < g y) (hgdom : (effectiveDomain g).Nonempty) (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hbdd : Bornology.IsBounded (range x)) :
    ∃ w, IsCriticalPoint (fun y ↦ (f y : EReal) + g y) w ∧ Tendsto x atTop (𝓝 w) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      (∃ θ ∈ Ico (0 : ℝ) 1, HasKLExponentAt (fun y ↦ (f y : EReal) + g y) w θ) ∧
      ∃ p : ℝ, 0 < p ∧
        (fun k ↦ ((f (x k) : EReal) + g (x k)).toReal - ((f w : EReal) + g w).toReal)
          =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
        (fun k ↦ ‖x k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  obtain ⟨w, hw⟩ := nonempty_setOf_mapClusterPt hbdd
  -- a negative Lipschitz constant can be replaced by `0`
  have hL' : γ₁ * max L 0 < 1 := by
    rw [mul_max_of_nonneg _ _ hγ₁.le, mul_zero]
    exact max_lt hγ₁L one_pos
  exact ⟨w, (proxGrad_isDescentSeqTo hf' (le_max_right L 0) (fun x y ↦ (hL x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))) (hglsc w) (hgbot w) hgdom hγ₀
    hγ hL' hx hw).exists_hasKLExponentAt_of_isSemialgebraicEReal (by fun_prop)
    (EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, hgbot w⟩)⟩

omit [FiniteDimensional ℝ H] in
/-- The iterates of the proximal gradient method are bounded if `f + g` has bounded sublevel sets
and `γ₁ L ≤ 1`. -/
theorem proxGrad_isBounded_range [CompleteSpace H] (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hgdom : (effectiveDomain g).Nonempty)
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L ≤ 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hb : ∀ c : ℝ, Bornology.IsBounded {y | (f y : EReal) + g y ≤ c}) :
    Bornology.IsBounded (range x) := by
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  refine isBounded_range_of_antitone (F := fun y ↦ (f y : EReal) + g y) (fun k ↦ ?_)
    (EReal.add_lt_top (EReal.coe_ne_top _)
      (IsProxAt.lt_top_of_const_mul (hγ₀.trans_le (hγ 0).1) hgdom (hx 0)).ne) hb
  refine le_trans ?_ (proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx k)
  refine le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg (div_nonneg ?_ ?_) (sq_nonneg _)))
    <;> linarith

omit [FiniteDimensional ℝ H] in
/-- A projected gradient step is a proximal gradient step for the indicator function. -/
private theorem isProxAt_convexIndicator_of_projectedGradient {C : Set H} (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ₀ ≤ γ k) (hx : ∀ k, x (k + 1) ∈ C ∧ ∀ y ∈ C,
      ‖x (k + 1) - (x k - γ k • f' (x k))‖ ≤ ‖y - (x k - γ k • f' (x k))‖) (k : ℕ) :
    IsProxAt (fun y ↦ (γ k : EReal) * convexIndicator C y) (x (k + 1))
      (x k - γ k • f' (x k)) := fun y ↦ by
  by_cases hy : y ∈ C
  · simp only [convexIndicator_of_mem hy, convexIndicator_of_mem (hx k).1, mul_zero, zero_add]
    have := (hx k).2 y hy
    exact EReal.coe_le_coe_iff.2 (by gcongr)
  · beta_reduce
    rw [convexIndicator_of_notMem hy, EReal.coe_mul_top_of_pos (hγ₀.trans_le (hγ k)),
      EReal.top_add_coe]
    exact le_top

/-- The iterates of the projected gradient method are bounded if `f` has bounded sublevel sets in
`C`. The set `C` need not be closed, convex or semialgebraic. -/
theorem projectedGradient_isBounded_range {C : Set H} (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L ≤ 1)
    (hx : ∀ k, x (k + 1) ∈ C ∧ ∀ y ∈ C,
      ‖x (k + 1) - (x k - γ k • f' (x k))‖ ≤ ‖y - (x k - γ k • f' (x k))‖)
    (hb : ∀ c : ℝ, Bornology.IsBounded {y ∈ C | f y ≤ c}) : Bornology.IsBounded (range x) := by
  refine proxGrad_isBounded_range (g := convexIndicator C) hf' hL ⟨x 1, by simp [(hx 0).1]⟩ hγ₀ hγ
    hγ₁L (isProxAt_convexIndicator_of_projectedGradient hγ₀ (fun k ↦ (hγ k).1) hx) fun c ↦
      (hb c).subset fun y hy ↦ ?_
  have hy : (f y : EReal) + convexIndicator C y ≤ c := hy
  by_cases hyC : y ∈ C
  · rw [convexIndicator_of_mem hyC, add_zero, EReal.coe_le_coe_iff] at hy
    exact ⟨hyC, hy⟩
  · simp [convexIndicator_of_notMem hyC] at hy

/-- **The projected gradient method on a closed semialgebraic set**
[ABS, Theorem 5.3][AttouchBolteSvaiter2013], for semialgebraic data and with a rate. The set `C`
need not be convex, `x (k + 1)` is any point of `C` nearest to `x k - γ k ∇f (x k)`, and the start
need not lie in `C`. Bounded iterates converge to a point of `C` that is critical for `f + ι_C`. For
boundedness see `ConvexAnalysis.projectedGradient_isBounded_range`, for the existence of iterates
`ConvexAnalysis.exists_projectedGradient_seq`. -/
theorem projectedGradient_exists_tendsto_of_isSemialgebraic (hf : IsSemialgebraicFun f) {C : Set H}
    (hC : IsSemialgebraic C) (hCc : IsClosed C) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L < 1)
    (hx : ∀ k, x (k + 1) ∈ C ∧ ∀ y ∈ C,
      ‖x (k + 1) - (x k - γ k • f' (x k))‖ ≤ ‖y - (x k - γ k • f' (x k))‖)
    (hbdd : Bornology.IsBounded (range x)) :
    ∃ w ∈ C, IsCriticalPoint (fun y ↦ (f y : EReal) + convexIndicator C y) w ∧
      Tendsto x atTop (𝓝 w) ∧ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      (∃ θ ∈ Ico (0 : ℝ) 1, HasKLExponentAt (fun y ↦ (f y : EReal) + convexIndicator C y) w θ) ∧
      ∃ p : ℝ, 0 < p ∧ (fun k ↦ f (x k) - f w) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
        (fun k ↦ ‖x k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  have hprox := isProxAt_convexIndicator_of_projectedGradient hγ₀ (fun k ↦ (hγ k).1) hx
  obtain ⟨w, h1, h2, h3, h4, p, hp, h5, h6⟩ := proxGrad_exists_tendsto_of_isSemialgebraic hf
    (isSemialgebraicEReal_convexIndicator_iff.2 hC) hf' hL
    (lowerSemicontinuous_convexIndicator_iff.2 hCc)
    (fun y ↦ (convexIndicator_ne_bot C y).bot_lt) ⟨x 1, by simp [(hx 0).1]⟩ hγ₀ hγ hγ₁L hprox hbdd
  have hw : w ∈ C := hCc.mem_of_tendsto h2 ((eventually_ge_atTop 1).mono fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact (hx j).1)
  refine ⟨w, hw, h1, h2, h3, h4, p, hp, h5.congr' ?_ .rfl, h6⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [convexIndicator_of_mem hw, convexIndicator_of_mem (hx j).1]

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

section PALM

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] {f : H → EReal} {g : K → EReal}
  {Φ : WithLp 2 (H × K) → ℝ} {Φ' : WithLp 2 (H × K) → WithLp 2 (H × K)} {s t : ℕ → ℝ}
  {z : ℕ → WithLp 2 (H × K)} {L₁ : K → ℝ} {L₂ : H → ℝ} {γ τ₀ τ₁ : ℝ}

/-- **PALM for semialgebraic problems** [BST, Theorem 3.1][BolteSabachTeboulle2014], with the rate
of [BST, Remark 3.4 (ii)][BolteSabachTeboulle2014]. For semialgebraic `f`, `g`, `Φ` with the
hypotheses of `ConvexAnalysis.palm_exists_tendsto_of_isKLFunction` on the data and the steps, every
**bounded** sequence of PALM iterates converges to a critical point of `f x + g y + Φ (x, y)`, with
finite length and at least at a polynomial rate. For boundedness see
`ConvexAnalysis.palm_isBounded_range`, for the existence of iterates
`ConvexAnalysis.exists_isPALMSeq_of_adaptive`. -/
theorem palm_exists_tendsto_of_isSemialgebraic [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]
    (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) (hΦs : IsSemialgebraicFun Φ)
    (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g) (hfbot : ∀ x, ⊥ < f x)
    (hgbot : ∀ y, ⊥ < g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w)
    (hΦ' : ∀ S, Bornology.IsBounded S → ∃ M, LipschitzOnWith M Φ' S)
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hz : IsPALMSeq f g Φ' s t z)
    (hbdd : Bornology.IsBounded (range z)) :
    ∃ w, IsCriticalPoint (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w ∧
      Tendsto z atTop (𝓝 w) ∧ Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      (∃ θ ∈ Ico (0 : ℝ) 1,
        HasKLExponentAt (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w θ) ∧
      ∃ p : ℝ, 0 < p ∧
        (fun k ↦ (f (z k).fst + g (z k).snd + Φ (z k)).toReal -
          (f w.fst + g w.snd + Φ w).toReal) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
        (fun k ↦ ‖z k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  obtain ⟨w, hw⟩ := nonempty_setOf_mapClusterPt hbdd
  obtain ⟨M, hM⟩ := hΦ' _ hbdd
  exact ⟨w, (palm_isDescentSeqTo (hflsc _) (hglsc _) (hfbot _) (hgbot _) hfdom hgdom hΦ
    (continuous_of_lipschitzOnWith_isBounded hΦ') hM hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz
    hw).exists_hasKLExponentAt_of_isSemialgebraicEReal (by fun_prop) (EReal.bot_lt_add_iff.2
      ⟨EReal.bot_lt_add_iff.2 ⟨hfbot _, hgbot _⟩, EReal.bot_lt_coe _⟩)⟩

/-- The iterates of PALM are bounded if `Ψ (x, y) = f x + g y + Φ (x, y)` has bounded sublevel sets
(compare [BST, Remark 3.4 (i)][BolteSabachTeboulle2014]). Bounds on the steps are not needed. -/
theorem palm_isBounded_range [CompleteSpace H] [CompleteSpace K]
    (hfdom : (effectiveDomain f).Nonempty) (hgdom : (effectiveDomain g).Nonempty)
    (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w)
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    (hγ : 1 ≤ γ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k)
    (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hz : IsPALMSeq f g Φ' s t z)
    (hb : ∀ c : ℝ, Bornology.IsBounded {v : WithLp 2 (H × K) | f v.fst + g v.snd + Φ v ≤ c}) :
    Bornology.IsBounded (range z) := by
  refine isBounded_range_of_antitone (F := fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v)
    (fun k ↦ ?_) (palm_lt_top hfdom hgdom hs ht hz 0) hb
  refine le_trans ?_ (palm_add_mul_norm_sub_sq_le_of_step hΦ hL₁ hL₂ hγ (hs k) (ht k)
    (le_max_left _ _) (le_max_right _ _) (hsL k) (htL k) hz)
  have h1 : γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ
  have h2 : 0 < max (s k) (t k) := lt_max_of_lt_left (hs k)
  exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg (div_nonneg (by linarith)
    (by positivity)) (sq_nonneg _)))

/-- Real summands of a bounded sum move to the other side. -/
private theorem le_coe_sub_sub_of_add_le {u : EReal} {p q c : ℝ} (h : u + p + q ≤ (c : EReal)) :
    u ≤ ((c - p - q : ℝ) : EReal) := by
  induction u with
  | bot => exact bot_le
  | top => simp at h
  | coe r => norm_cast at h ⊢; linarith

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] in
/-- If `f`, `g` and `Φ` are bounded below and `f`, `g` have bounded sublevel sets, then so has
`f x + g y + Φ (x, y)` (corrected form of [BST, Remark 3.4 (i)][BolteSabachTeboulle2014]). The
bound for `Φ` cannot be dropped (`ConvexAnalysis.exists_palm_forall_not_isBounded_range`). -/
theorem isBounded_setOf_add_le {a₁ a₂ m : ℝ} (hfa : ∀ x, (a₁ : EReal) ≤ f x)
    (hga : ∀ y, (a₂ : EReal) ≤ g y) (hm : ∀ v, m ≤ Φ v)
    (hf : ∀ c : ℝ, Bornology.IsBounded {x | f x ≤ c})
    (hg : ∀ c : ℝ, Bornology.IsBounded {y | g y ≤ c}) (c : ℝ) :
    Bornology.IsBounded {v : WithLp 2 (H × K) | f v.fst + g v.snd + Φ v ≤ c} := by
  obtain ⟨R₁, h1⟩ := (hf (c - a₂ - m)).exists_norm_le
  obtain ⟨R₂, h2⟩ := (hg (c - a₁ - m)).exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨√(R₁ ^ 2 + R₂ ^ 2), fun v hv ↦ ?_⟩
  have h3 : f v.fst + g v.snd + (m : EReal) ≤ c :=
    (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (hm v))).trans hv
  have h4 : f v.fst ≤ ((c - a₂ - m : ℝ) : EReal) := le_coe_sub_sub_of_add_le
    ((add_le_add (add_le_add le_rfl (hga v.snd)) le_rfl).trans h3)
  have h5 : g v.snd ≤ ((c - a₁ - m : ℝ) : EReal) := le_coe_sub_sub_of_add_le (by
    rw [add_comm (g v.snd)]
    exact (add_le_add (add_le_add (hfa v.fst) le_rfl) le_rfl).trans h3)
  refine Real.le_sqrt_of_sq_le ?_
  rw [prod_norm_sq_eq_of_L2]
  gcongr
  · exact h1 _ h4
  · exact h2 _ h5

end PALM

/-- **Unbounded iterates of PALM although `f` and `g` have bounded sublevel sets** (counterexample
to [BST, Remark 3.4 (i)][BolteSabachTeboulle2014]). There are nonnegative continuous semialgebraic
`f`, `g` with bounded sublevel sets and a semialgebraic `Φ` with a `1`-Lipschitz gradient such that
`f x + g y + Φ (x, y) ≥ 0`, and for every constant step `τ ∈ (0, 1)` PALM has iterates from every
start and all of them are unbounded. The least Lipschitz constant of both partial gradients of `Φ`
is `1`, at every point, so the bounds on the block moduli in
[BST, Assumption B (iii)][BolteSabachTeboulle2014] hold for the least moduli as well. -/
theorem exists_palm_forall_not_isBounded_range :
    ∃ (f g : ℝ → ℝ) (Φ : WithLp 2 (ℝ × ℝ) → ℝ) (Φ' : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)),
      (IsSemialgebraicFun f ∧ IsSemialgebraicFun g ∧ IsSemialgebraicFun Φ) ∧
      (Continuous f ∧ Continuous g) ∧
      ((∀ x, 0 ≤ f x) ∧ (∀ y, 0 ≤ g y) ∧ ∀ v, 0 ≤ f v.fst + g v.snd + Φ v) ∧
      ((∀ c, Bornology.IsBounded {x | f x ≤ c}) ∧ ∀ c, Bornology.IsBounded {y | g y ≤ c}) ∧
      (∀ v, HasGradientAt Φ (Φ' v) v) ∧ (∀ v w, ‖Φ' v - Φ' w‖ ≤ ‖v - w‖) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1,
        (∀ z₀, ∃ z, z 0 = z₀ ∧ IsPALMSeq (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) Φ'
          (fun _ ↦ τ) (fun _ ↦ τ) z) ∧
        ∀ z, IsPALMSeq (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) Φ' (fun _ ↦ τ) (fun _ ↦ τ)
          z → ¬ Bornology.IsBounded (range z) := by
  let h : ℝ → ℝ := fun x ↦ x / √(1 + x ^ 2)
  have hs (x : ℝ) : 0 < √(1 + x ^ 2) := by positivity
  have hsq (x : ℝ) : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ √(1 + x ^ 2)) (h x) x := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    convert h1.sqrt (by positivity) using 1
    simp only [h]
    field_simp
  have hh (x : ℝ) : HasDerivAt h (1 / √(1 + x ^ 2) ^ 3) x := by
    refine HasDerivAt.congr_deriv ((hasDerivAt_id x).div (hd x) (hs x).ne') ?_
    have h1 := (hs x).ne'
    have h2 := hsq x
    simp only [h, id]
    field_simp
    rw [h2]
    ring
  have hmono : Monotone h := monotone_of_hasDerivAt_nonneg hh fun x ↦ by positivity
  have hmono' : Monotone fun x ↦ x - h x := monotone_of_hasDerivAt_nonneg
    (fun x ↦ (hasDerivAt_id x).sub (hh x)) fun x ↦ by
      have h1 : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])
      have h2 : 1 ≤ √(1 + x ^ 2) ^ 3 := one_le_pow₀ h1
      simpa using (inv_le_one_of_one_le₀ h2)
  have hlip (x y : ℝ) : |(h x - x) - (h y - y)| ≤ |x - y| := by
    rcases le_total x y with hxy | hxy
    · have h1 := hmono hxy
      have h2 := hmono' hxy
      simp only at h2
      rw [abs_le, abs_of_nonpos (by linarith : x - y ≤ 0)]
      constructor <;> linarith
    · have h1 := hmono hxy
      have h2 := hmono' hxy
      simp only at h2
      rw [abs_le, abs_of_nonneg (by linarith : 0 ≤ x - y)]
      constructor <;> linarith
  have hlt (x : ℝ) : h x < 1 := by
    rw [div_lt_one (hs x)]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hpos (x : ℝ) : 0 ≤ √(1 + x ^ 2) - x :=
    sub_nonneg.2 (Real.le_sqrt_of_sq_le (by linarith))
  let Φ : WithLp 2 (ℝ × ℝ) → ℝ := fun v ↦ √(1 + v.fst ^ 2) - v.fst - v.fst ^ 2 / 2 + v.snd ^ 2 / 2
  let Φ' : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := fun v ↦ toLp 2 (h v.fst - 1 - v.fst, v.snd)
  have hfst (v : WithLp 2 (ℝ × ℝ)) : HasFDerivAt (fun v : WithLp 2 (ℝ × ℝ) ↦ v.fst)
      (fstL 2 ℝ ℝ ℝ) v := (fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hsnd (v : WithLp 2 (ℝ × ℝ)) : HasFDerivAt (fun v : WithLp 2 (ℝ × ℝ) ↦ v.snd)
      (sndL 2 ℝ ℝ ℝ) v := (sndL 2 ℝ ℝ ℝ).hasFDerivAt
  have hΦ (v) : HasGradientAt Φ (Φ' v) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasDerivAt (fun x : ℝ ↦ √(1 + x ^ 2) - x - x ^ 2 / 2)
        (h v.fst - 1 - v.fst) v.fst := by
      refine HasDerivAt.congr_deriv
        (((hd v.fst).sub (hasDerivAt_id _)).sub ((hasDerivAt_pow 2 v.fst).div_const 2)) ?_
      simp
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) v.snd v.snd :=
      ((hasDerivAt_pow 2 v.snd).div_const 2).congr_deriv (by simp)
    refine ((h1.comp_hasFDerivAt v (hfst v)).add (h2.comp_hasFDerivAt v (hsnd v))).congr_fderiv
      (ContinuousLinearMap.ext fun d ↦ ?_)
    change _ = ⟪Φ' v, d⟫_ℝ
    rw [prod_inner_apply]
    simp [Φ', mul_comm]
  have hΦL (v w) : ‖Φ' v - Φ' w‖ ≤ ‖v - w‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    refine add_le_add (sq_le_sq.2 ?_) le_rfl
    rw [abs_norm, abs_norm]
    have e : (Φ' v - Φ' w).fst = (h v.fst - v.fst) - (h w.fst - w.fst) := by
      change h v.fst - 1 - v.fst - (h w.fst - 1 - w.fst) = _
      ring
    rw [e]
    exact hlip _ _
  have hball {f : ℝ → ℝ} (hf : ∀ x, x ^ 2 / 2 ≤ f x) (c : ℝ) :
      Bornology.IsBounded {x | f x ≤ c} := by
    refine isBounded_iff_forall_norm_le.2 ⟨√(2 * c), fun x hx ↦ Real.le_sqrt_of_sq_le ?_⟩
    have h1 : f x ≤ c := hx
    rw [Real.norm_eq_abs, sq_abs]
    linarith [hf x]
  have hΦs : IsSemialgebraicFun Φ := by fun_prop
  have hlsc₁ : LowerSemicontinuous fun x : ℝ ↦ ((x ^ 2 / 2 : ℝ) : EReal) :=
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  have hlsc₂ : LowerSemicontinuous fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal) :=
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  refine ⟨fun x ↦ x ^ 2 / 2, fun y ↦ y ^ 2 / 2, Φ, Φ', ⟨by fun_prop, by fun_prop, hΦs⟩,
    ⟨by fun_prop, by fun_prop⟩, ⟨fun x ↦ by positivity, fun y ↦ by positivity, fun v ↦ ?_⟩,
    ⟨hball fun x ↦ le_rfl, hball fun x ↦ le_rfl⟩, hΦ, hΦL, fun τ hτ ↦
    ⟨fun z₀ ↦ ?_, fun z hz hb ↦ ?_⟩⟩
  · have := hpos v.fst
    simp only [Φ]
    nlinarith [sq_nonneg v.snd]
  · refine exists_isPALMSeq (a₁ := 0) (b₁ := 0) (a₂ := 0) (b₂ := 0) hlsc₁ hlsc₂
      ⟨0, by simp⟩ ⟨0, by simp⟩
      (fun x ↦ ?_) (fun y ↦ ?_) (fun _ ↦ hτ.1) (fun _ ↦ hτ.1) (by simp) (by simp) Φ' z₀
    · exact EReal.coe_le_coe_iff.2 (by simp; positivity)
    · exact EReal.coe_le_coe_iff.2 (by simp; positivity)
  obtain ⟨w, hw, -⟩ := palm_const_exists_tendsto_of_isKLFunction (L := 1)
    (IsSemialgebraicEReal.isKLFunction (by fun_prop)) hlsc₁ hlsc₂
    (fun _ ↦ EReal.bot_lt_coe _) (fun _ ↦ EReal.bot_lt_coe _) ⟨0, by simp⟩ ⟨0, by simp⟩ hΦ
    (fun v w ↦ by simpa using hΦL v w) hτ.1 (by simpa using hτ.2) hz hb
  -- `Ψ v = √(1 + x²) - x + y²` has no critical point, as its derivative in `x` is negative
  have hc : ContDiffAt ℝ 1 Φ w := by
    have h1 : ContDiff ℝ 1 fun v : WithLp 2 (ℝ × ℝ) ↦ v.fst := (fstL 2 ℝ ℝ ℝ).contDiff
    have h2 : ContDiff ℝ 1 fun v : WithLp 2 (ℝ × ℝ) ↦ √(1 + v.fst ^ 2) :=
      ((contDiff_const.add (h1.pow 2)).sqrt fun v ↦ by positivity)
    have h3 : ContDiff ℝ 1 fun v : WithLp 2 (ℝ × ℝ) ↦ v.snd := (sndL 2 ℝ ℝ ℝ).contDiff
    exact (((h2.sub h1).sub ((h1.pow 2).div_const 2)).add ((h3.pow 2).div_const 2)).contDiffAt
  have h1 := ((mem_limitingSubdifferential_prod_add_iff
    (f := fun x : ℝ ↦ ((x ^ 2 / 2 : ℝ) : EReal)) (g := fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal))
    (hlsc₁ _) (hlsc₂ _) hc).1 hw).1
  have h2 : HasGradientAt (fun x : ℝ ↦ x ^ 2 / 2) w.fst w.fst := by
    have := ((hasDerivAt_pow 2 w.fst).div_const 2).hasGradientAt'
    simpa using this
  rw [limitingSubdifferential_coe_of_contDiffAt (by fun_prop), h2.gradient, (hΦ w).gradient] at h1
  have h3 : -(h w.fst - 1 - w.fst) = w.fst := by simpa [Φ'] using h1
  linarith [hlt w.fst]

end ConvexAnalysis
