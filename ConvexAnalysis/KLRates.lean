/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.KLExponent
public import ConvexAnalysis.PALM
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Convergence rates under a Kurdyka–Łojasiewicz exponent

A descent method that decreases `f` sufficiently and has a limiting subgradient bounded by its last
step converges at a rate that depends only on the Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` of `f`
at the limit `z` (`KLExponent.lean`)
[Frankel–Garrigos–Peypouquet, Theorem 4][FrankelGarrigosPeypouquet2015]:

* `θ = 0`: `x k = z` after finitely many steps;
* `0 ≤ θ ≤ 1 / 2`: the values and the iterates converge linearly, and for `0 < θ < 1 / 2` the
  values and the iterates converge superlinearly with the order `1 / (2 θ)`;
* `1 / 2 < θ < 1`: `f (x k) - f z = O(k ^ (-1 / (2 θ - 1)))` and
  `‖x k - z‖ = O(k ^ (-(1 - θ) / (2 θ - 1)))`.

The results come in three layers, each with explicit constants: recursions for real sequences,
sequences in a normed space with real gaps, and descent sequences of `f : H → EReal`. The last
layer applies to the **proximal point method**, the **proximal gradient method** and **PALM** for
nonconvex functions.

## Main definitions

* `ConvexAnalysis.IsDescentSeqTo f a b x z`: `x` satisfies the hypotheses (H1)–(H3) of the abstract
  convergence theorem of Attouch, Bolte and Svaiter with the constants `a`, `b` and the cluster
  point `z`.

## Main statements

* Recursion `r (k + 1) ^ α ≤ C (r k - r (k + 1))`: `ConvexAnalysis.eq_zero_of_one_le_mul_sub`
  (`α = 0`, `r k = 0` for `k ≥ C r 0`), `ConvexAnalysis.le_inv_pow_mul_of_rpow_succ_le_mul_sub`
  (`α ≤ 1`, linear), `ConvexAnalysis.succ_le_mul_rpow_of_rpow_succ_le_mul_sub` (order `1 / α`) and
  `ConvexAnalysis.le_rpow_of_rpow_succ_le_mul_sub` (`1 < α ≤ 2`, sublinear).
* Sequences in a normed space, for every `k`:
  `ConvexAnalysis.summable_and_tsum_norm_sub_le_of_kl` bounds the remaining length
  `∑ j ≥ k, ‖x (j + 1) - x j‖` by the gap of the values
  [Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015];
  `ConvexAnalysis.eq_zero_and_eq_of_descent` (finite termination),
  `ConvexAnalysis.le_pow_and_tsum_le_pow_of_descent` (linear),
  `ConvexAnalysis.norm_sub_succ_le_mul_rpow_of_descent` (superlinear iterates) and
  `ConvexAnalysis.le_rpow_and_tsum_le_rpow_of_descent` (sublinear) are the rates.
* Descent sequences, under an exponent at the cluster point:
  `ConvexAnalysis.IsDescentSeqTo.eventually_forall_eq` (**finite termination**),
  `ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` (**linear**),
  `ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow_half` (**linear, `θ = 1 / 2`**),
  `ConvexAnalysis.IsDescentSeqTo.eventually_succ_le_mul_rpow` (**superlinear values**),
  `ConvexAnalysis.IsDescentSeqTo.eventually_norm_sub_succ_le_mul_rpow` (**superlinear iterates**),
  `ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_rpow` (**sublinear**), and
  `ConvexAnalysis.IsDescentSeqTo.rates`, the three regimes in `O` form, and
  `ConvexAnalysis.IsDescentSeqTo.exists_isBigO_rpow`, a polynomial rate for an exponent that is not
  known.
  `ConvexAnalysis.IsDescentSeqTo.eventually_tsum_le` is the bound of the remaining length for a
  given desingularizing function.
* Descent sequences, from a known index on: `ConvexAnalysis.IsDescentSeqTo.forall_eq_of_forall_ge`,
  `ConvexAnalysis.IsDescentSeqTo.forall_le_pow_of_forall_ge`,
  `ConvexAnalysis.IsDescentSeqTo.forall_le_pow_half_of_forall_ge`,
  `ConvexAnalysis.IsDescentSeqTo.succ_le_mul_rpow_of_forall_ge`,
  `ConvexAnalysis.IsDescentSeqTo.eventually_norm_sub_succ_le_mul_rpow_of_forall_ge`,
  `ConvexAnalysis.IsDescentSeqTo.forall_le_rpow_of_forall_ge` and
  `ConvexAnalysis.IsDescentSeqTo.summable_and_tsum_le_of_forall_ge`.
* Methods: `ConvexAnalysis.proximalPoint_isDescentSeqTo`,
  `ConvexAnalysis.proxGrad_isDescentSeqTo` and `ConvexAnalysis.palm_isDescentSeqTo` give the
  constants `a`, `b` in terms of the steps; `ConvexAnalysis.proximalPoint_rates_of_hasKLExponentAt`,
  `ConvexAnalysis.proxGrad_rates_of_hasKLExponentAt` and
  `ConvexAnalysis.palm_rates_of_hasKLExponentAt` are the rates in `O` form;
  `ConvexAnalysis.proximalPoint_eventually_forall_le_pow`,
  `ConvexAnalysis.proxGrad_eventually_forall_le_pow` and
  `ConvexAnalysis.palm_eventually_forall_le_pow` are the linear rates for `θ = 1 / 2` with all
  constants written out.

The rates in terms of the predicates of `ConvergenceRates.lean` (Q-linear, Q-order, R-linear) are in
`ConvergenceRateBridges.lean`.

## Implementation notes

**From which index the bounds hold.** The Łojasiewicz inequality holds only near `z` and for values
slightly above `f z`, so the rates start at some index `N` from which the iterates stay there. The
statements have the form "for all large `N`, for every `k`", with the gap `f (x N) - f z` at the
start in the constants. "Large" always means the same: `N ≥ 1`, and the inequality of
`ConvexAnalysis.IsDescentSeqTo.eventually_rpow_le` holds from `N` on. `N ≥ 1` is needed because
`f (x 0)` may be `⊤`, whose `toReal` is `0`. `N` cannot be computed from `a`, `b`, `c` alone: it
depends on the size of the neighbourhood and on the run. From `N` on nothing is asymptotic, except
that the superlinear rate of the iterates also needs `x k` close to `z`. If the inequality along the
sequence is known from an index `N` on, for example because the Łojasiewicz inequality is global,
the versions `…_of_forall_ge` give the rates from that index, also for `N = 0` if `f (x 0) < ⊤`; the
eventual statements are derived from them.

**Index of the relative error.** As in (H2) of [AttouchBolteSvaiter2013], the subgradient at
`x (k + 1)` is bounded by the step from `x k` to `x (k + 1)`. This gives the implicit recursion
`r (k + 1) ^ (2 θ) ≤ C (r k - r (k + 1))` with `C = (c b)² / a`. In the linear regime with
`α = 2 θ < 1`, `r (k + 1) ^ (α - 1) ≥ r 0 ^ (α - 1)` gives a linear factor from the first step,
without `r 0 ≤ 1`. In the sublinear regime the inequality of Bernoulli for the exponent
`α - 1 ∈ (0, 1]` shows that `r k ^ (1 - α)` grows at least by `κ` in every step.

**Exponents.** [FrankelGarrigosPeypouquet2015] writes the desingularizing function as a multiple of
`t ^ θ`, so its exponent is `1 - θ` here. Its constants `a k`, `b k` may vary with `k` and the
relative error may have summable errors; here they are constant and the method is exact.

Not formalized: these variable parameters and errors, the explicit relative error condition of
[Frankel–Garrigos–Peypouquet, Theorem 5][FrankelGarrigosPeypouquet2015], and lower bounds. That the
sublinear order is attained is shown by an example in `verify/NonVacuity.lean` (the proximal point
method for `x⁴`).

Other work: PaperLib (`google-deepmind/formal-papers`, Lean 4) has rates for the iterates under a
Łojasiewicz inequality. `LinearRate.lean` works with the subgradient at the new point, as here, and
proves R-linear convergence for `θ ∈ (0, 1 / 2]`, finite termination for `θ = 0` under a two-sided
inequality, and convergence at a linear rate for bounded sequences in finite dimension.
`DiscreteKLRate.lean` bounds the subgradient at `x k` by the next step and proves the three regimes,
also for extended real valued functions with limiting subgradients. The constants are not explicit
there. Here the constants are explicit, the values are treated as well as the iterates, the
sublinear regime and the superlinear orders have the subgradient at the new point, and `a` and `b`
are computed for the three methods. Nothing is adapted from it. optlib proves convergence of block
coordinate descent under the KL property, without rates. ReasBook (branch `v4.32.2`,
`Papers/TR_LALM_theory`) uses the KL property of real valued functions for the finite length of a
linearized augmented Lagrangian method, without rates. Mathlib has no such rates, and no open
Mathlib pull request proposes them (searched for "Lojasiewicz", "Kurdyka", "linear convergence" and
"sublinear convergence"). The original result for the proximal point method is due to
[AttouchBolte2009]; its text was not available to us, and the statements were compared with the
later references.

## References

* [P. Frankel, G. Garrigos, J. Peypouquet, *Splitting methods with variable metric for
  Kurdyka–Łojasiewicz functions and general convergence rates*][FrankelGarrigosPeypouquet2015],
  J. Optim. Theory Appl. 165 (2015), 874–900; results are cited with the numbers of
  arXiv:1405.1357.
* [G. C. Bento, B. S. Mordukhovich, T. S. Mota, Yu. Nesterov, *Convergence of descent optimization
algorithms under Polyak–Łojasiewicz–Kurdyka conditions*][BentoMordukhovichMotaNesterov2025], J.
Optim. Theory Appl. 207 (2025), article 41; results are cited with the numbers of
arXiv:2407.00812v2.
* [G. Li, T. K. Pong, *Calculus of the exponent of Kurdyka–Łojasiewicz inequality and its
  applications to linear convergence of first-order methods*][LiPong2018], Found. Comput. Math. 18
  (2018), 1199–1232; results are cited with the numbers of arXiv:1602.02915v6.
* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and
  tame problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129.
* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex
  and nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494; Remark 3.4
  is cited with the numbers of the authors' public version.
* [H. Attouch, J. Bolte, *On the convergence of the proximal algorithm for nonsmooth functions
  involving analytic features*][AttouchBolte2009], Math. Program. 116 (2009), 5–16.

## Tags

Kurdyka–Łojasiewicz exponent, convergence rate, linear convergence, sublinear convergence,
superlinear convergence, finite termination, proximal point method, proximal gradient method, PALM
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics WithLp
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

/-! ### Recursions for real sequences -/

section Recursion

variable {r : ℕ → ℝ} {α C : ℝ}

/-- A nonnegative sequence with `r (k + 1) ^ α ≤ C (r k - r (k + 1))` whenever `r (k + 1) > 0`,
`C > 0`, is nonincreasing. -/
theorem antitone_of_rpow_succ_le_mul_sub (hC : 0 < C) (hr : ∀ k, 0 ≤ r k)
    (h : ∀ k, 0 < r (k + 1) → r (k + 1) ^ α ≤ C * (r k - r (k + 1))) : Antitone r := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases (hr (k + 1)).eq_or_lt with h0 | h0
  · rw [← h0]; exact hr k
  · have := (Real.rpow_nonneg h0.le α).trans (h k h0)
    linarith [nonneg_of_mul_nonneg_right this hC]

/-- **Finite termination** (`α = 0`): if a nonnegative sequence decreases by at least `1 / C` in
every step to a positive value, `C > 0`, then `r k = 0` for all `k ≥ C r 0`. -/
theorem eq_zero_of_one_le_mul_sub (hC : 0 < C) (hr : ∀ k, 0 ≤ r k)
    (h : ∀ k, 0 < r (k + 1) → 1 ≤ C * (r k - r (k + 1))) {k : ℕ} (hk : C * r 0 ≤ k) :
    r k = 0 := by
  have hanti := antitone_of_rpow_succ_le_mul_sub (α := 0) hC hr (by simpa using h)
  by_contra hne
  have hpos : 0 < r k := (hr k).lt_of_ne' hne
  have key : ∀ j ≤ k, (j : ℝ) ≤ C * (r 0 - r j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h j (hpos.trans_le (hanti hj))
      push_cast
      linarith
  nlinarith [key k le_rfl, mul_pos hC hpos]

/-- **One step of the linear regime** (`α ≤ 1`): if a nonnegative sequence satisfies
`r (k + 1) ^ α ≤ C (r k - r (k + 1))` whenever `r (k + 1) > 0`, `C > 0`, then
`r (k + 1) ≤ q r k` with `q = (1 + r 0 ^ (α - 1) / C)⁻¹`, for every `k`. For `α = 1` this is
`q = C / (C + 1)`. -/
theorem succ_le_inv_mul_of_rpow_succ_le_mul_sub (hC : 0 < C) (hα : α ≤ 1) (hr : ∀ k, 0 ≤ r k)
    (h : ∀ k, 0 < r (k + 1) → r (k + 1) ^ α ≤ C * (r k - r (k + 1))) (k : ℕ) :
    r (k + 1) ≤ (1 + r 0 ^ (α - 1) / C)⁻¹ * r k := by
  have hq : 0 < 1 + r 0 ^ (α - 1) / C := by
    have := Real.rpow_nonneg (hr 0) (α - 1)
    positivity
  rw [inv_mul_eq_div, le_div_iff₀ hq]
  rcases (hr (k + 1)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact hr k
  have h1 : r 0 ^ (α - 1) ≤ r (k + 1) ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos h0
      (antitone_of_rpow_succ_le_mul_sub hC hr h (Nat.zero_le _)) (by linarith)
  have h2 : r (k + 1) ^ α = r (k + 1) * r (k + 1) ^ (α - 1) := by
    rw [mul_comm, ← Real.rpow_add_one h0.ne', sub_add_cancel]
  have h3 : r (k + 1) * r 0 ^ (α - 1) / C ≤ r k - r (k + 1) := by
    rw [div_le_iff₀' hC]
    exact (mul_le_mul_of_nonneg_left h1 h0.le).trans (h2 ▸ h k h0)
  rw [mul_add, mul_one, mul_div_assoc']
  linarith

/-- **The linear regime** (`α ≤ 1`): if a nonnegative sequence satisfies
`r (k + 1) ^ α ≤ C (r k - r (k + 1))` whenever `r (k + 1) > 0`, `C > 0`, then
`r k ≤ q ^ k r 0` with `q = (1 + r 0 ^ (α - 1) / C)⁻¹`, for every `k`. -/
theorem le_inv_pow_mul_of_rpow_succ_le_mul_sub (hC : 0 < C) (hα : α ≤ 1) (hr : ∀ k, 0 ≤ r k)
    (h : ∀ k, 0 < r (k + 1) → r (k + 1) ^ α ≤ C * (r k - r (k + 1))) (k : ℕ) :
    r k ≤ (1 + r 0 ^ (α - 1) / C)⁻¹ ^ k * r 0 := by
  have hq : 0 ≤ (1 + r 0 ^ (α - 1) / C)⁻¹ := by
    have := Real.rpow_nonneg (hr 0) (α - 1)
    positivity
  exact le_geom hq k fun j _ ↦ succ_le_inv_mul_of_rpow_succ_le_mul_sub hC hα hr h j

/-- **Superlinear order** (`α > 0`, of interest for `α < 1`): if `r k`, `r (k + 1) ≥ 0` and
`r (k + 1) ^ α ≤ C (r k - r (k + 1))` whenever `r (k + 1) > 0`, `C > 0`, then
`r (k + 1) ≤ (C r k) ^ (1 / α)`. -/
theorem succ_le_mul_rpow_of_rpow_succ_le_mul_sub {s t : ℝ} (hC : 0 < C) (hα : 0 < α) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (h : 0 < t → t ^ α ≤ C * (s - t)) : t ≤ (C * s) ^ (1 / α) := by
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [one_div, Real.le_rpow_inv_iff_of_pos ht (by positivity) hα]
    nlinarith [h h0]

/-- **The sublinear regime** (`1 < α ≤ 2`): if a nonnegative sequence satisfies
`r (k + 1) ^ α ≤ C (r k - r (k + 1))` whenever `r (k + 1) > 0`, `C > 0`, then
`r k ≤ (r 0 ^ (1 - α) + κ k) ^ (-1 / (α - 1))` with `κ = (α - 1) / (C + r 0 ^ (α - 1))`, for every
`k`. For `α = 2` and `r 0 ≤ C` this gives `r k ≤ 2 C / (k + 2)`, the bound of
`ConvexAnalysis.le_div_of_sq_succ_le_mul_sub`. -/
theorem le_rpow_of_rpow_succ_le_mul_sub (hC : 0 < C) (hα : 1 < α) (hα2 : α ≤ 2)
    (hr : ∀ k, 0 ≤ r k)
    (h : ∀ k, 0 < r (k + 1) → r (k + 1) ^ α ≤ C * (r k - r (k + 1))) (k : ℕ) :
    r k ≤ (r 0 ^ (1 - α) + (α - 1) / (C + r 0 ^ (α - 1)) * k) ^ (-(1 / (α - 1))) := by
  have hp : 0 < α - 1 := by linarith
  have hanti := antitone_of_rpow_succ_le_mul_sub hC hr h
  have hr0 := Real.rpow_nonneg (hr 0) (α - 1)
  have hκ : 0 < (α - 1) / (C + r 0 ^ (α - 1)) := by positivity
  rcases (hr k).eq_or_lt with h0 | h0
  · rw [← h0]
    have := Real.rpow_nonneg (hr 0) (1 - α)
    positivity
  -- the powers `r k ^ (1 - α)` grow by at least `κ` in every step
  have hstep : ∀ j, 0 < r (j + 1) →
      r j ^ (1 - α) + (α - 1) / (C + r 0 ^ (α - 1)) ≤ r (j + 1) ^ (1 - α) := by
    intro j ht
    have hs : 0 < r j := ht.trans_le (hanti (Nat.le_succ j))
    set t := r (j + 1)
    set s := r j
    have htp : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos ht _
    have hCt : 0 < C + t ^ (α - 1) := by positivity
    have h1 : t * t ^ (α - 1) = t ^ α := by
      rw [mul_comm, ← Real.rpow_add_one ht.ne', sub_add_cancel]
    have h2 : t / s ≤ 1 + -(t ^ (α - 1) / (C + t ^ (α - 1))) := by
      have e : 1 + -(t ^ (α - 1) / (C + t ^ (α - 1))) = C / (C + t ^ (α - 1)) := by
        field_simp
        ring
      rw [e, div_le_div_iff₀ hs hCt]
      nlinarith [h j ht]
    have h3 : (t / s) ^ (α - 1) ≤ 1 + (α - 1) * -(t ^ (α - 1) / (C + t ^ (α - 1))) :=
      (Real.rpow_le_rpow (by positivity) h2 hp.le).trans
        (rpow_one_add_le_one_add_mul_self (by
          rw [neg_le_neg_iff, div_le_one hCt]
          linarith) hp.le (by linarith))
    have h4 : s ^ (1 - α) = t ^ (1 - α) * (t / s) ^ (α - 1) := by
      rw [Real.div_rpow ht.le hs.le, ← mul_div_assoc, ← Real.rpow_add ht,
        show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero, one_div, ← Real.rpow_neg hs.le, neg_sub]
    have h5 : t ^ (1 - α) * t ^ (α - 1) = 1 := by
      rw [← Real.rpow_add ht, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
    have h6 : (α - 1) / (C + r 0 ^ (α - 1)) ≤ (α - 1) / (C + t ^ (α - 1)) := by
      have : t ^ (α - 1) ≤ r 0 ^ (α - 1) :=
        Real.rpow_le_rpow ht.le (hanti (Nat.zero_le _)) hp.le
      gcongr
    have h7 : t ^ (1 - α) * (1 + (α - 1) * -(t ^ (α - 1) / (C + t ^ (α - 1)))) =
        t ^ (1 - α) - (α - 1) / (C + t ^ (α - 1)) := by
      linear_combination -((α - 1) / (C + t ^ (α - 1))) * h5
    have h8 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ht.le (1 - α))
    rw [← h4, h7] at h8
    linarith
  have key : ∀ j ≤ k, r 0 ^ (1 - α) + (α - 1) / (C + r 0 ^ (α - 1)) * j ≤ r j ^ (1 - α) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep j (h0.trans_le (hanti hj))
      push_cast
      linarith
  have hr0' : 0 < r 0 ^ (1 - α) := Real.rpow_pos_of_pos (h0.trans_le (hanti (Nat.zero_le k))) _
  calc r k = (r k ^ (1 - α)) ^ (-(1 / (α - 1))) := by
        rw [← Real.rpow_mul h0.le, show (1 - α) * -(1 / (α - 1)) = 1 by field_simp; ring,
          Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (key k le_rfl)
        (by rw [neg_nonpos]; positivity)

end Recursion

/-! ### Descent sequences in a normed space -/

section Sequence

variable {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E} {r : ℕ → ℝ} {a D θ : ℝ}

/-- **The recursion for the values**: sufficient decrease `r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`,
`a > 0`, and `r (k + 1) ^ θ ≤ D ‖x (k + 1) - x k‖` give
`r (k + 1) ^ (2 θ) ≤ (D² / a) (r k - r (k + 1))`; the key step of
[Frankel–Garrigos–Peypouquet, Theorem 4][FrankelGarrigosPeypouquet2015]. -/
theorem rpow_two_mul_le_of_descent {d s t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (h1 : t + a * d ^ 2 ≤ s) (h2 : t ^ θ ≤ D * d) : t ^ (2 * θ) ≤ D ^ 2 / a * (s - t) := by
  have h3 : t ^ (2 * θ) = (t ^ θ) ^ 2 := by
    rw [mul_comm, Real.rpow_mul ht, Real.rpow_two]
  have h4 : (t ^ θ) ^ 2 ≤ (D * d) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg ht θ) h2 2
  rw [h3, div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_right h4 ha.le, mul_le_mul_of_nonneg_left h1 (sq_nonneg D)]

/-- **The remaining length in terms of the gap**, for a general desingularizing function; special
case of [Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015] (exact steps and
constant parameters): let `r k ≥ 0` with sufficient decrease
`r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, let `r 0 < η`, and let the KL inequality with
the relative error, `1 ≤ φ' (r (k + 1)) b ‖x (k + 1) - x k‖`, hold whenever `r (k + 1) > 0`. Then
the steps are summable, and for every `k`
`∑ j ≥ k, ‖x (j + 1) - x j‖ ≤ 2 √(r k / a) + (b / a) φ (r (k + 1))`. The length bounds the distance
from `x k` to the limit (`ConvexAnalysis.norm_sub_le_tsum_norm_sub`). -/
theorem summable_and_tsum_norm_sub_le_of_kl {η b : ℝ} {φ : ℝ → ℝ} (hφ : IsDesingularizing η φ)
    (ha : 0 < a) (hb : 0 ≤ b) (hr : ∀ k, 0 ≤ r k) (hη : r 0 < η)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (hkl : ∀ k, 0 < r (k + 1) → 1 ≤ deriv φ (r (k + 1)) * (b * ‖x (k + 1) - x k‖)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∀ k, ∑' j, ‖x (k + j + 1) - x (k + j)‖ ≤ 2 * √(r k / a) + b / a * φ (r (k + 1)) := by
  have hanti : Antitone r := antitone_nat_of_succ_le fun k ↦ by
    nlinarith [h1 k, mul_nonneg ha.le (sq_nonneg ‖x (k + 1) - x k‖)]
  have hlt : ∀ k, r k < η := fun k ↦ (hanti (Nat.zero_le k)).trans_lt hη
  have hba : 0 ≤ b / a := div_nonneg hb ha.le
  have hd : ∀ k, ‖x (k + 1) - x k‖ ≤ √(r k / a) := fun k ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ ha]
    nlinarith [h1 k, hr (k + 1)]
  have hstep : ∀ k, 2 * ‖x (k + 2) - x (k + 1)‖ ≤
      ‖x (k + 1) - x k‖ + b / a * (φ (r (k + 1)) - φ (r (k + 2))) := fun k ↦ by
    have := two_mul_le_of_kl (r := 0) hφ ha hb (norm_nonneg (x (k + 1) - x k)) (h1 (k + 1))
      (hr _) (by simpa using hlt (k + 1)) (by simpa using hkl k)
    simpa using this
  have hsum : ∀ k n, ∑ j ∈ Finset.range n, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖ +
      ‖x (k + n + 1) - x (k + n)‖ ≤
        ‖x (k + 1) - x k‖ + b / a * (φ (r (k + 1)) - φ (r (k + n + 1))) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hstep (k + n)
      rw [Finset.sum_range_succ, show k + 1 + n = k + n + 1 by omega,
        show k + (n + 1) = k + n + 1 by omega]
      change _ ≤ _ + b / a * (_ - φ (r (k + n + 2)))
      change _ + ‖x (k + n + 2) - x (k + n + 1)‖ + ‖x (k + n + 2) - x (k + n + 1)‖ ≤ _
      linarith
  have hφ0 : ∀ k, 0 ≤ b / a * φ (r k) := fun k ↦ mul_nonneg hba (hφ.nonneg ⟨hr k, hlt k⟩)
  have hbound : ∀ k n, ∑ j ∈ Finset.range n, ‖x (k + j + 1) - x (k + j)‖ ≤
      2 * √(r k / a) + b / a * φ (r (k + 1)) := fun k n ↦ by
    cases n with
    | zero =>
      have := hφ0 (k + 1)
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ n =>
      have e : ∑ j ∈ Finset.range n, ‖x (k + (j + 1) + 1) - x (k + (j + 1))‖ =
          ∑ j ∈ Finset.range n, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [show k + (j + 1) = k + 1 + j by omega]
      rw [Finset.sum_range_succ', e, add_zero]
      linarith [hsum k n, hd k, hφ0 (k + n + 1), norm_nonneg (x (k + n + 1) - x (k + n))]
  exact ⟨summable_of_sum_range_le (fun _ ↦ norm_nonneg _) fun n ↦ by simpa using hbound 0 n,
    fun k ↦ Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) (hbound k)⟩

/-- **The remaining length in terms of the gap**, for a power; special case of
[Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015] with
`φ s = D / (1 - θ) s ^ (1 - θ)`: let `r k ≥ 0` with sufficient decrease
`r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, and `r (k + 1) ^ θ ≤ D ‖x (k + 1) - x k‖`
whenever `r (k + 1) > 0`, `D > 0`, `θ ∈ [0, 1)`. Then for every `k`
`∑ j ≥ k, ‖x (j + 1) - x j‖ ≤ 2 √(r k / a) + D / (a (1 - θ)) r k ^ (1 - θ)`. -/
theorem summable_and_tsum_norm_sub_le_of_descent (ha : 0 < a) (hD : 0 < D) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hr : ∀ k, 0 ≤ r k)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (h2 : ∀ k, 0 < r (k + 1) → r (k + 1) ^ θ ≤ D * ‖x (k + 1) - x k‖) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∀ k, ∑' j, ‖x (k + j + 1) - x (k + j)‖ ≤
        2 * √(r k / a) + D / (a * (1 - θ)) * r k ^ (1 - θ) := by
  have hθ : 0 < 1 - θ := by linarith
  obtain ⟨hs, ht⟩ := summable_and_tsum_norm_sub_le_of_kl (b := 1)
    (isDesingularizing_const_mul_rpow (div_pos hD hθ) hθ0 hθ1 (r 0 + 1)) ha zero_le_one hr
    (lt_add_one _) h1 fun k hk ↦ by
      rw [deriv_const_mul_field, Real.deriv_rpow_const, show 1 - θ - 1 = -θ by ring,
        Real.rpow_neg hk.le]
      have hp := Real.rpow_pos_of_pos hk θ
      have e : D / (1 - θ) * ((1 - θ) * (r (k + 1) ^ θ)⁻¹) * (1 * ‖x (k + 1) - x k‖) =
          D * ‖x (k + 1) - x k‖ / r (k + 1) ^ θ := by field_simp
      rw [e, le_div_iff₀ hp, one_mul]
      exact h2 k hk
  refine ⟨hs, fun k ↦ (ht k).trans (add_le_add le_rfl ?_)⟩
  have hle : r (k + 1) ≤ r k := by
    nlinarith [h1 k, mul_nonneg ha.le (sq_nonneg ‖x (k + 1) - x k‖)]
  have h3 : r (k + 1) ^ (1 - θ) ≤ r k ^ (1 - θ) := Real.rpow_le_rpow (hr _) hle hθ.le
  calc 1 / a * (D / (1 - θ) * r (k + 1) ^ (1 - θ))
      = D / (a * (1 - θ)) * r (k + 1) ^ (1 - θ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Finite termination** (`θ = 0`), with an explicit index: let `r k ≥ 0` with sufficient decrease
`r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, and `1 ≤ D ‖x (k + 1) - x k‖` whenever
`r (k + 1) > 0`, `D > 0`. Then for every `k ≥ (D² / a) r 0` the gap is `0` and the sequence has
stopped: `r (k + j) = 0` and `x (k + j) = x k` for all `j`. -/
theorem eq_zero_and_eq_of_descent {F : Type*} [NormedAddCommGroup F] {x : ℕ → F} (ha : 0 < a)
    (hD : 0 < D) (hr : ∀ k, 0 ≤ r k) (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (h2 : ∀ k, 0 < r (k + 1) → 1 ≤ D * ‖x (k + 1) - x k‖) {k : ℕ} (hk : D ^ 2 / a * r 0 ≤ k)
    (j : ℕ) : r (k + j) = 0 ∧ x (k + j) = x k := by
  have hzero : ∀ i, r (k + i) = 0 := fun i ↦ eq_zero_of_one_le_mul_sub (C := D ^ 2 / a)
    (by positivity) hr (fun j hj ↦ by
      simpa using rpow_two_mul_le_of_descent (θ := 0) ha hj.le (h1 j) (by simpa using h2 j hj))
    (hk.trans (by push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]))
  refine ⟨hzero j, ?_⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    have h3 := h1 (k + j)
    have h4 : ‖x (k + j + 1) - x (k + j)‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith [hzero j, hr (k + j + 1)]) ha
    have h5 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _))
    rw [← ih, ← Nat.add_assoc]
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- **The linear regime** `θ ∈ [0, 1 / 2]`, with explicit constants and for every `k`: let `r k ≥ 0`
with sufficient decrease `r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, and
`r (k + 1) ^ θ ≤ D ‖x (k + 1) - x k‖` whenever `r (k + 1) > 0`, `D > 0`. With
`q = (1 + a / D² r 0 ^ (2 θ - 1))⁻¹`, which is `D² / (D² + a)` for `θ = 1 / 2`, one has
`r k ≤ q ^ k r 0`, and `∑ j ≥ k, ‖x (j + 1) - x j‖ ≤ K √q ^ k` with
`K = 2 √(r 0 / a) + D / (a (1 - θ)) r 0 ^ (1 - θ)`. -/
theorem le_pow_and_tsum_le_pow_of_descent (ha : 0 < a) (hD : 0 < D) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 2) (hr : ∀ k, 0 ≤ r k)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (h2 : ∀ k, 0 < r (k + 1) → r (k + 1) ^ θ ≤ D * ‖x (k + 1) - x k‖) (k : ℕ) :
    r k ≤ (1 + a / D ^ 2 * r 0 ^ (2 * θ - 1))⁻¹ ^ k * r 0 ∧
      ∑' j, ‖x (k + j + 1) - x (k + j)‖ ≤
        (2 * √(r 0 / a) + D / (a * (1 - θ)) * r 0 ^ (1 - θ)) *
          √(1 + a / D ^ 2 * r 0 ^ (2 * θ - 1))⁻¹ ^ k := by
  have hθ : 0 < 1 - θ := by linarith
  have e : r 0 ^ (2 * θ - 1) / (D ^ 2 / a) = a / D ^ 2 * r 0 ^ (2 * θ - 1) := by field_simp
  have hv := le_inv_pow_mul_of_rpow_succ_le_mul_sub (α := 2 * θ) (C := D ^ 2 / a) (by positivity)
    (by linarith) hr (fun k hk ↦ rpow_two_mul_le_of_descent ha hk.le (h1 k) (h2 k hk)) k
  rw [e] at hv
  refine ⟨hv, ((summable_and_tsum_norm_sub_le_of_descent ha hD hθ0 (by linarith) hr h1 h2).2
    k).trans ?_⟩
  have hp : 0 ≤ a / D ^ 2 * r 0 ^ (2 * θ - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (hr 0) _)
  set q := (1 + a / D ^ 2 * r 0 ^ (2 * θ - 1))⁻¹ with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hqk : √q ^ k = √(q ^ k) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm,
      pow_mul, Real.sq_sqrt hq0]
  have h3 : √(r k / a) ≤ √(r 0 / a) * √q ^ k := by
    rw [hqk, ← Real.sqrt_mul (div_nonneg (hr 0) ha.le)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, mul_comm (r 0)]
    gcongr
  have h4 : r k ^ (1 - θ) ≤ r 0 ^ (1 - θ) * √q ^ k := by
    calc r k ^ (1 - θ) ≤ (q ^ k * r 0) ^ (1 - θ) := Real.rpow_le_rpow (hr k) hv hθ.le
      _ = r 0 ^ (1 - θ) * (q ^ k) ^ (1 - θ) := by
        rw [Real.mul_rpow (pow_nonneg hq0 k) (hr 0), mul_comm]
      _ ≤ r 0 ^ (1 - θ) * √q ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hr 0) _)
        rcases hq0.eq_or_lt with h0 | h0
        · rw [hq_def] at h0
          have : 0 < (1 + a / D ^ 2 * r 0 ^ (2 * θ - 1))⁻¹ := by positivity
          exact absurd h0 this.ne
        · rw [hqk, Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_ge (pow_pos h0 k) (pow_le_one₀ hq0 hq1)
            (by linarith)
  calc 2 * √(r k / a) + D / (a * (1 - θ)) * r k ^ (1 - θ)
      ≤ 2 * (√(r 0 / a) * √q ^ k) + D / (a * (1 - θ)) * (r 0 ^ (1 - θ) * √q ^ k) := by gcongr
    _ = _ := by ring

/-- **The sublinear regime** `θ ∈ (1 / 2, 1)`, with explicit constants and for every `k`: let
`r k ≥ 0` with sufficient decrease `r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, and
`r (k + 1) ^ θ ≤ D ‖x (k + 1) - x k‖` whenever `r (k + 1) > 0`, `D > 0`. With
`κ = (2 θ - 1) / (D² / a + r 0 ^ (2 θ - 1))` and `R k = r 0 ^ (1 - 2 θ) + κ k`, one has
`r k ≤ R k ^ (-1 / (2 θ - 1))`, and
`∑ j ≥ k, ‖x (j + 1) - x j‖ ≤ K R k ^ (-(1 - θ) / (2 θ - 1))` with
`K = 2 r 0 ^ (θ - 1 / 2) / √a + D / (a (1 - θ))`. -/
theorem le_rpow_and_tsum_le_rpow_of_descent (ha : 0 < a) (hD : 0 < D) (hθ0 : 1 / 2 < θ)
    (hθ1 : θ < 1) (hr : ∀ k, 0 ≤ r k)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (h2 : ∀ k, 0 < r (k + 1) → r (k + 1) ^ θ ≤ D * ‖x (k + 1) - x k‖) (k : ℕ) :
    r k ≤ (r 0 ^ (1 - 2 * θ) + (2 * θ - 1) / (D ^ 2 / a + r 0 ^ (2 * θ - 1)) * k) ^
        (-(1 / (2 * θ - 1))) ∧
      ∑' j, ‖x (k + j + 1) - x (k + j)‖ ≤
        (2 * r 0 ^ (θ - 1 / 2) / √a + D / (a * (1 - θ))) *
          (r 0 ^ (1 - 2 * θ) + (2 * θ - 1) / (D ^ 2 / a + r 0 ^ (2 * θ - 1)) * k) ^
            (-((1 - θ) / (2 * θ - 1))) := by
  have hθ : 0 < 1 - θ := by linarith
  have hp : 0 < 2 * θ - 1 := by linarith
  have hrec : ∀ k, 0 < r (k + 1) → r (k + 1) ^ (2 * θ) ≤ D ^ 2 / a * (r k - r (k + 1)) :=
    fun k hk ↦ rpow_two_mul_le_of_descent ha hk.le (h1 k) (h2 k hk)
  have hv := le_rpow_of_rpow_succ_le_mul_sub (α := 2 * θ) (C := D ^ 2 / a) (by positivity)
    (by linarith) (by linarith) hr hrec k
  refine ⟨hv, ((summable_and_tsum_norm_sub_le_of_descent ha hD (by linarith) hθ1 hr h1 h2).2
    k).trans ?_⟩
  have hR : 0 ≤ r 0 ^ (1 - 2 * θ) + (2 * θ - 1) / (D ^ 2 / a + r 0 ^ (2 * θ - 1)) * k := by
    have h3 := Real.rpow_nonneg (hr 0) (1 - 2 * θ)
    have h4 := Real.rpow_nonneg (hr 0) (2 * θ - 1)
    positivity
  set R := r 0 ^ (1 - 2 * θ) + (2 * θ - 1) / (D ^ 2 / a + r 0 ^ (2 * θ - 1)) * k
  have hle : r k ≤ r 0 := antitone_of_rpow_succ_le_mul_sub (α := 2 * θ) (C := D ^ 2 / a)
    (by positivity) hr hrec (Nat.zero_le k)
  have h3 : √(r k / a) ≤ r 0 ^ (θ - 1 / 2) / √a * r k ^ (1 - θ) := by
    rw [Real.sqrt_div (hr k), Real.sqrt_eq_rpow, show (1 : ℝ) / 2 = (θ - 1 / 2) + (1 - θ) by ring,
      Real.rpow_add_of_nonneg (hr k) (by linarith) hθ.le, div_mul_eq_mul_div,
      show (θ - (θ - 1 / 2 + (1 - θ))) = θ - 1 / 2 by ring]
    gcongr
    · exact Real.rpow_nonneg (hr k) _
    · exact hr k
  have h4 : r k ^ (1 - θ) ≤ R ^ (-((1 - θ) / (2 * θ - 1))) := by
    refine (Real.rpow_le_rpow (hr k) hv hθ.le).trans_eq ?_
    rw [← Real.rpow_mul hR]
    congr 1
    ring
  have hK : 0 ≤ 2 * r 0 ^ (θ - 1 / 2) / √a + D / (a * (1 - θ)) := by
    have := Real.rpow_nonneg (hr 0) (θ - 1 / 2)
    positivity
  calc 2 * √(r k / a) + D / (a * (1 - θ)) * r k ^ (1 - θ)
      ≤ (2 * r 0 ^ (θ - 1 / 2) / √a + D / (a * (1 - θ))) * r k ^ (1 - θ) := by
        rw [add_mul, mul_div_assoc, mul_assoc 2]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK

/-- The distance to the limit is at most the remaining length. -/
theorem norm_sub_le_tsum_norm_sub {z : E} (hs : Summable fun k ↦ ‖x (k + 1) - x k‖)
    (hx : Tendsto x atTop (𝓝 z)) (k : ℕ) :
    ‖x k - z‖ ≤ ∑' j, ‖x (k + j + 1) - x (k + j)‖ := by
  have hd : ∀ n, dist (x (k + n)) (x (k + n.succ)) = ‖x (k + n + 1) - x (k + n)‖ := fun n ↦ by
    rw [dist_comm, dist_eq_norm]
    rfl
  have h := dist_le_tsum_dist_of_tendsto₀ (f := fun n ↦ x (k + n)) (a := z) ?_ ?_
  · simpa only [hd, add_zero, dist_eq_norm] using h
  · simp only [hd]
    exact ((summable_nat_add_iff k).2 hs).congr fun n ↦ by rw [Nat.add_comm n k]
  · exact (tendsto_add_atTop_iff_nat k).2 hx |>.congr fun n ↦ by rw [Nat.add_comm n k]

/-- **One superlinear step of the iterates**, for `θ ∈ (0, 1 / 2)`: let `r k ≥ 0` with sufficient
decrease `r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, let
`r (k + 1) ^ θ ≤ D ‖x (k + 1) - x k‖` whenever `r (k + 1) > 0`, `D > 0`, and let `x k → z`. With
`p = 1 / (2 θ) > 1` and `K = (2 / √a + D / (a (1 - θ))) (2 D) ^ p`, one has
`‖x (k + 1) - z‖ ≤ K ‖x k - z‖ ^ p` for each `k` with `r (k + 1) ≤ 1` and
`K ‖x (k + 1) - z‖ ^ (p - 1) < 1`. -/
theorem norm_sub_succ_le_mul_rpow_of_descent {z : E} (ha : 0 < a) (hD : 0 < D) (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hr : ∀ k, 0 ≤ r k)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (h2 : ∀ k, 0 < r (k + 1) → r (k + 1) ^ θ ≤ D * ‖x (k + 1) - x k‖)
    (hx : Tendsto x atTop (𝓝 z)) {k : ℕ} (hk : r (k + 1) ≤ 1)
    (hk' : (2 / √a + D / (a * (1 - θ))) * (2 * D) ^ (1 / (2 * θ)) *
      ‖x (k + 1) - z‖ ^ (1 / (2 * θ) - 1) < 1) :
    ‖x (k + 1) - z‖ ≤ (2 / √a + D / (a * (1 - θ))) * (2 * D) ^ (1 / (2 * θ)) *
      ‖x k - z‖ ^ (1 / (2 * θ)) := by
  have hθ : 0 < 1 - θ := by linarith
  obtain ⟨hs, ht⟩ := summable_and_tsum_norm_sub_le_of_descent ha hD hθ0.le (by linarith) hr h1 h2
  have hp : θ * (1 / (2 * θ)) = 1 / 2 := by field_simp
  have hp0 : 0 < 1 / (2 * θ) := by positivity
  have h3 := h2 k
  set p := 1 / (2 * θ)
  set K := 2 / √a + D / (a * (1 - θ))
  have hK : 0 ≤ K := by positivity
  set R := r (k + 1)
  have hR : 0 ≤ R := hr (k + 1)
  have he1 : ‖x (k + 1) - z‖ ≤ K * √R := by
    refine ((norm_sub_le_tsum_norm_sub hs hx (k + 1)).trans (ht (k + 1))).trans ?_
    have h4 : R ^ (1 - θ) ≤ √R := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge' hR hk (by norm_num) (by linarith)
    calc 2 * √(R / a) + D / (a * (1 - θ)) * R ^ (1 - θ)
        ≤ 2 * √(R / a) + D / (a * (1 - θ)) * √R := by gcongr
      _ = K * √R := by rw [Real.sqrt_div hR]; ring
  have hsq : √R ≤ (D * ‖x (k + 1) - x k‖) ^ p := by
    rcases hR.eq_or_lt with h0 | h0
    · rw [← h0, Real.sqrt_zero]; positivity
    · rw [Real.sqrt_eq_rpow, ← hp, Real.rpow_mul hR]
      exact Real.rpow_le_rpow (by positivity) (h3 h0) hp0.le
  -- a step is at most twice the larger of the two distances
  have key : ∀ e, ‖x k - z‖ ≤ e → ‖x (k + 1) - z‖ ≤ e →
      ‖x (k + 1) - z‖ ≤ K * (2 * D) ^ p * e ^ p := fun e h4 h5 ↦ by
    have he : 0 ≤ e := (norm_nonneg _).trans h4
    have h6 : ‖x (k + 1) - x k‖ ≤ 2 * e := by
      have := norm_sub_le (x (k + 1) - z) (x k - z)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    calc ‖x (k + 1) - z‖ ≤ K * √R := he1
      _ ≤ K * (D * (2 * e)) ^ p := by
        gcongr
        exact hsq.trans (by gcongr)
      _ = K * (2 * D) ^ p * e ^ p := by
        rw [show D * (2 * e) = 2 * D * e by ring, Real.mul_rpow (by positivity) he, mul_assoc]
  rcases le_total ‖x (k + 1) - z‖ ‖x k - z‖ with h | h
  · exact key _ le_rfl h
  · rcases (norm_nonneg (x (k + 1) - z)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have h4 := key _ h le_rfl
      have h5 : ‖x (k + 1) - z‖ ^ p = ‖x (k + 1) - z‖ ^ (p - 1) * ‖x (k + 1) - z‖ := by
        rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
      rw [h5, ← mul_assoc] at h4
      exact absurd h4 (not_le.2 (mul_lt_of_lt_one_left h0 hk'))

/-- **The superlinear regime of the iterates** `θ ∈ (0, 1 / 2)`, with the order `1 / (2 θ) > 1`:
under the hypotheses of `ConvexAnalysis.norm_sub_succ_le_mul_rpow_of_descent`, for all large `k`
`‖x (k + 1) - z‖ ≤ K ‖x k - z‖ ^ (1 / (2 θ))` with
`K = (2 / √a + D / (a (1 - θ))) (2 D) ^ (1 / (2 θ))`. -/
theorem eventually_norm_sub_succ_le_mul_rpow_of_descent {z : E} (ha : 0 < a) (hD : 0 < D)
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hr : ∀ k, 0 ≤ r k)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (h2 : ∀ k, 0 < r (k + 1) → r (k + 1) ^ θ ≤ D * ‖x (k + 1) - x k‖)
    (hx : Tendsto x atTop (𝓝 z)) :
    ∀ᶠ k in atTop, ‖x (k + 1) - z‖ ≤
      (2 / √a + D / (a * (1 - θ))) * (2 * D) ^ (1 / (2 * θ)) * ‖x k - z‖ ^ (1 / (2 * θ)) := by
  have hx1 : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 z) := (tendsto_add_atTop_iff_nat 1).2 hx
  have hd : Tendsto (fun k ↦ ‖x (k + 1) - z‖) atTop (𝓝 0) := by
    simpa using (hx1.sub_const z).norm
  have hs : Tendsto (fun k ↦ D * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    simpa using ((hx1.sub hx).norm).const_mul D
  have hp : 0 < 1 / (2 * θ) - 1 := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    linarith
  have hlim := (hd.rpow_const (.inr hp.le)).const_mul
    ((2 / √a + D / (a * (1 - θ))) * (2 * D) ^ (1 / (2 * θ)))
  rw [Real.zero_rpow hp.ne', mul_zero] at hlim
  filter_upwards [hs.eventually (gt_mem_nhds one_pos), hlim.eventually (gt_mem_nhds one_pos)]
    with k hk hk'
  refine norm_sub_succ_le_mul_rpow_of_descent ha hD hθ0 hθ1 hr h1 h2 hx (not_lt.1 fun h ↦ ?_) hk'
  linarith [h2 k (by linarith), Real.one_lt_rpow h hθ0]

end Sequence

/-! ### Descent sequences of a function with a Kurdyka–Łojasiewicz exponent -/

section Descent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x : ℕ → H}
  {z : H} {a b c θ : ℝ}

/-- `x` is a **descent sequence** of `f` with cluster point `z` and the constants `a, b > 0`: the
hypotheses (H1)–(H3) of the abstract convergence theorem of Attouch, Bolte and Svaiter
[ABS, Section 2.3][AttouchBolteSvaiter2013], as in
`ConvexAnalysis.HasKLPropertyAt.summable_norm_sub_of_descent`. The proximal point method, the
proximal gradient method and PALM produce such sequences
(`ConvexAnalysis.proximalPoint_isDescentSeqTo`, `ConvexAnalysis.proxGrad_isDescentSeqTo`,
`ConvexAnalysis.palm_isDescentSeqTo`), with constants given by the step sizes. -/
structure IsDescentSeqTo (f : H → EReal) (a b : ℝ) (x : ℕ → H) (z : H) : Prop where
  /-- The constant of the sufficient decrease is positive. -/
  pos_left : 0 < a
  /-- The constant of the relative error is positive. -/
  pos_right : 0 < b
  /-- (H1), sufficient decrease. -/
  add_mul_norm_sq_le : ∀ k,
    f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k)
  /-- (H2), relative error: a small limiting subgradient at the new point. -/
  exists_norm_le : ∀ k, ∃ w ∈ limitingSubdifferential f (x (k + 1)), ‖w‖ ≤ b * ‖x (k + 1) - x k‖
  /-- (H3), a subsequence that converges to `z` with its values. -/
  exists_subseq : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 z) ∧
    Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z))

namespace IsDescentSeqTo

/-- A descent sequence converges to its cluster point `z` and has finite length, if `f` has the
Kurdyka–Łojasiewicz property at `z` [ABS, Theorem 2.9][AttouchBolteSvaiter2013]. -/
theorem summable_and_tendsto (h : IsDescentSeqTo f a b x z) (hKL : HasKLPropertyAt f z) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 z) :=
  ⟨hKL.summable_norm_sub_of_descent h.pos_left h.add_mul_norm_sq_le h.exists_norm_le
      h.exists_subseq,
    hKL.tendsto_of_descent h.pos_left h.add_mul_norm_sq_le h.exists_norm_le h.exists_subseq⟩

/-- **The gaps of a descent sequence**: if `f z = r` is real, then from `k = 1` on the values are
real, the gaps `f (x k) - f z` are nonnegative and satisfy sufficient decrease, and they tend to
`0`. (`f (x 0)` may be `⊤`.) -/
theorem gap (h : IsDescentSeqTo f a b x z) {r : ℝ} (hr : f z = r) :
    (∀ k, f (x (k + 1)) = ((f (x (k + 1))).toReal : EReal)) ∧
      (∀ k, 0 ≤ (f (x (k + 1))).toReal - (f z).toReal) ∧
      (∀ k, (f (x (k + 2))).toReal - (f z).toReal + a * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤
        (f (x (k + 1))).toReal - (f z).toReal) ∧
      Tendsto (fun k ↦ (f (x k)).toReal - (f z).toReal) atTop (𝓝 0) := by
  have hlim := tendsto_apply_of_descent h.pos_left h.add_mul_norm_sq_le h.exists_subseq
  rw [hr] at hlim
  obtain ⟨h1, h2, h3, h4⟩ := descent_toReal h.pos_left h.add_mul_norm_sq_le
    (fun k ↦ let ⟨_, hw, _⟩ := h.exists_norm_le k; hw.1) hlim
  rw [hr, EReal.toReal_coe]
  exact ⟨h1, fun k ↦ sub_nonneg.2 (h3 k), fun k ↦ by linarith [h4 k],
    by simpa using h2.sub_const r⟩

/-- From the first step on the values of a descent sequence are less than `⊤`, by (H2). -/
theorem apply_succ_lt_top (h : IsDescentSeqTo f a b x z) (k : ℕ) : f (x (k + 1)) < ⊤ :=
  let ⟨_, hw, _⟩ := h.exists_norm_le k; hw.1

/-- **The gaps of a descent sequence from an index `N` on**: if `f z > ⊥` and `f (x N) < ⊤`, then
the shifted sequence `x (N + ·)` with the gaps `r k = f (x (N + k)) - f z` satisfies the hypotheses
`r k ≥ 0` and `r (k + 1) + a ‖x (N + k + 1) - x (N + k)‖² ≤ r k` of the results on sequences in a
normed space. For `N ≥ 1` the condition `f (x N) < ⊤` holds
(`ConvexAnalysis.IsDescentSeqTo.apply_succ_lt_top`); for `N = 0` it says that the starting point has
a finite value. -/
theorem shift (h : IsDescentSeqTo f a b x z) (hz : ⊥ < f z) {N : ℕ} (hN : f (x N) < ⊤) :
    (∀ k, 0 ≤ (f (x (N + k))).toReal - (f z).toReal) ∧
      ∀ k, (f (x (N + (k + 1)))).toReal - (f z).toReal +
        a * ‖x (N + (k + 1)) - x (N + k)‖ ^ 2 ≤ (f (x (N + k))).toReal - (f z).toReal := by
  have hanti := antitone_of_descent h.pos_left h.add_mul_norm_sq_le
  have hle : ∀ k, f z ≤ f (x k) := hanti.le_of_tendsto
    (tendsto_apply_of_descent h.pos_left h.add_mul_norm_sq_le h.exists_subseq)
  have hcoe : ∀ k, f (x (N + k)) = ((f (x (N + k))).toReal : EReal) := fun k ↦
    (EReal.coe_toReal ((hanti (Nat.le_add_right N k)).trans_lt hN).ne
      (hz.trans_le (hle _)).ne').symm
  have hfz : f z ≠ ⊤ := ((hle N).trans_lt hN).ne
  refine ⟨fun k ↦ sub_nonneg.2 (EReal.toReal_le_toReal (hle _) hz.ne' ?_), fun k ↦ ?_⟩
  · rw [hcoe]; exact EReal.coe_ne_top _
  · have h1 := h.add_mul_norm_sq_le (N + k)
    change f (x (N + (k + 1))) + _ ≤ _ at h1
    rw [hcoe k, hcoe (k + 1), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    change (f (x (N + (k + 1)))).toReal + a * ‖x (N + (k + 1)) - x (N + k)‖ ^ 2 ≤ _ at h1
    linarith

/-- A descent sequence of finite length converges to its cluster point `z`. -/
theorem tendsto_of_summable (h : IsDescentSeqTo f a b x z)
    (hs : Summable fun k ↦ ‖x (k + 1) - x k‖) : Tendsto x atTop (𝓝 z) := by
  obtain ⟨ψ, hψ, hxψ, -⟩ := h.exists_subseq
  refine tendsto_nhds_of_cauchySeq_of_subseq (cauchySeq_of_summable_dist ?_) hψ.tendsto_atTop hxψ
  exact hs.congr fun k ↦ by rw [dist_comm, dist_eq_norm]

/-! #### Rates from a known index -/

section KnownIndex

variable {D : ℝ} {N : ℕ}

/-- **The remaining length in terms of the gap, from a known index on**, for a general
desingularizing function `φ`; special case of
[Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015] (exact steps and constant
parameters): if `f z > ⊥`, `f (x N) < ⊤`, `f (x N) - f z < η`, and for `k ≥ N` the KL inequality
with the relative error `1 ≤ φ' (f (x (k + 1)) - f z) b ‖x (k + 1) - x k‖` holds whenever
`f (x (k + 1)) > f z`, then
`∑ j ≥ N, ‖x (j + 1) - x j‖ ≤ 2 √((f (x N) - f z) / a) + (b / a) φ (f (x (N + 1)) - f z)`. -/
theorem summable_and_tsum_le_of_forall_ge (h : IsDescentSeqTo f a b x z) (hz : ⊥ < f z)
    (hN : f (x N) < ⊤) {η : ℝ} {φ : ℝ → ℝ} (hφ : IsDesingularizing η φ)
    (hNη : (f (x N)).toReal - (f z).toReal < η)
    (hL : ∀ k ≥ N, 0 < (f (x (k + 1))).toReal - (f z).toReal →
      1 ≤ deriv φ ((f (x (k + 1))).toReal - (f z).toReal) * (b * ‖x (k + 1) - x k‖)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∑' j, ‖x (N + j + 1) - x (N + j)‖ ≤ 2 * √(((f (x N)).toReal - (f z).toReal) / a) +
        b / a * φ ((f (x (N + 1))).toReal - (f z).toReal) := by
  obtain ⟨h0, h1⟩ := h.shift hz hN
  obtain ⟨hs, ht⟩ := summable_and_tsum_norm_sub_le_of_kl (x := fun k ↦ x (N + k))
    (r := fun k ↦ (f (x (N + k))).toReal - (f z).toReal) hφ h.pos_left h.pos_right.le h0 hNη h1
    fun k ↦ hL (N + k) (Nat.le_add_right N k)
  refine ⟨(summable_nat_add_iff N).1 (hs.congr fun k ↦ ?_), ?_⟩
  · rw [show N + (k + 1) = k + N + 1 by omega, Nat.add_comm N k]
  · simpa only [← Nat.add_assoc, Nat.add_zero] using ht 0

/-- **Convergence from a Łojasiewicz inequality along the sequence**: if `f z > ⊥`, `f (x N) < ⊤`
and `(f (x (k + 1)) - f z) ^ θ ≤ D ‖x (k + 1) - x k‖` for all `k ≥ N` with `f (x (k + 1)) > f z`,
`D > 0`, `θ ∈ [0, 1)`, then the descent sequence has finite length and converges to `z`. -/
theorem summable_and_tendsto_of_forall_ge (h : IsDescentSeqTo f a b x z) (hz : ⊥ < f z)
    (hN : f (x N) < ⊤) (hD : 0 < D) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hL : ∀ k ≥ N, 0 < (f (x (k + 1))).toReal - (f z).toReal →
      ((f (x (k + 1))).toReal - (f z).toReal) ^ θ ≤ D * ‖x (k + 1) - x k‖) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨h0, h1⟩ := h.shift hz hN
  have hs := (summable_and_tsum_norm_sub_le_of_descent (x := fun k ↦ x (N + k)) h.pos_left hD hθ0
    hθ1 h0 h1 fun k ↦ hL (N + k) (Nat.le_add_right N k)).1
  have hs' : Summable fun k ↦ ‖x (k + 1) - x k‖ := (summable_nat_add_iff N).1 <| hs.congr fun k ↦ by
    rw [show N + (k + 1) = k + N + 1 by omega, Nat.add_comm N k]
  exact ⟨hs', h.tendsto_of_summable hs'⟩

/-- **Finite termination from a known index on** (`θ = 0`): if `f z > ⊥`, `f (x N) < ⊤` and
`1 ≤ D ‖x (k + 1) - x k‖` for all `k ≥ N` with `f (x (k + 1)) > f z`, `D > 0`, then `x (N + k) = z`
for all `k ≥ (D² / a) (f (x N) - f z)`. -/
theorem forall_eq_of_forall_ge (h : IsDescentSeqTo f a b x z) (hz : ⊥ < f z)
    (hN : f (x N) < ⊤) (hD : 0 < D)
    (hL : ∀ k ≥ N, 0 < (f (x (k + 1))).toReal - (f z).toReal → 1 ≤ D * ‖x (k + 1) - x k‖)
    {k : ℕ} (hk : D ^ 2 / a * ((f (x N)).toReal - (f z).toReal) ≤ k) : x (N + k) = z := by
  obtain ⟨h0, h1⟩ := h.shift hz hN
  have hx := (h.summable_and_tendsto_of_forall_ge hz hN hD le_rfl one_pos
    (by simpa only [Real.rpow_zero] using hL)).2
  have hstep := fun j ↦ (eq_zero_and_eq_of_descent (x := fun k ↦ x (N + k)) h.pos_left hD h0 h1
    (fun k ↦ hL (N + k) (Nat.le_add_right N k)) hk j).2
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun j ↦ (hstep j).symm)
    (((tendsto_add_atTop_iff_nat (N + k)).2 hx).congr fun j ↦ ?_)
  rw [show j + (N + k) = N + (k + j) by omega]

/-- **Linear convergence from a known index on**, for `θ ∈ [0, 1 / 2]`: let `f z > ⊥`, `f (x N) < ⊤`
and `(f (x (k + 1)) - f z) ^ θ ≤ D ‖x (k + 1) - x k‖` for all `k ≥ N` with `f (x (k + 1)) > f z`,
`D > 0`. With `g = f (x N) - f z` and `q = (1 + a / D² g ^ (2 θ - 1))⁻¹`, for every `k`,
* `f (x (N + k)) - f z ≤ q ^ k g`,
* `∑ j ≥ N + k, ‖x (j + 1) - x j‖ ≤ K √q ^ k`, `K = 2 √(g / a) + D / (a (1 - θ)) g ^ (1 - θ)`,

and the sum bounds `‖x (N + k) - z‖` (`ConvexAnalysis.norm_sub_le_tsum_norm_sub` with
`ConvexAnalysis.IsDescentSeqTo.summable_and_tendsto_of_forall_ge`). For `θ = 1 / 2` see
`ConvexAnalysis.IsDescentSeqTo.forall_le_pow_half_of_forall_ge`. -/
theorem forall_le_pow_of_forall_ge (h : IsDescentSeqTo f a b x z) (hz : ⊥ < f z)
    (hN : f (x N) < ⊤) (hD : 0 < D) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (hL : ∀ k ≥ N, 0 < (f (x (k + 1))).toReal - (f z).toReal →
      ((f (x (k + 1))).toReal - (f z).toReal) ^ θ ≤ D * ‖x (k + 1) - x k‖) (k : ℕ) :
    (f (x (N + k))).toReal - (f z).toReal ≤
        (1 + a / D ^ 2 * ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1))⁻¹ ^ k *
          ((f (x N)).toReal - (f z).toReal) ∧
      ∑' j, ‖x (N + k + j + 1) - x (N + k + j)‖ ≤
        (2 * √(((f (x N)).toReal - (f z).toReal) / a) +
            D / (a * (1 - θ)) * ((f (x N)).toReal - (f z).toReal) ^ (1 - θ)) *
          √(1 + a / D ^ 2 * ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1))⁻¹ ^ k := by
  obtain ⟨h0, h1⟩ := h.shift hz hN
  simpa only [← Nat.add_assoc, Nat.add_zero] using
    le_pow_and_tsum_le_pow_of_descent (x := fun k ↦ x (N + k))
    (r := fun k ↦ (f (x (N + k))).toReal - (f z).toReal) h.pos_left hD hθ0 hθ1 h0 h1
    (fun k ↦ hL (N + k) (Nat.le_add_right N k)) k

/-- **Linear convergence from a known index on, for `θ = 1 / 2`**: let `f z > ⊥`, `f (x N) < ⊤` and
`√(f (x (k + 1)) - f z) ≤ D ‖x (k + 1) - x k‖` for all `k ≥ N` with `f (x (k + 1)) > f z`, `D > 0`.
With `g = f (x N) - f z` and `q = (1 + a / D²)⁻¹`, for every `k`,
`f (x (N + k)) - f z ≤ q ^ k g` and `‖x (N + k) - z‖ ≤ 2 (1 / √a + D / a) √g √q ^ k`. -/
theorem forall_le_pow_half_of_forall_ge (h : IsDescentSeqTo f a b x z) (hz : ⊥ < f z)
    (hN : f (x N) < ⊤) (hD : 0 < D)
    (hL : ∀ k ≥ N, 0 < (f (x (k + 1))).toReal - (f z).toReal →
      ((f (x (k + 1))).toReal - (f z).toReal) ^ (1 / 2 : ℝ) ≤ D * ‖x (k + 1) - x k‖) (k : ℕ) :
    (f (x (N + k))).toReal - (f z).toReal ≤
        (1 + a / D ^ 2)⁻¹ ^ k * ((f (x N)).toReal - (f z).toReal) ∧
      ‖x (N + k) - z‖ ≤
        2 * (1 / √a + D / a) * √((f (x N)).toReal - (f z).toReal) * √(1 + a / D ^ 2)⁻¹ ^ k := by
  obtain ⟨hs, hx⟩ := h.summable_and_tendsto_of_forall_ge hz hN hD (by norm_num) (by norm_num) hL
  obtain ⟨h1, h2⟩ := h.forall_le_pow_of_forall_ge hz hN hD (by norm_num) le_rfl hL k
  have e : (2 * (1 / 2) - 1 : ℝ) = 0 := by norm_num
  rw [e, Real.rpow_zero, mul_one] at h1 h2
  refine ⟨h1, (norm_sub_le_tsum_norm_sub hs hx _).trans (h2.trans_eq ?_)⟩
  rw [Real.sqrt_div' _ h.pos_left.le, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  ring

/-- **Superlinear values from a known index on**, of interest for `θ ∈ (0, 1 / 2)`: if `f z > ⊥`,
`f (x N) < ⊤` and `(f (x (k + 1)) - f z) ^ θ ≤ D ‖x (k + 1) - x k‖` for all `k ≥ N` with
`f (x (k + 1)) > f z`, `D > 0`, `θ > 0`, then
`f (x (k + 1)) - f z ≤ (D² / a (f (x k) - f z)) ^ (1 / (2 θ))` for all `k ≥ N`. -/
theorem succ_le_mul_rpow_of_forall_ge (h : IsDescentSeqTo f a b x z) (hz : ⊥ < f z)
    (hN : f (x N) < ⊤) (hD : 0 < D) (hθ0 : 0 < θ)
    (hL : ∀ k ≥ N, 0 < (f (x (k + 1))).toReal - (f z).toReal →
      ((f (x (k + 1))).toReal - (f z).toReal) ^ θ ≤ D * ‖x (k + 1) - x k‖) {k : ℕ} (hk : N ≤ k) :
    (f (x (k + 1))).toReal - (f z).toReal ≤
      (D ^ 2 / a * ((f (x k)).toReal - (f z).toReal)) ^ (1 / (2 * θ)) := by
  obtain ⟨h0, h1⟩ := h.shift hz hN
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have ha := h.pos_left
  exact succ_le_mul_rpow_of_rpow_succ_le_mul_sub (by positivity) (by positivity) (h0 j) (h0 (j + 1))
    fun hpos ↦ rpow_two_mul_le_of_descent ha hpos.le (h1 j) (hL (N + j) hk hpos)

/-- **Superlinear iterates**, for `θ ∈ (0, 1 / 2)`, from the hypotheses of
`ConvexAnalysis.IsDescentSeqTo.succ_le_mul_rpow_of_forall_ge`: for all large `k`
`‖x (k + 1) - z‖ ≤ K ‖x k - z‖ ^ (1 / (2 θ))` with
`K = (2 / √a + D / (a (1 - θ))) (2 D) ^ (1 / (2 θ))`. Even if the Łojasiewicz inequality holds from
the start, this needs `x k` close to `z`: "large" means `k ≥ N`, `f (x (k + 1)) - f z ≤ 1` and
`K ‖x (k + 1) - z‖ ^ (1 / (2 θ) - 1) < 1`
(`ConvexAnalysis.norm_sub_succ_le_mul_rpow_of_descent`). -/
theorem eventually_norm_sub_succ_le_mul_rpow_of_forall_ge (h : IsDescentSeqTo f a b x z)
    (hz : ⊥ < f z) (hN : f (x N) < ⊤) (hD : 0 < D) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hL : ∀ k ≥ N, 0 < (f (x (k + 1))).toReal - (f z).toReal →
      ((f (x (k + 1))).toReal - (f z).toReal) ^ θ ≤ D * ‖x (k + 1) - x k‖) :
    ∀ᶠ k in atTop, ‖x (k + 1) - z‖ ≤
      (2 / √a + D / (a * (1 - θ))) * (2 * D) ^ (1 / (2 * θ)) * ‖x k - z‖ ^ (1 / (2 * θ)) := by
  obtain ⟨h0, h1⟩ := h.shift hz hN
  have hx := (h.summable_and_tendsto_of_forall_ge hz hN hD hθ0.le (by linarith) hL).2
  obtain ⟨m, hm⟩ := eventually_atTop.1 <| eventually_norm_sub_succ_le_mul_rpow_of_descent
    (x := fun k ↦ x (N + k)) h.pos_left hD hθ0 hθ1 h0 h1
    (fun k ↦ hL (N + k) (Nat.le_add_right N k))
    (((tendsto_add_atTop_iff_nat N).2 hx).congr fun k ↦ by rw [Nat.add_comm])
  filter_upwards [eventually_ge_atTop (N + m)] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ k by omega)
  exact hm j (by omega)

/-- **Sublinear convergence from a known index on**, for `θ ∈ (1 / 2, 1)`: let `f z > ⊥`,
`f (x N) < ⊤` and `(f (x (k + 1)) - f z) ^ θ ≤ D ‖x (k + 1) - x k‖` for all `k ≥ N` with
`f (x (k + 1)) > f z`, `D > 0`. With `g = f (x N) - f z`,
`κ = (2 θ - 1) / (D² / a + g ^ (2 θ - 1))` and `R k = g ^ (1 - 2 θ) + κ k`, for every `k`,
* `f (x (N + k)) - f z ≤ R k ^ (-1 / (2 θ - 1))`,
* `∑ j ≥ N + k, ‖x (j + 1) - x j‖ ≤ K R k ^ (-(1 - θ) / (2 θ - 1))`,
  `K = 2 g ^ (θ - 1 / 2) / √a + D / (a (1 - θ))`,

and the sum bounds `‖x (N + k) - z‖` (`ConvexAnalysis.norm_sub_le_tsum_norm_sub` with
`ConvexAnalysis.IsDescentSeqTo.summable_and_tendsto_of_forall_ge`). -/
theorem forall_le_rpow_of_forall_ge (h : IsDescentSeqTo f a b x z) (hz : ⊥ < f z)
    (hN : f (x N) < ⊤) (hD : 0 < D) (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (hL : ∀ k ≥ N, 0 < (f (x (k + 1))).toReal - (f z).toReal →
      ((f (x (k + 1))).toReal - (f z).toReal) ^ θ ≤ D * ‖x (k + 1) - x k‖) (k : ℕ) :
    (f (x (N + k))).toReal - (f z).toReal ≤
        (((f (x N)).toReal - (f z).toReal) ^ (1 - 2 * θ) + (2 * θ - 1) /
          (D ^ 2 / a + ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1)) * k) ^
            (-(1 / (2 * θ - 1))) ∧
      ∑' j, ‖x (N + k + j + 1) - x (N + k + j)‖ ≤
        (2 * ((f (x N)).toReal - (f z).toReal) ^ (θ - 1 / 2) / √a + D / (a * (1 - θ))) *
          (((f (x N)).toReal - (f z).toReal) ^ (1 - 2 * θ) + (2 * θ - 1) /
            (D ^ 2 / a + ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1)) * k) ^
              (-((1 - θ) / (2 * θ - 1))) := by
  obtain ⟨h0, h1⟩ := h.shift hz hN
  simpa only [← Nat.add_assoc, Nat.add_zero] using
    le_rpow_and_tsum_le_rpow_of_descent (x := fun k ↦ x (N + k))
    (r := fun k ↦ (f (x (N + k))).toReal - (f z).toReal) h.pos_left hD hθ0 hθ1 h0 h1
    (fun k ↦ hL (N + k) (Nat.le_add_right N k)) k

end KnownIndex

/-! #### Rates under a Kurdyka–Łojasiewicz exponent at the cluster point -/

/-- **The remaining length in terms of the gap**, for a desingularizing function `φ` of `f` at `z`;
special case of [Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015] (exact steps
and constant parameters; there for proper lower semicontinuous `f`): let `f` have the
Kurdyka–Łojasiewicz property at the cluster point `z` with `φ` on `[0, η)`, that is,
`φ' (f y - f z) ‖u‖ ≥ 1` for `u ∈ ∂_L f y`, for `y` near `z` with `f z < f y < f z + η`. Then for
all large `k` the gap `f (x k) - f z` is less than `η` and
`∑ j ≥ k, ‖x (j + 1) - x j‖ ≤ 2 √((f (x k) - f z) / a) + (b / a) φ (f (x (k + 1)) - f z)`. The
left-hand side bounds `‖x k - z‖` (`ConvexAnalysis.norm_sub_le_tsum_norm_sub`). "Large" means
`k ≥ 1` and that from `k` on the iterates stay in the neighbourhood of `z` and the range of values
of the KL inequality. -/
theorem eventually_tsum_le (h : IsDescentSeqTo f a b x z) {η : ℝ} {φ : ℝ → ℝ} (hη : 0 < η)
    (hφ : IsDesingularizing η φ) (hz : (limitingSubdifferential f z).Nonempty)
    (hev : ∀ᶠ y in 𝓝 z, f z < f y → f y < f z + (η : ℝ) → ∀ u ∈ limitingSubdifferential f y,
      1 ≤ deriv φ ((f y).toReal - (f z).toReal) * ‖u‖) :
    ∀ᶠ k in atTop, (f (x k)).toReal - (f z).toReal < η ∧
      ∑' j, ‖x (k + j + 1) - x (k + j)‖ ≤ 2 * √(((f (x k)).toReal - (f z).toReal) / a) +
        b / a * φ ((f (x (k + 1))).toReal - (f z).toReal) := by
  have hx := (h.summable_and_tendsto ⟨hz, η, hη, φ, hφ, hev⟩).2
  obtain ⟨u₀, hu₀⟩ := hz
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  have hz' : ⊥ < f z := by rw [hr]; exact EReal.bot_lt_coe r
  obtain ⟨hfx, -, -, hglim⟩ := h.gap hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx.eventually hev).and
    (hglim.eventually (gt_mem_nhds hη)))
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  have hk1 : f (x k) < ⊤ := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact h.apply_succ_lt_top m
  refine ⟨(hN k (by omega)).2, (h.summable_and_tsum_le_of_forall_ge hz' hk1 hφ
    (hN k (by omega)).2 fun j hj hpos ↦ ?_).2⟩
  obtain ⟨w, hw, hwb⟩ := h.exists_norm_le j
  obtain ⟨h3, h4⟩ := hN (j + 1) (by omega)
  refine (h3 ?_ ?_ w hw).trans (mul_le_mul_of_nonneg_left hwb (hφ.deriv_pos _ ⟨hpos, h4⟩).le)
  · rw [hr, hfx, EReal.coe_lt_coe_iff]
    rw [hr, EReal.toReal_coe] at hpos
    linarith
  · rw [hr, hfx, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    rw [hr, EReal.toReal_coe] at h4
    linarith

/-- **The Łojasiewicz inequality along a descent sequence**: if `f` has the
Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` at `z` with constant `c`, then for all large `k`
`(f (x (k + 1)) - f z) ^ θ ≤ c b ‖x (k + 1) - x k‖` if `f (x (k + 1)) > f z`: this holds as soon as
the iterates stay in the neighbourhood of `z` and the range of values of the Łojasiewicz
inequality. It is all that the rates use besides (H1)–(H3). If it holds from a known index on, for
example because the Łojasiewicz inequality is global, the results `…_of_forall_ge` above give the
rates from that index. -/
theorem eventually_rpow_le (h : IsDescentSeqTo f a b x z) (hKL : HasKLExponentAtWith c f z θ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∀ᶠ k in atTop, 0 < (f (x (k + 1))).toReal - (f z).toReal →
      ((f (x (k + 1))).toReal - (f z).toReal) ^ θ ≤ c * b * ‖x (k + 1) - x k‖ := by
  have hx := (h.summable_and_tendsto (HasKLExponentAt.hasKLPropertyAt ⟨c, hKL⟩ hθ0 hθ1)).2
  obtain ⟨u₀, hu₀⟩ := hKL.nonempty
  obtain ⟨η, hη, hev⟩ := hKL.exists_eventually_rpow_le
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  obtain ⟨hfx, -, -, hglim⟩ := h.gap hr
  filter_upwards [(tendsto_add_atTop_iff_nat 1).2 hx |>.eventually hev,
    (tendsto_add_atTop_iff_nat 1).2 hglim |>.eventually (gt_mem_nhds hη)] with k hk hkη hpos
  obtain ⟨w, hw, hwb⟩ := h.exists_norm_le k
  have h3 := hk (by rw [hr, hfx, EReal.coe_lt_coe_iff]; rw [hr, EReal.toReal_coe] at hpos; linarith)
    (by rw [hr, hfx, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        rw [hr, EReal.toReal_coe] at hkη; linarith) w hw
  rw [mul_assoc]
  exact h3.trans (mul_le_mul_of_nonneg_left hwb hKL.pos.le)

/-- The hypotheses of the rates from a known index `N` hold for all large `N`: `f z > ⊥`,
`f (x N) < ⊤`, and the Łojasiewicz inequality along the sequence from `N` on. -/
private theorem eventually_forall_ge (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    0 < c * b ∧ ⊥ < f z ∧ ∀ᶠ N in atTop, f (x N) < ⊤ ∧
      ∀ k ≥ N, 0 < (f (x (k + 1))).toReal - (f z).toReal →
        ((f (x (k + 1))).toReal - (f z).toReal) ^ θ ≤ c * b * ‖x (k + 1) - x k‖ := by
  obtain ⟨u₀, hu₀⟩ := hKL.nonempty
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  refine ⟨mul_pos hKL.pos h.pos_right, by rw [hr]; exact EReal.bot_lt_coe r, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 (h.eventually_rpow_le hKL hθ0 hθ1),
    eventually_ge_atTop 1] with N hN hN1
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  exact ⟨h.apply_succ_lt_top m, hN⟩

/-- **Finite termination for the exponent `0`**; special case of
[Frankel–Garrigos–Peypouquet, Theorem 4 (i)][FrankelGarrigosPeypouquet2015] (exact steps and
constant parameters), and
[Bento–Mordukhovich–Mota–Nesterov, Theorems 2 (i) and 3 (i)][BentoMordukhovichMotaNesterov2025]: if
`f` has the Kurdyka–Łojasiewicz exponent `0` at the cluster point `z` with constant `c`, then for
all large `N` the descent sequence is at `z` from the index `N + ((c b)² / a) (f (x N) - f z)` on.
"Large" means `N ≥ 1` and that from `N` on the inequality of
`ConvexAnalysis.IsDescentSeqTo.eventually_rpow_le` holds. -/
theorem eventually_forall_eq (h : IsDescentSeqTo f a b x z) (hKL : HasKLExponentAtWith c f z 0) :
    ∀ᶠ N in atTop, ∀ k : ℕ, (c * b) ^ 2 / a * ((f (x N)).toReal - (f z).toReal) ≤ k →
      x (N + k) = z := by
  obtain ⟨hD, hz, hev⟩ := h.eventually_forall_ge hKL le_rfl one_pos
  filter_upwards [hev] with N ⟨hN, hL⟩ k hk
  exact h.forall_eq_of_forall_ge hz hN hD (by simpa only [Real.rpow_zero] using hL) hk

/-- **Linear convergence for an exponent `θ ∈ [0, 1 / 2]`**, with explicit constants; special case
of [Frankel–Garrigos–Peypouquet, Theorem 4 (ii)][FrankelGarrigosPeypouquet2015] (exact steps and
constant parameters; `θ = 0`, which belongs to the finite case there, is allowed here): let `f` have
the Kurdyka–Łojasiewicz exponent `θ` at the cluster point `z` of a descent sequence, with constant
`c`. For all large `N`, with `g = f (x N) - f z` and `q = (1 + a / (c b)² g ^ (2 θ - 1))⁻¹`, for
every `k`,
* `f (x (N + k)) - f z ≤ q ^ k g`,
* `∑ j ≥ N + k, ‖x (j + 1) - x j‖ ≤ K √q ^ k`, `K = 2 √(g / a) + c b / (a (1 - θ)) g ^ (1 - θ)`,

and the sum bounds `‖x (N + k) - z‖` (`ConvexAnalysis.norm_sub_le_tsum_norm_sub`). For `θ = 1 / 2`
the factor is `q = (c b)² / ((c b)² + a)`, independent of `N`
(`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow_half`). For `θ < 1 / 2` it tends to `0` as
`N → ∞` as long as the gaps are positive, see
`ConvexAnalysis.IsDescentSeqTo.eventually_succ_le_mul_rpow`; once a gap is `0`, the sequence has
stopped and both bounds are `0`. "Large" means `N ≥ 1` and that from `N` on the inequality of
`ConvexAnalysis.IsDescentSeqTo.eventually_rpow_le` holds. -/
theorem eventually_forall_le_pow (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    ∀ᶠ N in atTop, ∀ k,
      (f (x (N + k))).toReal - (f z).toReal ≤
        (1 + a / (c * b) ^ 2 * ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1))⁻¹ ^ k *
          ((f (x N)).toReal - (f z).toReal) ∧
      ∑' j, ‖x (N + k + j + 1) - x (N + k + j)‖ ≤
        (2 * √(((f (x N)).toReal - (f z).toReal) / a) +
            c * b / (a * (1 - θ)) * ((f (x N)).toReal - (f z).toReal) ^ (1 - θ)) *
          √(1 + a / (c * b) ^ 2 * ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1))⁻¹ ^ k := by
  obtain ⟨hD, hz, hev⟩ := h.eventually_forall_ge hKL hθ0 (by linarith)
  filter_upwards [hev] with N ⟨hN, hL⟩
  exact h.forall_le_pow_of_forall_ge hz hN hD hθ0 hθ1 hL

/-- **Linear convergence for the exponent `1 / 2`**, with explicit constants; special case of
[Frankel–Garrigos–Peypouquet, Theorem 4 (ii)][FrankelGarrigosPeypouquet2015] (exact steps and
constant parameters): let `f` have the Kurdyka–Łojasiewicz exponent `1 / 2` at the cluster point `z`
of a descent sequence, with constant `c`. For all large `N`, with `g = f (x N) - f z` and
`q = (1 + a / (c b)²)⁻¹`, for every `k`, `f (x (N + k)) - f z ≤ q ^ k g` and
`‖x (N + k) - z‖ ≤ 2 (1 / √a + c b / a) √g √q ^ k`. "Large" means `N ≥ 1` and that from `N` on the
inequality of `ConvexAnalysis.IsDescentSeqTo.eventually_rpow_le` holds. -/
theorem eventually_forall_le_pow_half (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z (1 / 2)) :
    ∀ᶠ N in atTop, ∀ k,
      (f (x (N + k))).toReal - (f z).toReal ≤
        (1 + a / (c * b) ^ 2)⁻¹ ^ k * ((f (x N)).toReal - (f z).toReal) ∧
      ‖x (N + k) - z‖ ≤ 2 * (1 / √a + c * b / a) * √((f (x N)).toReal - (f z).toReal) *
        √(1 + a / (c * b) ^ 2)⁻¹ ^ k := by
  obtain ⟨hD, hz, hev⟩ := h.eventually_forall_ge hKL (by norm_num) (by norm_num)
  filter_upwards [hev] with N ⟨hN, hL⟩
  exact h.forall_le_pow_half_of_forall_ge hz hN hD hL

/-- **Superlinear convergence of the values for an exponent `θ ∈ (0, 1 / 2)`**, with the order
`1 / (2 θ) > 1`; variant of
[Bento–Mordukhovich–Mota–Nesterov, Theorem 2 (ii)][BentoMordukhovichMotaNesterov2025], which
states superlinear convergence without an order. If `f` has the Kurdyka–Łojasiewicz exponent
`θ > 0` at the cluster point `z` with constant `c`, then for all large `k`
`f (x (k + 1)) - f z ≤ ((c b)² / a (f (x k) - f z)) ^ (1 / (2 θ))`. The inequality holds for all
`θ ∈ (0, 1)`, but it says little for `θ ≥ 1 / 2`. "Large" means `k ≥ 1` and that from `k` on the
inequality of `ConvexAnalysis.IsDescentSeqTo.eventually_rpow_le` holds. -/
theorem eventually_succ_le_mul_rpow (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ k in atTop, (f (x (k + 1))).toReal - (f z).toReal ≤
      ((c * b) ^ 2 / a * ((f (x k)).toReal - (f z).toReal)) ^ (1 / (2 * θ)) := by
  obtain ⟨hD, hz, hev⟩ := h.eventually_forall_ge hKL hθ0.le hθ1
  filter_upwards [hev] with N ⟨hN, hL⟩
  exact h.succ_le_mul_rpow_of_forall_ge hz hN hD hθ0 hL le_rfl

/-- **Superlinear convergence of the iterates for an exponent `θ ∈ (0, 1 / 2)`**, with the order
`1 / (2 θ) > 1`; variant of
[Bento–Mordukhovich–Mota–Nesterov, Theorem 3 (ii)][BentoMordukhovichMotaNesterov2025], proved here
with an order and a constant: if `f` has the Kurdyka–Łojasiewicz exponent `θ` at the cluster point
`z` with constant `c`, then for all large `k` `‖x (k + 1) - z‖ ≤ K ‖x k - z‖ ^ (1 / (2 θ))` with
`K = (2 / √a + c b / (a (1 - θ))) (2 c b) ^ (1 / (2 θ))`. "Large" means `k ≥ 1`, that from `k` on
the inequality of `ConvexAnalysis.IsDescentSeqTo.eventually_rpow_le` holds, and that `x (k + 1)` is
close to `z` as made precise in
`ConvexAnalysis.IsDescentSeqTo.eventually_norm_sub_succ_le_mul_rpow_of_forall_ge`. -/
theorem eventually_norm_sub_succ_le_mul_rpow (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    ∀ᶠ k in atTop, ‖x (k + 1) - z‖ ≤
      (2 / √a + c * b / (a * (1 - θ))) * (2 * (c * b)) ^ (1 / (2 * θ)) *
        ‖x k - z‖ ^ (1 / (2 * θ)) := by
  obtain ⟨hD, hz, hev⟩ := h.eventually_forall_ge hKL hθ0.le (by linarith)
  obtain ⟨N, hN, hL⟩ := hev.exists
  exact h.eventually_norm_sub_succ_le_mul_rpow_of_forall_ge hz hN hD hθ0 hθ1 hL

/-- **Sublinear convergence for an exponent `θ ∈ (1 / 2, 1)`**, with explicit constants; special
case of [Frankel–Garrigos–Peypouquet, Theorem 4 (iii)][FrankelGarrigosPeypouquet2015] (exact steps
and constant parameters): let `f` have the Kurdyka–Łojasiewicz exponent `θ` at the cluster point `z`
of a descent sequence, with constant `c`. For all large `N`, with `g = f (x N) - f z`,
`κ = (2 θ - 1) / ((c b)² / a + g ^ (2 θ - 1))` and `R k = g ^ (1 - 2 θ) + κ k`, for every `k`,
* `f (x (N + k)) - f z ≤ R k ^ (-1 / (2 θ - 1))`,
* `∑ j ≥ N + k, ‖x (j + 1) - x j‖ ≤ K R k ^ (-(1 - θ) / (2 θ - 1))`,
  `K = 2 g ^ (θ - 1 / 2) / √a + c b / (a (1 - θ))`,

and the sum bounds `‖x (N + k) - z‖` (`ConvexAnalysis.norm_sub_le_tsum_norm_sub`). "Large" means
`N ≥ 1` and that from `N` on the inequality of
`ConvexAnalysis.IsDescentSeqTo.eventually_rpow_le` holds. -/
theorem eventually_forall_le_rpow (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1) :
    ∀ᶠ N in atTop, ∀ k : ℕ,
      (f (x (N + k))).toReal - (f z).toReal ≤
        (((f (x N)).toReal - (f z).toReal) ^ (1 - 2 * θ) + (2 * θ - 1) /
          ((c * b) ^ 2 / a + ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1)) * k) ^
            (-(1 / (2 * θ - 1))) ∧
      ∑' j, ‖x (N + k + j + 1) - x (N + k + j)‖ ≤
        (2 * ((f (x N)).toReal - (f z).toReal) ^ (θ - 1 / 2) / √a + c * b / (a * (1 - θ))) *
          (((f (x N)).toReal - (f z).toReal) ^ (1 - 2 * θ) + (2 * θ - 1) /
            ((c * b) ^ 2 / a + ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1)) * k) ^
              (-((1 - θ) / (2 * θ - 1))) := by
  obtain ⟨hD, hz, hev⟩ := h.eventually_forall_ge hKL (by linarith) hθ1
  filter_upwards [hev] with N ⟨hN, hL⟩
  exact h.forall_le_rpow_of_forall_ge hz hN hD hθ0 hθ1 hL

/-- A bound `u (N + k) ≤ K q ^ k` gives `u = O(q ^ k)`. -/
private theorem isBigO_pow_of_le {u : ℕ → ℝ} {N : ℕ} {K q : ℝ} (hq : 0 < q)
    (hu : ∀ k, 0 ≤ u (N + k)) (h : ∀ k, u (N + k) ≤ K * q ^ k) :
    u =O[atTop] fun k ↦ q ^ k := by
  refine IsBigO.of_bound (K / q ^ N) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.norm_of_nonneg (hu k), Real.norm_of_nonneg (by positivity), pow_add]
  refine (h k).trans_eq ?_
  field_simp

/-- A bound `u (N + k) ≤ K (B + κ k) ^ (-s)` gives `u = O(k ^ (-s))`. -/
private theorem isBigO_rpow_of_le {u : ℕ → ℝ} {N : ℕ} {K B κ s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hκ : 0 < κ) (hs : 0 ≤ s) (hu : ∀ k, 0 ≤ u (N + k))
    (h : ∀ k : ℕ, u (N + k) ≤ K * (B + κ * k) ^ (-s)) :
    u =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-s) := by
  refine IsBigO.of_bound (K * (κ / 2) ^ (-s)) ?_
  filter_upwards [eventually_ge_atTop (2 * N + 1)] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have hn0 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + k)
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast (by omega : N ≤ k)
  rw [Real.norm_of_nonneg (hu k), Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), mul_assoc,
    ← Real.mul_rpow (by positivity) hn0.le]
  refine (h k).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) hK)
  push_cast
  nlinarith

/-- **The three regimes of convergence under a Kurdyka–Łojasiewicz exponent** `θ ∈ [0, 1)`, without
constants; special case of
[Frankel–Garrigos–Peypouquet, Theorem 4][FrankelGarrigosPeypouquet2015] (exact steps and constant
parameters; their exponent is `1 - θ`): a descent sequence with cluster point `z` at which `f` has
the exponent `θ`
* reaches `z` in finitely many steps if `θ = 0`,
* converges linearly if `θ ≤ 1 / 2`: `f (x k) - f z = O(q ^ (2 k))`, `‖x k - z‖ = O(q ^ k)` with
  `q ∈ (0, 1)`,
* converges sublinearly if `θ > 1 / 2`: `f (x k) - f z = O(k ^ (-1 / (2 θ - 1)))`,
  `‖x k - z‖ = O(k ^ (-(1 - θ) / (2 θ - 1)))`.

The constants are in `ConvexAnalysis.IsDescentSeqTo.eventually_forall_eq`,
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` and
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_rpow`; the superlinear orders for
`0 < θ < 1 / 2` are in `ConvexAnalysis.IsDescentSeqTo.eventually_succ_le_mul_rpow` and
`ConvexAnalysis.IsDescentSeqTo.eventually_norm_sub_succ_le_mul_rpow`. -/
theorem rates (h : IsDescentSeqTo f a b x z) (hKL : HasKLExponentAt f z θ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    (θ = 0 → ∀ᶠ k in atTop, x k = z) ∧
    (θ ≤ 1 / 2 → ∃ q ∈ Ioo (0 : ℝ) 1,
      (fun k ↦ (f (x k)).toReal - (f z).toReal) =O[atTop] (fun k ↦ q ^ (2 * k)) ∧
      (fun k ↦ ‖x k - z‖) =O[atTop] fun k ↦ q ^ k) ∧
    (1 / 2 < θ →
      (fun k ↦ (f (x k)).toReal - (f z).toReal) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / (2 * θ - 1)))) ∧
      (fun k ↦ ‖x k - z‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  obtain ⟨hs, hx⟩ := h.summable_and_tendsto (hKL.hasKLPropertyAt hθ0 hθ1)
  obtain ⟨c, hKL⟩ := hKL
  have ha := h.pos_left
  obtain ⟨hD, hz, hev⟩ := h.eventually_forall_ge hKL hθ0 hθ1
  refine ⟨?_, fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · rintro rfl
    obtain ⟨N, hN⟩ := (h.eventually_forall_eq hKL).exists
    obtain ⟨m, hm⟩ := exists_nat_ge ((c * b) ^ 2 / a * ((f (x N)).toReal - (f z).toReal))
    filter_upwards [eventually_ge_atTop (N + m)] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_assoc]
    exact hN (m + j) (hm.trans (by push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]))
  · -- the exponent `1 / 2` gives a factor independent of the gap
    obtain ⟨N, hN, hN', -⟩ := ((h.eventually_forall_le_pow_half (hKL.mono hθ)).and hev).exists
    have hq0 : 0 < (1 + a / (c * b) ^ 2)⁻¹ := by positivity
    have hq1 : (1 + a / (c * b) ^ 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (by positivity))
    refine ⟨√(1 + a / (c * b) ^ 2)⁻¹,
      ⟨Real.sqrt_pos.2 hq0, by rwa [Real.sqrt_lt' one_pos, one_pow]⟩, ?_, ?_⟩
    · simp only [pow_mul, Real.sq_sqrt hq0.le]
      exact isBigO_pow_of_le hq0 (h.shift hz hN').1 fun k ↦ (hN k).1.trans_eq (mul_comm _ _)
    · exact isBigO_pow_of_le (Real.sqrt_pos.2 hq0) (fun _ ↦ norm_nonneg _) fun k ↦ (hN k).2
  · obtain ⟨N, hN, hN', -⟩ := ((h.eventually_forall_le_rpow hKL hθ hθ1).and hev).exists
    have hN0 := (h.shift hz hN').1
    have hg0 : 0 ≤ (f (x N)).toReal - (f z).toReal := hN0 0
    have hp : 0 < 2 * θ - 1 := by linarith
    have hθ' : 0 < 1 - θ := by linarith
    have h3 := Real.rpow_nonneg hg0 (2 * θ - 1)
    have h4 := Real.rpow_nonneg hg0 (θ - 1 / 2)
    constructor
    · exact isBigO_rpow_of_le zero_le_one (Real.rpow_nonneg hg0 _) (by positivity) (by positivity)
        hN0 fun k ↦ (hN k).1.trans_eq (one_mul _).symm
    · exact isBigO_rpow_of_le (by positivity) (Real.rpow_nonneg hg0 _) (by positivity)
        (by positivity) (fun _ ↦ norm_nonneg _)
        fun k ↦ (norm_sub_le_tsum_norm_sub hs hx (N + k)).trans (hN k).2

/-- **A Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` gives at least a polynomial rate**: a descent
sequence with cluster point `z` at which `f` has some exponent below `1` satisfies
`f (x k) - f z = O(k ^ (-p))` and `‖x k - z‖ = O(k ^ (-p))` for some `p > 0`. This is what remains
of `ConvexAnalysis.IsDescentSeqTo.rates` if `θ` is not known, as for semialgebraic functions. -/
theorem exists_isBigO_rpow (h : IsDescentSeqTo f a b x z) (hKL : HasKLExponentAt f z θ)
    (hθ1 : θ < 1) : ∃ p : ℝ, 0 < p ∧
      (fun k ↦ (f (x k)).toReal - (f z).toReal) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      (fun k ↦ ‖x k - z‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  -- enlarge the exponent to `θ' > 1 / 2`
  set θ' := max θ (3 / 4)
  have h1 : θ' < 1 := max_lt hθ1 (by norm_num)
  have h2 : 1 / 2 < θ' := (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le (le_max_right _ _)
  obtain ⟨h3, h4⟩ := (h.rates (hKL.mono (le_max_left _ _)) (by linarith) h1).2.2 h2
  have hp : 0 < (1 - θ') / (2 * θ' - 1) := div_pos (by linarith) (by linarith)
  refine ⟨_, hp, h3.trans (IsBigO.of_bound 1 ?_), h4⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le hk' (neg_le_neg ?_)
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end IsDescentSeqTo

end Descent

/-! ### The proximal point method, the proximal gradient method and PALM -/

section ProximalPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x : ℕ → H}
  {z : H} {c θ : ℝ} {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ}

/-- **The proximal point method gives descent sequences** with `a = 1 / (2 γ₁)` and `b = 1 / γ₀`:
for `f` that is finite somewhere, and steps `x (k + 1) ∈ prox_{γ k f} (x k)` with `γ k ∈ [γ₀, γ₁]`,
`γ₀ > 0`, at every cluster point `z` of the iterates at which `f` is lower semicontinuous with
`f z > ⊥`. -/
theorem proximalPoint_isDescentSeqTo (hlsc : LowerSemicontinuousAt f z) (hfz : ⊥ < f z)
    (hdom : (effectiveDomain f).Nonempty) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k))
    (hz : MapClusterPt z atTop x) : IsDescentSeqTo f (1 / (2 * γ₁)) (1 / γ₀) x z := by
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  have hbot := forall_bot_lt_of_isProxAt_succ (fun k ↦ hγ₀.trans_le (hγ k).1) hlsc hfz hz hx
  obtain ⟨ψ, hψ, hxψ⟩ := hz.tendsto_subseq
  exact ⟨by positivity, by positivity, proximalPoint_add_mul_norm_sub_sq_le hγ₀ hγ hx,
    proximalPoint_exists_norm_le hγ₀ hγ hbot hdom hx, ψ, hψ, hxψ,
    proximalPoint_tendsto_apply_of_tendsto hγ₀ hγ hlsc hfz hdom hx hψ hxψ⟩

/-- At a cluster point in `dom ∂_L f` the proximal point method gives a descent sequence. -/
private theorem proximalPoint_isDescentSeqTo_of_nonempty
    (hz' : (limitingSubdifferential f z).Nonempty) (hlsc : LowerSemicontinuousAt f z)
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k))
    (hz : MapClusterPt z atTop x) : IsDescentSeqTo f (1 / (2 * γ₁)) (1 / γ₀) x z := by
  obtain ⟨u, hu⟩ := hz'
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu
  exact proximalPoint_isDescentSeqTo hlsc (by rw [hr]; exact EReal.bot_lt_coe r) ⟨z, hu.1⟩ hγ₀ hγ
    hx hz

/-- **Convergence rates of the proximal point method** for nonconvex `f` with a
Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` at a cluster point `z` of the iterates: finitely many
steps for `θ = 0`, linear for `θ ≤ 1 / 2`, sublinear for `θ > 1 / 2`; special case of
[Frankel–Garrigos–Peypouquet, Theorem 4][FrankelGarrigosPeypouquet2015], for this method. That `f`
is finite somewhere and never takes the value `⊥` follows from the hypotheses. A cluster point
exists for bounded iterates in finite dimension (`ConvexAnalysis.nonempty_setOf_mapClusterPt`). The
rates with constants are those of `ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` and its
companions, through `ConvexAnalysis.proximalPoint_isDescentSeqTo`; for `θ = 1 / 2` see
`ConvexAnalysis.proximalPoint_eventually_forall_le_pow`. -/
theorem proximalPoint_rates_of_hasKLExponentAt (hKL : HasKLExponentAt f z θ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hlsc : LowerSemicontinuousAt f z) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k))
    (hz : MapClusterPt z atTop x) :
    (θ = 0 → ∀ᶠ k in atTop, x k = z) ∧
    (θ ≤ 1 / 2 → ∃ q ∈ Ioo (0 : ℝ) 1,
      (fun k ↦ (f (x k)).toReal - (f z).toReal) =O[atTop] (fun k ↦ q ^ (2 * k)) ∧
      (fun k ↦ ‖x k - z‖) =O[atTop] fun k ↦ q ^ k) ∧
    (1 / 2 < θ →
      (fun k ↦ (f (x k)).toReal - (f z).toReal) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / (2 * θ - 1)))) ∧
      (fun k ↦ ‖x k - z‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) :=
  (proximalPoint_isDescentSeqTo_of_nonempty (let ⟨_, h⟩ := hKL; h.nonempty) hlsc hγ₀ hγ hx hz).rates
    hKL hθ0 hθ1

/-- **Linear convergence of the proximal point method under the exponent `1 / 2`**, with explicit
constants: let `f` have the Kurdyka–Łojasiewicz exponent `1 / 2` with constant `c` at a cluster
point `z` of the iterates, under the hypotheses of
`ConvexAnalysis.proximalPoint_rates_of_hasKLExponentAt`. With `a = 1 / (2 γ₁)`, `D = c / γ₀` and
`q = (1 + a / D²)⁻¹`, for all large `N` and every `k`, `f (x (N + k)) - f z ≤ q ^ k (f (x N) - f z)`
and `‖x (N + k) - z‖ ≤ 2 (1 / √a + D / a) √(f (x N) - f z) √q ^ k`. The meaning of "large" is that
of `ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow_half`, in particular `N ≥ 1`. -/
theorem proximalPoint_eventually_forall_le_pow (hKL : HasKLExponentAtWith c f z (1 / 2))
    (hlsc : LowerSemicontinuousAt f z) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k))
    (hz : MapClusterPt z atTop x) :
    ∀ᶠ N in atTop, ∀ k,
      (f (x (N + k))).toReal - (f z).toReal ≤
        (1 + 1 / (2 * γ₁) / (c * (1 / γ₀)) ^ 2)⁻¹ ^ k * ((f (x N)).toReal - (f z).toReal) ∧
      ‖x (N + k) - z‖ ≤ 2 * (1 / √(1 / (2 * γ₁)) + c * (1 / γ₀) / (1 / (2 * γ₁))) *
        √((f (x N)).toReal - (f z).toReal) *
          √(1 + 1 / (2 * γ₁) / (c * (1 / γ₀)) ^ 2)⁻¹ ^ k :=
  (proximalPoint_isDescentSeqTo_of_nonempty hKL.nonempty hlsc hγ₀ hγ hx
    hz).eventually_forall_le_pow_half hKL

end ProximalPoint

section ProxGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ}
  {f' : H → H} {g : H → EReal} {L : ℝ} {γ : ℕ → ℝ} {γ₀ γ₁ c θ : ℝ} {x : ℕ → H} {w : H}

/-- **The proximal gradient method gives descent sequences** of `F = f + g` with
`a = (1 - γ₁ L) / (2 γ₁)` and `b = 1 / γ₀ + L`: for `f` with an `L`-Lipschitz gradient `f'`, `g`
that is finite somewhere (convexity is not needed), and steps
`x (k + 1) ∈ prox_{γ k g} (x k - γ k f' (x k))` with `γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`, `γ₁ L < 1`, at
every cluster point `w` of the iterates at which `g` is lower semicontinuous with `g w > ⊥`.

The gradient must be Lipschitz on the whole space, as in the sources. If it is not, a different
splitting may help: for the double well `(x² - 1)² = (1 - 2 x²) + x⁴` one can take
`f x = 1 - 2 x²` and `g x = x⁴`, whose proximal points exist. -/
theorem proxGrad_isDescentSeqTo (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : LowerSemicontinuousAt g w) (hgw : ⊥ < g w)
    (hgdom : (effectiveDomain g).Nonempty) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hγ₁L : γ₁ * L < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hw : MapClusterPt w atTop x) :
    IsDescentSeqTo (fun y ↦ (f y : EReal) + g y) ((1 - γ₁ * L) / (2 * γ₁)) (γ₀⁻¹ + L) x w := by
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  have hgbot := forall_bot_lt_of_isProxAt_succ (fun k ↦ hγ₀.trans_le (hγ k).1) hg hgw hw hx
  obtain ⟨ψ, hψ, hxψ⟩ := hw.tendsto_subseq
  exact ⟨div_pos (by linarith) (by positivity), by positivity,
    proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx,
    proxGrad_exists_norm_le hf' hL hγ₀ hγ hgbot hgdom hx, ψ, hψ, hxψ,
    (proxGrad_tendsto_apply_of_tendsto hf' hL hγ₀ hγ hγ₁L hgdom hx hg hgw hψ hxψ).comp
      hψ.tendsto_atTop⟩

/-- **Convergence rates of the proximal gradient method** for nonconvex functions, under a
Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` of `F = f + g` at a cluster point `w` of the iterates:
finitely many steps for `θ = 0`, linear for `θ ≤ 1 / 2`, sublinear for `θ > 1 / 2`; special case of
[Frankel–Garrigos–Peypouquet, Theorem 4][FrankelGarrigosPeypouquet2015], for this method. The
hypotheses on `f`, `g` and the steps are those of
`ConvexAnalysis.proxGrad_tendsto_of_hasKLPropertyAt`; for a gradient that is not Lipschitz on the
whole space see the remark at `ConvexAnalysis.proxGrad_isDescentSeqTo`. A cluster point exists for
bounded iterates in finite dimension (`ConvexAnalysis.nonempty_setOf_mapClusterPt`), and it is
critical (`ConvexAnalysis.proxGrad_isCriticalPoint_of_mapClusterPt`). The rates with constants are
those of `ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` and its companions, through
`ConvexAnalysis.proxGrad_isDescentSeqTo`; for `θ = 1 / 2` see
`ConvexAnalysis.proxGrad_eventually_forall_le_pow`. -/
theorem proxGrad_rates_of_hasKLExponentAt
    (hKL : HasKLExponentAt (fun y ↦ (f y : EReal) + g y) w θ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : LowerSemicontinuousAt g w) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hw : MapClusterPt w atTop x) :
    (θ = 0 → ∀ᶠ k in atTop, x k = w) ∧
    (θ ≤ 1 / 2 → ∃ q ∈ Ioo (0 : ℝ) 1,
      (fun k ↦ ((f (x k) : EReal) + g (x k)).toReal - ((f w : EReal) + g w).toReal)
        =O[atTop] (fun k ↦ q ^ (2 * k)) ∧
      (fun k ↦ ‖x k - w‖) =O[atTop] fun k ↦ q ^ k) ∧
    (1 / 2 < θ →
      (fun k ↦ ((f (x k) : EReal) + g (x k)).toReal - ((f w : EReal) + g w).toReal)
        =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / (2 * θ - 1)))) ∧
      (fun k ↦ ‖x k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  obtain ⟨hgbot, hgdom⟩ := proxGrad_finite_of_mapClusterPt (fun k ↦ hγ₀.trans_le (hγ k).1) hg
    (let ⟨_, h⟩ := hKL; h.nonempty) hw hx
  -- a negative Lipschitz constant can be replaced by `0`
  refine (proxGrad_isDescentSeqTo hf' (le_max_right L 0) (fun x y ↦ (hL x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))) hg (hgbot w) hgdom hγ₀ hγ ?_ hx
    hw).rates hKL hθ0 hθ1
  rw [mul_max_of_nonneg _ _ hγ₁.le, mul_zero]
  exact max_lt hγ₁L one_pos

/-- **Linear convergence of the proximal gradient method under the exponent `1 / 2`**, with
explicit constants; variant of [Li–Pong, Proposition 5.1][LiPong2018], which has the exponent at all
points, `F` bounded below and bounded iterates, and no constants. Let `F = f + g` have the
Kurdyka–Łojasiewicz exponent `1 / 2` with constant `c` at a cluster point `w` of the iterates, under
the hypotheses of `ConvexAnalysis.proxGrad_isDescentSeqTo`. With `a = (1 - γ₁ L) / (2 γ₁)`,
`D = c (1 / γ₀ + L)` and `q = (1 + a / D²)⁻¹`, for all large `N` and every `k`,
`F (x (N + k)) - F w ≤ q ^ k (F (x N) - F w)` and
`‖x (N + k) - w‖ ≤ 2 (1 / √a + D / a) √(F (x N) - F w) √q ^ k`. The meaning of "large" is that of
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow_half`, in particular `N ≥ 1`. For strongly
convex `F` the constant `c` is that of `ConvexAnalysis.StrongConvexFun.hasKLExponentAtWith`. -/
theorem proxGrad_eventually_forall_le_pow
    (hKL : HasKLExponentAtWith c (fun y ↦ (f y : EReal) + g y) w (1 / 2))
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : LowerSemicontinuousAt g w)
    (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hw : MapClusterPt w atTop x) :
    ∀ᶠ N in atTop, ∀ k,
      ((f (x (N + k)) : EReal) + g (x (N + k))).toReal - ((f w : EReal) + g w).toReal ≤
        (1 + (1 - γ₁ * L) / (2 * γ₁) / (c * (γ₀⁻¹ + L)) ^ 2)⁻¹ ^ k *
          (((f (x N) : EReal) + g (x N)).toReal - ((f w : EReal) + g w).toReal) ∧
      ‖x (N + k) - w‖ ≤
        2 * (1 / √((1 - γ₁ * L) / (2 * γ₁)) + c * (γ₀⁻¹ + L) / ((1 - γ₁ * L) / (2 * γ₁))) *
          √(((f (x N) : EReal) + g (x N)).toReal - ((f w : EReal) + g w).toReal) *
            √(1 + (1 - γ₁ * L) / (2 * γ₁) / (c * (γ₀⁻¹ + L)) ^ 2)⁻¹ ^ k := by
  obtain ⟨hgbot, hgdom⟩ := proxGrad_finite_of_mapClusterPt (fun k ↦ hγ₀.trans_le (hγ k).1) hg
    hKL.nonempty hw hx
  exact (proxGrad_isDescentSeqTo hf' hL0 hL hg (hgbot w) hgdom hγ₀ hγ hγ₁L hx
    hw).eventually_forall_le_pow_half hKL

end ProxGrad

section PALM

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K] {f : H → EReal} {g : K → EReal}
  {Φ : WithLp 2 (H × K) → ℝ} {Φ' : WithLp 2 (H × K) → WithLp 2 (H × K)} {s t : ℕ → ℝ}
  {z : ℕ → WithLp 2 (H × K)} {w : WithLp 2 (H × K)} {L₁ : K → ℝ} {L₂ : H → ℝ} {γ τ₀ τ₁ θ : ℝ}

/-- **PALM gives descent sequences** of `Ψ (x, y) = f x + g y + Φ (x, y)` with
`a = (1 - 1 / γ) / (2 τ₁)` and `b = M + 3 / τ₀`, where `M` is a Lipschitz constant of `∇Φ` on the
iterates: under the hypotheses of `ConvexAnalysis.palm_add_mul_norm_sub_sq_le`, for `f`, `g` that
are finite somewhere and continuous `∇Φ`, at every cluster point `w` of the iterates at which `f`
and `g` are lower semicontinuous and greater than `⊥`. For bounded iterates and `∇Φ` Lipschitz on
bounded sets [BST, Assumption B (iv)][BolteSabachTeboulle2014] such an `M` exists. -/
theorem palm_isDescentSeqTo (hf : LowerSemicontinuousAt f w.fst)
    (hg : LowerSemicontinuousAt g w.snd) (hfw : ⊥ < f w.fst) (hgw : ⊥ < g w.snd)
    (hfdom : (effectiveDomain f).Nonempty) (hgdom : (effectiveDomain g).Nonempty)
    (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) (hΦ' : Continuous Φ') {M : ℝ≥0}
    (hM : LipschitzOnWith M Φ' (range z))
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hz : IsPALMSeq f g Φ' s t z)
    (hw : MapClusterPt w atTop z) :
    IsDescentSeqTo (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v)
      ((1 - γ⁻¹) / (2 * τ₁)) (M + 3 / τ₀) z w := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((hs 0).1.trans (hs 0).2)
  have hfbot := forall_bot_lt_of_isProxAt_succ (fun k ↦ hτ₀.trans_le (hs k).1) hf hfw
    (hw.continuousAt_comp (WithLp.continuous_fst 2 H K).continuousAt) fun k ↦ (hz k).1
  have hgbot := forall_bot_lt_of_isProxAt_succ (fun k ↦ hτ₀.trans_le (ht k).1) hg hgw
    (hw.continuousAt_comp (WithLp.continuous_snd 2 H K).continuousAt) fun k ↦ (hz k).2
  obtain ⟨ψ, hψ, hzψ⟩ := hw.tendsto_subseq
  exact ⟨div_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hγ)) (by positivity), by positivity,
    palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz,
    palm_exists_norm_le hΦ hL₂ hM hγ hτ₀ hs ht htL hfbot hgbot hfdom hgdom hz, ψ, hψ, hzψ,
    (palm_tendsto_apply_of_tendsto hΦ hΦ' hL₁ hL₂ hγ hτ₀ hs ht hsL htL hfdom hgdom hz hf hg
      hfw hgw hψ hzψ).comp hψ.tendsto_atTop⟩

/-- **Convergence rates of PALM** under a Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` of
`Ψ (x, y) = f x + g y + Φ (x, y)` at a cluster point `w` of bounded iterates
[BST, Remark 3.4][BolteSabachTeboulle2014]: finitely many steps for `θ = 0`, linear for
`θ ≤ 1 / 2`, sublinear for `θ > 1 / 2`. The hypotheses on `f`, `g`, `Φ` and the steps are those of
`ConvexAnalysis.palm_tendsto_of_hasKLPropertyAt`. The rates with constants are those of
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` and its companions, through
`ConvexAnalysis.palm_isDescentSeqTo`; for `θ = 1 / 2` see
`ConvexAnalysis.palm_eventually_forall_le_pow`. -/
theorem palm_rates_of_hasKLExponentAt
    (hKL : HasKLExponentAt (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w θ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hf : LowerSemicontinuousAt f w.fst)
    (hg : LowerSemicontinuousAt g w.snd) (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w)
    (hΦ' : ∀ S, Bornology.IsBounded S → ∃ M, LipschitzOnWith M Φ' S)
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hz : IsPALMSeq f g Φ' s t z)
    (hbdd : Bornology.IsBounded (range z)) (hw : MapClusterPt w atTop z) :
    (θ = 0 → ∀ᶠ k in atTop, z k = w) ∧
    (θ ≤ 1 / 2 → ∃ q ∈ Ioo (0 : ℝ) 1,
      (fun k ↦ (f (z k).fst + g (z k).snd + Φ (z k)).toReal -
        (f w.fst + g w.snd + Φ w).toReal) =O[atTop] (fun k ↦ q ^ (2 * k)) ∧
      (fun k ↦ ‖z k - w‖) =O[atTop] fun k ↦ q ^ k) ∧
    (1 / 2 < θ →
      (fun k ↦ (f (z k).fst + g (z k).snd + Φ (z k)).toReal -
        (f w.fst + g w.snd + Φ w).toReal) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / (2 * θ - 1)))) ∧
      (fun k ↦ ‖z k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  obtain ⟨hfbot, hgbot, hfdom, hgdom⟩ := hz.finite_of_mapClusterPt (fun k ↦ hτ₀.trans_le (hs k).1)
    (fun k ↦ hτ₀.trans_le (ht k).1) hf hg (let ⟨_, h⟩ := hKL; h.nonempty) hw
  obtain ⟨M, hM⟩ := hΦ' _ hbdd
  exact (palm_isDescentSeqTo hf hg (hfbot _) (hgbot _) hfdom hgdom hΦ
    (continuous_of_lipschitzOnWith_isBounded hΦ') hM hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz hw).rates hKL
    hθ0 hθ1

/-- **Linear convergence of PALM under the exponent `1 / 2`**, with explicit constants: let
`Ψ (x, y) = f x + g y + Φ (x, y)` have the Kurdyka–Łojasiewicz exponent `1 / 2` with constant `c` at
a cluster point `w` of the iterates, let `∇Φ` be continuous and Lipschitz with constant `M` on the
iterates, and let the steps be as in `ConvexAnalysis.palm_isDescentSeqTo`. With
`a = (1 - 1 / γ) / (2 τ₁)`, `D = c (M + 3 / τ₀)` and `q = (1 + a / D²)⁻¹`, for all large `N` and
every `k`, `Ψ (z (N + k)) - Ψ w ≤ q ^ k (Ψ (z N) - Ψ w)` and
`‖z (N + k) - w‖ ≤ 2 (1 / √a + D / a) √(Ψ (z N) - Ψ w) √q ^ k`. The meaning of "large" is that of
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow_half`, in particular `N ≥ 1`. -/
theorem palm_eventually_forall_le_pow {c : ℝ}
    (hKL : HasKLExponentAtWith c (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w (1 / 2))
    (hf : LowerSemicontinuousAt f w.fst) (hg : LowerSemicontinuousAt g w.snd)
    (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w) (hΦ' : Continuous Φ') {M : ℝ≥0}
    (hM : LipschitzOnWith M Φ' (range z))
    (hL₁ : ∀ y x x', ‖(Φ' (toLp 2 (x, y))).fst - (Φ' (toLp 2 (x', y))).fst‖ ≤ L₁ y * ‖x - x'‖)
    (hL₂ : ∀ x y y', ‖(Φ' (toLp 2 (x, y))).snd - (Φ' (toLp 2 (x, y'))).snd‖ ≤ L₂ x * ‖y - y'‖)
    (hγ : 1 < γ) (hτ₀ : 0 < τ₀) (hs : ∀ k, s k ∈ Icc τ₀ τ₁)
    (ht : ∀ k, t k ∈ Icc τ₀ τ₁) (hsL : ∀ k, γ * s k * L₁ (z k).snd ≤ 1)
    (htL : ∀ k, γ * t k * L₂ (z (k + 1)).fst ≤ 1) (hz : IsPALMSeq f g Φ' s t z)
    (hw : MapClusterPt w atTop z) :
    ∀ᶠ N in atTop, ∀ k,
      (f (z (N + k)).fst + g (z (N + k)).snd + Φ (z (N + k))).toReal -
          (f w.fst + g w.snd + Φ w).toReal ≤
        (1 + (1 - γ⁻¹) / (2 * τ₁) / (c * (M + 3 / τ₀)) ^ 2)⁻¹ ^ k *
          ((f (z N).fst + g (z N).snd + Φ (z N)).toReal - (f w.fst + g w.snd + Φ w).toReal) ∧
      ‖z (N + k) - w‖ ≤
        2 * (1 / √((1 - γ⁻¹) / (2 * τ₁)) + c * (M + 3 / τ₀) / ((1 - γ⁻¹) / (2 * τ₁))) *
          √((f (z N).fst + g (z N).snd + Φ (z N)).toReal - (f w.fst + g w.snd + Φ w).toReal) *
            √(1 + (1 - γ⁻¹) / (2 * τ₁) / (c * (M + 3 / τ₀)) ^ 2)⁻¹ ^ k := by
  obtain ⟨hfbot, hgbot, hfdom, hgdom⟩ := hz.finite_of_mapClusterPt (fun k ↦ hτ₀.trans_le (hs k).1)
    (fun k ↦ hτ₀.trans_le (ht k).1) hf hg hKL.nonempty hw
  exact (palm_isDescentSeqTo hf hg (hfbot _) (hgbot _) hfdom hgdom hΦ hΦ' hM hL₁ hL₂ hγ hτ₀ hs ht
    hsL htL hz hw).eventually_forall_le_pow_half hKL

end PALM

end ConvexAnalysis
