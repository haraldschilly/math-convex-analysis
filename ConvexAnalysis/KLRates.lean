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
  values converge superlinearly with the order `1 / (2 θ)`;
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
* Remaining length: `ConvexAnalysis.summable_and_tsum_norm_sub_le_of_kl` bounds
  `∑ j > k, ‖x (j + 1) - x j‖` by the gap of the values
  [Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015];
  `ConvexAnalysis.le_pow_and_tsum_le_pow_of_descent` and
  `ConvexAnalysis.le_rpow_and_tsum_le_rpow_of_descent` are the linear and the sublinear rates from
  the first index on.
* Descent sequences: `ConvexAnalysis.IsDescentSeqTo.eventually_forall_eq` (**finite termination**),
  `ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` (**linear**),
  `ConvexAnalysis.IsDescentSeqTo.eventually_succ_le_mul_rpow` (**superlinear values**),
  `ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_rpow` (**sublinear**), and
  `ConvexAnalysis.IsDescentSeqTo.rates`, the three regimes in `O` form.
* Methods: `ConvexAnalysis.proximalPoint_isDescentSeqTo`,
  `ConvexAnalysis.proxGrad_isDescentSeqTo` and `ConvexAnalysis.palm_isDescentSeqTo` give the
  constants `a`, `b` in terms of the steps; `ConvexAnalysis.proximalPoint_rates_of_hasKLExponentAt`,
  `ConvexAnalysis.proxGrad_rates_of_hasKLExponentAt` and
  `ConvexAnalysis.palm_rates_of_hasKLExponentAt` are the rates;
  `ConvexAnalysis.proxGrad_eventually_forall_le_pow` is the linear rate of the proximal gradient
  method for `θ = 1 / 2` with all constants written out.

## Implementation notes

**From which index the bounds hold.** The Łojasiewicz inequality holds only near `z` and for values
slightly above `f z`, so the rates for descent sequences start at some index `N` from which the
iterates stay there. The statements have the form "for all large `N`, for every `k`", with the gap
`f (x N) - f z` at the start in the constants. `N` cannot be computed from `a`, `b`, `c` alone: it
depends on the size of the neighbourhood and on the run. From `N` on nothing is asymptotic. If the
inequality is known from a given index on, for example because it holds globally, the results for
sequences in normed spaces give the rates from that index.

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
[Frankel–Garrigos–Peypouquet, Theorem 5][FrankelGarrigosPeypouquet2015], a superlinear rate for
the iterates, and lower bounds. That the sublinear order is attained is shown by an example in
`verify/NonVacuity.lean` (the proximal point method for `x⁴`).

Other work: PaperLib (`google-deepmind/formal-papers`, `DiscreteKLRate.lean`) proves the three
regimes in Lean for the iterates of abstract sequences whose subgradient at `x k` is bounded by the
next step, with constants that are not explicit; here the relative error is that of the proximal
methods, the values are treated as well, and the methods are instantiated. Nothing is adapted from
it. optlib proves convergence of block coordinate descent under the KL property, without rates.
Mathlib has no such rates, and no open Mathlib pull request proposes them (searched for
"Lojasiewicz", "Kurdyka", "linear convergence" and "sublinear convergence"). The original result
for the proximal point method is due to [AttouchBolte2009]; its text was not available to us, and
the statements were compared with the later references.

## References

* [P. Frankel, G. Garrigos, J. Peypouquet, *Splitting methods with variable metric for
  Kurdyka–Łojasiewicz functions and general convergence rates*][FrankelGarrigosPeypouquet2015],
  J. Optim. Theory Appl. 165 (2015), 874–900; results are cited with the numbers of
  arXiv:1405.1357.
* [G. C. Bento, B. S. Mordukhovich, T. S. Mota, Yu. Nesterov, *Convergence of descent optimization
  algorithms under Polyak–Łojasiewicz–Kurdyka conditions*][BentoMordukhovichMotaNesterov2025],
  J. Optim. Theory Appl. 207 (2025); results are cited with the numbers of arXiv:2407.00812v2.
* [G. Li, T. K. Pong, *Calculus of the exponent of Kurdyka–Łojasiewicz inequality and its
  applications to linear convergence of first-order methods*][LiPong2018], Found. Comput. Math. 18
  (2018), 1199–1232; results are cited with the numbers of arXiv:1602.02915v6.
* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and
  tame problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129.
* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex
  and nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494, Remark 3.4.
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
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (succ_le_inv_mul_of_rpow_succ_le_mul_sub hC hα hr h k).trans
      (mul_le_mul_of_nonneg_left ih hq)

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

/-- **The remaining length in terms of the gap**, for a general desingularizing function
[Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015]: let `r k ≥ 0` with
sufficient decrease `r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, let `r 0 < η`, and let the
KL inequality with the relative error, `1 ≤ φ' (r (k + 1)) b ‖x (k + 1) - x k‖`, hold whenever
`r (k + 1) > 0`. Then the steps are summable, and for every `k`
`∑ j ≥ k + 1, ‖x (j + 1) - x j‖ ≤ √(r k / a) + (b / a) φ (r (k + 1))`. The length bounds the
distance from `x (k + 1)` to the limit. -/
theorem summable_and_tsum_norm_sub_le_of_kl {η b : ℝ} {φ : ℝ → ℝ} (hφ : IsDesingularizing η φ)
    (ha : 0 < a) (hb : 0 ≤ b) (hr : ∀ k, 0 ≤ r k) (hη : r 0 < η)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (hkl : ∀ k, 0 < r (k + 1) → 1 ≤ deriv φ (r (k + 1)) * (b * ‖x (k + 1) - x k‖)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∀ k, ∑' j, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖ ≤ √(r k / a) + b / a * φ (r (k + 1)) := by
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
  have hbound : ∀ k n, ∑ j ∈ Finset.range n, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖ ≤
      √(r k / a) + b / a * φ (r (k + 1)) := fun k n ↦ by
    have h2 := mul_nonneg hba (hφ.nonneg ⟨hr (k + n + 1), hlt (k + n + 1)⟩)
    linarith [hsum k n, hd k, norm_nonneg (x (k + n + 1) - x (k + n))]
  refine ⟨?_, fun k ↦ Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) (hbound k)⟩
  refine (summable_nat_add_iff 1).1 (summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
    fun n ↦ (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le (hbound 0 n))
  rw [zero_add, Nat.add_comm 1 j]

/-- **The remaining length in terms of the gap**, for a power
([Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015] for
`φ s = D / (1 - θ) s ^ (1 - θ)`): let `r k ≥ 0` with sufficient decrease
`r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, and `r (k + 1) ^ θ ≤ D ‖x (k + 1) - x k‖`
whenever `r (k + 1) > 0`, `D > 0`, `θ ∈ [0, 1)`. Then for every `k`
`∑ j ≥ k + 1, ‖x (j + 1) - x j‖ ≤ √(r k / a) + D / (a (1 - θ)) r k ^ (1 - θ)`. -/
theorem summable_and_tsum_norm_sub_le_of_descent (ha : 0 < a) (hD : 0 < D) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hr : ∀ k, 0 ≤ r k)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (h2 : ∀ k, 0 < r (k + 1) → r (k + 1) ^ θ ≤ D * ‖x (k + 1) - x k‖) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∀ k, ∑' j, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖ ≤
        √(r k / a) + D / (a * (1 - θ)) * r k ^ (1 - θ) := by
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

/-- **The linear regime** `θ ∈ [0, 1 / 2]`, with explicit constants and for every `k`: let `r k ≥ 0`
with sufficient decrease `r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, and
`r (k + 1) ^ θ ≤ D ‖x (k + 1) - x k‖` whenever `r (k + 1) > 0`, `D > 0`. With
`q = (1 + a / D² r 0 ^ (2 θ - 1))⁻¹`, which is `D² / (D² + a)` for `θ = 1 / 2`, one has
`r k ≤ q ^ k r 0`, and `∑ j ≥ k + 1, ‖x (j + 1) - x j‖ ≤ K √q ^ k` with
`K = √(r 0 / a) + D / (a (1 - θ)) r 0 ^ (1 - θ)`. -/
theorem le_pow_and_tsum_le_pow_of_descent (ha : 0 < a) (hD : 0 < D) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 2) (hr : ∀ k, 0 ≤ r k)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (h2 : ∀ k, 0 < r (k + 1) → r (k + 1) ^ θ ≤ D * ‖x (k + 1) - x k‖) (k : ℕ) :
    r k ≤ (1 + a / D ^ 2 * r 0 ^ (2 * θ - 1))⁻¹ ^ k * r 0 ∧
      ∑' j, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖ ≤
        (√(r 0 / a) + D / (a * (1 - θ)) * r 0 ^ (1 - θ)) *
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
  calc √(r k / a) + D / (a * (1 - θ)) * r k ^ (1 - θ)
      ≤ √(r 0 / a) * √q ^ k + D / (a * (1 - θ)) * (r 0 ^ (1 - θ) * √q ^ k) := by gcongr
    _ = _ := by ring

/-- **The sublinear regime** `θ ∈ (1 / 2, 1)`, with explicit constants and for every `k`: let
`r k ≥ 0` with sufficient decrease `r (k + 1) + a ‖x (k + 1) - x k‖² ≤ r k`, `a > 0`, and
`r (k + 1) ^ θ ≤ D ‖x (k + 1) - x k‖` whenever `r (k + 1) > 0`, `D > 0`. With
`κ = (2 θ - 1) / (D² / a + r 0 ^ (2 θ - 1))` and `R k = r 0 ^ (1 - 2 θ) + κ k`, one has
`r k ≤ R k ^ (-1 / (2 θ - 1))`, and
`∑ j ≥ k + 1, ‖x (j + 1) - x j‖ ≤ K R k ^ (-(1 - θ) / (2 θ - 1))` with
`K = r 0 ^ (θ - 1 / 2) / √a + D / (a (1 - θ))`. -/
theorem le_rpow_and_tsum_le_rpow_of_descent (ha : 0 < a) (hD : 0 < D) (hθ0 : 1 / 2 < θ)
    (hθ1 : θ < 1) (hr : ∀ k, 0 ≤ r k)
    (h1 : ∀ k, r (k + 1) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ r k)
    (h2 : ∀ k, 0 < r (k + 1) → r (k + 1) ^ θ ≤ D * ‖x (k + 1) - x k‖) (k : ℕ) :
    r k ≤ (r 0 ^ (1 - 2 * θ) + (2 * θ - 1) / (D ^ 2 / a + r 0 ^ (2 * θ - 1)) * k) ^
        (-(1 / (2 * θ - 1))) ∧
      ∑' j, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖ ≤
        (r 0 ^ (θ - 1 / 2) / √a + D / (a * (1 - θ))) *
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
  have hK : 0 ≤ r 0 ^ (θ - 1 / 2) / √a + D / (a * (1 - θ)) := by
    have := Real.rpow_nonneg (hr 0) (θ - 1 / 2)
    positivity
  calc √(r k / a) + D / (a * (1 - θ)) * r k ^ (1 - θ)
      ≤ (r 0 ^ (θ - 1 / 2) / √a + D / (a * (1 - θ))) * r k ^ (1 - θ) := by
        rw [add_mul]
        exact add_le_add h3 le_rfl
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

/-- **The remaining length in terms of the gap**
[Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015] (there for proper lower
semicontinuous `f` and constants that vary with `k`): if `f` has the Kurdyka–Łojasiewicz property
at `z`, then for a desingularizing function `φ` of `f` at `z`, for all large `k`,
`∑ j ≥ k + 1, ‖x (j + 1) - x j‖ ≤ √((f (x k) - f z) / a) + (b / a) φ (f (x (k + 1)) - f z)`. The
left-hand side bounds `‖x (k + 1) - z‖` (`ConvexAnalysis.norm_sub_le_tsum_norm_sub`). The bound
holds as soon as the iterates stay in the neighbourhood of `z` and the range of values of the KL
inequality. -/
theorem exists_eventually_tsum_le (h : IsDescentSeqTo f a b x z) (hKL : HasKLPropertyAt f z) :
    ∃ η > 0, ∃ φ : ℝ → ℝ, IsDesingularizing η φ ∧ ∀ᶠ k in atTop,
      (f (x (k + 1))).toReal - (f z).toReal < η ∧
      ∑' j, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖ ≤
        √(((f (x k)).toReal - (f z).toReal) / a) +
          b / a * φ ((f (x (k + 1))).toReal - (f z).toReal) := by
  have hx := (h.summable_and_tendsto hKL).2
  obtain ⟨⟨u₀, hu₀⟩, η, hη, φ, hφ, hev⟩ := hKL
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  obtain ⟨hfx, hg0, hg1, hglim⟩ := h.gap hr
  refine ⟨η, hη, φ, hφ, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx.eventually hev).and
    (hglim.eventually (gt_mem_nhds hη)))
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨(hN (m + 1 + 1) (by omega)).2, ?_⟩
  refine (summable_and_tsum_norm_sub_le_of_kl (x := fun j ↦ x (m + 1 + j))
    (r := fun j ↦ (f (x (m + 1 + j))).toReal - (f z).toReal) hφ h.pos_left h.pos_right.le
    (fun j ↦ ?_) (hN (m + 1) (by omega)).2 (fun j ↦ ?_) fun j hj ↦ ?_).2 0 |>.trans_eq' ?_
  · rw [show m + 1 + j = m + j + 1 by omega]; exact hg0 _
  · rw [show m + 1 + (j + 1) = m + j + 2 by omega, show m + 1 + j = m + j + 1 by omega]
    exact hg1 _
  · obtain ⟨w, hw, hwb⟩ := h.exists_norm_le (m + 1 + j)
    have hj' := (hN (m + 1 + j + 1) (by omega)).2
    change 0 < (f (x (m + 1 + j + 1))).toReal - (f z).toReal at hj
    have h3 := (hN (m + 1 + j + 1) (by omega)).1
      (by rw [hr, hfx, EReal.coe_lt_coe_iff]; rw [hr, EReal.toReal_coe] at hj; linarith)
      (by rw [hr, hfx, ← EReal.coe_add, EReal.coe_lt_coe_iff]
          rw [hr, EReal.toReal_coe] at hj'; linarith) w hw
    exact h3.trans (mul_le_mul_of_nonneg_left hwb (hφ.deriv_pos _ ⟨hj, hj'⟩).le)
  · refine tsum_congr fun j ↦ ?_
    rw [show m + 1 + (0 + 1 + j + 1) = m + 1 + 1 + j + 1 by omega,
      show m + 1 + (0 + 1 + j) = m + 1 + 1 + j by omega]

/-- **The Łojasiewicz inequality along a descent sequence**: if `f` has the
Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` at `z` with constant `c`, then for all large `k`
`(f (x (k + 1)) - f z) ^ θ ≤ c b ‖x (k + 1) - x k‖` if `f (x (k + 1)) > f z`: this holds as soon as
the iterates stay in the neighbourhood of `z` and the range of values of the Łojasiewicz
inequality. With `ConvexAnalysis.IsDescentSeqTo.gap` it is all that the rates use; if it holds
from a known index on, the rates of `ConvexAnalysis.le_pow_and_tsum_le_pow_of_descent` and
`ConvexAnalysis.le_rpow_and_tsum_le_rpow_of_descent` hold from there. -/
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

/-- The hypotheses of the results on real sequences hold for the shifted sequence `x (N + ·)`, for
all large `N`. -/
private theorem eventually_shift (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∀ᶠ N in atTop, (∀ k, 0 ≤ (f (x (N + k))).toReal - (f z).toReal) ∧
      (∀ k, (f (x (N + (k + 1)))).toReal - (f z).toReal +
        a * ‖x (N + (k + 1)) - x (N + k)‖ ^ 2 ≤ (f (x (N + k))).toReal - (f z).toReal) ∧
      ∀ k, 0 < (f (x (N + (k + 1)))).toReal - (f z).toReal →
        ((f (x (N + (k + 1)))).toReal - (f z).toReal) ^ θ ≤
          c * b * ‖x (N + (k + 1)) - x (N + k)‖ := by
  obtain ⟨u₀, hu₀⟩ := hKL.nonempty
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  obtain ⟨-, hg0, hg1, -⟩ := h.gap hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_rpow_le hKL hθ0 hθ1)
  filter_upwards [eventually_ge_atTop (N + 1)] with M hM
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ hN (m + 1 + k) (by omega)⟩
  · rw [show m + 1 + k = m + k + 1 by omega]; exact hg0 _
  · rw [show m + 1 + (k + 1) = m + k + 2 by omega, show m + 1 + k = m + k + 1 by omega]
    exact hg1 _

/-- **Finite termination for the exponent `0`**
[Frankel–Garrigos–Peypouquet, Theorem 4 (i)][FrankelGarrigosPeypouquet2015],
[Bento–Mordukhovich–Mota–Nesterov, Theorems 2 (i) and 3 (i)][BentoMordukhovichMotaNesterov2025]:
if `f` has the Kurdyka–Łojasiewicz exponent `0` at the cluster point `z` with constant `c`, then
for all large `N` the descent sequence is at `z` from the index `N + ((c b)² / a) (f (x N) - f z)`
on. -/
theorem eventually_forall_eq (h : IsDescentSeqTo f a b x z) (hKL : HasKLExponentAtWith c f z 0) :
    ∀ᶠ N in atTop, ∀ k : ℕ, (c * b) ^ 2 / a * ((f (x N)).toReal - (f z).toReal) ≤ k →
      x (N + k) = z := by
  have hx := (h.summable_and_tendsto (HasKLExponentAt.hasKLPropertyAt ⟨c, hKL⟩ le_rfl one_pos)).2
  have ha := h.pos_left
  have hD : 0 < c * b := mul_pos hKL.pos h.pos_right
  filter_upwards [h.eventually_shift hKL le_rfl one_pos] with N hN k hk
  obtain ⟨h0, h1, h2⟩ := hN
  have hzero : ∀ {k : ℕ}, (c * b) ^ 2 / a * ((f (x (N + 0))).toReal - (f z).toReal) ≤ k →
      (f (x (N + k))).toReal - (f z).toReal = 0 := fun hk ↦ eq_zero_of_one_le_mul_sub
    (r := fun k ↦ (f (x (N + k))).toReal - (f z).toReal) (C := (c * b) ^ 2 / a) (by positivity) h0
    (fun j hj ↦ by
      simpa using rpow_two_mul_le_of_descent (θ := 0) ha hj.le (h1 j) (h2 j hj)) hk
  have hstep : ∀ j, (f (x (N + k + j))).toReal - (f z).toReal = 0 ∧ x (N + k + j) = x (N + k) := by
    intro j
    have hj : (c * b) ^ 2 / a * ((f (x (N + 0))).toReal - (f z).toReal) ≤ ((k + j : ℕ) : ℝ) :=
      hk.trans (by push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
    refine ⟨by rw [Nat.add_assoc]; exact hzero hj, ?_⟩
    clear hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : (c * b) ^ 2 / a * ((f (x (N + 0))).toReal - (f z).toReal) ≤ ((k + j : ℕ) : ℝ) :=
        hk.trans (by push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
      have h3 := h1 (k + j)
      have h4 : (f (x (N + (k + j)))).toReal - (f z).toReal = 0 := hzero hj'
      have h5 := h0 (k + j + 1)
      have h6 : ‖x (N + (k + j + 1)) - x (N + (k + j))‖ ^ 2 ≤ 0 := by
        refine nonpos_of_mul_nonpos_right ?_ ha
        linarith
      have h7 : x (N + (k + j + 1)) = x (N + (k + j)) := by
        rw [← sub_eq_zero, ← norm_eq_zero]
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _))
      rw [show N + k + (j + 1) = N + (k + j + 1) by omega, h7, ← Nat.add_assoc]
      exact ih
  have hlim : Tendsto (fun j ↦ x (N + k + j)) atTop (𝓝 z) :=
    ((tendsto_add_atTop_iff_nat (N + k)).2 hx).congr fun j ↦ by rw [Nat.add_comm j]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun j ↦ (hstep j).2.symm) hlim

/-- **Linear convergence for an exponent `θ ∈ [0, 1 / 2]`**, with explicit constants
[Frankel–Garrigos–Peypouquet, Theorem 4 (ii)][FrankelGarrigosPeypouquet2015] (for constant
parameters): let `f` have the Kurdyka–Łojasiewicz exponent `θ` at the cluster point `z` of a
descent sequence, with constant `c`. For all large `N`, with `g = f (x N) - f z` and
`q = (1 + a / (c b)² g ^ (2 θ - 1))⁻¹`, for every `k`,
* `f (x (N + k)) - f z ≤ q ^ k g`,
* `∑ j ≥ N + k + 1, ‖x (j + 1) - x j‖ ≤ K √q ^ k`, `K = √(g / a) + c b / (a (1 - θ)) g ^ (1 - θ)`,

and the sum bounds `‖x (N + k + 1) - z‖` (`ConvexAnalysis.norm_sub_le_tsum_norm_sub`). For
`θ = 1 / 2` the factor is `q = (c b)² / ((c b)² + a)`, independent of `N`; for `θ < 1 / 2` it
tends to `0` as `N → ∞`, see `ConvexAnalysis.IsDescentSeqTo.eventually_succ_le_mul_rpow`. "Large"
means that from `N` on the inequality of `ConvexAnalysis.IsDescentSeqTo.eventually_rpow_le`
holds, and `N ≥ 1`. -/
theorem eventually_forall_le_pow (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    ∀ᶠ N in atTop, ∀ k,
      (f (x (N + k))).toReal - (f z).toReal ≤
        (1 + a / (c * b) ^ 2 * ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1))⁻¹ ^ k *
          ((f (x N)).toReal - (f z).toReal) ∧
      ∑' j, ‖x (N + k + 1 + j + 1) - x (N + k + 1 + j)‖ ≤
        (√(((f (x N)).toReal - (f z).toReal) / a) +
            c * b / (a * (1 - θ)) * ((f (x N)).toReal - (f z).toReal) ^ (1 - θ)) *
          √(1 + a / (c * b) ^ 2 * ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1))⁻¹ ^ k := by
  filter_upwards [h.eventually_shift hKL hθ0 (by linarith)] with N hN k
  simpa only [← Nat.add_assoc, Nat.add_zero] using
    le_pow_and_tsum_le_pow_of_descent (x := fun k ↦ x (N + k))
    (r := fun k ↦ (f (x (N + k))).toReal - (f z).toReal) h.pos_left (mul_pos hKL.pos h.pos_right)
    hθ0 hθ1 hN.1 hN.2.1 hN.2.2 k

/-- **Superlinear convergence of the values for an exponent `θ ∈ (0, 1 / 2)`**, with the order
`1 / (2 θ) > 1`; variant of
[Bento–Mordukhovich–Mota–Nesterov, Theorem 2 (ii)][BentoMordukhovichMotaNesterov2025], which
states superlinear convergence without an order. If `f` has the Kurdyka–Łojasiewicz exponent
`θ > 0` at the cluster point `z` with constant `c`, then for all large `k`
`f (x (k + 1)) - f z ≤ ((c b)² / a (f (x k) - f z)) ^ (1 / (2 θ))`. The inequality holds for all
`θ ∈ (0, 1)`, but it says little for `θ ≥ 1 / 2`. -/
theorem eventually_succ_le_mul_rpow (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ k in atTop, (f (x (k + 1))).toReal - (f z).toReal ≤
      ((c * b) ^ 2 / a * ((f (x k)).toReal - (f z).toReal)) ^ (1 / (2 * θ)) := by
  have ha := h.pos_left
  have hD : 0 < c * b := mul_pos hKL.pos h.pos_right
  filter_upwards [h.eventually_shift hKL hθ0.le hθ1] with N hN
  exact succ_le_mul_rpow_of_rpow_succ_le_mul_sub (by positivity) (by positivity) (hN.1 0) (hN.1 1)
    fun hpos ↦ rpow_two_mul_le_of_descent ha hpos.le (hN.2.1 0) (hN.2.2 0 hpos)

/-- **Sublinear convergence for an exponent `θ ∈ (1 / 2, 1)`**, with explicit constants
[Frankel–Garrigos–Peypouquet, Theorem 4 (iii)][FrankelGarrigosPeypouquet2015] (for constant
parameters): let `f` have the Kurdyka–Łojasiewicz exponent `θ` at the cluster point `z` of a
descent sequence, with constant `c`. For all large `N`, with `g = f (x N) - f z`,
`κ = (2 θ - 1) / ((c b)² / a + g ^ (2 θ - 1))` and `R k = g ^ (1 - 2 θ) + κ k`, for every `k`,
* `f (x (N + k)) - f z ≤ R k ^ (-1 / (2 θ - 1))`,
* `∑ j ≥ N + k + 1, ‖x (j + 1) - x j‖ ≤ K R k ^ (-(1 - θ) / (2 θ - 1))`,
  `K = g ^ (θ - 1 / 2) / √a + c b / (a (1 - θ))`,

and the sum bounds `‖x (N + k + 1) - z‖` (`ConvexAnalysis.norm_sub_le_tsum_norm_sub`). "Large"
means that from `N` on the inequality of `ConvexAnalysis.IsDescentSeqTo.eventually_rpow_le`
holds, and `N ≥ 1`. -/
theorem eventually_forall_le_rpow (h : IsDescentSeqTo f a b x z)
    (hKL : HasKLExponentAtWith c f z θ) (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1) :
    ∀ᶠ N in atTop, ∀ k : ℕ,
      (f (x (N + k))).toReal - (f z).toReal ≤
        (((f (x N)).toReal - (f z).toReal) ^ (1 - 2 * θ) + (2 * θ - 1) /
          ((c * b) ^ 2 / a + ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1)) * k) ^
            (-(1 / (2 * θ - 1))) ∧
      ∑' j, ‖x (N + k + 1 + j + 1) - x (N + k + 1 + j)‖ ≤
        (((f (x N)).toReal - (f z).toReal) ^ (θ - 1 / 2) / √a + c * b / (a * (1 - θ))) *
          (((f (x N)).toReal - (f z).toReal) ^ (1 - 2 * θ) + (2 * θ - 1) /
            ((c * b) ^ 2 / a + ((f (x N)).toReal - (f z).toReal) ^ (2 * θ - 1)) * k) ^
              (-((1 - θ) / (2 * θ - 1))) := by
  filter_upwards [h.eventually_shift hKL (by linarith) hθ1] with N hN k
  simpa only [← Nat.add_assoc, Nat.add_zero] using
    le_rpow_and_tsum_le_rpow_of_descent (x := fun k ↦ x (N + k))
    (r := fun k ↦ (f (x (N + k))).toReal - (f z).toReal) h.pos_left (mul_pos hKL.pos h.pos_right)
    hθ0 hθ1 hN.1 hN.2.1 hN.2.2 k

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

/-- **The three regimes of convergence under a Kurdyka–Łojasiewicz exponent** `θ ∈ [0, 1)`
[Frankel–Garrigos–Peypouquet, Theorem 4][FrankelGarrigosPeypouquet2015] (for constant parameters;
their exponent is `1 - θ`), without constants: a descent sequence with cluster point `z` at which
`f` has the exponent `θ`
* reaches `z` in finitely many steps if `θ = 0`,
* converges linearly if `θ ≤ 1 / 2`: `f (x k) - f z = O(q ^ (2 k))`, `‖x k - z‖ = O(q ^ k)` with
  `q ∈ (0, 1)`,
* converges sublinearly if `θ > 1 / 2`: `f (x k) - f z = O(k ^ (-1 / (2 θ - 1)))`,
  `‖x k - z‖ = O(k ^ (-(1 - θ) / (2 θ - 1)))`.

The constants are in `ConvexAnalysis.IsDescentSeqTo.eventually_forall_eq`,
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` and
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_rpow`. -/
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
  have hD : 0 < c * b := mul_pos hKL.pos h.pos_right
  have hdist : ∀ N k, ‖x (N + 1 + k) - z‖ ≤
      ∑' j, ‖x (N + k + 1 + j + 1) - x (N + k + 1 + j)‖ := fun N k ↦ by
    rw [show N + 1 + k = N + k + 1 by omega]
    exact norm_sub_le_tsum_norm_sub hs hx _
  refine ⟨?_, fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · rintro rfl
    obtain ⟨N, hN⟩ := (h.eventually_forall_eq hKL).exists
    obtain ⟨m, hm⟩ := exists_nat_ge ((c * b) ^ 2 / a * ((f (x N)).toReal - (f z).toReal))
    filter_upwards [eventually_ge_atTop (N + m)] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_assoc]
    exact hN (m + j) (hm.trans (by push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]))
  · obtain ⟨N, hN, hN0, -⟩ :=
      ((h.eventually_forall_le_pow hKL hθ0 hθ).and (h.eventually_shift hKL hθ0 hθ1)).exists
    set g := (f (x N)).toReal - (f z).toReal with hg
    set q := (1 + a / (c * b) ^ 2 * g ^ (2 * θ - 1))⁻¹
    have hg0 : 0 ≤ g := hN0 0
    rcases hg0.eq_or_lt with h0 | h0
    · -- the gap is `0`, so the sequence has stopped
      have hv : ∀ k, (f (x (N + k))).toReal - (f z).toReal ≤ 0 := fun k ↦ by
        simpa [← h0] using (hN k).1
      have ht : ∀ k, ∑' j, ‖x (N + k + 1 + j + 1) - x (N + k + 1 + j)‖ ≤ 0 := fun k ↦ by
        have := (hN k).2
        rwa [← h0, zero_div, Real.sqrt_zero, Real.zero_rpow (by linarith), mul_zero, add_zero,
          zero_mul] at this
      refine ⟨1 / 2, by norm_num, ?_, ?_⟩
      · simp only [pow_mul]
        exact isBigO_pow_of_le (K := 0) (by norm_num) hN0 fun k ↦ by simpa using hv k
      · exact isBigO_pow_of_le (N := N + 1) (K := 0) (by norm_num) (fun _ ↦ norm_nonneg _)
          fun k ↦ by simpa using (hdist N k).trans (ht k)
    · have hp : 0 < a / (c * b) ^ 2 * g ^ (2 * θ - 1) := by
        have := Real.rpow_pos_of_pos h0 (2 * θ - 1)
        positivity
      have hq0 : 0 < q := by positivity
      have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      refine ⟨√q, ⟨Real.sqrt_pos.2 hq0, by rwa [Real.sqrt_lt' one_pos, one_pow]⟩, ?_, ?_⟩
      · simp only [pow_mul, Real.sq_sqrt hq0.le]
        exact isBigO_pow_of_le hq0 hN0 fun k ↦ (hN k).1.trans_eq (mul_comm _ _)
      · exact isBigO_pow_of_le (N := N + 1) (Real.sqrt_pos.2 hq0) (fun _ ↦ norm_nonneg _)
          fun k ↦ (hdist N k).trans (hN k).2
  · obtain ⟨N, hN, hN0, -⟩ :=
      ((h.eventually_forall_le_rpow hKL hθ hθ1).and (h.eventually_shift hKL hθ0 hθ1)).exists
    have hg0 : 0 ≤ (f (x N)).toReal - (f z).toReal := hN0 0
    have hp : 0 < 2 * θ - 1 := by linarith
    have hθ' : 0 < 1 - θ := by linarith
    have h3 := Real.rpow_nonneg hg0 (2 * θ - 1)
    have h4 := Real.rpow_nonneg hg0 (θ - 1 / 2)
    constructor
    · exact isBigO_rpow_of_le zero_le_one (Real.rpow_nonneg hg0 _) (by positivity) (by positivity)
        hN0 fun k ↦ (hN k).1.trans_eq (one_mul _).symm
    · exact isBigO_rpow_of_le (N := N + 1) (by positivity) (Real.rpow_nonneg hg0 _)
        (by positivity) (by positivity) (fun _ ↦ norm_nonneg _)
        fun k ↦ (hdist N k).trans (hN k).2

end IsDescentSeqTo

end Descent

/-! ### The proximal point method, the proximal gradient method and PALM -/

section ProximalPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x : ℕ → H}
  {z : H} {θ : ℝ} {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ}

/-- **The proximal point method gives descent sequences** with `a = 1 / (2 γ₁)` and `b = 1 / γ₀`:
for `f` that never takes the value `⊥` and is finite somewhere, and steps
`x (k + 1) ∈ prox_{γ k f} (x k)` with `γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`, at every cluster point `z` of the
iterates at which `f` is lower semicontinuous. -/
theorem proximalPoint_isDescentSeqTo (hlsc : LowerSemicontinuousAt f z) (hbot : ∀ y, ⊥ < f y)
    (hdom : (effectiveDomain f).Nonempty) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k))
    (hz : MapClusterPt z atTop x) : IsDescentSeqTo f (1 / (2 * γ₁)) (1 / γ₀) x z := by
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  obtain ⟨ψ, hψ, hxψ⟩ := hz.tendsto_subseq
  exact ⟨by positivity, by positivity, proximalPoint_add_mul_norm_sub_sq_le hγ₀ hγ hx,
    proximalPoint_exists_norm_le hγ₀ hγ hbot hdom hx, ψ, hψ, hxψ,
    proximalPoint_tendsto_apply_of_tendsto hγ₀ hγ hlsc (hbot z) hdom hx hψ hxψ⟩

/-- **Convergence rates of the proximal point method** for nonconvex `f` with a
Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` at a cluster point `z` of the iterates: finitely many
steps for `θ = 0`, linear for `θ ≤ 1 / 2`, sublinear for `θ > 1 / 2`
([Frankel–Garrigos–Peypouquet, Theorem 4][FrankelGarrigosPeypouquet2015] for this method). A
cluster point exists for bounded iterates in finite dimension
(`ConvexAnalysis.nonempty_setOf_mapClusterPt`). The rates with constants are those of
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` and its companions, through
`ConvexAnalysis.proximalPoint_isDescentSeqTo`. -/
theorem proximalPoint_rates_of_hasKLExponentAt (hKL : HasKLExponentAt f z θ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hlsc : LowerSemicontinuousAt f z) (hbot : ∀ y, ⊥ < f y) (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k))
    (hz : MapClusterPt z atTop x) :
    (θ = 0 → ∀ᶠ k in atTop, x k = z) ∧
    (θ ≤ 1 / 2 → ∃ q ∈ Ioo (0 : ℝ) 1,
      (fun k ↦ (f (x k)).toReal - (f z).toReal) =O[atTop] (fun k ↦ q ^ (2 * k)) ∧
      (fun k ↦ ‖x k - z‖) =O[atTop] fun k ↦ q ^ k) ∧
    (1 / 2 < θ →
      (fun k ↦ (f (x k)).toReal - (f z).toReal) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / (2 * θ - 1)))) ∧
      (fun k ↦ ‖x k - z‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  have hdom : (effectiveDomain f).Nonempty := by
    obtain ⟨_, h⟩ := hKL
    obtain ⟨_, hu⟩ := h.nonempty
    exact ⟨z, hu.1⟩
  exact (proximalPoint_isDescentSeqTo hlsc hbot hdom hγ₀ hγ hx hz).rates hKL hθ0 hθ1

end ProximalPoint

section ProxGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ}
  {f' : H → H} {g : H → EReal} {L : ℝ} {γ : ℕ → ℝ} {γ₀ γ₁ c θ : ℝ} {x : ℕ → H} {w : H}

/-- **The proximal gradient method gives descent sequences** of `F = f + g` with
`a = (1 - γ₁ L) / (2 γ₁)` and `b = 1 / γ₀ + L`: for `f` with an `L`-Lipschitz gradient `f'`, `g`
that never takes the value `⊥` and is finite somewhere (convexity is not needed), and steps
`x (k + 1) ∈ prox_{γ k g} (x k - γ k f' (x k))` with `γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`, `γ₁ L < 1`, at
every cluster point `w` of the iterates at which `g` is lower semicontinuous. -/
theorem proxGrad_isDescentSeqTo (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : LowerSemicontinuousAt g w)
    (hgbot : ∀ y, ⊥ < g y) (hgdom : (effectiveDomain g).Nonempty) (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hw : MapClusterPt w atTop x) :
    IsDescentSeqTo (fun y ↦ (f y : EReal) + g y) ((1 - γ₁ * L) / (2 * γ₁)) (γ₀⁻¹ + L) x w := by
  obtain ⟨ψ, hψ, hxψ⟩ := hw.tendsto_subseq
  exact ⟨proxGrad_const_pos hγ₀ hγ hγ₁L, by positivity,
    proxGrad_add_mul_norm_sub_sq_le hf' hL hγ₀ hγ hx,
    proxGrad_exists_norm_le hf' hL hγ₀ hγ hgbot hgdom hx, ψ, hψ, hxψ,
    (proxGrad_tendsto_apply_of_tendsto hf' hL hγ₀ hγ hγ₁L hgdom hx hg (hgbot w) hψ hxψ).comp
      hψ.tendsto_atTop⟩

omit [CompleteSpace H] in
/-- If `F = f + g` has a limiting subgradient at `w`, then `g` is finite somewhere. -/
private theorem nonempty_effectiveDomain_of_nonempty
    (h : (limitingSubdifferential (fun y ↦ (f y : EReal) + g y) w).Nonempty) :
    (effectiveDomain g).Nonempty := by
  obtain ⟨u, hu⟩ := h
  have hF : (f w : EReal) + g w < ⊤ := hu.1
  have hg : g w < ⊤ := lt_top_iff_ne_top.2 fun h ↦ by
    rw [h, EReal.coe_add_top] at hF
    exact lt_irrefl _ hF
  exact ⟨w, hg⟩

/-- **Convergence rates of the proximal gradient method** for nonconvex functions, under a
Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` of `F = f + g` at a cluster point `w` of the iterates:
finitely many steps for `θ = 0`, linear for `θ ≤ 1 / 2`, sublinear for `θ > 1 / 2`
([Frankel–Garrigos–Peypouquet, Theorem 4][FrankelGarrigosPeypouquet2015] for this method). The
hypotheses on `f`, `g` and the steps are those of
`ConvexAnalysis.proxGrad_tendsto_of_hasKLPropertyAt`. A cluster point exists for bounded iterates
in finite dimension (`ConvexAnalysis.nonempty_setOf_mapClusterPt`), and it is critical
(`ConvexAnalysis.proxGrad_isCriticalPoint_of_mapClusterPt`). The rates with constants are those of
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` and its companions, through
`ConvexAnalysis.proxGrad_isDescentSeqTo`; for `θ = 1 / 2` see
`ConvexAnalysis.proxGrad_eventually_forall_le_pow`. -/
theorem proxGrad_rates_of_hasKLExponentAt
    (hKL : HasKLExponentAt (fun y ↦ (f y : EReal) + g y) w θ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : LowerSemicontinuousAt g w)
    (hgbot : ∀ y, ⊥ < g y) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L < 1)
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
  have hgdom : (effectiveDomain g).Nonempty :=
    let ⟨_, h⟩ := hKL; nonempty_effectiveDomain_of_nonempty h.nonempty
  exact (proxGrad_isDescentSeqTo hf' hL0 hL hg hgbot hgdom hγ₀ hγ hγ₁L hx hw).rates hKL hθ0 hθ1

/-- **Linear convergence of the proximal gradient method under the exponent `1 / 2`**, with
explicit constants: let `F = f + g` have the Kurdyka–Łojasiewicz exponent `1 / 2` with constant
`c` at a cluster point `w` of the iterates, under the hypotheses of
`ConvexAnalysis.proxGrad_isDescentSeqTo`. With `m = (1 - γ₁ L) / (2 γ₁) / (c (1 / γ₀ + L))²`, for
all large `N` and every `k`, `F (x (N + k)) - F w ≤ (1 + m)⁻¹ ^ k (F (x N) - F w)` and
`‖x (N + k + 1) - w‖ ≤ K √(1 + m)⁻¹ ^ k`, where `K` is a multiple of `√(F (x N) - F w)`. The
local linear convergence of the proximal gradient method under this exponent is stated in
[Li–Pong, Remark 5.1][LiPong2018] for classes of problems. -/
theorem proxGrad_eventually_forall_le_pow
    (hKL : HasKLExponentAtWith c (fun y ↦ (f y : EReal) + g y) w (1 / 2))
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : LowerSemicontinuousAt g w)
    (hgbot : ∀ y, ⊥ < g y) (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hγ₁L : γ₁ * L < 1)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * g y) (x (k + 1)) (x k - γ k • f' (x k)))
    (hw : MapClusterPt w atTop x) :
    ∀ᶠ N in atTop, ∀ k,
      ((f (x (N + k)) : EReal) + g (x (N + k))).toReal - ((f w : EReal) + g w).toReal ≤
        (1 + (1 - γ₁ * L) / (2 * γ₁) / (c * (γ₀⁻¹ + L)) ^ 2)⁻¹ ^ k *
          (((f (x N) : EReal) + g (x N)).toReal - ((f w : EReal) + g w).toReal) ∧
      ‖x (N + k + 1) - w‖ ≤
        (1 / √((1 - γ₁ * L) / (2 * γ₁)) +
            2 * (c * (γ₀⁻¹ + L)) / ((1 - γ₁ * L) / (2 * γ₁))) *
          √(((f (x N) : EReal) + g (x N)).toReal - ((f w : EReal) + g w).toReal) *
            √(1 + (1 - γ₁ * L) / (2 * γ₁) / (c * (γ₀⁻¹ + L)) ^ 2)⁻¹ ^ k := by
  have h := proxGrad_isDescentSeqTo hf' hL0 hL hg hgbot
    (nonempty_effectiveDomain_of_nonempty hKL.nonempty) hγ₀ hγ hγ₁L hx hw
  obtain ⟨hs, ht⟩ := h.summable_and_tendsto
    (HasKLExponentAt.hasKLPropertyAt ⟨c, hKL⟩ (by norm_num) (by norm_num))
  filter_upwards [h.eventually_forall_le_pow hKL (by norm_num) le_rfl] with N hN k
  obtain ⟨h1, h2⟩ := hN k
  have e : (2 * (1 / 2) - 1 : ℝ) = 0 := by norm_num
  rw [e, Real.rpow_zero, mul_one] at h1 h2
  refine ⟨h1, (norm_sub_le_tsum_norm_sub hs ht _).trans (h2.trans_eq ?_)⟩
  rw [Real.sqrt_div' _ h.pos_left.le, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  generalize (1 - γ₁ * L) / (2 * γ₁) = a
  ring

end ProxGrad

section PALM

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K] {f : H → EReal} {g : K → EReal}
  {Φ : WithLp 2 (H × K) → ℝ} {Φ' : WithLp 2 (H × K) → WithLp 2 (H × K)} {s t : ℕ → ℝ}
  {z : ℕ → WithLp 2 (H × K)} {w : WithLp 2 (H × K)} {L₁ : K → ℝ} {L₂ : H → ℝ} {γ τ₀ τ₁ θ : ℝ}

/-- **PALM gives descent sequences** of `Ψ (x, y) = f x + g y + Φ (x, y)` with
`a = (1 - 1 / γ) / (2 τ₁)` and `b = M + 3 / τ₀`, where `M` is a Lipschitz constant of `∇Φ` on the
iterates: under the hypotheses of `ConvexAnalysis.palm_add_mul_norm_sub_sq_le`, for `f`, `g` that
never take the value `⊥` and are finite somewhere and continuous `∇Φ`, at every cluster point `w`
of the iterates at which `f` and `g` are lower semicontinuous. For bounded iterates and `∇Φ`
Lipschitz on bounded sets [BST, Assumption B (iv)][BolteSabachTeboulle2014] such an `M` exists. -/
theorem palm_isDescentSeqTo (hf : LowerSemicontinuousAt f w.fst)
    (hg : LowerSemicontinuousAt g w.snd) (hfbot : ∀ x, ⊥ < f x) (hgbot : ∀ y, ⊥ < g y)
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
  obtain ⟨ψ, hψ, hzψ⟩ := hw.tendsto_subseq
  exact ⟨palm_const_pos hγ hτ₀ hs, by positivity,
    palm_add_mul_norm_sub_sq_le hΦ hL₁ hL₂ hγ hτ₀ hs ht hsL htL hz,
    palm_exists_norm_le hΦ hL₂ hM hγ hτ₀ hs ht htL hfbot hgbot hfdom hgdom hz, ψ, hψ, hzψ,
    (palm_tendsto_apply_of_tendsto hΦ hΦ' hL₁ hL₂ hγ hτ₀ hs ht hsL htL hfdom hgdom hz hf hg
      (hfbot _) (hgbot _) hψ hzψ).comp hψ.tendsto_atTop⟩

/-- **Convergence rates of PALM** under a Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` of
`Ψ (x, y) = f x + g y + Φ (x, y)` at a cluster point `w` of bounded iterates
[BST, Remark 3.4][BolteSabachTeboulle2014]: finitely many steps for `θ = 0`, linear for
`θ ≤ 1 / 2`, sublinear for `θ > 1 / 2`. The hypotheses on `f`, `g`, `Φ` and the steps are those of
`ConvexAnalysis.palm_tendsto_of_hasKLPropertyAt`. The rates with constants are those of
`ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow` and its companions, through
`ConvexAnalysis.palm_isDescentSeqTo`. -/
theorem palm_rates_of_hasKLExponentAt
    (hKL : HasKLExponentAt (fun v : WithLp 2 (H × K) ↦ f v.fst + g v.snd + Φ v) w θ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hf : LowerSemicontinuousAt f w.fst)
    (hg : LowerSemicontinuousAt g w.snd) (hfbot : ∀ x, ⊥ < f x) (hgbot : ∀ y, ⊥ < g y)
    (hΦ : ∀ w, HasGradientAt Φ (Φ' w) w)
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
  obtain ⟨hfdom, hgdom⟩ : (effectiveDomain f).Nonempty ∧ (effectiveDomain g).Nonempty := by
    obtain ⟨_, h⟩ := hKL
    obtain ⟨_, hu⟩ := h.nonempty
    exact nonempty_effectiveDomain_of_add_lt_top hfbot hgbot hu.1
  obtain ⟨M, hM⟩ := hΦ' _ hbdd
  have hc : Continuous Φ' := continuous_iff_continuousAt.2 fun v ↦
    let ⟨_, hM⟩ := hΦ' (ball v 1) isBounded_ball
    hM.continuousOn.continuousAt (ball_mem_nhds v one_pos)
  exact (palm_isDescentSeqTo hf hg hfbot hgbot hfdom hgdom hΦ hc hM hL₁ hL₂ hγ hτ₀ hs ht hsL htL
    hz hw).rates hKL hθ0 hθ1

end PALM

end ConvexAnalysis
