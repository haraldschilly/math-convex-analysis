/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalDerivative
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt

/-!
# Verified interval evaluation with dyadic endpoints

The interval theory of `ConvexAnalysis.IntervalArithmetic` and `ConvexAnalysis.IntervalDerivative`
works with real intervals and describes computed results abstractly, as outward roundings
(`ConvexAnalysis.ArithExpr.IsRoundedEval`). This file supplies the computation: an evaluator of
arithmetic expressions with dyadic endpoints, built from the operations of Mathlib's `inclusion`
tactic, whose results are outward roundings, and with it an interval Krawczyk test that the
kernel evaluates. A successful test proves that a system of equations has exactly one solution in
a box; no inequality has to be proved by hand.

## Main definitions

* `ConvexAnalysis.DyadicInterval.inv`: the inverse of a dyadic interval not containing `0`, with
  outward rounding (the `inclusion` tactic has no inverse yet).
* `ConvexAnalysis.DyadicInterval.toReal D`: the real interval of an interval
  `D : NonemptyInterval Dyadic`; `ConvexAnalysis.DyadicInterval.toInterval` and
  `ConvexAnalysis.DyadicInterval.ofInterval` convert between `NonemptyInterval Dyadic` and the
  intervals `Inclusion.Interval Dyadic` of the tactic; `ConvexAnalysis.DyadicInterval.ofRat` is a
  dyadic interval containing a rational interval.
* `ConvexAnalysis.RatArithExpr ι`: arithmetic expressions with rational constants, mapped to
  `ConvexAnalysis.ArithExpr` by `ConvexAnalysis.RatArithExpr.toArithExpr`, with the symbolic
  derivative `ConvexAnalysis.RatArithExpr.pderiv`.
* `ConvexAnalysis.RatArithExpr.dyadicEval prec X e`: the **computable dyadic interval
  evaluation** of `e` on a box `X` of dyadic intervals at the precision `2⁻ᵖʳᵉᶜ`.
* `ConvexAnalysis.DyadicInterval.krawczyk`, `ConvexAnalysis.RatArithExpr.krawczykTest`: the
  Krawczyk operator in dyadic interval arithmetic and the **dyadic Krawczyk test** for a system
  `F : Fin n → RatArithExpr (Fin n)` on a rational box.

## Main statements

* `ConvexAnalysis.IntervalArith.exp_le_of_ofInclusion`,
  `ConvexAnalysis.IntervalArith.log_le_of_ofInclusion`,
  `ConvexAnalysis.IntervalArith.sqrt_le_of_ofInclusion`,
  `ConvexAnalysis.IntervalArith.pow_le_of_ofInclusion`,
  `ConvexAnalysis.IntervalArith.le_of_ofInclusion_roundOut`,
  `ConvexAnalysis.IntervalArith.ratCast_mem_of_ofInclusion`: the **bridge** for the dyadic
  operations of the `inclusion` tactic: its exponential, logarithm (of positive intervals),
  square root, natural powers, outward rounding and rational constants contain the exact
  interval operations of `ConvexAnalysis.IntervalArithmetic`, so they are outward roundings;
  `ConvexAnalysis.DyadicInterval.inv_le_of_ofInclusion` is the same for the dyadic inverse.
  Together with `ConvexAnalysis.IntervalArith.ofInclusion_add`,
  `ConvexAnalysis.IntervalArith.ofInclusion_neg` and
  `ConvexAnalysis.IntervalArith.mul_le_of_ofInclusion` this covers every operation of
  `ConvexAnalysis.ArithExpr`.
* `ConvexAnalysis.RatArithExpr.toArithExpr_pderiv`: the symbolic derivatives agree.
* `ConvexAnalysis.RatArithExpr.isRoundedEval_dyadicEval`: **the dyadic evaluation is an outward
  rounding**: its result, as a real interval, satisfies `ConvexAnalysis.ArithExpr.IsRoundedEval`
  for `e.toArithExpr`, so every theorem with `IsRoundedEval` hypotheses applies to it;
  `ConvexAnalysis.RatArithExpr.eval_mem_of_dyadicEval` is the fundamental theorem for it.
* `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`: if the dyadic Krawczyk test
  returns `true`, the system has exactly one zero in the box;
  `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest_real` is the case of one
  equation in one variable.

## Implementation notes

* Mathlib's `inclusion` tactic (Mathlib `5a27f5e`). Its family `interval_dyadic_real` computes
  with `Inclusion.Interval Dyadic` (endpoints in `WithBot Dyadic` and `WithTop Dyadic`, denoting
  real sets through `Dyadic.toReal`) and provides: `+`, `-` and `*` (exact on the dyadic
  endpoints), `|·|`, natural powers `Inclusion.Interval.pow` (exact), the exponential
  `Inclusion.IntervalDyadicReal.exp` (Taylor series with remainder and argument reduction), the
  logarithm `Inclusion.IntervalDyadicReal.log` (series of `artanh` and `log 2`, for all intervals,
  as Mathlib's `Real.log` with `log x = log |x|`), the square root
  `Inclusion.IntervalDyadicReal.sqrt` (from `Nat.sqrt`), rational constants
  `Inclusion.IntervalDyadicReal.rat`, and the outward rounding
  `Inclusion.IntervalDyadicReal.roundOut`; the family `interval_int` handles integers. It has
  no inverse or division (open PR #46311), no real powers (open PR #45432) and no cosine (open
  PR #46628); open PR #45720 replaces `Dyadic.toReal` by the coercion `Dyadic → ℝ`, which will
  rename it here without changing the statements. `ConvexAnalysis.ArithExpr` has natural powers
  only; integer powers are inverses of natural powers.
* Rounding. The tactic's products and powers are exact on dyadic endpoints, so their bit length
  doubles with every product; the evaluator rounds them outward to multiples of `2⁻ᵖʳᵉᶜ` with
  `roundOut`. The exponential, logarithm and square root round at the precision `prec` already.
* Constants. `ConvexAnalysis.ArithExpr` has real constants, with which one cannot compute, so the
  computable expressions `ConvexAnalysis.RatArithExpr` have rational constants;
  `ConvexAnalysis.RatArithExpr.toArithExpr` maps them to `ArithExpr`, and the symbolic
  derivatives commute with it, so the theorems of `ConvexAnalysis.IntervalDerivative` apply to
  `e.toArithExpr`.
* Bounded results. The evaluator converts each result back with
  `ConvexAnalysis.DyadicInterval.ofInterval`, which fails on unbounded intervals; therefore the
  bridge lemmas are stated for results whose conversion is defined, and no lemma about the
  boundedness of the tactic's results is needed.
* The Krawczyk test. `ConvexAnalysis.intervalKrawczyk` uses the exact value `F(x₀)` and exact
  real interval arithmetic; the dyadic operator encloses `F(x₀)` by evaluating on a dyadic interval
  around `x₀` and is proved to enclose the Krawczyk operator `ConvexAnalysis.krawczyk` directly, by
  the inclusion property of each operation. The box is rational and is enclosed in a dyadic box
  for the computation of the slopes; the operator is compared with the rational box. The
  dimension is `Fin n`, so that sums are folds over `List.finRange n`, which the kernel evaluates.
* Kernel evaluation. The test is a `Bool` computed by `decide +kernel`, without native code; the
  examples in `ConvexAnalysis.ComputerAssistedProofs` (precision `2⁻⁶⁰`, boxes of radius down to
  `10⁻¹⁵`, up to four variables) are checked by the kernel in `0.03`–`0.35` seconds each.
* Searches on 2026-12-01 (Mathlib `5a27f5e`): no Mathlib pull request (any state) matches
  "Krawczyk", "interval Newton", "interval evaluation" or "arithmetic expression interval"; the
  `inclusion` pull requests are listed above.

## References

* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Section 5.1.
* [S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*][Rump2010],
  Acta Numerica 19 (2010), 287–449.

## Tags

interval arithmetic, dyadic numbers, outward rounding, verified computation, Krawczyk test,
computer-assisted proof, `inclusion` tactic, `dyadic_interval`
-/

@[expose] public section

open Set Inclusion Inclusion.IntervalDyadicReal
open scoped Matrix

namespace ConvexAnalysis

/-! ### Bridge for the operations of the `inclusion` tactic on dyadic intervals -/

namespace IntervalArith

variable {I J K : Inclusion.Interval Dyadic} {X Y Z : NonemptyInterval ℝ} {prec : ℕ}

/-- An interval `K` of the `inclusion` tactic with dyadic endpoints whose conversion `Z` is
defined contains every interval `Y` all of whose points lie in `K`. -/
theorem le_of_ofInclusion_of_forall_mem (hK : ofInclusion Dyadic.toReal K = some Z)
    (h : ∀ y ∈ Y, y ∈ K) : Y ≤ Z :=
  le_of_forall_mem fun y hy ↦ (mem_ofInclusion_iff hK).2 (h y hy)

/-- The points of an interval `I` of the `inclusion` tactic with dyadic endpoints are the points
of its conversion. -/
theorem mem_of_ofInclusion (hI : ofInclusion Dyadic.toReal I = some X) {x : ℝ} (hx : x ∈ X) :
    x ∈ I :=
  (mem_ofInclusion_iff hI).1 hx

/-- **Rational constants** of the `inclusion` tactic (`Inclusion.IntervalDyadicReal.rat`): the
dyadic interval of a rational number `q` contains `q`. -/
theorem ratCast_mem_of_ofInclusion {q : ℚ} (hZ : ofInclusion Dyadic.toReal (rat q prec) = some Z) :
    (q : ℝ) ∈ Z :=
  (mem_ofInclusion_iff hZ).2 (ratCast_mem q prec)

/-- **Outward rounding of the `inclusion` tactic** (`Inclusion.IntervalDyadicReal.roundOut`, the
endpoints rounded outward to multiples of `2⁻ᵖʳᵉᶜ`) contains the interval it rounds. -/
theorem le_of_ofInclusion_roundOut (hI : ofInclusion Dyadic.toReal I = some X)
    (hZ : ofInclusion Dyadic.toReal (roundOut I prec) = some Z) : X ≤ Z :=
  le_of_ofInclusion_of_forall_mem hZ fun _ hx ↦ roundOut_mem (mem_of_ofInclusion hI hx) prec

/-- **The exponential of the `inclusion` tactic is an outward rounding**: the dyadic interval
`Inclusion.IntervalDyadicReal.exp I prec` (Taylor series with remainder bound at the endpoints),
whenever its conversion is defined, contains the exact interval exponential
`ConvexAnalysis.IntervalArith.exp` of the conversion of `I`. -/
theorem exp_le_of_ofInclusion (hI : ofInclusion Dyadic.toReal I = some X)
    (hZ : ofInclusion Dyadic.toReal (IntervalDyadicReal.exp I prec) = some Z) : exp X ≤ Z :=
  exp_le_iff.2 fun _ hx ↦ (mem_ofInclusion_iff hZ).2 (exp_mem (mem_of_ofInclusion hI hx) prec)

/-- **The logarithm of the `inclusion` tactic is an outward rounding**: for an interval of
positive numbers, the dyadic interval `Inclusion.IntervalDyadicReal.log I prec`, whenever its
conversion is defined, contains the exact interval logarithm `ConvexAnalysis.IntervalArith.log`.
(The tactic's logarithm is defined for all intervals, as Mathlib's `Real.log` with
`log x = log |x|`; the library's logarithm needs positivity.) -/
theorem log_le_of_ofInclusion (hI : ofInclusion Dyadic.toReal I = some X) (h : 0 < X.fst)
    (hZ : ofInclusion Dyadic.toReal (IntervalDyadicReal.log I prec) = some Z) : log X h ≤ Z :=
  (log_le_iff h).2 fun _ hx ↦ (mem_ofInclusion_iff hZ).2 (log_mem prec (mem_of_ofInclusion hI hx))

/-- **The square root of the `inclusion` tactic is an outward rounding**: the dyadic interval
`Inclusion.IntervalDyadicReal.sqrt I prec` (from `Nat.sqrt` of the scaled endpoints), whenever its
conversion is defined, contains the exact interval square root `ConvexAnalysis.IntervalArith.sqrt`.
No sign condition is needed, since both use Mathlib's `Real.sqrt`. -/
theorem sqrt_le_of_ofInclusion (hI : ofInclusion Dyadic.toReal I = some X)
    (hZ : ofInclusion Dyadic.toReal (IntervalDyadicReal.sqrt I prec) = some Z) : sqrt X ≤ Z :=
  sqrt_le_iff.2 fun _ hx ↦ (mem_ofInclusion_iff hZ).2 (sqrt_mem prec (mem_of_ofInclusion hI hx))

/-- **The power of the `inclusion` tactic is an outward rounding**: the dyadic interval
`I.pow k` (`Inclusion.Interval.pow`, exact on the dyadic endpoints, with the case of an even
power of an interval containing `0`), whenever its conversion is defined, contains the exact
interval power `ConvexAnalysis.IntervalArith.pow`. -/
theorem pow_le_of_ofInclusion (hI : ofInclusion Dyadic.toReal I = some X) (k : ℕ)
    (hZ : ofInclusion Dyadic.toReal (I.pow k) = some Z) : pow X k ≤ Z :=
  (pow_le_iff k).2 fun _ hx ↦ (mem_ofInclusion_iff hZ).2 (pow_mem k (mem_of_ofInclusion hI hx))

end IntervalArith

/-! ### The inverse of a dyadic interval -/

namespace DyadicInterval

/-- A dyadic lower bound of the rational number `q`, at the precision `2⁻ᵖʳᵉᶜ`. -/
def lowerRat (q : ℚ) (prec : ℕ) : Dyadic := q.toDyadic prec

/-- A dyadic upper bound of the rational number `q`, at the precision `2⁻ᵖʳᵉᶜ`. -/
def upperRat (q : ℚ) (prec : ℕ) : Dyadic := -((-q).toDyadic prec)

/-- `ConvexAnalysis.DyadicInterval.lowerRat q prec` is a lower bound of `q`. -/
theorem toReal_lowerRat_le (q : ℚ) (prec : ℕ) : Dyadic.toReal (lowerRat q prec) ≤ q := by
  simpa [Dyadic.toReal, lowerRat] using (Rat.cast_le (K := ℝ)).2 Rat.toRat_toDyadic_le

/-- `ConvexAnalysis.DyadicInterval.upperRat q prec` is an upper bound of `q`. -/
theorem le_toReal_upperRat (q : ℚ) (prec : ℕ) : (q : ℝ) ≤ Dyadic.toReal (upperRat q prec) := by
  have h := (Rat.cast_le (K := ℝ)).2 (Rat.toRat_toDyadic_le (x := -q) (prec := prec))
  simp only [Rat.cast_neg] at h
  simp only [Dyadic.toReal, upperRat, Dyadic.toRat_neg, Rat.cast_neg]
  linarith

/-- The **inverse** of an interval `[a, b]` of the `inclusion` tactic with dyadic endpoints
that does not contain `0`: the interval `[1 / b, 1 / a]` with the endpoints rounded outward to
multiples of `2⁻ᵖʳᵉᶜ`; the whole line if the interval is unbounded or may contain `0`. Mathlib's
`inclusion` tactic has no inverse yet (open PR #46311 adds division). -/
protected def inv (I : Inclusion.Interval Dyadic) (prec : ℕ) : Inclusion.Interval Dyadic :=
  match I with
  | ⟨some a, some b⟩ =>
    if 0 < a ∨ b < 0 then ⟨some (lowerRat b.toRat⁻¹ prec), some (upperRat a.toRat⁻¹ prec)⟩
    else Interval.univ Dyadic
  | _ => Interval.univ Dyadic

/-- The **inclusion property** of the dyadic inverse. -/
protected theorem inv_mem {x : ℝ} {I : Inclusion.Interval Dyadic} (hx : x ∈ I) (prec : ℕ) :
    x⁻¹ ∈ DyadicInterval.inv I prec := by
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hx
  rcases I with ⟨_ | a, _ | b⟩
  · exact Interval.mem_map_univ _ _
  · exact Interval.mem_map_univ _ _
  · exact Interval.mem_map_univ _ _
  simp only [DyadicInterval.inv]
  split_ifs with h
  · have ha : Dyadic.toReal a ≤ x := hx.1 a rfl
    have hb : x ≤ Dyadic.toReal b := hx.2 b rfl
    have hab : ∀ c : Dyadic, (Dyadic.toReal c)⁻¹ = ((c.toRat⁻¹ : ℚ) : ℝ) := fun c ↦ by
      simp [Dyadic.toReal]
    have key : (Dyadic.toReal b)⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ (Dyadic.toReal a)⁻¹ := by
      rcases h with h | h
      · have ha0 : 0 < Dyadic.toReal a := by simpa [Dyadic.toReal_zero] using
          (Dyadic.toReal_lt_toReal (a := 0) (b := a)).2 h
        exact ⟨inv_anti₀ (ha0.trans_le ha) hb, inv_anti₀ ha0 ha⟩
      · have hb0 : Dyadic.toReal b < 0 := by simpa [Dyadic.toReal_zero] using
          (Dyadic.toReal_lt_toReal (a := b) (b := 0)).2 h
        have hx0 : x < 0 := hb.trans_lt hb0
        exact ⟨(inv_le_inv_of_neg hb0 hx0).2 hb, (inv_le_inv_of_neg hx0 (ha.trans_lt hx0)).2 ha⟩
    rw [mem_iff_mem_map, Interval.mem_map_iff]
    refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · cases hl
      exact (toReal_lowerRat_le _ _).trans ((hab b).symm ▸ key.1)
    · cases hu
      exact ((hab a).symm ▸ key.2).trans (le_toReal_upperRat _ _)
  · exact Interval.mem_map_univ _ _

/-- **The dyadic inverse is an outward rounding**: for an interval not containing `0`,
`ConvexAnalysis.DyadicInterval.inv I prec`, whenever its conversion is defined, contains the exact
interval inverse `ConvexAnalysis.IntervalArith.inv`. -/
theorem inv_le_of_ofInclusion {I : Inclusion.Interval Dyadic} {X Z : NonemptyInterval ℝ}
    {prec : ℕ} (hI : IntervalArith.ofInclusion Dyadic.toReal I = some X) (h : (0 : ℝ) ∉ X)
    (hZ : IntervalArith.ofInclusion Dyadic.toReal (DyadicInterval.inv I prec) = some Z) :
    IntervalArith.inv X h ≤ Z :=
  (IntervalArith.inv_le_iff h).2 fun _ hx ↦
    (IntervalArith.mem_ofInclusion_iff hZ).2
      (DyadicInterval.inv_mem (IntervalArith.mem_of_ofInclusion hI hx) prec)

/-! ### Intervals with dyadic endpoints -/

variable {I : Inclusion.Interval Dyadic} {D E : NonemptyInterval Dyadic} {x : ℝ}

/-- The real interval `[a, b]` denoted by an interval `D = [a, b]` with dyadic endpoints. -/
noncomputable def toReal (D : NonemptyInterval Dyadic) : NonemptyInterval ℝ :=
  ⟨(Dyadic.toReal D.fst, Dyadic.toReal D.snd), Dyadic.toReal_le_toReal.2 D.fst_le_snd⟩

/-- The lower endpoint of `ConvexAnalysis.DyadicInterval.toReal D`. -/
@[simp] theorem fst_toReal (D : NonemptyInterval Dyadic) :
    (toReal D).fst = Dyadic.toReal D.fst := rfl

/-- The upper endpoint of `ConvexAnalysis.DyadicInterval.toReal D`. -/
@[simp] theorem snd_toReal (D : NonemptyInterval Dyadic) :
    (toReal D).snd = Dyadic.toReal D.snd := rfl

/-- A dyadic interval as an interval `Inclusion.Interval Dyadic` of Mathlib's `inclusion`
tactic. -/
def toInterval (D : NonemptyInterval Dyadic) : Inclusion.Interval Dyadic := ⟨D.fst, D.snd⟩

/-- The dyadic interval `[a, b]` of an interval of the `inclusion` tactic with finite endpoints
`a ≤ b`; `none` otherwise. -/
def ofInterval : Inclusion.Interval Dyadic → Option (NonemptyInterval Dyadic)
  | ⟨some a, some b⟩ => if h : a ≤ b then some ⟨(a, b), h⟩ else none
  | _ => none

/-- The conversion (`ConvexAnalysis.IntervalArith.ofInclusion`) of `toInterval D` is
`toReal D`. -/
theorem ofInclusion_toInterval (D : NonemptyInterval Dyadic) :
    IntervalArith.ofInclusion Dyadic.toReal (toInterval D) = some (toReal D) :=
  IntervalArith.ofInclusion_eq_some_iff.2 ⟨D.fst, D.snd, rfl, rfl, rfl⟩

/-- If `ofInterval I = some D`, the conversion of `I` is `toReal D`. -/
theorem ofInclusion_of_ofInterval (h : ofInterval I = some D) :
    IntervalArith.ofInclusion Dyadic.toReal I = some (toReal D) := by
  rcases I with ⟨_ | a, _ | b⟩ <;> simp only [ofInterval, reduceCtorEq] at h
  split_ifs at h with hab
  cases h
  exact IntervalArith.ofInclusion_eq_some_iff.2 ⟨a, b, rfl, rfl, rfl⟩

/-- The points of `toReal D` are the real points of the interval `toInterval D` of the
`inclusion` tactic. -/
theorem mem_toReal_iff : x ∈ toReal D ↔ x ∈ toInterval D :=
  IntervalArith.mem_ofInclusion_iff (ofInclusion_toInterval D)

/-- If `ofInterval I = some D`, the points of `toReal D` are the real points of `I`. -/
theorem mem_toReal_iff_of_ofInterval (h : ofInterval I = some D) : x ∈ toReal D ↔ x ∈ I :=
  IntervalArith.mem_ofInclusion_iff (ofInclusion_of_ofInterval h)

/-- An interval of reals lies in `toReal D` if `ofInterval I = some D` and all its points lie in
`I`. -/
theorem le_toReal_of_ofInterval {X : NonemptyInterval ℝ} (h : ofInterval I = some D)
    (hX : ∀ x ∈ X, x ∈ I) : X ≤ toReal D :=
  IntervalArith.le_of_ofInclusion_of_forall_mem (ofInclusion_of_ofInterval h) hX

/-- The dyadic interval `[⌊a⌋, ⌈b⌉]` (endpoints rounded outward to multiples of `2⁻ᵖʳᵉᶜ`) for
rational `a`, `b`; it contains `[a, b]`. If `b < a`, the upper endpoint is raised to the lower
one. -/
def ofRat (a b : ℚ) (prec : ℕ) : NonemptyInterval Dyadic :=
  ⟨(lowerRat a prec, max (lowerRat a prec) (upperRat b prec)), le_max_left _ _⟩

/-- `ConvexAnalysis.DyadicInterval.ofRat a b prec` contains every real `x` with `a ≤ x ≤ b`. -/
theorem mem_toReal_ofRat {a b : ℚ} (prec : ℕ) (ha : (a : ℝ) ≤ x) (hb : x ≤ b) :
    x ∈ toReal (ofRat a b prec) :=
  ⟨(toReal_lowerRat_le a prec).trans ha, hb.trans ((le_toReal_upperRat b prec).trans
    (Dyadic.toReal_le_toReal.2 (le_max_right _ _)))⟩

end DyadicInterval

/-! ### Expressions with rational constants and their dyadic evaluation -/

/-- **Arithmetic expressions with rational constants**, the computable counterpart of
`ConvexAnalysis.ArithExpr` (whose constants are real numbers): the same constructors, with
constants in `ℚ`. `ConvexAnalysis.RatArithExpr.toArithExpr` maps them to `ArithExpr`. -/
inductive RatArithExpr (ι : Type*) : Type _
  /-- A rational constant. -/
  | const (c : ℚ)
  /-- The variable `x i`. -/
  | var (i : ι)
  /-- The sum `e₁ + e₂`. -/
  | add (e₁ e₂ : RatArithExpr ι)
  /-- The negative `-e`. -/
  | neg (e : RatArithExpr ι)
  /-- The product `e₁ * e₂`. -/
  | mul (e₁ e₂ : RatArithExpr ι)
  /-- The inverse `e⁻¹`. -/
  | inv (e : RatArithExpr ι)
  /-- The exponential `exp e`. -/
  | exp (e : RatArithExpr ι)
  /-- The logarithm `log e`. -/
  | log (e : RatArithExpr ι)
  /-- The square root `√e`. -/
  | sqrt (e : RatArithExpr ι)
  /-- The power `e ^ k`. -/
  | pow (e : RatArithExpr ι) (k : ℕ)

namespace RatArithExpr

open DyadicInterval

variable {ι : Type*}

/-- The difference `e₁ - e₂ = e₁ + (-e₂)`. -/
def sub (e₁ e₂ : RatArithExpr ι) : RatArithExpr ι := add e₁ (neg e₂)

/-- The quotient `e₁ / e₂ = e₁ * e₂⁻¹`. -/
def div (e₁ e₂ : RatArithExpr ι) : RatArithExpr ι := mul e₁ (inv e₂)

/-- The notation `e₁ + e₂` for `RatArithExpr.add`. -/
instance : Add (RatArithExpr ι) := ⟨add⟩
/-- The notation `-e` for `RatArithExpr.neg`. -/
instance : Neg (RatArithExpr ι) := ⟨neg⟩
/-- The notation `e₁ - e₂` for `RatArithExpr.sub`. -/
instance : Sub (RatArithExpr ι) := ⟨sub⟩
/-- The notation `e₁ * e₂` for `RatArithExpr.mul`. -/
instance : Mul (RatArithExpr ι) := ⟨mul⟩
/-- The notation `e⁻¹` for `RatArithExpr.inv`. -/
instance : Inv (RatArithExpr ι) := ⟨inv⟩
/-- The notation `e₁ / e₂` for `RatArithExpr.div`. -/
instance : Div (RatArithExpr ι) := ⟨div⟩
/-- The notation `e ^ k` for `RatArithExpr.pow`. -/
instance : Pow (RatArithExpr ι) ℕ := ⟨pow⟩
/-- Numerals `(n : RatArithExpr ι)` are constants. -/
instance {n : ℕ} : OfNat (RatArithExpr ι) n := ⟨const n⟩

/-- `e₁ + e₂` is `RatArithExpr.add e₁ e₂`. -/
@[simp] protected theorem add_eq (e₁ e₂ : RatArithExpr ι) : e₁ + e₂ = add e₁ e₂ := rfl
/-- `-e` is `RatArithExpr.neg e`. -/
@[simp] protected theorem neg_eq (e : RatArithExpr ι) : -e = neg e := rfl
/-- `e₁ - e₂` is `RatArithExpr.sub e₁ e₂`. -/
@[simp] protected theorem sub_eq (e₁ e₂ : RatArithExpr ι) : e₁ - e₂ = sub e₁ e₂ := rfl
/-- `e₁ * e₂` is `RatArithExpr.mul e₁ e₂`. -/
@[simp] protected theorem mul_eq (e₁ e₂ : RatArithExpr ι) : e₁ * e₂ = mul e₁ e₂ := rfl
/-- `e⁻¹` is `RatArithExpr.inv e`. -/
@[simp] protected theorem inv_eq (e : RatArithExpr ι) : e⁻¹ = inv e := rfl
/-- `e₁ / e₂` is `RatArithExpr.div e₁ e₂`. -/
@[simp] protected theorem div_eq (e₁ e₂ : RatArithExpr ι) : e₁ / e₂ = div e₁ e₂ := rfl
/-- `e ^ k` is `RatArithExpr.pow e k`. -/
@[simp] protected theorem pow_eq (e : RatArithExpr ι) (k : ℕ) : e ^ k = pow e k := rfl
/-- A numeral is a constant. -/
@[simp] protected theorem ofNat_eq (n : ℕ) : (OfNat.ofNat n : RatArithExpr ι) = const n := rfl

/-- The expression `ConvexAnalysis.ArithExpr` with the same structure and the constants mapped
to `ℝ`. -/
def toArithExpr : RatArithExpr ι → ArithExpr ι
  | const c => .const c
  | var i => .var i
  | add e₁ e₂ => .add e₁.toArithExpr e₂.toArithExpr
  | neg e => .neg e.toArithExpr
  | mul e₁ e₂ => .mul e₁.toArithExpr e₂.toArithExpr
  | inv e => .inv e.toArithExpr
  | exp e => .exp e.toArithExpr
  | log e => .log e.toArithExpr
  | sqrt e => .sqrt e.toArithExpr
  | pow e k => .pow e.toArithExpr k

/-- The **symbolic partial derivative** with respect to `x i`, by the rules of
`ConvexAnalysis.ArithExpr.pderiv` (`ConvexAnalysis.RatArithExpr.toArithExpr_pderiv`). -/
def pderiv [DecidableEq ι] (i : ι) : RatArithExpr ι → RatArithExpr ι
  | const _ => const 0
  | var j => const (if j = i then 1 else 0)
  | add e₁ e₂ => add (pderiv i e₁) (pderiv i e₂)
  | neg e => neg (pderiv i e)
  | mul e₁ e₂ => add (mul (pderiv i e₁) e₂) (mul e₁ (pderiv i e₂))
  | inv e => neg (mul (pderiv i e) (pow (inv e) 2))
  | exp e => mul (pderiv i e) (exp e)
  | log e => mul (pderiv i e) (inv e)
  | sqrt e => mul (pderiv i e) (inv (mul (const 2) (sqrt e)))
  | pow e k => mul (pderiv i e) (mul (const k) (pow e (k - 1)))

/-- The symbolic derivative commutes with `ConvexAnalysis.RatArithExpr.toArithExpr`. -/
theorem toArithExpr_pderiv [DecidableEq ι] (i : ι) (e : RatArithExpr ι) :
    (pderiv i e).toArithExpr = ArithExpr.pderiv i e.toArithExpr := by
  induction e with
  | const c => simp [pderiv, toArithExpr, ArithExpr.pderiv]
  | var j =>
    simp only [pderiv, toArithExpr, ArithExpr.pderiv]
    split_ifs <;> simp
  | add e₁ e₂ ih₁ ih₂ => simp [pderiv, toArithExpr, ArithExpr.pderiv, ih₁, ih₂]
  | neg e ih => simp [pderiv, toArithExpr, ArithExpr.pderiv, ih]
  | mul e₁ e₂ ih₁ ih₂ => simp [pderiv, toArithExpr, ArithExpr.pderiv, ih₁, ih₂]
  | inv e ih => simp [pderiv, toArithExpr, ArithExpr.pderiv, ih]
  | exp e ih => simp [pderiv, toArithExpr, ArithExpr.pderiv, ih]
  | log e ih => simp [pderiv, toArithExpr, ArithExpr.pderiv, ih]
  | sqrt e ih => simp [pderiv, toArithExpr, ArithExpr.pderiv, ih]
  | pow e k ih => simp [pderiv, toArithExpr, ArithExpr.pderiv, ih]

/-- The **dyadic interval evaluation** of an expression on the box `X` of dyadic intervals, at
the precision `2⁻ᵖʳᵉᶜ`: constants are enclosed by `Inclusion.IntervalDyadicReal.rat`, `+` and `-`
are the exact operations of the `inclusion` tactic, products and powers are its operations
rounded outward by `Inclusion.IntervalDyadicReal.roundOut`, `exp`, `log` and `√` are its
operations, and the inverse is `ConvexAnalysis.DyadicInterval.inv`. It is `none` if an inverse is
applied to an interval that may contain `0`, a logarithm to one that may contain a nonpositive
number, a square root to one that may contain a negative number, or if an operation returns an
unbounded interval. The function is computable and can be evaluated by the kernel
(`decide +kernel`); its results are outward roundings
(`ConvexAnalysis.RatArithExpr.isRoundedEval_dyadicEval`). -/
def dyadicEval (prec : ℕ) (X : ι → NonemptyInterval Dyadic) :
    RatArithExpr ι → Option (NonemptyInterval Dyadic)
  | const c => ofInterval (rat c prec)
  | var i => some (X i)
  | add e₁ e₂ => (e₁.dyadicEval prec X).bind fun F₁ ↦ (e₂.dyadicEval prec X).bind fun F₂ ↦
      ofInterval ((toInterval F₁).add (toInterval F₂))
  | neg e => (e.dyadicEval prec X).bind fun F ↦ ofInterval (toInterval F).neg
  | mul e₁ e₂ => (e₁.dyadicEval prec X).bind fun F₁ ↦ (e₂.dyadicEval prec X).bind fun F₂ ↦
      ofInterval (roundOut ((toInterval F₁).mul (toInterval F₂)) prec)
  | inv e => (e.dyadicEval prec X).bind fun F ↦
      if 0 < F.fst ∨ F.snd < 0 then ofInterval (DyadicInterval.inv (toInterval F) prec) else none
  | exp e => (e.dyadicEval prec X).bind fun F ↦
      ofInterval (IntervalDyadicReal.exp (toInterval F) prec)
  | log e => (e.dyadicEval prec X).bind fun F ↦
      if 0 < F.fst then ofInterval (IntervalDyadicReal.log (toInterval F) prec) else none
  | sqrt e => (e.dyadicEval prec X).bind fun F ↦
      if 0 ≤ F.fst then ofInterval (IntervalDyadicReal.sqrt (toInterval F) prec) else none
  | pow e k => (e.dyadicEval prec X).bind fun F ↦
      ofInterval (roundOut ((toInterval F).pow k) prec)

variable {prec : ℕ} {X : ι → NonemptyInterval Dyadic} {Xr : ι → NonemptyInterval ℝ}
  {e : RatArithExpr ι} {D : NonemptyInterval Dyadic}

/-- **The dyadic evaluation is an outward rounding**: if `e.dyadicEval prec X = some D` and the
real box `Xr` lies in the box of `X`, then `toReal D` is a rounded evaluation of the expression
`e.toArithExpr` on `Xr` in the sense of `ConvexAnalysis.ArithExpr.IsRoundedEval`. So every
theorem stated with `IsRoundedEval` hypotheses applies to the results of the computation: the
fundamental theorem of interval arithmetic, derivative and slope enclosures, and the Krawczyk
and interval Newton tests of `ConvexAnalysis.IntervalDerivative`. -/
theorem isRoundedEval_dyadicEval (hX : ∀ i, Xr i ≤ toReal (X i))
    (h : e.dyadicEval prec X = some D) : ArithExpr.IsRoundedEval Xr e.toArithExpr (toReal D) := by
  induction e generalizing D with
  | const c =>
    exact .const ((mem_toReal_iff_of_ofInterval h).2 (ratCast_mem c prec))
  | var i =>
    cases h
    exact .var (hX i)
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [dyadicEval, Option.bind_eq_some_iff] at h
    obtain ⟨F₁, h₁, F₂, h₂, h⟩ := h
    refine .add (ih₁ h₁) (ih₂ h₂) (IntervalArith.add_le_iff.2 fun x hx y hy ↦
      (mem_toReal_iff_of_ofInterval h).2 (add_mem (mem_toReal_iff.1 hx) (mem_toReal_iff.1 hy)))
  | neg e ih =>
    simp only [dyadicEval, Option.bind_eq_some_iff] at h
    obtain ⟨F, h₁, h⟩ := h
    refine .neg (ih h₁) (IntervalArith.neg_le_iff.2 fun x hx ↦
      (mem_toReal_iff_of_ofInterval h).2 (neg_mem (mem_toReal_iff.1 hx)))
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [dyadicEval, Option.bind_eq_some_iff] at h
    obtain ⟨F₁, h₁, F₂, h₂, h⟩ := h
    refine .mul (ih₁ h₁) (ih₂ h₂) (IntervalArith.mul_le_iff.2 fun x hx y hy ↦
      (mem_toReal_iff_of_ofInterval h).2
        (roundOut_mem (mul_mem (mem_toReal_iff.1 hx) (mem_toReal_iff.1 hy)) prec))
  | inv e ih =>
    simp only [dyadicEval, Option.bind_eq_some_iff] at h
    obtain ⟨F, h₁, h⟩ := h
    split_ifs at h with h0
    have h0' : (0 : ℝ) ∉ toReal F := by
      rw [IntervalArith.zero_notMem_iff, fst_toReal, snd_toReal]
      rcases h0 with h0 | h0
      · exact .inl (by simpa using Dyadic.toReal_lt_toReal.2 h0)
      · exact .inr (by simpa using Dyadic.toReal_lt_toReal.2 h0)
    exact .inv h0' (ih h₁) (DyadicInterval.inv_le_of_ofInclusion (ofInclusion_toInterval F) h0'
      (ofInclusion_of_ofInterval h))
  | exp e ih =>
    simp only [dyadicEval, Option.bind_eq_some_iff] at h
    obtain ⟨F, h₁, h⟩ := h
    exact .exp (ih h₁) (IntervalArith.exp_le_of_ofInclusion (ofInclusion_toInterval F)
      (ofInclusion_of_ofInterval h))
  | log e ih =>
    simp only [dyadicEval, Option.bind_eq_some_iff] at h
    obtain ⟨F, h₁, h⟩ := h
    split_ifs at h with h0
    have h0' : 0 < (toReal F).fst := by simpa using Dyadic.toReal_lt_toReal.2 h0
    exact .log h0' (ih h₁) (IntervalArith.log_le_of_ofInclusion (ofInclusion_toInterval F) h0'
      (ofInclusion_of_ofInterval h))
  | sqrt e ih =>
    simp only [dyadicEval, Option.bind_eq_some_iff] at h
    obtain ⟨F, h₁, h⟩ := h
    split_ifs at h with h0
    have h0' : 0 ≤ (toReal F).fst := by simpa using Dyadic.toReal_le_toReal.2 h0
    exact .sqrt h0' (ih h₁) (IntervalArith.sqrt_le_of_ofInclusion (ofInclusion_toInterval F)
      (ofInclusion_of_ofInterval h))
  | pow e k ih =>
    simp only [dyadicEval, Option.bind_eq_some_iff] at h
    obtain ⟨F, h₁, h⟩ := h
    refine .pow (ih h₁) ((IntervalArith.pow_le_iff k).2 fun x hx ↦
      (mem_toReal_iff_of_ofInterval h).2 (roundOut_mem (pow_mem k (mem_toReal_iff.1 hx)) prec))

/-- The dyadic evaluation on the box `X` is a rounded evaluation on the real box of `X`. -/
theorem isRoundedEval_dyadicEval_toReal (h : e.dyadicEval prec X = some D) :
    ArithExpr.IsRoundedEval (fun i ↦ toReal (X i)) e.toArithExpr (toReal D) :=
  isRoundedEval_dyadicEval (fun _ ↦ le_rfl) h

/-- **Fundamental theorem for the dyadic evaluation**: the value of `e` at every point of the
real box `Xr` lies in the computed interval. -/
theorem eval_mem_of_dyadicEval (hX : ∀ i, Xr i ≤ toReal (X i))
    (h : e.dyadicEval prec X = some D) {x : ι → ℝ} (hx : x ∈ IntervalArith.box Xr) :
    e.toArithExpr.eval x ∈ toReal D :=
  (isRoundedEval_dyadicEval hX h).eval_mem hx

end RatArithExpr

/-! ### The Krawczyk test computed with dyadic intervals -/

namespace DyadicInterval

variable {n : ℕ}

/-- The sum `∑ j, f j` of intervals of the `inclusion` tactic over `Fin n`, with the tactic's
addition. -/
protected def sum (f : Fin n → Inclusion.Interval Dyadic) : Inclusion.Interval Dyadic :=
  (List.finRange n).foldr (fun j acc ↦ (f j).add acc) (Interval.singleton 0)

/-- The **inclusion property** of `ConvexAnalysis.DyadicInterval.sum`. -/
theorem sum_mem_sum {f : Fin n → Inclusion.Interval Dyadic} {x : Fin n → ℝ}
    (h : ∀ j, x j ∈ f j) : ∑ j, x j ∈ DyadicInterval.sum f := by
  rw [Fin.sum_univ_def, DyadicInterval.sum]
  induction List.finRange n with
  | nil =>
    have h0 := Interval.mem_map_singleton (0 : Dyadic) Dyadic.toReal
    rw [Dyadic.toReal_zero] at h0
    simpa [mem_iff_mem_map] using h0
  | cons j l ih => simpa using add_mem (h j) ih

/-- `inside I a b`: the interval `I` of the `inclusion` tactic is bounded, and its dyadic
endpoints lie strictly between the rationals `a` and `b`. -/
def inside (I : Inclusion.Interval Dyadic) (a b : ℚ) : Bool :=
  match I with
  | ⟨some l, some u⟩ => decide (a < l.toRat ∧ u.toRat < b)
  | _ => false

/-- The points of an interval `I` with `inside I a b` lie in the open interval `(a, b)`. -/
theorem mem_Ioo_of_inside {I : Inclusion.Interval Dyadic} {a b : ℚ} (h : inside I a b = true)
    {x : ℝ} (hx : x ∈ I) : x ∈ Ioo (a : ℝ) b := by
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hx
  rcases I with ⟨_ | l, _ | u⟩ <;> simp only [inside, Bool.false_eq_true] at h
  rw [decide_eq_true_eq] at h
  have hl := hx.1 l rfl
  have hu := hx.2 u rfl
  simp only [Dyadic.toReal] at hl hu
  exact ⟨lt_of_lt_of_le (Rat.cast_lt.2 h.1) hl, lt_of_le_of_lt hu (Rat.cast_lt.2 h.2)⟩

/-- The `i`-th side of the **Krawczyk operator** `x₀ - Y F(x₀) + (1 - Y M) (X - x₀)` in dyadic
interval arithmetic, for enclosures `Fx₀ k` of the values `F k (x₀)`, an interval matrix `M`,
a rational matrix `Y`, a rational point `x₀` and a box `X`; products are rounded outward to
multiples of `2⁻ᵖʳᵉᶜ`. -/
protected def krawczyk (prec : ℕ) (Fx₀ : Fin n → Inclusion.Interval Dyadic)
    (M : Fin n → Fin n → Inclusion.Interval Dyadic) (Y : Matrix (Fin n) (Fin n) ℚ)
    (x₀ : Fin n → ℚ) (X : Fin n → Inclusion.Interval Dyadic) (i : Fin n) :
    Inclusion.Interval Dyadic :=
  ((rat (x₀ i) prec).sub
    (DyadicInterval.sum fun k ↦ roundOut ((rat (Y i k) prec).mul (Fx₀ k)) prec)).add
    (DyadicInterval.sum fun j ↦ roundOut (((rat (if i = j then 1 else 0) prec).sub
      (DyadicInterval.sum fun k ↦ roundOut ((rat (Y i k) prec).mul (M k j)) prec)).mul
        ((X j).sub (rat (x₀ j) prec))) prec)

/-- The **inclusion property** of `ConvexAnalysis.DyadicInterval.krawczyk`: if the intervals
enclose `F k (x₀)`, the entries of a matrix `A` and the coordinates of a point `x`, then the
`i`-th coordinate of `x₀ - Y F(x₀) + (1 - Y A) (x - x₀)` lies in the `i`-th side. -/
protected theorem mem_krawczyk {prec : ℕ} {Fx₀ : Fin n → Inclusion.Interval Dyadic}
    {M : Fin n → Fin n → Inclusion.Interval Dyadic} {Y : Matrix (Fin n) (Fin n) ℚ}
    {x₀ : Fin n → ℚ} {X : Fin n → Inclusion.Interval Dyadic} {f : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hf : ∀ k, f k ∈ Fx₀ k)
    (hA : ∀ k j, A k j ∈ M k j) (hx : ∀ j, x j ∈ X j) (i : Fin n) :
    ((fun j ↦ (x₀ j : ℝ)) - Y.map (Rat.cast : ℚ → ℝ) *ᵥ f +
      (1 - Y.map (Rat.cast : ℚ → ℝ) * A) *ᵥ (x - fun j ↦ (x₀ j : ℝ)) : Fin n → ℝ) i ∈
        DyadicInterval.krawczyk prec Fx₀ M Y x₀ X i := by
  have e : ((fun j ↦ (x₀ j : ℝ)) - Y.map (Rat.cast : ℚ → ℝ) *ᵥ f +
      (1 - Y.map (Rat.cast : ℚ → ℝ) * A) *ᵥ (x - fun j ↦ (x₀ j : ℝ)) : Fin n → ℝ) i =
        ((x₀ i : ℝ) - ∑ k, (Y i k : ℝ) * f k) +
          ∑ j, (((if i = j then 1 else 0 : ℚ) : ℝ) - ∑ k, (Y i k : ℝ) * A k j) * (x j - x₀ j) := by
    simp [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
      apply_ite]
  rw [e]
  exact add_mem (sub_mem (ratCast_mem _ prec) (sum_mem_sum fun k ↦
    roundOut_mem (mul_mem (ratCast_mem _ prec) (hf k)) prec)) (sum_mem_sum fun j ↦
      roundOut_mem (mul_mem (sub_mem (ratCast_mem _ prec) (sum_mem_sum fun k ↦
        roundOut_mem (mul_mem (ratCast_mem _ prec) (hA k j)) prec))
          (sub_mem (hx j) (ratCast_mem _ prec))) prec)

end DyadicInterval

namespace RatArithExpr

open DyadicInterval

variable {n : ℕ}

/-- The **interval Krawczyk test computed with dyadic intervals** for the system
`F : Fin n → RatArithExpr (Fin n)` on the box `[lo, hi]`, with the rational point `x₀` and the
rational matrix `Y` (an approximate inverse of the Jacobian at `x₀`), at the precision `2⁻ᵖʳᵉᶜ`.
It checks that `lo ≤ x₀ ≤ hi`, evaluates `F` at `x₀` and the symbolic partial derivatives
`ConvexAnalysis.RatArithExpr.pderiv j (F k)` on a dyadic box containing `[lo, hi]` with
`ConvexAnalysis.RatArithExpr.dyadicEval`, and checks that every side of the dyadic Krawczyk
operator `ConvexAnalysis.DyadicInterval.krawczyk` lies strictly inside `(lo i, hi i)`. The test is
computable and is evaluated by the kernel; if it returns `true`, the system has exactly one zero
in the box (`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`). -/
def krawczykTest (prec : ℕ) (F : Fin n → RatArithExpr (Fin n)) (lo hi x₀ : Fin n → ℚ)
    (Y : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  let X := fun i ↦ ofRat (lo i) (hi i) prec
  let P := fun i ↦ ofRat (x₀ i) (x₀ i) prec
  let Fx₀ := fun k ↦ (F k).dyadicEval prec P
  let M := fun k j ↦ ((F k).pderiv j).dyadicEval prec X
  (List.finRange n).all fun i ↦
    decide (lo i ≤ x₀ i ∧ x₀ i ≤ hi i) && (Fx₀ i).isSome &&
      (List.finRange n).all (fun j ↦ (M i j).isSome) &&
      inside (DyadicInterval.krawczyk prec (fun k ↦ (Fx₀ k).elim (Interval.univ Dyadic) toInterval)
        (fun k j ↦ (M k j).elim (Interval.univ Dyadic) toInterval) Y x₀
        (fun j ↦ toInterval (X j)) i) (lo i) (hi i)

/-- **A verified computation of a unique zero**: if the dyadic Krawczyk test
`ConvexAnalysis.RatArithExpr.krawczykTest` succeeds, the system of equations
`(F k).toArithExpr.eval x = 0` has exactly one solution `x` in the box `[lo, hi]`. Nothing else
is assumed: differentiability, the slope enclosure and the inclusion of the Krawczyk operator in
the interior of the box follow from the computation
(`ConvexAnalysis.RatArithExpr.isRoundedEval_dyadicEval`,
`ConvexAnalysis.isSlopeEnclosure_of_isRoundedEval_pderiv`), so the hypothesis can be proved by
`decide +kernel`. This is the strict Krawczyk test
([Neumaier, Theorem 5.1.8 (iii)][Neumaier1990],
`ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_subset_interior`) with the slopes from interval
differentiation and the operator computed in dyadic interval arithmetic. -/
theorem existsUnique_eq_zero_of_krawczykTest {prec : ℕ} {F : Fin n → RatArithExpr (Fin n)}
    {lo hi x₀ : Fin n → ℚ} {Y : Matrix (Fin n) (Fin n) ℚ}
    (h : krawczykTest prec F lo hi x₀ Y = true) :
    ∃! x, x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) ∧
      (fun k ↦ (F k).toArithExpr.eval x) = 0 := by
  simp only [krawczykTest, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have hx₀ : ∀ i, lo i ≤ x₀ i ∧ x₀ i ≤ hi i := fun i ↦ (h i).1.1.1
  have hF₀ : ∀ k, ∃ D, (F k).dyadicEval prec (fun i ↦ ofRat (x₀ i) (x₀ i) prec) = some D :=
    fun k ↦ Option.isSome_iff_exists.1 (h k).1.1.2
  have hM : ∀ k j, ∃ D, ((F k).pderiv j).dyadicEval prec (fun i ↦ ofRat (lo i) (hi i) prec) =
      some D := fun k j ↦ Option.isSome_iff_exists.1 ((h k).1.2 j)
  choose DF hDF using hF₀
  choose DM hDM using hM
  have hK := fun i ↦ (h i).2
  simp only [hDF, hDM, Option.elim] at hK
  set f : (Fin n → ℝ) → Fin n → ℝ := fun x k ↦ (F k).toArithExpr.eval x
  set Xd : Fin n → NonemptyInterval ℝ := fun i ↦ toReal (ofRat (lo i) (hi i) prec)
  have hab : (fun i ↦ (lo i : ℝ)) ≤ fun i ↦ (hi i : ℝ) := fun i ↦
    Rat.cast_le.2 ((hx₀ i).1.trans (hx₀ i).2)
  have hsub : Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) ⊆ IntervalArith.box Xd :=
    fun x hx ↦ IntervalArith.mem_box.2 fun i ↦ mem_toReal_ofRat prec (hx.1 i) (hx.2 i)
  have hMr : ∀ k j, ArithExpr.IsRoundedEval Xd (ArithExpr.pderiv j (F k).toArithExpr)
      (toReal (DM k j)) := fun k j ↦ by
    rw [← toArithExpr_pderiv]
    exact isRoundedEval_dyadicEval_toReal (hDM k j)
  have hslope := (isSlopeEnclosure_of_isRoundedEval_pderiv hMr).mono subset_rfl hsub
  have hcont := (continuousOn_of_isRoundedEval_pderiv hMr).mono hsub
  have hx₀' : (fun i ↦ (x₀ i : ℝ)) ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) :=
    ⟨fun i ↦ Rat.cast_le.2 (hx₀ i).1, fun i ↦ Rat.cast_le.2 (hx₀ i).2⟩
  refine existsUnique_eq_zero_of_krawczyk_subset_interior (Y := Y.map (Rat.cast : ℚ → ℝ)) hab
    hcont hslope hx₀' fun z hz ↦ ?_
  obtain ⟨A, hA, x, hx, rfl⟩ := mem_krawczyk.1 hz
  rw [interior_Icc_pi]
  refine fun i _ ↦ mem_Ioo_of_inside (hK i) (DyadicInterval.mem_krawczyk (fun k ↦ ?_)
    (fun k j ↦ mem_toReal_iff.1 (hA k j)) (fun j ↦ mem_toReal_iff.1 ?_) i)
  · refine mem_toReal_iff.1 (eval_mem_of_dyadicEval (fun _ ↦ le_rfl) (hDF k) ?_)
    exact IntervalArith.mem_box.2 fun i ↦ mem_toReal_ofRat prec le_rfl le_rfl
  · exact IntervalArith.mem_box.1 (hsub hx) j

/-- **The dyadic Krawczyk test for one equation** `e(x) = 0` in one real variable (the case
`n = 1` of `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`): if the test
succeeds with the rational interval `[lo, hi]`, the point `x₀` and the approximate inverse `y` of
`e'(x₀)`, then `e(x) = 0` has exactly one solution in `[lo, hi]`. -/
theorem existsUnique_eq_zero_of_krawczykTest_real {prec : ℕ} {e : RatArithExpr (Fin 1)}
    {lo hi x₀ y : ℚ} (h : krawczykTest prec (fun _ ↦ e) (fun _ ↦ lo) (fun _ ↦ hi) (fun _ ↦ x₀)
      (fun _ _ ↦ y) = true) :
    ∃! x : ℝ, x ∈ Icc (lo : ℝ) hi ∧ e.toArithExpr.eval (fun _ ↦ x) = 0 := by
  refine ((Equiv.funUnique (Fin 1) ℝ).existsUnique_congr fun x ↦ ?_).1
    (existsUnique_eq_zero_of_krawczykTest h)
  have hx : (fun _ ↦ x 0) = x := funext fun i ↦ by rw [Subsingleton.elim i 0]
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero, hx, funext_iff, Pi.zero_apply,
    forall_const]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1 0, h2 0⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, h3⟩ <;> rwa [Subsingleton.elim i 0]

end RatArithExpr

end ConvexAnalysis
