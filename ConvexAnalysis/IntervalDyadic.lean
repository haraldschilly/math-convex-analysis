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
* `ConvexAnalysis.RatArithExpr.HasUniqueZero F lo hi`: the system has exactly one zero in the
  rational box `[lo, hi]`, the conclusion of the dyadic existence tests.

## Main statements

* `ConvexAnalysis.IntervalArith.exp_le_of_ofInclusion`,
  `ConvexAnalysis.IntervalArith.log_le_of_ofInclusion`,
  `ConvexAnalysis.IntervalArith.sqrt_le_of_ofInclusion`,
  `ConvexAnalysis.DyadicInterval.inv_le_of_ofInclusion`: the **bridge** for the exponential,
  logarithm (of positive intervals) and square root of the `inclusion` tactic and for the dyadic
  inverse: they contain the exact interval operations of `ConvexAnalysis.IntervalArithmetic`, so
  they are outward roundings; the evaluator uses them for these operations.
* `ConvexAnalysis.IntervalArith.pow_le_of_ofInclusion`,
  `ConvexAnalysis.IntervalArith.le_of_ofInclusion_roundOut`,
  `ConvexAnalysis.IntervalArith.ratCast_mem_of_ofInclusion`: the same for the tactic's natural
  powers, outward rounding and rational constants. With
  `ConvexAnalysis.IntervalArith.ofInclusion_add`, `ConvexAnalysis.IntervalArith.ofInclusion_neg`
  and `ConvexAnalysis.IntervalArith.mul_le_of_ofInclusion` of
  `ConvexAnalysis.IntervalArithmetic` they connect the results of the tactic (for example of
  `dyadic_interval`) for every operation of `ConvexAnalysis.ArithExpr` with the library's exact
  operations. The evaluator does not need them: it rounds products and powers outward in one
  step and proves those cases from the membership lemmas of the tactic.
* `ConvexAnalysis.RatArithExpr.toArithExpr_pderiv`: the symbolic derivatives agree.
* `ConvexAnalysis.RatArithExpr.isRoundedEval_dyadicEval`: **the dyadic evaluation is an outward
  rounding**: its result, as a real interval, satisfies `ConvexAnalysis.ArithExpr.IsRoundedEval`
  for `e.toArithExpr`, so every theorem with `IsRoundedEval` hypotheses applies to it;
  `ConvexAnalysis.RatArithExpr.eval_mem_of_dyadicEval` is the fundamental theorem for it.
* `ConvexAnalysis.DyadicInterval.mem_krawczyk_of_mem_intervalKrawczyk`: the dyadic Krawczyk
  operator encloses the interval Krawczyk operator `ConvexAnalysis.intervalKrawczyk`.
* `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`: if the dyadic Krawczyk test
  returns `true`, the system has exactly one zero in the box;
  `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest_real` is the case of one
  equation in one variable, stated on `ℝ` by
  `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_real_of_hasUniqueZero`, which serves every
  test.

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
  no inverse or division (open PR #46311) and no real powers (open PR #45432); open PR #45720
  replaces `Dyadic.toReal` by the coercion `Dyadic → ℝ`, which will rename it here without
  changing the statements. The cosine `Inclusion.IntervalDyadicReal.cos` (PR #46628, merged in
  Mathlib `24cdd2a`, an opt-in import) is not bridged: `ConvexAnalysis.ArithExpr` has no
  trigonometric functions, whose derivatives the mean value forms would need as well.
  `ConvexAnalysis.ArithExpr` has natural powers only; integer powers are inverses of natural
  powers.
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
* The Krawczyk test. The dyadic operator `ConvexAnalysis.DyadicInterval.krawczyk` is the
  interval Krawczyk operator `ConvexAnalysis.intervalKrawczyk` computed with dyadic endpoints:
  `F(x₀)` is enclosed by evaluating `F` on a dyadic interval around `x₀`, and each operation
  contains the corresponding real interval operation point by point. So the test is the
  real-interval statement `ConvexAnalysis.existsUnique_eq_zero_of_intervalKrawczyk_pderiv` with
  computed inputs, and no part of the Krawczyk argument is proved twice. The box is rational and
  is enclosed in a dyadic box for the computation of the slopes; the operator is compared with
  the rational box. The dimension is `Fin n`, so that sums are folds over `List.finRange n`, which
  the kernel evaluates.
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

/-- **Rational constants** of the `inclusion` tactic (`Inclusion.IntervalDyadicReal.rat`): the
dyadic interval of a rational number `q` contains `q`. -/
theorem ratCast_mem_of_ofInclusion {q : ℚ} (hZ : ofInclusion Dyadic.toReal (rat q prec) = some Z) :
    (q : ℝ) ∈ Z :=
  (mem_ofInclusion_iff hZ).2 (ratCast_mem q prec)

/-- **Outward rounding of the `inclusion` tactic** (`Inclusion.IntervalDyadicReal.roundOut`, the
endpoints rounded outward to multiples of `2⁻ᵖʳᵉᶜ`) contains the interval it rounds. -/
theorem le_of_ofInclusion_roundOut (hI : ofInclusion Dyadic.toReal I = some X)
    (hZ : ofInclusion Dyadic.toReal (roundOut I prec) = some Z) : X ≤ Z :=
  le_of_ofInclusion_of_forall_mem hZ fun _ hx ↦ roundOut_mem ((mem_ofInclusion_iff hI).1 hx) prec

/-- **The exponential of the `inclusion` tactic is an outward rounding**: the dyadic interval
`Inclusion.IntervalDyadicReal.exp I prec` (Taylor series with remainder bound at the endpoints),
whenever its conversion is defined, contains the exact interval exponential
`ConvexAnalysis.IntervalArith.exp` of the conversion of `I`. -/
theorem exp_le_of_ofInclusion (hI : ofInclusion Dyadic.toReal I = some X)
    (hZ : ofInclusion Dyadic.toReal (IntervalDyadicReal.exp I prec) = some Z) : exp X ≤ Z :=
  exp_le_iff.2 fun _ hx ↦ (mem_ofInclusion_iff hZ).2 (exp_mem ((mem_ofInclusion_iff hI).1 hx) prec)

/-- **The logarithm of the `inclusion` tactic is an outward rounding**: for an interval of
positive numbers, the dyadic interval `Inclusion.IntervalDyadicReal.log I prec`, whenever its
conversion is defined, contains the exact interval logarithm `ConvexAnalysis.IntervalArith.log`.
(The tactic's logarithm is defined for all intervals, as Mathlib's `Real.log` with
`log x = log |x|`; the library's logarithm needs positivity.) -/
theorem log_le_of_ofInclusion (hI : ofInclusion Dyadic.toReal I = some X) (h : 0 < X.fst)
    (hZ : ofInclusion Dyadic.toReal (IntervalDyadicReal.log I prec) = some Z) : log X h ≤ Z :=
  (log_le_iff h).2 fun _ hx ↦
    (mem_ofInclusion_iff hZ).2 (log_mem prec ((mem_ofInclusion_iff hI).1 hx))

/-- **The square root of the `inclusion` tactic is an outward rounding**: the dyadic interval
`Inclusion.IntervalDyadicReal.sqrt I prec` (from `Nat.sqrt` of the scaled endpoints), whenever its
conversion is defined, contains the exact interval square root `ConvexAnalysis.IntervalArith.sqrt`.
No sign condition is needed, since both use Mathlib's `Real.sqrt`. -/
theorem sqrt_le_of_ofInclusion (hI : ofInclusion Dyadic.toReal I = some X)
    (hZ : ofInclusion Dyadic.toReal (IntervalDyadicReal.sqrt I prec) = some Z) : sqrt X ≤ Z :=
  sqrt_le_iff.2 fun _ hx ↦
    (mem_ofInclusion_iff hZ).2 (sqrt_mem prec ((mem_ofInclusion_iff hI).1 hx))

/-- **The power of the `inclusion` tactic is an outward rounding**: the dyadic interval
`I.pow k` (`Inclusion.Interval.pow`, exact on the dyadic endpoints, with the case of an even
power of an interval containing `0`), whenever its conversion is defined, contains the exact
interval power `ConvexAnalysis.IntervalArith.pow`. -/
theorem pow_le_of_ofInclusion (hI : ofInclusion Dyadic.toReal I = some X) (k : ℕ)
    (hZ : ofInclusion Dyadic.toReal (I.pow k) = some Z) : pow X k ≤ Z :=
  (pow_le_iff k).2 fun _ hx ↦ (mem_ofInclusion_iff hZ).2 (pow_mem k ((mem_ofInclusion_iff hI).1 hx))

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
      (DyadicInterval.inv_mem ((IntervalArith.mem_ofInclusion_iff hI).1 hx) prec)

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

/-- The maximum `max e₁ e₂ = (e₁ + e₂ + √((e₁ - e₂)²)) / 2`. `ConvexAnalysis.ArithExpr` has no
maximum or absolute value; this form lets the reification of `ConvexAnalysis.IntervalTactic`
handle `max`, for example ReLU `max t 0`. -/
protected def max (e₁ e₂ : RatArithExpr ι) : RatArithExpr ι :=
  mul (const (1 / 2)) (add (add e₁ e₂) (sqrt (pow (sub e₁ e₂) 2)))

/-- The minimum `min e₁ e₂ = (e₁ + e₂ - √((e₁ - e₂)²)) / 2`. -/
protected def min (e₁ e₂ : RatArithExpr ι) : RatArithExpr ι :=
  mul (const (1 / 2)) (sub (add e₁ e₂) (sqrt (pow (sub e₁ e₂) 2)))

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

/-- `isInside I a b`: the interval `I` of the `inclusion` tactic is bounded, and its dyadic
endpoints lie strictly between the rationals `a` and `b`. -/
def isInside (I : Inclusion.Interval Dyadic) (a b : ℚ) : Bool :=
  match I with
  | ⟨some l, some u⟩ => decide (a < l.toRat ∧ u.toRat < b)
  | _ => false

/-- The points of an interval `I` with `isInside I a b` lie in the open interval `(a, b)`. -/
theorem mem_Ioo_of_isInside {I : Inclusion.Interval Dyadic} {a b : ℚ}
    (h : isInside I a b = true) {x : ℝ} (hx : x ∈ I) : x ∈ Ioo (a : ℝ) b := by
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hx
  rcases I with ⟨_ | l, _ | u⟩ <;> simp only [isInside, Bool.false_eq_true] at h
  rw [decide_eq_true_eq] at h
  have hl := hx.1 l rfl
  have hu := hx.2 u rfl
  simp only [Dyadic.toReal] at hl hu
  exact ⟨lt_of_lt_of_le (Rat.cast_lt.2 h.1) hl, lt_of_le_of_lt hu (Rat.cast_lt.2 h.2)⟩

/-- The `i`-th side of the **Krawczyk operator** `x₀ - Y F(x₀) + (1 - Y M) (X - x₀)` in dyadic
interval arithmetic, for enclosures `Fx₀ k` of the values `F k (x₀)`, an interval matrix `M`,
a rational matrix `Y`, a rational point `x₀` and a box `X`; products are rounded outward to
multiples of `2⁻ᵖʳᵉᶜ`. It encloses the interval Krawczyk operator `ConvexAnalysis.intervalKrawczyk`
(`ConvexAnalysis.DyadicInterval.mem_krawczyk_of_mem_intervalKrawczyk`). -/
protected def krawczyk (prec : ℕ) (Fx₀ : Fin n → Inclusion.Interval Dyadic)
    (M : Fin n → Fin n → Inclusion.Interval Dyadic) (Y : Matrix (Fin n) (Fin n) ℚ)
    (x₀ : Fin n → ℚ) (X : Fin n → Inclusion.Interval Dyadic) (i : Fin n) :
    Inclusion.Interval Dyadic :=
  ((rat (x₀ i) prec).sub
    (DyadicInterval.sum fun k ↦ roundOut ((rat (Y i k) prec).mul (Fx₀ k)) prec)).add
    (DyadicInterval.sum fun j ↦ roundOut (((rat (if i = j then 1 else 0) prec).sub
      (DyadicInterval.sum fun k ↦ roundOut ((rat (Y i k) prec).mul (M k j)) prec)).mul
        ((X j).sub (rat (x₀ j) prec))) prec)

/-! The operations of real interval arithmetic and of the `inclusion` tactic, compared point by
point: if the real arguments lie in the tactic's arguments, so does the real result. -/

section Enclose

variable {R₁ R₂ : NonemptyInterval ℝ} {I₁ I₂ : Inclusion.Interval Dyadic}

/-- A rational point interval lies in the tactic's interval of the rational. -/
theorem forall_mem_pure {q : ℚ} (prec : ℕ) :
    ∀ y ∈ NonemptyInterval.pure (q : ℝ), y ∈ rat q prec := fun _ hy ↦
  (NonemptyInterval.mem_pure.1 hy) ▸ ratCast_mem q prec

/-- Interval addition, compared with the tactic's addition. -/
theorem forall_mem_add (h₁ : ∀ y ∈ R₁, y ∈ I₁) (h₂ : ∀ y ∈ R₂, y ∈ I₂) :
    ∀ y ∈ R₁ + R₂, y ∈ I₁.add I₂ := by
  intro y hy
  rw [← SetLike.mem_coe, IntervalArith.coe_add] at hy
  obtain ⟨a, ha, b, hb, rfl⟩ := hy
  exact add_mem (h₁ a ha) (h₂ b hb)

/-- Interval subtraction, compared with the tactic's subtraction. -/
theorem forall_mem_sub (h₁ : ∀ y ∈ R₁, y ∈ I₁) (h₂ : ∀ y ∈ R₂, y ∈ I₂) :
    ∀ y ∈ R₁ - R₂, y ∈ I₁.sub I₂ := by
  intro y hy
  rw [sub_eq_add_neg, ← SetLike.mem_coe, IntervalArith.coe_add, IntervalArith.coe_neg] at hy
  obtain ⟨a, ha, b, hb, rfl⟩ := hy
  simpa [sub_eq_add_neg] using sub_mem (h₁ a ha) (h₂ (-b) hb)

/-- Interval multiplication, compared with the tactic's multiplication rounded outward. -/
theorem forall_mem_roundOut_mul (prec : ℕ) (h₁ : ∀ y ∈ R₁, y ∈ I₁)
    (h₂ : ∀ y ∈ R₂, y ∈ I₂) : ∀ y ∈ IntervalArith.mul R₁ R₂, y ∈ roundOut (I₁.mul I₂) prec := by
  intro y hy
  rw [← SetLike.mem_coe, IntervalArith.coe_mul] at hy
  obtain ⟨a, ha, b, hb, rfl⟩ := hy
  exact roundOut_mem (mul_mem (h₁ a ha) (h₂ b hb)) prec

/-- Sums of intervals, compared with `ConvexAnalysis.DyadicInterval.sum`. -/
theorem forall_mem_sum {R : Fin n → NonemptyInterval ℝ}
    {f : Fin n → Inclusion.Interval Dyadic} (h : ∀ j, ∀ y ∈ R j, y ∈ f j) :
    ∀ y ∈ ∑ j, R j, y ∈ DyadicInterval.sum f := by
  rw [Fin.sum_univ_def, DyadicInterval.sum]
  induction List.finRange n with
  | nil =>
    intro y hy
    have h0 := Interval.mem_map_singleton (0 : Dyadic) Dyadic.toReal
    rw [Dyadic.toReal_zero] at h0
    rw [List.map_nil, List.sum_nil, ← NonemptyInterval.pure_zero,
      NonemptyInterval.mem_pure] at hy
    simpa [mem_iff_mem_map, hy] using h0
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons]
    exact forall_mem_add (h j) ih

end Enclose

/-- **The dyadic Krawczyk operator encloses the interval Krawczyk operator**: if the points of
the real intervals `Fr k`, `Mr k j` and `Xr j` lie in the dyadic intervals `Fx₀ k`, `M k j` and
`X j`, then every point of the side `i` of `ConvexAnalysis.intervalKrawczyk` with the rational
matrix `Y` and point `x₀` lies in the side `i` of `ConvexAnalysis.DyadicInterval.krawczyk`. -/
theorem mem_krawczyk_of_mem_intervalKrawczyk {prec : ℕ} {Fx₀ : Fin n → Inclusion.Interval Dyadic}
    {M : Fin n → Fin n → Inclusion.Interval Dyadic} {Y : Matrix (Fin n) (Fin n) ℚ}
    {x₀ : Fin n → ℚ} {X : Fin n → Inclusion.Interval Dyadic} {Fr Xr : Fin n → NonemptyInterval ℝ}
    {Mr : Fin n → Fin n → NonemptyInterval ℝ} (hF : ∀ k, ∀ y ∈ Fr k, y ∈ Fx₀ k)
    (hM : ∀ k j, ∀ y ∈ Mr k j, y ∈ M k j) (hX : ∀ j, ∀ y ∈ Xr j, y ∈ X j) (i : Fin n) :
    ∀ y ∈ intervalKrawczyk Fr Mr (Y.map (Rat.cast : ℚ → ℝ)) (fun j ↦ (x₀ j : ℝ)) Xr i,
      y ∈ DyadicInterval.krawczyk prec Fx₀ M Y x₀ X i := by
  have h1 : ∀ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j = ((if i = j then 1 else 0 : ℚ) : ℝ) :=
    fun j ↦ by rw [Matrix.one_apply]; split_ifs <;> simp
  simp only [intervalKrawczyk, Matrix.map_apply, h1]
  exact forall_mem_add (forall_mem_sub (forall_mem_pure prec) (forall_mem_sum fun k ↦
    forall_mem_roundOut_mul prec (forall_mem_pure prec) (hF k))) (forall_mem_sum fun j ↦
      forall_mem_roundOut_mul prec (forall_mem_sub (forall_mem_pure prec) (forall_mem_sum fun k ↦
        forall_mem_roundOut_mul prec (forall_mem_pure prec) (hM k j)))
          (forall_mem_sub (hX j) (forall_mem_pure prec)))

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
      isInside (DyadicInterval.krawczyk prec
        (fun k ↦ (Fx₀ k).elim (Interval.univ Dyadic) toInterval)
        (fun k j ↦ (M k j).elim (Interval.univ Dyadic) toInterval) Y x₀
        (fun j ↦ toInterval (X j)) i) (lo i) (hi i)

/-- **A verified computation of a unique zero**: if the dyadic Krawczyk test
`ConvexAnalysis.RatArithExpr.krawczykTest` succeeds, the system of equations
`(F k).toArithExpr.eval x = 0` has exactly one solution `x` in the box `[lo, hi]`. Nothing else
is assumed: differentiability, the slope enclosure and the inclusion of the Krawczyk operator in
the interior of the box follow from the computation, so the hypothesis can be proved by
`decide +kernel`. This is the strict Krawczyk test
([Neumaier, Theorem 5.1.8 (iii)][Neumaier1990]) in the form
`ConvexAnalysis.existsUnique_eq_zero_of_intervalKrawczyk_pderiv`, with slopes from interval
differentiation and all inputs computed in dyadic interval arithmetic
(`ConvexAnalysis.RatArithExpr.isRoundedEval_dyadicEval`,
`ConvexAnalysis.DyadicInterval.mem_krawczyk_of_mem_intervalKrawczyk`). -/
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
  have hab : (fun i ↦ (lo i : ℝ)) ≤ fun i ↦ (hi i : ℝ) := fun i ↦
    Rat.cast_le.2 ((hx₀ i).1.trans (hx₀ i).2)
  let Xr : Fin n → NonemptyInterval ℝ := fun i ↦ ⟨((lo i : ℝ), (hi i : ℝ)), hab i⟩
  have hXd : ∀ i, ∀ x ∈ Xr i, x ∈ toReal (ofRat (lo i) (hi i) prec) := fun i _ hx ↦
    mem_toReal_ofRat prec hx.1 hx.2
  have hMr : ∀ k j, ArithExpr.IsRoundedEval Xr (ArithExpr.pderiv j (F k).toArithExpr)
      (toReal (DM k j)) := fun k j ↦ by
    rw [← toArithExpr_pderiv]
    exact isRoundedEval_dyadicEval (fun i ↦ IntervalArith.le_of_forall_mem (hXd i)) (hDM k j)
  have hFx₀ : ∀ k, (F k).toArithExpr.eval (fun i ↦ (x₀ i : ℝ)) ∈ toReal (DF k) := fun k ↦
    eval_mem_of_dyadicEval (fun _ ↦ le_rfl) (hDF k)
      (IntervalArith.mem_box.2 fun i ↦ mem_toReal_ofRat prec le_rfl le_rfl)
  refine existsUnique_eq_zero_of_intervalKrawczyk_pderiv (Y := Y.map (Rat.cast : ℚ → ℝ)) hMr
    ⟨fun i ↦ Rat.cast_le.2 (hx₀ i).1, fun i ↦ Rat.cast_le.2 (hx₀ i).2⟩ hFx₀ fun i ↦ ?_
  have hI := fun y hy ↦ mem_Ioo_of_isInside (hK i) (mem_krawczyk_of_mem_intervalKrawczyk
    (fun k _ hy ↦ mem_toReal_iff.1 hy) (fun k j _ hy ↦ mem_toReal_iff.1 hy)
    (fun j y hy ↦ mem_toReal_iff.1 (hXd j y hy)) i y hy)
  exact ⟨(hI _ (IntervalArith.fst_mem _)).1, (hI _ (IntervalArith.snd_mem _)).2⟩

/-- `HasUniqueZero F lo hi`: the system of equations `(F k).toArithExpr.eval x = 0` has exactly
one solution `x` in the rational box `[lo, hi]`. This is the conclusion of the dyadic existence
tests (`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`,
`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`), and the hypothesis of
the theorems that restate it for one variable, complex zeros, eigenpairs and matrix square roots
(`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_real_of_hasUniqueZero`), so that these serve
every test. -/
abbrev HasUniqueZero (F : Fin n → RatArithExpr (Fin n)) (lo hi : Fin n → ℚ) : Prop :=
  ∃! x, x ∈ Icc (fun i ↦ (lo i : ℝ)) (fun i ↦ (hi i : ℝ)) ∧ (fun k ↦ (F k).toArithExpr.eval x) = 0

/-- **One equation in one variable**: if the system `fun _ ↦ e` in one variable has exactly one
zero in the box `[lo, hi]` (for example by
`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`), then `e(x) = 0` has exactly
one solution `x : ℝ` in `[lo, hi]`; the statement on `ℝ` instead of `Fin 1 → ℝ`, with the suffix
`_real` as in `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_real`. -/
theorem existsUnique_eq_zero_real_of_hasUniqueZero {e : RatArithExpr (Fin 1)} {lo hi : ℚ}
    (h : HasUniqueZero (fun _ ↦ e) (fun _ ↦ lo) (fun _ ↦ hi)) :
    ∃! x : ℝ, x ∈ Icc (lo : ℝ) hi ∧ e.toArithExpr.eval (fun _ ↦ x) = 0 := by
  refine ((Equiv.funUnique (Fin 1) ℝ).existsUnique_congr fun x ↦ ?_).1 h
  have hx : (fun _ ↦ x 0) = x := funext fun i ↦ by rw [Subsingleton.elim i 0]
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero, hx, funext_iff, Pi.zero_apply,
    forall_const]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1 0, h2 0⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, h3⟩ <;> rwa [Subsingleton.elim i 0]

/-- **The dyadic Krawczyk test for one equation** `e(x) = 0` in one real variable (the case
`n = 1` of `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_of_krawczykTest`, stated on `ℝ`
by `ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_real_of_hasUniqueZero`): if the test
succeeds with the rational interval `[lo, hi]`, the point `x₀` and the approximate inverse `y` of
`e'(x₀)`, then `e(x) = 0` has exactly one solution in `[lo, hi]`. -/
theorem existsUnique_eq_zero_of_krawczykTest_real {prec : ℕ} {e : RatArithExpr (Fin 1)}
    {lo hi x₀ y : ℚ} (h : krawczykTest prec (fun _ ↦ e) (fun _ ↦ lo) (fun _ ↦ hi) (fun _ ↦ x₀)
      (fun _ _ ↦ y) = true) :
    ∃! x : ℝ, x ∈ Icc (lo : ℝ) hi ∧ e.toArithExpr.eval (fun _ ↦ x) = 0 :=
  existsUnique_eq_zero_real_of_hasUniqueZero (existsUnique_eq_zero_of_krawczykTest h)

end RatArithExpr

end ConvexAnalysis
