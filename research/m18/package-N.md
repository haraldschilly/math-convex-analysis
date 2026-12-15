# Package M18-N: accelerated cubic regularization of Newton's method

Read `research/m18/common-brief.md` first; its rules apply. Sources: [Nesterov, Section 4.2][Nesterov]
(2nd ed. 2018): 4.2.1 (Lipschitz Hessian, (4.2.7)–(4.2.9)), 4.2.2 (uniform convexity (4.2.10)–(4.2.22), Lemmas
4.2.1–4.2.4, Theorem 4.2.1), 4.2.3 (the cubic step `T_M(x)` (4.2.24)–(4.2.30), Lemma 4.2.5, Theorem 4.2.2), 4.2.4
(the accelerated scheme (4.2.38)–(4.2.46), **Theorem 4.2.3**), 4.2.5–4.2.6 (Lemmas 4.2.6, 4.2.7, the restart (4.2.54),
Theorem 4.2.4); Yu. Nesterov, *Accelerating the cubic regularization of Newton's method on convex problems*, Math.
Program. 112 (2008) 159–181 (new key `Nesterov2008`; public version CORE Discussion Paper 2005/68 — cite its
numbering). Check every number against the book before citing it.

**Overlap.** Mathlib: nothing. ReasBook (`optpku/ReasBook`, branch `v4.30.0`, `…/Nesterov_2004/Chap04`, Apache 2.0,
authors as in `package-L.md`): `Lemma_4_2_5` (the inequality (4.2.31), sorry-free, 632 lines) and `Lemma_4_2_4`
(`‖·‖³/3` has a 2-Lipschitz Hessian, sorry-free) are adaptable; `Lemma_4_2_3` (uniform convexity of `‖·‖^p`) depends
on a `sorryAx`; **`Theorem_4_2_3` (the rate (4.2.47) with `C = 6L₃`) depends on a sorried helper exactly at the step
discussed below**. Ideas only; their `C22[L]`/`hessian` framework does not fit ours.

## Existing API (reuse, do not duplicate)
- `CubicNewton.lean`: `cubicModel` (`M/6 ‖h‖³`, same as (4.2.24)), `IsCubicNewtonStep g A M x h` (first-order
  condition = (4.2.25), plus the second-order condition), `IsCubicNewtonStep.inner_eq` (= (4.2.27)),
  `.cubicModel_le`, `.isMinOn`, `.norm_gradient_le` (= (4.2.26)), `.apply_add_le` (`M/12`),
  **`.apply_add_le_add`** (= (4.2.30): `f(x + h) ≤ f y + (L + M)/6 ‖y - x‖³`), `exists_isCubicNewtonStep` (finite
  dimension, `M > 0`), `cubicNewton_rate_of_convexOn` (Nesterov Theorem 4.1.4: `9(L + M)D³/(2(k + 5)²)`; with
  `M = L` this is Theorem 4.2.2 (4.2.35) up to an index shift — note it, do not reprove).
- `Kantorovich.lean`: `norm_sub_sub_apply_le_of_segment_subset` (= (4.2.8)).
- `EstimateSequences.lean`: the style of estimating-sequence proofs (`IsOptimalMethodRun`, statements "for every
  `z`", not only a minimizer); nothing there is cubic, so no direct reuse.
- `ConvergenceRates.lean`, `LineSearchRates.lean` (`le_pow_mul_of_succ_le`) for the restart's linear rate.

## Setting
Real inner product space `H`, the book's `B = I` (Nesterov's general Euclidean norm `⟪B·,·⟫^{1/2}` is a change of
inner product; say so). The accelerated points `y k` are not in a level set, so assume the Hessian is `L`-Lipschitz
on all of `H` (`∀ y z, ‖A y - A z‖ ≤ L ‖y - z‖`) and `ConvexOn ℝ univ f`; finite dimension only for existence.

## Content, in priority order
1. **Lemma 4.2.5**: for `IsCubicNewtonStep g A M x h`, `T = x + h`, Hessian `L`-Lipschitz on `[x, T]`, `M ≥ 2L`:
   (4.2.32) and **(4.2.31)** in squared form without `rpow`: `0 ≤ ⟪g T, x - T⟫` and
   `2 ‖g T‖ ^ 3 ≤ (L + M) * ⟪g T, x - T⟫ ^ 2`. (Checked: minimizing the right side of (4.2.32) over
   `r ≥ (2‖g T‖/(L + M))^{1/2}` is monotone exactly when `M ≥ 2L` and gives `√(2/(L + M)) ‖g T‖^{3/2}`.)
2. **The cubic prox-function**: `d₃ z = ‖z - x₀‖³/3` has gradient `‖z - x₀‖ • (z - x₀)`, and the uniform convexity
   of degree 3 with `σ₃ = 1/2` (Lemma 4.2.3 / Theorem 4.2.1 for `p = 3`; check which number states it):
   `‖y‖³ ≥ ‖x‖³ + 3‖x‖⟪x, y - x⟫ + ½‖y - x‖³`. Prove it directly (a 2-D reduction in `a = ‖x‖`, `b = ‖y‖`,
   `c = ⟪x, y⟫`, or the gradient monotonicity `⟪‖x‖x - ‖y‖y, x - y⟫ ≥ ½‖x - y‖³` and the antiderivative technique of
   `DampedNewton.lean`). Then for `ψ z = ℓ z + C/6 ‖z - x₀‖³` with `ℓ` affine: the minimizer (closed form
   `v = x₀ - √(2/(C‖s‖)) • s`, `s = ∇ℓ`, `v = x₀` for `s = 0`) and the growth (4.2.42)
   `ψ z ≥ ψ v + C/12 ‖z - v‖³`.
3. **The accelerated estimate with general weights** (the heart): a run predicate `IsAcceleratedCubicNewtonRun`
   (fields: `x 1 = x 0 + h₀` with `IsCubicNewtonStep … M₀ (x 0) h₀`, `M₀ ≥ L`; `v k` minimizes `ψ k`, with
   `ψ 1 z = f (x 1) + C/6 ‖z - x 0‖³` and `ψ (k+1) z = ψ k z + a k (f (x (k+1)) + ⟪g (x (k+1)), z - x (k+1)⟫)` as a
   def; `A (k+1) = A k + a k`, `A 1 = 1`; `A (k+1) • y k = A k • x k + a k • v k`; `x (k+1) = y k + h k` with
   `IsCubicNewtonStep … M (y k) (h k)`, `M ≥ 2L`). Weight condition (4.2.43) squared:
   `8 (L + M) (a k)³ ≤ 9 C (A (k+1))²`. Result: `R¹_k`, `R²_k` of (4.2.39) and
   **`f (x k) - f z ≤ (L + M₀ + C) ‖z - x 0‖³ / (6 A k)` for every `z`**. Existence of runs in finite dimension.
4. **Theorem 4.2.3 with corrected constants**: `A k = k(k+1)(k+2)/6`, `a k = (k+1)(k+2)/2`, `M₀ = L`, `M = 2L`,
   `C = 12L`: `f (x k) - f x⋆ ≤ 14 L ‖x 0 - x⋆‖³ / (k(k+1)(k+2))` for `k ≥ 1`. **The book's `C = 6L` (4.2.45) does not
   follow from its argument**: it uses `a_k^{-3/2} A_{k+1} = √2 (k+3)/(3√((k+1)(k+2))) ≥ 2/3`, which holds only for
   `k ≤ 2` (`(k+3)² ≥ 2(k+1)(k+2)` iff `k² ≤ 5`); the infimum is `√2/3`, and the squared weight condition holds for all
   `k` iff `C ≥ 4(L + M) = 12L`, giving `2L + C = 14L` instead of `8L` in (4.2.47). Formalize the failing step
   (`k = 3`: `36 < 40`) as a small lemma, prove the corrected theorem, and check whether the 2008 paper (Theorem 2 or
   the corresponding result of the discussion paper) has the constant 14 — a secondary source quotes "14" for it.
   Whether (4.2.47) with constant 8 is true by another argument stays open; do not claim it is false.
5. **The restart (4.2.54) and Lemma 4.2.7**: for `f` uniformly convex of degree 3 (`σ₃/3 ‖y - x‖³ ≤ f y - f x -
   ⟪g x, y - x⟫`), restarting the accelerated method every `m` steps with `m(m+1)(m+2) ≥ 3e (L + M₀ + C)/σ₃`
   (book: `m = ⌈(24e/γ₃)^{1/3}⌉` with its constant 8; adjust to 14) gives (4.2.55) and the linear rate (4.2.56).
6. Optional: (4.2.28)/(4.2.29) for convex `f` (`f x - f T ≥ M/3 ‖h‖³` and the gradient form); Lemma 4.2.6; the
   quadratic-convergence region (4.2.58)–(4.2.62); Theorem 4.2.4 (strongly convex `f`, process (4.2.64)) with
   corrected constants and integer stage lengths (the book's `m_{k+1} = m_k/2^{1/3}` is not an integer).

Left out (say why): general `p` in Lemmas 4.2.1–4.2.3 (only `p = 3` is used), Lemma 4.2.4 (only needed in 4.2.8,
4.2.9), Section 4.2.7 (false acceleration: a discussion, (4.2.68)–(4.2.73)), 4.2.8 (gradient norms (4.2.74),
(4.2.75), the regularization `f + δ/3 ‖· - x₀‖³`), 4.2.9 (discussion); Section 4.3 (optimal second-order methods)
and inexact or adaptive variants.

Doubts for FINDINGS.md: the step to (4.2.45) above (a proof gap with a corrected constant; consequently also the
constants in Lemma 4.2.7 / (4.2.54) and Theorem 4.2.4 / (4.2.64), which use (4.2.47)); Lemma 4.2.2's proof assumes the
minimum is attained; Theorem 4.2.4's non-integer stage lengths. Verify each against the book page before recording.

## Non-vacuity
`verify/NonVacuity.lean`: the cubic inequality of item 2 at concrete vectors; Theorem 4.2.3 (corrected) applied to
`f x = log (cosh x)` on `ℝ` (convex, `f''' = -2 sech² x tanh x`, so `L = 1`) with a run from the existence lemma;
the restart theorem for `f x = |x|³/3 + x²` (`σ₃ = 1/2`, `L = 2`).

File: `AcceleratedCubicNewton.lean`. Mathlib search terms: cubic regularization, Newton method, uniformly convex,
estimating sequence. Finish as in the common brief; tick item M18-N in ROADMAP.
