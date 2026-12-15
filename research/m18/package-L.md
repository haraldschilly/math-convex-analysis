# Package M18-L: self-concordant functions

Read `research/m18/common-brief.md` first; its rules apply. Source: [Nesterov, Section 5.1][Nesterov]
(2nd ed. 2018; Sections 5.1.1–5.1.4 and 5.1.6, i.e. Definition 5.1.1 to Theorem 5.1.16 and the damped Newton method
(5.1.28)) and the first part of [Nesterov, Section 5.2.1][Nesterov] (methods (5.2.1) A/B/C, Lemma 5.2.1, Theorems
5.2.1, 5.2.2, the region (5.2.9) and the bound (5.2.10)). Optionally [NesterovNemirovskii1994] (new key; Yu.
Nesterov, A. Nemirovskii, *Interior-Point Polynomial Algorithms in Convex Programming*, SIAM 1994) for Lemma 5.1.2,
and [SunTranDinh2019] (already in the bibliography) for the relation to generalized self-concordance. Check every
number against the book before citing it. Package M18-M builds on this one: keep to the interface at the end.

**Overlap.** Mathlib: no self-concordance, no Banach-type theorem for symmetric trilinear forms (only polarization
for linear maps, `LinearMap.IsSymmetric.inner_map_polarization`); open PR #45056 (bundled symmetric multilinear maps)
is tangential. ReasBook (Apache 2.0, `optpku/ReasBook`, branch `v4.30.0`, directory
`ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05`, follows the 2018 numbering; authors
Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long) formalizes 5.1 almost
completely, sorry-free except `Lemma_5_1_6` (Fenchel duality, out of scope here). Its framework (`hessian` via
`iteratedFDeriv`, `det`, `class IsSelfConcordantOnWith`) does not fit ours; adapt ideas, not code. **Adapt with
attribution `Lemma_5_1_2.lean`** (1790 lines, sorry-free): it proves the book's unproved Lemma 5.1.2 by an elementary
2-D reduction — the "sixty-degree interpolation" `T(u,w,w) = 4/9 [T(a₊³) + T(a₋³)] - 1/9 T(u³)`,
`a± = u/2 ± (√3/2) w`, plus polarization in the last two slots and a separate treatment of the radical (degenerate)
case. Note also its lesson: its definition omits Nesterov's closedness, so its Theorem 5.1.13 needs an extra
attainment premise and it proves a counterexample without it (`openQuadraticObjectiveCounterexample`). Our definition
includes closedness.

## Existing API (reuse, do not duplicate)
- `DampedNewton.lean`: `sub_le_inner_sub_of_le_hessian` (integrated Hessian lower bound through an antiderivative
  `g`, `g'` — the tool for (5.1.13)–(5.1.16) without integrals), `mul_norm_sq_le_inner_of_hessian`,
  `mul_one_sub_exp_le_inner_of_hessian`, `add_smul_sub_mem_segment`, `hasDerivAt_inner_apply_add_smul`,
  `IsDampedNewtonRun` (the BV damped Newton method; different from (5.1.28), do not merge).
- `CubicNewton.lean`: `isSymmetric_of_hasFDerivAt_gradient` (symmetry of `A x`); Mathlib's
  `second_derivative_symmetric` applied to `f'` gives the symmetry of `T x` in its first two slots.
- `QuasiNewtonUpdates.lean`: `isInvertible_of_inner_pos` (finite dimension: positive definite ⇒ invertible), for the
  existence of Newton directions; `ConvergenceRates.lean` for the quadratic rate in the local norm.

## Lean shape
Setting: a real inner product space `H` (finite dimension only where existence needs it), `D : Set H`,
`f : H → ℝ`, `f' : H → H`, `A : H → H →L[ℝ] H`, `T : H → H →L[ℝ] H →L[ℝ] H`.
- `IsSelfConcordantOn D M f f' A T`: `IsOpen D`, `Convex ℝ D`, on `D` `HasGradientAt f (f' x) x`,
  `HasFDerivAt f' (A x) x`, `HasFDerivAt A (T x) x`, `0 ≤ ⟪A x u, u⟫`, the bound (5.1.4) **squared**,
  `⟪T x u u, u⟫ ^ 2 ≤ 4 * M ^ 2 * ⟪A x u, u⟫ ^ 3` (no `rpow`), and **closedness** as
  `∀ z ∈ frontier D, Tendsto f (𝓝[D] z) atTop` (for open `D` this is Nesterov's "closed convex"; then Theorem 5.1.3
  is the field itself — say so). `M ≥ 0`; results with `ω(·)/M²` assume `0 < M`.
- Local norm `‖u‖_x = √⟪A x u, u⟫` (a def or inline). Dual norm and Newton decrement **without inverses**: work with a
  Newton direction `p`, `A x p = f' x`; `λ = √⟪f' x, p⟫`. Basic lemma: `|⟪g, u⟫| ≤ √⟪g, p⟫ · ‖u‖_x` for `A x p = g`,
  equality at `u = p` (Cauchy–Schwarz for the positive semidefinite form). Existence of `p` from
  `∀ u ≠ 0, 0 < ⟪A x u, u⟫` in finite dimension. Nesterov's standing assumption from Theorem 5.1.12 on ("`dom f`
  contains no straight line", hence nondegenerate Hessians, Theorem 5.1.6) becomes this explicit hypothesis where
  needed.
- `ω t = t - log (1 + t)`, `ω⋆ τ = -τ - log (1 - τ)` as defs with Lemmas 5.1.4, 5.1.5 ((5.1.23), (5.1.24)).

## Content, in priority order
1. **Lemma 5.1.2 for two equal arguments**, as a standalone lemma on a symmetric trilinear form `T` and a positive
   semidefinite quadratic form `q`: `T(u,u,u)² ≤ 4M² q(u)³ ∀ u` ⇒ `|T(u,v,v)| ≤ 2M √q(u) q(v)`. Adapt ReasBook's
   proof (it may go into a small separate file `SymmetricTrilinear.lean` if it is long). The full three-argument
   form and Corollary 5.1.1 only if they come for free.
2. **The one-dimensional core**: Lemma 5.1.3 (`|φ'| ≤ M` for `φ(t) = ⟪A(x+th)h,h⟫^{-1/2}`) as two-sided bounds
   `r/(1 + tMr) ≤ ‖h‖_{x+th} ≤ r/(1 - tMr)` (`r = ‖h‖_x`), Corollary 5.1.4, **Theorem 5.1.5** (1) the Dikin ellipsoid
   `W⁰(x; 1/M) ⊆ D` (via closedness: the Hessian stays bounded on the segment, so `f` stays bounded), (2) (5.1.9),
   (3) (5.1.10). The degenerate case `‖h‖_x = 0` by Nesterov's `ε‖·‖²/2` trick or by a Grönwall argument
   (`ψ' ≤ 2Mψ^{3/2}`, `ψ(0) = 0` ⇒ `ψ ≡ 0`); choose the shorter.
   **Theorem 5.1.6** is then a corollary: if `⟪A x u, u⟫ = 0`, the whole line `x + ℝu` lies in the Dikin
   ellipsoid, hence in `D`; so a domain without lines (e.g. a bounded one) has positive definite Hessians.
3. **Theorems 5.1.8, 5.1.9** ((5.1.13)–(5.1.16)), by `sub_le_inner_sub_of_le_hessian` with explicit antiderivatives
   (e.g. `g t = (r/M)(1 - 1/(1 + tMr))` for (5.1.13)); **Theorem 5.1.7** (Hessian comparison (5.1.11), needs item 1)
   and Corollary 5.1.5 with Remark 5.1.1 (integrated bounds `1 - Mr + M²r²/3`, `1/(1 - Mr)`).
4. **Closure rules**: Theorem 5.1.1 (sums, `max(M₁/√α, M₂/√β)`), Corollaries 5.1.2 (adding a convex quadratic or
   linear term) and 5.1.3 (scaling), Theorem 5.1.2 (affine composition `x ↦ f(Bx + b)`, domain the preimage; state
   it for a continuous affine map), Theorem 5.1.4 (`-log(β - f)`). Examples 5.1.1 (1)–(4) (linear, convex quadratic,
   `-log x`, `-log` of a concave quadratic), (6) (strongly convex with `L`-Lipschitz Hessian: `M = L/(2μ^{3/2})`
   — this one needs no Lemma 5.1.2, only `‖T x‖ ≤ L`). Example 5.1.1 (5) optional.
5. **Minimization**: Theorem 5.1.12 ((5.1.21), (5.1.22)), **Theorem 5.1.13** (`Mλ < 1` ⇒ a minimizer exists, is
   unique, and (5.1.26); existence needs finite dimension and closedness: the level set is bounded by (5.1.14) and
   closed in `H` by closedness of `f`), Example 5.1.2 (`εx - log x`: `λ(x) = |εx - 1|`, so `λ(x) < 1` somewhere iff `ε > 0`, and a
   minimizer exists iff `ε > 0`), Theorem 5.1.14 (optional), **the damped Newton method (5.1.28)** `x⁺ = x - (1 + Mλ)⁻¹ p`: it stays in
   `D` and **Theorem 5.1.15** (decrease `ω(Mλ)/M²`, (5.1.29)); **Theorem 5.1.16** (bounded below ⇒ unique minimizer,
   with nondegenerate Hessians).
6. **Section 5.2.1**: methods (5.2.1) A/B/C (`ξ = 0, Mλ, M²λ²/(1 + Mλ)`), Lemma 5.2.1 ((5.2.2)), **Theorem 5.2.1**
   ((5.2.3)–(5.2.5)), **Theorem 5.2.2** ((5.2.6) for A, (5.2.7) for B, (5.2.8) for C with its condition
   `Mλ + M²λ² + M³λ³ ≤ 1`), the region `Q_f` (5.2.9) and the two-stage count (5.2.10)/(5.2.11) as a theorem with
   explicit constants. Proof hints: variant A needs only the pointwise sandwich (5.1.11) along the segment,
   integrated with an antiderivative (the constant `Mr/(1 - Mr)` comes out exactly); variants B, C need the operator
   `G = ∫₀¹ A(x + th) dt` (Mathlib's interval integral in `H →L[ℝ] H`, with `G h = f'(x + h) - f' x`) and a lemma
   "`-aH ⪯ S ⪯ bH`, `S` symmetric ⇒ `|⟪S h, u⟫| ≤ max(a, b) ‖h‖_H ‖u‖_H`" (polarization). Keep the integral in one
   lemma.

Left out (say why in the docstring): Section 5.1.5 (Fenchel dual of a self-concordant function: Lemma 5.1.6,
Theorem 5.1.17, Lemma 5.1.7, Remark 5.1.2), Theorem 5.1.10 (characterisation; optional), Theorem 5.1.11 (partial
minimization), Section 5.2.2–5.2.3 (path-following for self-concordant functions, Theorems 5.2.3–5.2.5).

**Interface for M18-M** (keep these names stable, or tell the lead): the predicate and its closure rules (sum, affine
composition, adding a linear term, `-log` of an affine function on a half-space); Theorem 5.1.5 (1) (Dikin ellipsoid
in `D`); Theorem 5.1.7 in dual form (`‖g‖*_y ≤ ‖g‖*_x/(1 - r)` for `r = M‖y - x‖_x < 1`); Theorem 5.1.13 (existence
of `x*(t)`); Theorem 5.2.1 (5.2.4); a one-step contraction lemma for the Newton step, `λ(x⁺) ≤ φ_A(λ)` (variant A) and,
if done, `≤ φ_C(λ)` (variant C), with monotonicity of `φ` in `λ`; the dual-norm lemma for `A x p = g`.

Doubts for FINDINGS.md: Lemma 5.1.2 and Corollary 5.1.1 are stated without proof in the book (a gap filled, cite
Nesterov–Nemirovskii if their proof is checked). Theorem 5.1.13's existence needs closedness of `f` (ReasBook's
counterexample) and finite dimension — part of Nesterov's setting, record only if the formalization shows more. Theorem
5.1.16's uniqueness relies on the standing "no straight lines" assumption (without it `x - log x` on `(0,∞) × ℝ` is a
bounded-below self-concordant function with a line of minimizers — a nice `example`). Theorem 5.1.4's constant
`√(1 + M_f²(β - f*))`: check the maximization in its proof; prove a weaker constant if that step does not go
through, and record it.

## Non-vacuity
`verify/NonVacuity.lean`: `-log` on `Ioi 0` is standard self-concordant (`M = 1`, closedness at `0`); `x - log x`
satisfies Theorem 5.1.13 at `x = 1/2` (`λ = 1/2`); a damped Newton run on `εx - log x`; Example 5.1.1 (6) for
`x² + sin x` on `ℝ` (`μ = 1`, `L = 1`). One `example` for each predicate of item 6 (an A/B/C step).

File: `SelfConcordant.lean` (and `SymmetricTrilinear.lean` if item 1 is long). Mathlib search terms:
self-concordant, trilinear, symmetric multilinear, polarization, Dikin, Newton decrement. Finish as in the common
brief; tick item M18-L in ROADMAP.
