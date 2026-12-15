# Package M18-M: self-concordant barriers and path-following

Read `research/m18/common-brief.md` first; its rules apply. **Start only after M18-L is committed**; this
package uses its predicate and lemmas (see "Interface for M18-M" in `package-L.md`; read `SelfConcordant.lean` first).
Source: [Nesterov, Section 5.3][Nesterov] (2nd ed. 2018), Sections 5.3.1–5.3.4: Definitions 5.3.1–5.3.3, Lemma
5.3.1, Example 5.3.1, Theorems 5.3.1–5.3.11, Corollaries 5.3.1–5.3.4, Lemma 5.3.2, the scheme (5.3.29); plus
Lemma 5.2.2 from Section 5.2.2 (the one-step lemma of path-following, reused in (5.3.26)). Check every number
against the book before citing it.

**Overlap.** Mathlib: nothing (no self-concordance, barrier or interior-point method; no open PR). ReasBook
(`optpku/ReasBook`, branch `v4.30.0`, `…/Nesterov_2004/Chap05`, Apache 2.0, authors as in `package-L.md`):
`Definition_5_3_2` (`IsSelfConcordantBarrierOnWith`), Theorems 5.3.7, 5.3.8, 5.3.10, Lemma 5.3.2 are sorry-free;
**Theorem 5.3.11 (the complexity bound) has two sorries**, Theorem 5.2.3/5.2.4 have sorries. Ideas only (their
framework uses `det` and `iteratedFDeriv`). In the library: `BarrierMethods.lean` (`logBarrier`,
`strictFeasibleSet`, `le_add_card_mul_of_isMinOn_logBarrier` — the gap `mμ` for the NW barrier method; its
docstring lists "self-concordant barriers, planned for M18": update it) and `InteriorPointLP.lean` (NW Chapter 14
primal-dual; its docstring mentions ReasBook's Chapter 5) — link both from the new docstring; the conventions differ
(NW `μ` vs. Nesterov `t = 1/μ`).

## Existing API (reuse, do not duplicate)
- From M18-L (`SelfConcordant.lean`): `IsSelfConcordantOn` and its closure rules (sum, affine composition, adding
  a linear term, `-log` on `Ioi 0`), Theorem 5.1.5 (1) (Dikin ellipsoid), Theorem 5.1.6 (bounded domain ⇒
  positive definite Hessians), Theorem 5.1.7 in dual form, Theorem 5.1.13 (existence of a minimizer for `λ < 1`),
  Theorem 5.1.16, Theorem 5.2.1 (5.2.4), the Newton-step contraction lemmas of Theorem 5.2.2 (variant A, and C if
  done), the dual-norm lemma for `A x p = g`.
- `BarrierMethods.lean` (`strictFeasibleSet`, the polyhedral setting), `ConvergenceRates.lean` /
  `GlobalComplexity.lean` for the style of iteration-count statements.

## Lean shape
- `IsSelfConcordantBarrier D ν F F' A T := IsSelfConcordantOn D 1 F F' A T ∧ ∀ x ∈ D, ∀ u, ⟪F' x, u⟫ ^ 2 ≤ ν *
  ⟪A x u, u⟫` ((5.3.6), no sup); the equivalences with (5.3.4) and (5.3.5) as lemmas.
- Central path (5.3.19)/(5.3.20) as a predicate `t • c + F' x = 0`, not a function; approximate centering (5.3.22)
  as `⟪t • c + F' x, p⟫ ≤ β²` for the Newton direction `A x p = t • c + F' x`.
- A run of (5.3.29), `IsPathFollowingRun F F' A c β γ t x p q`: `t 0 = 0`, `A (x k) (q k) = c`,
  `t (k+1) = t k + γ / √⟪c, q k⟫`, `A (x k) (p k) = t (k+1) • c + F' (x k)`, `x (k+1) = x k - (1 + ξ k)⁻¹ • p k`
  with `ξ` of the chosen variant. Prove existence of runs in finite dimension with a bounded `D`.
- Make the scheme **generic in the Newton variant**: the analysis needs only "if `λ ≤ τ` then `λ(x⁺) ≤ β`" (from
  M18-L) and `γ ≤ τ - β`. Instantiate it with **variant C and the book's parameters** (5.3.28) `τ = 0.29`,
  `β = β(τ) = τ²(1 + τ + τ/(1 + τ + τ²)) ≈ 0.12624`, `γ = τ - β ≈ 0.164`, `γ⁻¹ < 6.11` if M18-L proved (5.2.8);
  otherwise (or in addition) with **variant A** (full Newton step, (5.2.6) with `M = 1`: `λ⁺ ≤ λ²/(1 - λ)²`) and
  `β = 1/9`, `γ = 5/36` (`β + γ = 1/4`, `(1/4)²/(3/4)² = 1/9`). Say in the docstring which is the book's.

## Content, in priority order
1. **Definition and examples**: Definition 5.3.2 with (5.3.4)–(5.3.6); Example 5.3.1 (`-log x`, `ν = 1`; `-log` of a
   concave quadratic, `ν = 1`; a non-constant linear function and a convex quadratic are not barriers);
   **Theorem 5.3.1** (`t⟪c,·⟫ + F` is standard self-concordant), **Theorem 5.3.2** (sum, `ν₁ + ν₂`, on `D₁ ∩ D₂`
   nonempty; closedness of the sum: at a frontier point one summand tends to `∞`, the other is bounded below near it
   by its affine minorant), **Theorem 5.3.3** (affine composition), and the **polyhedral barrier**
   `-∑ᵢ log(bᵢ - ⟪aᵢ, x⟫)` with `ν = m` on `{x | ∀ i, ⟪aᵢ, x⟫ < bᵢ}` (relate it to `logBarrier` of
   `BarrierMethods.lean`). Lemma 5.3.1, Theorem 5.3.4 (`-ν log(β - f)`), Theorem 5.3.5 / Corollary 5.3.1 (epigraph
   barriers) optional.
2. **Main inequalities**: **Theorem 5.3.7** ((5.3.10) `⟪F' x, y - x⟫ < ν`, (5.3.11), (5.3.12)), Corollary 5.3.2,
   Corollary 5.3.3 ((5.3.14)), **Theorem 5.3.8** ((5.3.16) `‖y - x‖_x ≤ ν + 2√ν` for `⟪F' x, y - x⟫ ≥ 0`), with the
   closure versions (`y ∈ closure D`, `≤ ν`) needed later. Definition 5.3.3 (analytic center), **Theorem 5.3.9**,
   Corollary 5.3.4 ((5.3.17)).
3. **Path-following**: **Theorem 5.3.10** ((5.3.23) `⟪c, x*(t)⟫ - c* ≤ ν/t`; (5.3.24) for approximately centred
   `x`: `⟪c, x⟫ - c* ≤ (ν + (β + √ν)β/(1 - β))/t`), where `c*` is the minimum of `⟪c,·⟫` over `closure D` (assume
   `D` bounded, as Nesterov does for (5.3.18); in finite dimension the minimum is attained); the existence of
   `x*(t)` from Theorem 5.1.13 at an approximately centred point; **Lemma 5.3.2** ((5.3.27)
   `‖c‖*_x ≤ (β + √ν)/t`); the one-step lemma (5.3.25)/(5.3.26) (Lemma 5.2.2 restated for barriers).
4. **Theorem 5.3.11 with an explicit bound** (the book gives only `O(√ν ln(ν‖c‖*_{x*_F}/ε))`): starting from `x 0`
   with `‖F'(x 0)‖*_{x 0} ≤ β` (e.g. the analytic center), `t k ≥ γ(1 - 2β)/((1 - β)‖c‖*_{x*_F}) · (1 + γ/(β + √ν))^(k-1)`
   for `k ≥ 1` (via (5.2.4) `r₀ ≤ β/(1 - β)` and Theorem 5.1.7), hence the stopping rule of (5.3.29) holds and
   `⟪c, x N⟫ - c* ≤ ε` for every `N ≥ 1 + (1 + (β + √ν)/γ) · log(K (1 - β) ‖c‖*_{x*_F} / (ε γ (1 - 2β)))`,
   `K = ν + (β + √ν)β/(1 - β)` (use `log(1 + a) ≥ a/(1 + a)`; state it with `ℕ`-valued `N` and `Real.log`).

Left out (say why): Theorem 5.3.6 (implicit barriers), Section 5.3.5 (finding the analytic center: Lemma 5.3.3,
Theorem 5.3.12) — optional extra if time remains, it reuses the same one-step lemma with decreasing `t`; Section 5.2.2
(path-following for self-concordant functions, Theorems 5.2.3, 5.2.4: "τ ≤ 0.23 by numerical evaluation" and index
slips like `(N+1)²`); Sections 5.4–5.5 (concrete barriers for cones, conic duality) — they belong to the later
milestone on interior-point methods in Nesterov's general form.

Doubts for FINDINGS.md: the proof of (5.3.23) applies (5.3.10) to `x* ∈ closure D`, where only `≤ ν` holds (limit
argument; a gap, not an error). Theorem 5.3.11 is stated only in O-form; the explicit bound above is ours. Lemma 5.2.2
is stated for the path of Section 5.2.2 and reused for barriers without restating; check that (5.2.8)'s condition
`λ + λ² + λ³ ≤ 1` holds at `λ ≤ τ = 0.29` (it does: ≈ 0.40) and record nothing if all is fine.

## Non-vacuity
`verify/NonVacuity.lean`: `F x = -log x - log (1 - x)` on `Ioo 0 1` is a `2`-self-concordant barrier (as a
polyhedral barrier with `m = 2`); the analytic center `1/2`; Theorem 5.3.11 applied to `c = 1` (minimize `x` over
`[0, 1]`) from `x 0 = 1/2` with a run given by the existence lemma.

File: `SelfConcordantBarrier.lean`. Mathlib search terms: barrier, interior point, central path, path following,
analytic center, self-concordant. Finish as in the common brief; tick item M18-M in ROADMAP.
