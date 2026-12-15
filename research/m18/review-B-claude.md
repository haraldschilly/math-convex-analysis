# Review of M18-B (commit 55c8ae0): `TrustRegionLocal.lean` and companions

Reviewer: Claude (independent). Read: `AGENTS.md`, `DESIGN.md`, ROADMAP M18/M19, the package brief, the whole of
`ConvexAnalysis/TrustRegionLocal.lean`, the diffs of `verify/NonVacuity.lean`, `TrustRegion.lean`,
`NonlinearLeastSquares.lean`, `NonlinearEquations.lean`, `ROADMAP.md`, `README.md`, `FINDINGS.md`; NW 2nd ed.
pp. 92–95 (Section 4.4), 259–262 (Section 10.3), 290–296 (Section 11.2), and Theorems 2.1 and 3.5 (for the cited
(2.6) and (3.33)), from my own text extraction. I also checked ReasBook's Sun–Yuan Chapter 6 file list on GitHub and
searched open Mathlib PRs. No Lean was run; no repository file was changed.

## Verdict

**No wrong statement found.** Every theorem is correct as stated, and every theorem number and equation number cited
((4.2), (4.3), (4.4), (4.20), (4.25), (4.53), (10.5), (10.23), (10.30), (10.31), (10.32), (10.42), (11.35), (11.46),
(11.57), Theorems 2.1, 3.5, 4.9, 11.2, 11.8, Algorithm 4.1, Algorithm 11.5, Exercise 11.9) matches the book. All four
slips reported in NW are real: I checked each against the page text and read it charitably. The Theorem 4.9 statements
are at least as strong as NW's. The one real faithfulness gap is Theorem 11.8: the Lean theorem is about Algorithm 4.1
applied to `½‖r‖²`, not about NW's Algorithm 11.5, and the documentation suggests otherwise (finding 1). The other
findings are about wording, API shape for M18-J and M19, weak witnesses, and small style and docking points.

## 1. Faithfulness to the literature

### Theorem 4.9 (p. 93)
NW's hypotheses are: `f` twice Lipschitz continuously differentiable near `x⋆`; the second-order sufficient
conditions; `x_k → x⋆`; and, for all large `k`, `B_k = ∇²f(x_k)`, steps with (4.20), and (4.53) whenever
`‖p_kᴺ‖ ≤ Δ_k/2`. Steps lie in the trust region, and `η ∈ [0, 1/4)` (Algorithm 4.1). The conclusion is that the
trust region is eventually inactive and the convergence is superlinear.

`IsTrustRegionRun.convergesQSuperlinearly_of_hessian` assumes:
- the gradient near `x⋆`;
- the Hessian `H` near `x⋆`, continuous at `x⋆`, with `H x⋆` coercive and `f' x⋆ = 0`;
- `B k = H (x k)` eventually;
- `hdec` with a free `β`;
- `‖p k‖ ≤ γ Δ k`;
- implicit Newton steps `hpN`;
- `hsim` in the form "for every ε, eventually (`‖pN‖ ≤ Δ/2` → `‖p − pN‖ ≤ ε‖pN‖`)";
- `η < 1`.

It concludes that eventually `‖pN‖ ≤ Δ/2`, `‖p‖ < Δ`, every step is taken, and the convergence is Q-superlinear.

`hsim` formalizes "o(‖pN‖) along the indices with `‖pN‖ ≤ Δ/2`" correctly. The `β` form of (4.20) is implied by NW's
form with `β ≥ sup_k ‖B_k‖`, which is finite because `B k → H x⋆`, so it is a genuine weakening. The Lean theorem is
at least as strong as NW's, and the list of hypotheses it does not need (module docstring, FINDINGS "weaker
hypotheses", ROADMAP) is accurate: continuity at `x⋆` instead of Lipschitz, `γ Δ`, `η < 1`, `β`, Hilbert space.

The quadratic remark ("if `p_k = p_kᴺ` for all large `k`") is `convergesQQuadratically_of_hessian`. It assumes the
Hessian is Lipschitz *at* `x⋆` on a ball and that `p = pN` whenever `‖pN‖ ≤ Δ/2`. This is again at least as strong,
because NW's hypothesis implies the library's. Calling it a "weaker hypothesis" is accurate but thin: NW's Theorem 4.9
already gives `‖pN‖ ≤ Δ/2` eventually, so the two hypotheses have the same effect.

The paragraph after the proof (p. 95) covers the dogleg, subspace minimization and nearly exact steps. Dogleg steps
and exact minimizers are formalized. Subspace minimization is not, because the library has no definition of it (it is
left out in `TrustRegion.lean`). The module's "Left out" list should say so (finding 9).

### Slips claimed in NW's proof of Theorem 4.9 (p. 94): both real
- **Taylor display.** The text reads `|½ pᵀ∇²f(x_k)p − ½ ∫₀¹ pᵀ∇²f(x_k + t p)p dt| ≤ (L/4)‖p‖³`. The correct remainder
  of `f(x+p) − f(x) − gᵀp` is `∫₀¹ (1−t) pᵀ∇²f(x+tp)p dt`. Theorem 2.1, which NW cite, gives only (2.4)–(2.6), and
  (2.6) is the mean-value form. The correct integral form gives `L/6`, so `L/4` still holds. The mean-value form (2.6)
  would only give `L/2`, which is a further reason the display is a slip. The FINDINGS wording is accurate.
- **"(3.33) gives `o(‖x_k − x⋆‖²)`".** The text has a lowercase `o`, and (3.33) on p. 45 is the bound
  `L̃‖x_k − x⋆‖²`, i.e. `O`. Confirmed.

### Levenberg–Marquardt (Section 10.3, p. 262)
NW say only, as a remark: near a solution where the first term of (10.5) dominates, the trust region becomes
inactive, the algorithm takes Gauss–Newton steps, and the rate is (10.30). `levenbergMarquardt_convergesQQuadratically`
covers zero residuals. There (10.30) is quadratic, and the docstring says exactly this. The nonzero-residual rate
(10.30) is listed as left out. This is an honest special case.

The FINDINGS entry, however, says the result holds "with inexact steps satisfying (10.42)". The Lean theorem also
needs `hN`: the step must equal the Gauss–Newton step whenever `‖p^GN‖ ≤ Δ/2`. See finding 3.

### Theorem 11.8 (p. 294)
NW's hypotheses: `x_k` generated by **Algorithm 11.5** converges to a nondegenerate root, `J` is Lipschitz on an open
`D ∋ x⋆`, and (11.46) is solved exactly for all large `k`. The conclusion is quadratic convergence.

`trustRegion_convergesQQuadratically_of_isMinOn` assumes:
- `h : IsTrustRegionRun (‖r‖²/2) (J†r) (J†J) …` for **all** `k`;
- `J` is the derivative of `r` and Lipschitz on a ball, `J x⋆` is invertible, `r x⋆ = 0`, `x_k → x⋆`;
- the exact minimizer of `‖J p + r‖²` on the ball, eventually.

It concludes that Newton steps are eventually taken and the convergence is Q-quadratic. The mathematics is correct and
the conclusion is as strong as NW's. But see finding 1: the run predicate is Algorithm 4.1, not Algorithm 11.5.

### Slips claimed in NW's proof of Theorem 11.8 (pp. 294–295): both real
- **(11.57).** NW use `‖r_k + J_k p_k‖ ≤ ‖r_k‖ = f(x_k)^{1/2}`, but (11.35) has `f = ½‖r‖²`, so
  `‖r‖ = (2f)^{1/2}`. Only a constant changes. Confirmed.
- **"increased".** NW write "`ρ_k > 1/4`, and so the trust region radius `Δ_k` will not be increased beyond this
  point", which should read "decreased"; the next line is `Δ_k ≥ Δ_K`. Confirmed.

### ReasBook claim
The module docstring says ReasBook's Sun–Yuan Chapter 6 has only *global* convergence theorems: Theorems 6.1.8 (proved),
6.1.9 and 6.1.10 (`sorry`). That is correct. It also has a double-dogleg development (Theorem 6.1.11, 858 lines, no
`sorry`) and Steihaug-CG (Algorithm 6.1.12 and Theorem 6.1.14, the model decreases strictly along Steihaug iterates,
no `sorry`). These are worth a pointer for M18-J (finding 8).

## Findings

### 1. Theorem 11.8 is stated for Algorithm 4.1, not for Algorithm 11.5, and the docs say the difference does not matter (should fix)
- **Where:** `ConvexAnalysis/TrustRegionLocal.lean:1085-1094` (docstring), `:84-86` (module docstring),
  `verify/NonVacuity.lean` (`ntRun` docstring "A run of Algorithm 11.5 (as Algorithm 4.1)"), ROADMAP M17-P and M18-B
  text.
- **The gap:** The hypothesis `h : IsTrustRegionRun …` fixes the radius rule `Δ (k+1) = Δ k / 4` when `ρ k < 1/4`,
  for every `k`, including far from `x⋆`. Algorithm 11.5 uses `‖p k‖ / 4`. A run of Algorithm 11.5 that ever shrinks
  with `‖p k‖ < Δ k` is therefore not an `IsTrustRegionRun`, and the theorem does not apply to it.
- **Why the docs mislead:** The docstring says "near `x⋆` only the branch `ρ k ≥ 1/4` is used, where the two agree".
  That describes the proof, not the hypothesis.
- **The witness shows it:** `ntRun` is not a run of Algorithm 11.5. Its `Δ 2 = 1/2` with `p 1 = 0`, where
  Algorithm 11.5 would give `Δ 2 = ‖p 1‖/4 = 0`.
- **Context:** NW themselves say the widely used methods "simply apply Algorithm 4.1 … to `½‖r‖²`" (p. 290). So the
  Lean theorem is a faithful theorem about that method, just not literally Theorem 11.8.
- **Fix, preferred:** The proofs use only properties of the run that hold eventually, plus positive radii. They use
  `step_succ`, the "`ρ ≥ 1/4` ⇒ `Δ k ≤ Δ (k+1)`" consequence of `radius_succ`, the "kept unless `‖p‖ = Δ`"
  consequence, and `radius_pos`. State the local theorems on a weaker interface with exactly these fields:
  - `∀ k, 0 < Δ k`;
  - eventually, `ρ k ≥ 1/4 → Δ k ≤ Δ (k+1)`;
  - eventually, `ρ k ≥ 1/4 → ‖p k‖ ≠ Δ k → Δ (k+1) = Δ k`;
  - eventually, the acceptance rule.

  This could be a structure or explicit hypotheses. Then derive the interface from `IsTrustRegionRun` and from an
  Algorithm 11.5 run predicate. M19 needs this anyway (TR-SQP and filter trust-region methods have other radius rules).
- **Fix, minimum:** Say plainly in the docstring, in ROADMAP M17-P and M18-B, and in `ntRun` that the theorem is for
  Algorithm 4.1 applied to `½‖r‖²`. Say that runs of Algorithm 11.5 (shrink to `‖p k‖/4`) are not covered, and why.
- **Positivity caveat:** Algorithm 11.5 can produce `Δ = 0` once `p = 0` at the root. The interface should require
  positivity only while `∇f (x k) ≠ 0`, or the theorem should handle the trivial tail.

### 2. `hsim` is stronger than the trust-region part needs; there is no fixed-ratio (Q-linear) companion (should fix, API for M18-J)
- **Where:** `TrustRegionLocal.lean:306-461`.
- **The over-strength:** `eventually_radius_inactive` uses `hsim` only at `ε = 1` (line 335) and `ε = 1/2` (line 445).
  Its conclusion follows from a fixed ratio: there is `θ < 1` with, eventually, `‖pN‖ ≤ Δ/2 → ‖p − pN‖ ≤ θ‖pN‖`.
  This gives `‖p‖ ≤ (1+θ)‖pN‖ < Δ`.
- **What M18-J needs:**
  - Newton–CG and Steihaug with a fixed forcing term give exactly a fixed `θ`, not `o(‖pN‖)`.
  - The rate with a fixed `θ` is Q-linear with every factor `q > θ`, because `‖x_{k+1} − x⋆‖ ≤ o(‖e‖) + θ(1+o(1))‖e‖`.
  - Steihaug steps satisfy a residual test, not a closeness test.
- **Fix:**
  - (a) Weaken `hsim` in `eventually_radius_inactive` to the `θ < 1` form, and derive the current form as a corollary.
  - (b) Add `IsTrustRegionRun.convergesQLinearly` (with `ConvergesQLinearly q` for `q > θ`).
  - (c) Add a lemma turning residual forcing into `hsim`: if, eventually, `‖pN‖ ≤ Δ/2 → ‖B k p k + f'(x k)‖ ≤ η k ‖f'(x k)‖`
    with `η k → 0`, then `hsim`. This uses `‖p − pN‖ ≤ ‖B⁻¹‖ η ‖g‖ ≤ ‖B⁻¹‖‖B‖ η ‖pN‖` and the eventual uniform
    coercivity and boundedness of `B k` that the proof already derives.

  Without (c), M18-J will redo this in its own file.

### 3. The FINDINGS and README wording on the inexact Levenberg–Marquardt theorem omits a hypothesis (should fix)
- **Where:** `FINDINGS.md`, entry "Local convergence of trust-region Newton methods": "with inexact steps
  satisfying (10.42)". The README row is similar.
- **The gap:** `levenbergMarquardt_convergesQQuadratically` also assumes `hN`: the step *equals* the Gauss–Newton
  step whenever `‖p^GN‖ ≤ Δ/2`.
- **Fix:** Write "with steps satisfying (10.42) that are the Gauss–Newton step whenever `‖p^GN‖ ≤ Δ/2` (as dogleg and
  exact steps are)".
- **Optional companion for M18-J:** `levenbergMarquardt_convergesQSuperlinearly`, with `hsim` in place of `hN`. This
  would cover inexact (CG-Steihaug) Levenberg–Marquardt steps, which NW mention on p. 261, and needs only the
  existing strict-derivative lemma.

### 4. The witnesses for Levenberg–Marquardt and Theorem 11.8 exercise none of the local content (minor, or record)
- **Where:** `verify/NonVacuity.lean`, the `lmRun` and `ntRun` examples.
- **The issue:** Both runs reach `x⋆` in one step and then stay there with `p = 0`. Every eventual hypothesis then
  holds trivially (`∇f = 0`, `hdec` is `0 ≤ 0`, `hN` holds trivially, and the radius shrinks to `0`). They show that
  the hypotheses can hold together, but not in the case the theorems are about (`x k ≠ x⋆` for all `k`).
- **Not affected:** The `tlRun` witness for Theorem 4.9 and dogleg is genuine: `x k > 0` for all `k`, with ratios
  `≥ 3/4`.
- **Remaining weakness of `tlRun`:** It still never meets the radius and has `p = pN`, so `hsim` and the
  "radius inactive" mechanism are trivial there.
- **Fix:** Add a Gauss–Newton run for `r(y) = (y, y²)` from `y₀ = 1/2`. Its iteration `y ↦ 2y³/(1+4y²)` is almost
  `tlX`, so the `tl_ratio` bounds adapt. Alternatively, record in ROADMAP that the Levenberg–Marquardt and 11.8
  witnesses are only joint-satisfiability checks.
- **Optional:** A witness for `IsTrustRegionRun.convergesQQuadratically_of_isMinOn` (general `f`, exact steps) costs
  little along `tlRun`. The Newton step minimizes the convex model globally (`isMinOn_quadraticModel_iff`).

### 5. A line over 100 characters (should fix, AGENTS.md rule)
- **Where:** `TrustRegionLocal.lean:1089` is 118 characters (inside the docstring of
  `trustRegion_convergesQQuadratically_of_isMinOn`).
- **Fix:** Wrap the line.

### 6. Name clash in spirit between two theorems (minor)
- **Where:** `ConvexAnalysis.trustRegion_convergesQQuadratically_of_isMinOn` (Theorem 11.8, `r : E → E`, invertible
  `J`) and `ConvexAnalysis.IsTrustRegionRun.convergesQQuadratically_of_isMinOn` (general `f`).
- **The issue:** The names differ only by the namespace prefix, and the root-namespace one sounds like the general
  result.
- **Fix:** Rename the former to `nonlinearEquations_trustRegion_convergesQQuadratically` or
  `trustRegion_convergesQQuadratically_of_isMinOn_of_isInvertible`. Also consider
  `hasStrictFDerivAt_adjoint_apply` → `hasStrictFDerivAt_adjoint_apply_of_eq_zero`: the zero-residual hypothesis is
  essential, and the current name reads like a general chain rule.

### 7. API for later packages: the model-Hessian hypothesis `hB : B k → A` (minor, design note for M18-K and M19)
- **Where:** `eventually_abs_sub_quadraticModel_le` and the general theorems.
- **What the proofs use:**
  - `⟪(B k − A) p k, p k⟫ = o(‖p k‖²)` for the model error;
  - eventual uniform coercivity and boundedness of `B k`;
  - `‖(B k − A) e_k‖ = o(‖e_k‖)` for the rate.
- **Why it matters:** Quasi-Newton trust-region methods (SR1-TR, NW Section 6.2) do not give `B k → A` in operator
  norm in general.
- **No change needed now.** When a quasi-Newton trust-region or TR-SQP result is planned (M18-K is line-search
  L-BFGS, so it does not need this), state the core lemma under these weaker hypotheses.
- **Related:** `abs_reductionRatio_sub_one_le` and `eventually_of_abs_sub_quadraticModel_le` are tied to
  `quadraticModel` and `reductionRatio`. For M19 (merit-function ratios), a version for an arbitrary pair of actual and
  predicted reductions would be reusable. This fits with finding 1.

### 8. Pointer for M18-J (minor, documentation)
- **Where:** Module docstring `:98-100`, and the M18-J brief.
- **Fix:** Note that ReasBook's Sun–Yuan Chapter 6 formalizes Steihaug-CG (Algorithm 6.1.12; Theorem 6.1.14, strict
  model decrease along iterates) and the double dogleg (Theorem 6.1.11), with no `sorry`. They are candidates for
  adaptation with attribution in M18-J.

### 9. Smaller documentation points (minor)
- `TrustRegionLocal.lean:91-93` ("Left out"): Add the two-dimensional subspace minimization step of NW's paragraph
  after Theorem 4.9. The library has no definition of it, so the remark is formalized only for dogleg and exact
  steps.
- `ROADMAP.md`, coverage table, NW row: it still lists "local superlinear convergence of trust-region Newton (4.9)"
  as a main gap. Either drop it, or leave it if the table is deliberately frozen "after M17"; in that case its heading
  already says so.
- `TrustRegionLocal.lean:149-153`: The docstring of `eventually_of_abs_sub_quadraticModel_le` says "the radius is not
  reduced (`ρ k ≥ 3/4`)", but the conclusion is `Δ k ≤ Δ (k+1)`. `ρ ≥ 3/4` is only the reason. Write "(the proof
  gives `ρ k ≥ 3/4`)" or drop the parenthesis.
- `DESIGN.md:182-188`: The design choice of implicit Newton steps (`B k p_kᴺ = -∇f (x k)` as a hypothesis on a free
  sequence `pN`, with (4.53) as the `∀ ε, ∀ᶠ` form) will be reused by M18-J and M19. One sentence in DESIGN would fix
  it as a convention. Optional, since DESIGN is to stay compact.

## Hypotheses: vacuity, redundancy, abstraction
- **Contradictory or vacuous hypotheses:** None found. `hdec`, `hp`, `hpN`, `hsim`, `hN` and `hB` hold together along
  `tlRun` with `x k ≠ x⋆`. Degenerate parameters (`γ ≤ 0`, `η < 0`) are allowed and harmless.
- **Redundancy:**
  - `‖p k‖ ≤ Δ k` next to `IsMinOn … (closedBall 0 (Δ k)) (p k)` is needed, because `IsMinOn` does not include
    membership.
  - In `convergesQQuadratically`, `hA` (strict derivative) and `hfq` (quadratic bound at `x⋆`) are independent. Both
    are needed.
  - Nothing is redundant.
- **Eventual forms:** These are the right abstraction (NW: "for all `k` sufficiently large"). The exception is the
  run predicate itself, which is global (finding 1).
- **Implicit Newton steps:** Implicit `pN` is a good choice. It avoids inverses, `B k` is eventually invertible
  anyway, and the exact-step theorems build `pN` from `ContinuousLinearMap.inverse` when needed.
- **`hsim`:** Correct, but stronger than the radius part needs (finding 2).
- **Free `β` in `hdec`:** Consistent with `TrustRegion.lean` and DESIGN.

## Use of the rate predicates
The theorems use `ConvergesQSuperlinearly` (`=o` form) and `ConvergesQQuadratically` (limit and `∃ C, ∀ᶠ …`) from
`ConvergenceRates.lean`, as the bridges in `ConvergenceRateBridges.lean` do (`newtonSeq_convergesQQuadratically`,
`inexactNewton_convergesQSuperlinearly`). The naming pattern `…_convergesQ…` matches. No `ConvergesQLinearly` result
exists yet (finding 2).

## Duplication and docking (minor, proof level)
- **`exists_forall_norm_sub_sub_le_of_hasStrictFDerivAt` (`:186`).** Mathlib's
  `HasStrictFDerivAt.approximates_deriv_on_nhds` (giving `ApproximatesLinearOn f f' s c` on a neighbourhood, with
  `c : ℝ≥0`) is the same statement. Keep the wrapper for the ball form if convenient, but mention the Mathlib lemma in
  its docstring, or prove the wrapper from it. The name is consistent with `LineSearchRates`'s
  `exists_forall_norm_sub_sub_le_of_hasFDerivAt`.
- **Private `eventually_norm_sub_le` (`:264`).** It repeats the inline block at `:228-231` in
  `eventually_abs_sub_quadraticModel_le`. Move the private lemma above and use it in both places.
- **Repeated proofs in the Levenberg–Marquardt section:**
  - `γJ² ‖z‖² ≤ ⟪J† J z, z⟫` is proved twice (`:948`, `:983`).
  - `‖J y‖ ≤ ‖J x⋆‖ + |L| ρ` is proved three times (`:855`, `:926`, `:992`).
  - The quadratic bound `hfq` (`:986-1016`) repeats part of `hasStrictFDerivAt_adjoint_apply`.

  Extract two or three small lemmas, for example `norm_adjoint_apply_sub_le_sq` for
  `‖J y† r y − J x⋆† J x⋆ (y − x⋆)‖ ≤ C ‖y − x⋆‖²`.
- **End of `trustRegion_convergesQQuadratically_of_isMinOn`.** The argument that `J† v = 0` and invertible `J` give
  `v = 0` could use Mathlib's kernel of the adjoint as the orthogonal complement of the range, if a lemma of that
  shape exists for `ContinuousLinearMap`. The present 6 lines are fine.
- **Other Mathlib overlap:** None. Mathlib has no trust-region, Gauss–Newton or Levenberg–Marquardt methods. My
  `gh search prs` for "trust region", "superlinear", "Levenberg", "Gauss-Newton" and "Newton method convergence" found
  no open PR, confirming the docstring.

## Documentation structure
- **Module docstring:** It follows AGENTS.md: title, summary, Main statements (no definitions, so no
  Main definitions section), Implementation notes, References, Tags. Main results are in bold and fully qualified.
- **Citations:** They use `[NW, Theorem 4.9][NW]` style, and `SunYuan2006` and `NW` exist in `docs/references.bib`.
- **Docstrings:** Every public declaration has one.
- **Updated files:** The diffs of `TrustRegion.lean`, `NonlinearLeastSquares.lean` and `NonlinearEquations.lean`
  correctly replace the old "left out" notes.
- **Changes needed:** Only findings 1, 3, 5 and 9.

## Proof simplifications
Beyond the docking points above, the proofs are direct and readable. Using ratios that tend to 1 instead of Taylor's
formula is a real simplification over NW.
