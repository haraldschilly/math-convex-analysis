# Review of M18-L (Claude)

Review of c9b10b4 (M18-L). I read the three Lean files, the examples, FINDINGS/README/ROADMAP, the brief for package M and the whole source extract. I found no wrong Lean statement. There are two false prose claims (findings 1 and 2), one part of a cited theorem missing without notice that package M needs (finding 3), and API gaps and duplicates.

Items marked "compiled" were checked in a scratch file, all without errors.

## Wrong or misleading claims

**1. FINDINGS.md, entry "Nesterov, Lemma 5.1.2" (severity: wrong)**
- Claim: "the comparison of Hessians (Theorem 5.1.7) and everything after it rest on it".
- This is false. Theorems 5.1.8 and 5.1.9 use only (5.1.9) and (5.1.10), that is, Definition 5.1.1 along one direction. Theorems 5.1.12–5.1.16 use only 5.1.6, 5.1.8, 5.1.9 and each other.
- What does rest on Lemma 5.1.2 in the extract is:
  - Theorem 5.1.7 and Corollary 5.1.5;
  - the left inequality of (5.2.4), and Theorem 5.2.2;
  - via Corollary 5.1.1 (also stated without proof): Example 5.1.1 (6), Theorem 5.1.17 and Lemma 5.1.7.
- The module docstring of `SelfConcordant.lean` contradicts the entry ("not for the inequalities along one direction").
- Fix: "Theorem 5.1.7 and through it the local convergence of Newton's method (Theorem 5.2.2) rest on it". Optionally mention that Corollary 5.1.1 is unproved in the book too.

**2. The reason for β < 1/2 (severity: wrong as stated)**
- Places: module docstring of `SelfConcordantNewton.lean` ("the second stage starts with `2 M λ < 1`, which gives no bound on the number of its steps") and ROADMAP M18-L ("Nesterov's `1/2` gives no bound on the number of steps of the second stage").
- Only the contraction estimate (5.2.8) gives no bound: `τ ↦ τ²(1+2τ)` has the fixed point 1/2.
- The library's own lemmas do give an absolute bound. From `M λ < 1/2`, `sub_scOmegaStar_le` gives `M²(f x − inf f) ≤ ω⋆(1/2) ≈ 0.193`. While `M λ ≥ β`, each step of method C decreases `M² f` by at least `β²/4` (`intermediateNewton_apply_le`).
- Compiled: `n * (β²/4) ≤ ω⋆(1/2)` for the number `n` of steps of method C with `β ≤ M λ ≤ 1/2`. The iterates stay below 1/2 by (5.2.8).
- For β = 1/4 this gives n ≤ 12, and n ≤ 7 with the exact right-hand side of (5.2.2). So Nesterov's own strategy (threshold 1/2, method C) has an explicit complexity.
- Consequence: `newton_complexity` does not cover the book's method. `hξ` allows method C only when `M λ < β`, with β < 1/2.
- Minimal fix: "(5.2.8) alone gives no bound …".
- Better fix: allow the intermediate step for `M λ < 1/2`, independently of the rate threshold β. Then `k₀ ≤ M²(f x₀ − f⋆)/min(ω β, β²/4)`, or keep `ω β` for the first stage and add `4 ω⋆(1/2)/β²`. The proof is `secondStage` in the scratch file.
- The sentence in the docstring of `newton_two_stages` ("for which the second bound does not give a rate") is correct.

**3. `IsSelfConcordantOn.neg_log_sub` (severity: misleading; important for M)**
- Theorem 5.1.4 has three items. Item 2, (5.1.8) `⟪∇²φ h, h⟫ ≥ ⟪∇φ, h⟫²`, is neither proved nor listed under "Left out", but the docstring, README and ROADMAP cite Theorem 5.1.4 as done.
- (5.1.8) is exactly the barrier condition (5.3.6) with ν = 1. Package M needs it for `-log x`, half-spaces, quadratic inequalities and the polyhedral barrier.
- Fix: add this lemma (compiled; `change` to the unfolded form, `simp only [inner_add_left, real_inner_smul_left]`, then `nlinarith`):
```lean
theorem sq_inner_neg_log_sub_le (hf : IsSelfConcordantOn D M f f' A T) (hx : x ∈ D) (hb : f x < β) (u : H) :
  ⟪(β - f x)⁻¹ • f' x, u⟫_ℝ ^ 2 ≤ ⟪((β - f x)⁻¹ • A x + ((β - f x)⁻¹)^2 • (innerSL ℝ (f' x)).smulRight (f' x)) u, u⟫_ℝ
```

**4. `SelfConcordant.lean`, implementation notes (severity: misleading)**
- Claim: Lemma 5.1.2 "is used for the comparison of Hessians only, not for the inequalities along one direction".
- The code differs: `localNorm_le_mul_one_add` (line 524) calls `hf.abs_inner_third_le _ d d d`, i.e. the full trilinear theorem.
- Fix: add a diagonal lemma `|⟪T x d d, d⟫| ≤ 2 M ‖d‖_x³` directly from `sq_inner_le` and use it there. It compiled in about 5 lines, and the calc step `h2` becomes simpler. `abs_inner_third_le` can use it too. The docstring is then true.

**5. "Left out" lists are incomplete (severity: misleading, minor)**
- Not mentioned in the docstring or ROADMAP:
  - the converse half of Lemma 5.1.2, and Corollary 5.1.1;
  - the negative examples in Example 5.1.1 (5) (`e^x`, `x^(-p)`, `|x|^p`);
  - Example 5.1.2 (sharpness of `λ < 1/M`; `ε = 0` shows that `λ = 1/M` is not enough).
- Fix: list them. Corollary 5.1.1 could be noted as the case `v = w` of `abs_inner_third_le`.

**6. FINDINGS "Weaker hypotheses", Theorems 5.1.13–5.2.2 (severity: misleading, minor)**
- The entry says the no-line assumption "is replaced by a coercive Hessian at one point". For Theorems 5.1.12, 5.2.1, 5.2.2 and the bound (5.1.26), the Lean statements need no coercivity at all, only a solution `p` of `A x p = f' x`.
- Fix: say that coercivity is needed only for existence and uniqueness of the minimizer and for existence of Newton directions. Add "in finite dimension" to the comparison: a no-line domain gives coercivity only there.

## Weaker than easily possible

**7. `localNorm_le_of_forall_inner_nonpos` (Theorem 5.1.14; improvement)**
- `hM : 0 < M` is superfluous and is not in the book, where `M_f ≥ 0`. The docstring does not mention it.
- Fix: apply the current proof to `hf.mono (M ≤ M + ε)` and let `ε → 0` (compiled, 6 lines).

**8. `exists_isMinOn` (Theorem 5.1.13; improvement)**
- The book states existence and uniqueness; the Lean theorem and its docstring give only existence.
- Fix: add the `∃!` version, which has the same hypotheses. It follows in 4 lines from `exists_isMinOn` and `existsUnique_isMinOn` (compiled). Package M needs it for `x*(t)`.
- Optional remark: in finite dimension, existence needs no positivity. If `A x p = f' x`, then `f` is constant along `ker (A x)` and `D + ker (A x) = D`. The phrase "where this is needed (existence …)" is therefore a convenience there. I checked this on paper, not in Lean.

**9. Theorem 5.2.2, "x⁺ ∈ dom f" (improvement)**
- For variant C, neither the statement nor the docstring gives `x⁺ ∈ D`. The needed inequality `M λ < 1 + ξ` is proved inside `intermediateNewton_apply_le` (`hlt`) but not exported. For variant A, `step_mem` gives the form `x - (1 + 0)⁻¹ • p`.
- Fix: add `newton_mem` (`x - p ∈ D`), `dampedNewton_mem` and `intermediateNewton_mem`.

## API for package M

**10. Missing lemmas (improvement)**
- a) (5.1.8), see finding 3.
- b) Membership lemmas for the three variants, see finding 9.
- c) A finite sum `∑ i ∈ s, f i` on `⋂ i ∈ s, D i` with one common constant `M`. The polyhedral barrier needs it; iterating `add` gives nested `∩` and `max`. The empty sum is the zero function on `univ`.
- d) `congr` for data that agree on `D` (`EqOn f g D`, etc.; compiled, about 15 lines). The `fderiv ℝ …` terms and the shapes `f x + (⟪a, x⟫ + α)`, `f' x + a` will not match M's `t • c + F' x`. Without `congr`, every adaptation needs `funext`/`simpa`.
- e) `∃ p, A y p = g` for all `y ∈ D` from coercivity at one point. The pair `exists_coercive` and `exists_apply_eq` is repeated in `existsUnique_isMinOn` and `exists_isScaledNewtonRun`.

**11. Namespace (improvement)**
- `IsSelfConcordantOn.exists_apply_eq` and `IsSelfConcordantOn.localNorm_step` have no `IsSelfConcordantOn` hypothesis, so dot notation does not work. `exists_isScaledNewtonRun` has to write the full name.
- Fix: move them to `ConvexAnalysis`, next to `localNorm`, stated for an operator `B`.

**12. `newton_two_stages` / `newton_complexity` (improvement)**
- The induction "all iterates stay in `D`" is written out twice.
- Fix: one lemma `IsScaledNewtonRun.mem` (`0 ≤ ξ k`, `M λ k < 1 + ξ k` ⇒ `x k ∈ D`), or add `∀ k, x k ∈ D` to the conclusion of `newton_two_stages`.

The one-step lemmas themselves fit M well: they apply to `t • c + F'` through `add_inner`, and `decrement_step_le` is generic in ξ. `IsScaledNewtonRun` does not fit path-following because its gradient is fixed. M's own run predicate is the right choice.

## Duplication

**13. `sq_apply_le_of_nonneg` (SymmetricTrilinear.lean; improvement)**
- It is Mathlib's `LinearMap.BilinForm.apply_sq_le_of_symm` (`Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean`).
- Compiled: `LinearMap.BilinForm.apply_sq_le_of_symm B hB0 ⟨hB⟩ u v` proves it.
- Fix: delete it, or reduce it to this line. `Mathlib.LinearAlgebra.SesquilinearForm.Basic` may have to be imported in that file.

**14. `abs_inner_le_localNorm_mul` (improvement)**
- It reproves Cauchy–Schwarz for `⟪A ·, ·⟫` through `hessianForm`. The library has `ConvexAnalysis.inner_map_sq_le_mul` (`LineSearchRates.lean:120`), already imported through `DampedNewton.lean`. Use that one.
- `hessianForm` is then needed only for `abs_inner_third_le` and could be inlined there, like `S`.
- For the next docking pass: `inner_map_sq_le_mul` itself could be derived from the Mathlib lemma.

`exists_mul_norm_sq_le_of_inner_pos` has no equivalent that I could find in the library. It belongs in a more basic file, near `isInvertible_of_mul_norm_sq_le_inner` in `Kantorovich.lean`.

## Examples

**15. `verify/NonVacuity.lean` (improvement)**
- The brief asked for an A/B/C step; there is a run of method B only. Theorem 5.2.2 (3) has a numeric condition plus a formula for ξ, so AGENTS.md suggests an example.
- Fix: one step of method C, e.g. for `x - log x` at `x = 1/2` (τ = 1/2, `1/2 + 1/4 + 1/8 ≤ 1`).
- Also useful: `neg_log_sub_of_le` with M > 0, since the present examples use M = 0 only.
- A blank line is missing before `end NonVacuity`.

## Checked and found correct

- **`IsSelfConcordantOn`:** faithful to Definition 5.1.1. The squared bound is equivalent for `M ≥ 0` and a positive semidefinite Hessian. Empty `D` is allowed and harmless, because every existence result takes a point of `D` or `D.Nonempty`.
- **Closedness equivalence:** true, also in Hilbert spaces. `f` is continuous on the open set `D`; extended by `+∞`, it is lower semicontinuous exactly when `f → ∞` at every frontier point. Theorem 5.1.3 is one direction, as stated.
- **Continuity:** continuity of the third derivative is indeed not used.
- **"Coercive at one point implies everywhere":** true and proved (`exists_hessian_le_mul`, `exists_coercive`).
- **Uniqueness counterexample:** `(x, y) ↦ x - log x` on `(0,∞) × ℝ` is right.
- **Independence of the dual norm from the choice of `p`:** true for symmetric `A`.
- **Theorem 5.1.14 without the boundary hypothesis:** correct, and it really is weaker than the book's.
- **Theorem 5.1.4:** the constant `√(1 + M²(β - f⋆))` agrees with the book, and so does the remark on `M = 0`.
- **Equation numbers, constants and directions**, compared with the source:
  - (5.1.9)–(5.1.11), (5.1.13)–(5.1.16), (5.1.21)–(5.1.24), (5.1.26)–(5.1.29);
  - (5.2.1)–(5.2.10);
  - Lemmas 5.1.2–5.1.5 and 5.2.1, Corollaries 5.1.2, 5.1.3 and 5.1.5;
  - Theorems 5.1.1, 5.1.2, 5.1.5–5.1.9, 5.1.12, 5.1.13, 5.1.15, 5.1.16, 5.2.1, 5.2.2;
  - Example 5.1.1 (1)–(4), (6).
- **Interpolation argument in `SymmetricTrilinear.lean`:** the angles `2s` and `s`, the weights `(1 + 2 cos(2s - 2πj/3))²/9` and the FINDINGS description as a convex combination agree with the formalized identity (first weight checked by hand; the sum 1 is proved in the file).
- **README rows:** correct apart from the Theorem 5.1.4 point in finding 3.
- **Mathlib search:** a grep found polarization only for linear maps and bilinear/quadratic forms, and no diagonal bound with constant 1 for symmetric multilinear forms.
- **Axioms:** `newton_complexity` and `existsUnique_isMinOn_of_no_line` use only the three standard ones.

**Not checked:** the statements about ReasBook's content (I compared them only with the package brief), the absence of open Mathlib PRs, and the full build or vacuity scan. No repository file was changed.
