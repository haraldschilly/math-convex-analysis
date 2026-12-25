### Summary

I reviewed commit `c9b10b43` (M18-L) across [SymmetricTrilinear.lean], [SelfConcordant.lean], [SelfConcordantNewton.lean], [verify/NonVacuity.lean], [FINDINGS.md], [README.md], and [ROADMAP.md].

**No wrong statement was found.** Every Lean definition and theorem statement is mathematically sound, faithful to Nesterov (2nd ed., 2018, Sections 5.1.3–5.1.5 and 5.2.1), and follows the repository's conventions (`module`, docstrings on all public declarations, lines ≤ 100 chars, inverse-free Hilbert-space API, bibliography entries present).

#### Adequacy of `IsSelfConcordantOn`
- **Closedness** (`tendsto_atTop : ∀ z ∈ frontier D, Tendsto f (𝓝[D] z) atTop`): Exact and adequate. For a continuous function on an open set `D`, tending to `∞` along `𝓝[D] z` at every `z ∈ frontier D` is equivalent in any topological space to closedness of all sublevel sets and of the epigraph of `f + ι_D` (Theorem 5.1.3). Allowing `D = ∅` is harmless and keeps closure rules (`add`, `comp_affine`, `neg_log_sub`) free of nonemptiness hypotheses.
- **Constant** (`0 ≤ M` and `⟪T x u u, u⟫² ≤ 4 M² ⟪A x u, u⟫³`): Faithful to Nesterov 2nd ed. Definition 5.1.1 (standard = `1`, quadratic = `0`) and mathematically equivalent to `|⟪T x u u, u⟫| ≤ 2 M ⟪A x u, u⟫^(3/2)` while avoiding `rpow`.
- **Third derivative** (`T : H → H →L[ℝ] H →L[ℝ] H` with `HasFDerivAt A (T x) x`, no continuity): Sound and genuinely weaker than `C³` (symmetry still holds via `second_derivative_symmetric_of_eventually`, and derivative-sign monotonicity replaces integration). Exposing `T` as a parameter introduces minor syntactic friction across closure rules, addressed in Finding 7.
- **Setting**: `[CompleteSpace H]` is required by Mathlib's `HasGradientAt`, and coercivity at one point is the right infinite-dimensional replacement for "no straight line" (Finding 2).

---

### Findings

1. **[misleading]** [SelfConcordantNewton.lean] (module docstring, `IsSelfConcordantOn.newton_two_stages`) and [ROADMAP.md] (M18-L): **Claim that Nesterov's threshold `β = 1/2` gives no bound on the number of steps of the second stage.**
   - `SelfConcordantNewton.lean` (lines 79–82) states: *"For `β = 1/2`, the threshold of [Nesterov, (5.2.9)][Nesterov], the second stage starts with `2 M λ < 1`, which gives no bound on the number of its steps; the theorems therefore have a threshold `β < 1/2` as a parameter of the method."* `ROADMAP.md` repeats: *"as Nesterov's `1/2` gives no bound on the number of steps of the second stage."*
   - **Justification:** This is only true of the crude recurrence `2 l (k + 1) ≤ (2 l k)²` used inside `newton_two_stages`, which throws away the `1 / (1 + l k)` and `l k / (1 + l k + l k²)` denominators. Using the sharper one-step bounds already proved in the same file, even `M λ ≤ 1/2` contracts uniformly below `1/2` in **one** step:
     - Damped step (`dampedNewton_decrement_le`): `t ↦ t² (1 + 1 / (1 + t))` is increasing on `[0, ∞)`, so `M λ ≤ 1/2` implies `M λ⁺ ≤ (1/4)(1 + 2/3) = 5/12`, hence `2 M λ⁺ ≤ 5/6 < 1`.
     - Intermediate step (`intermediateNewton_decrement_le`): `t ↦ t² (1 + t + t / (1 + t + t²))` is increasing on `[0, 1/2]`, so `M λ ≤ 1/2` implies `M λ⁺ ≤ (1/4)(3/2 + 2/7) = 25/56`, hence `2 M λ⁺ ≤ 25/28 < 1`.
     From `k₀ + 1` onward, `2 M λ (k₀ + 1 + j) ≤ (25/28)^(2^j)` (or `(5/6)^(2^j)` for damped steps alone), yielding an explicit universal complexity bound even for `β = 1/2`. The prose should attribute the degeneration at `β = 1/2` to the simplified recurrence `2 l⁺ ≤ (2 l)²` (or strengthen `newton_two_stages`/`newton_complexity` at `β = 1/2` using one step of the sharper bounds).

2. **[misleading]** [FINDINGS.md] (*Weaker hypotheses than in the source*, Nesterov Theorems 5.1.13, 5.1.16, 5.2.1, 5.2.2): **Inaccurate description of the hypotheses of Theorems 5.2.1 and 5.2.2, and of how coercivity compares to "no line" in Hilbert spaces.**
   - `FINDINGS.md` states for Theorems 5.1.13, 5.1.16, 5.2.1 and 5.2.2: *"The standing assumption that the domain contains no line is replaced by a coercive Hessian at one point of the domain; it is then coercive at every point."*
   - **Justification:**
     1. In [SelfConcordantNewton.lean], Theorems 5.2.1 (`scOmega_decrement_le`, `decrement_div_le_localNorm`, `localNorm_le_decrement_div`, `scOmega_dist_le`, `sub_le_scOmegaStar_dist`) and 5.2.2 (`newton_decrement_le`, `dampedNewton_decrement_le`, `intermediateNewton_decrement_le`) do **not** assume coercivity at all — they only assume a solution to `A x p = f' x` (and `A x⁺ q = f' x⁺`, or no Hessian equation for (5.2.5)). Thus they have even weaker hypotheses than `FINDINGS.md` indicates.
     2. In finite dimension, coercivity at one point is strictly weaker than "domain contains no line" (e.g., `x² + sin x` on `ℝ`). In an infinite-dimensional Hilbert space, however, "domain contains no line" does **not** imply coercivity, and Theorem 5.1.16 fails without coercivity: on `ℓ²`, `f(x) = -log(1 - ∑ n⁻² x_n²) - ∑ n⁻² x_n` on `D = {x | ∑ n⁻² x_n² < 1}` is standard self-concordant, bounded below (`|∑ n⁻² x_n| < π/√6`), with `A x ≻ 0` everywhere and `D` containing no line, yet `f'(x) = 0` requires `x_n = (1 - ∑ k⁻² x_k²)/2` constant and nonzero, which is not in `ℓ²`. `FINDINGS.md` should note that coercivity is strictly weaker in finite dimension and is the necessary strengthening of "no line" in infinite dimension.

3. **[misleading]** [FINDINGS.md] (Nesterov, Lemma 5.1.2): **Overstatement that "everything after" Theorem 5.1.7 rests on Lemma 5.1.2.**
   - `FINDINGS.md` states: *"the comparison of Hessians (Theorem 5.1.7) and everything after it rest on it."*
   - **Justification:** As [SelfConcordant.lean] itself accurately notes (*"It is used for the comparison of Hessians only, not for the inequalities along one direction"*), Theorems 5.1.8, 5.1.9, 5.1.12, 5.1.13 (`sub_scOmegaStar_le`, `exists_isMinOn`), 5.1.14, and 5.1.15 all come after Theorem 5.1.7 yet do not depend on Lemma 5.1.2 or Theorem 5.1.7. What rests on it is Theorem 5.1.7, Corollary 5.1.5 (`abs_inner_gradient_sub_le`), `exists_hessian_le_mul`/`exists_coercive`, `existsUnique_isMinOn`, the lower bound in (5.2.4), and Theorem 5.2.2.

4. **[improvement]** [SelfConcordantNewton.lean], `IsSelfConcordantOn.localNorm_le_of_forall_inner_nonpos` (Nesterov, Theorem 5.1.14): **Superfluous hypothesis `hM : 0 < M`, and `hh` is only needed along the ray `x + t • h` (`t ≥ 0`).**
   - **Justification:** Applying `sq_div_one_add_le_inner` (which does not require `0 < M`) to `x` and `x + t • h` (`t > 0`) gives
     `t * r² / (1 + t * M * r) ≤ -⟪f' x, h⟫_ℝ`, i.e., `t * (r² - M * r * (-⟪f' x, h⟫_ℝ)) ≤ -⟪f' x, h⟫_ℝ` for all `t > 0`.
     This forces `r * (r - M * (-⟪f' x, h⟫_ℝ)) ≤ 0`, hence `r ≤ M * (-⟪f' x, h⟫_ℝ)` for all `M ≥ 0` (including `M = 0`, where `r = 0`), with a shorter proof that avoids `scOmega`/`scOmegaStar`. Moreover, both the current proof and this proof only use `⟪f' y, h⟫_ℝ ≤ 0` at points `y = x + t • h ∈ D` with `t ≥ 0`, not on all of `D`.

5. **[improvement]** [SelfConcordant.lean], `IsSelfConcordantOn.localNorm_le_div_one_sub`, `IsSelfConcordantOn.inner_le_sq_div_one_sub`, `IsSelfConcordantOn.le_add_scOmegaStar`: **Superfluous hypothesis `hy : y ∈ D`.**
   - **Justification:** All three theorems assume `hx : x ∈ D`, `h1 : M * localNorm (A x) (y - x) < 1`, and `hy : y ∈ D`. By `mem_of_localNorm_lt`, `hx` and `h1` already imply `y ∈ D`, and later theorems in the same file (`hessian_comparison`, `dual_localNorm_le_div`, `mul_dual_localNorm_le`, `abs_inner_gradient_sub_le`) omit `hy`. `localNorm_le_div_one_sub` and `le_add_scOmegaStar` are not used in the proof of `mem_of_localNorm_lt`, and `inner_le_sq_div_one_sub` can be backed by a private helper before `mem_of_localNorm_lt`. Dropping `hy` makes the API uniform and eliminates redundant `hf.step_mem` / `hf.mem_of_localNorm_lt` arguments at call sites (such as `step_apply_le`).

6. **[improvement]** [SelfConcordantNewton.lean], `IsSelfConcordantOn.exists_isMinOn` and `IsSelfConcordantOn.exists_localNorm_le_of_le`: **Statements weaker than easily provable.**
   - `exists_isMinOn` (Nesterov, Theorem 5.1.13) already assumes coercivity of `A x`, which by `exists_coercive` and `eq_of_isMinOn` implies **uniqueness** of the minimizer (`∃! z, z ∈ D ∧ IsMinOn f D z`, matching Theorem 5.1.13 and `existsUnique_isMinOn`). Uniqueness from a small decrement is directly useful for the central path `x⋆(t)` in Section 5.3.
   - `exists_localNorm_le_of_le` assumes `hM : 0 < M`, whereas `exists_isMinOn` (lines 286–292) immediately shows it holds for `M = 0` as well via `hf.mono`.

7. **[improvement]** [SelfConcordant.lean]: **API gaps for the next package (Section 5.3: self-concordant barriers and path-following).**
   The core inverse-free design (`localNorm`, `abs_inner_le`, `newton_decrement_le`, `localNorm_le_decrement_div`, `dual_localNorm_le_div`, `localNorm_le_of_forall_inner_nonpos`) is well suited to Section 5.3, but three small additions will avoid friction:
   - **Finite sums (`IsSelfConcordantOn.sum`)**: M18-M requires the logarithmic barrier of a polyhedron `∑ i ∈ s, (-log (b i - ⟪a i, x⟫))` with `ν = m`. Only binary `add` is currently provided; adding a `Finset.sum` rule (using `isSelfConcordantOn_quadratic 0 0` for `∅` and `add` + `mono` for insertion) will cover polyhedra directly.
   - **Congruence and `T`-normalization (`IsSelfConcordantOn.congr`, `IsSelfConcordantOn.to_fderiv`)**: Because `f`, `f'`, `A`, `T` are explicit parameters, closure rules force awkward syntactic shapes (e.g., `fun x ↦ -log x + (⟪(1 : ℝ), x⟫_ℝ + 0)` in `verify/NonVacuity.lean`) and produce incompatible `T` expressions across `add`, `comp_affine`, and `neg_log_sub`, even though `T x = fderiv ℝ A x` on the open set `D`. A `congr` lemma (from `EqOn` on `D`) and `to_fderiv` will make central-path objectives `t * ⟪c, x⟫ + F x` and barrier sums much cleaner to state and compose.
   - **Dual-norm well-definedness (`localNorm_eq_of_apply_eq`) and `localNorm_sub_le`**: `SelfConcordantNewton.lean` (line 67) remarks that `‖p‖_x` for `A x p = g` does not depend on `p`, but no standalone lemma `(hA : (A : H →ₗ[ℝ] H).IsSymmetric) (hpq : A p = A q) : localNorm A p = localNorm A q` is provided. Both this and `localNorm_sub_le` (for the central-path gradient update `f'_{t_+}(x) = (1 + γ) f'_t(x) - γ F'(x)`) will be convenient in Section 5.3.

8. **[improvement]** [SelfConcordantNewton.lean], `IsSelfConcordantOn.newton_two_stages` and `IsSelfConcordantOn.newton_complexity`: **Pure Newton steps (`ξ k = 0`) excluded from the second stage, and `∀ k, x k ∈ D` not exposed.**
   - In the second stage (`M λ < β`), only damped and intermediate steps are permitted in `hξ`, even though `newton_decrement_le` already satisfies `2 M λ⁺ ≤ (2 M λ)²` whenever `β ≤ 1 - 1 / √2` (e.g., `β ≤ 1/4`, where `(1 - β)⁻² ≤ 16/9 < 2`).
   - `newton_two_stages` proves `∀ k, x k ∈ D` internally without exposing it in its conclusion, forcing `newton_complexity` to repeat the same induction.

9. **[improvement]** [SelfConcordant.lean] (`monotoneOn_scOmegaStar`) and [SelfConcordant.lean] (`isSelfConcordantOn_of_strongly_convex`): **Minor strengthenings.**
   - `monotoneOn_scOmegaStar` can be strengthened to `strictMonoOn_scOmegaStar : StrictMonoOn scOmegaStar (Ico 0 1)` (matching `strictMonoOn_scOmega`), since `τ / (1 - τ) > 0` on `(0, 1)`.
   - `isSelfConcordantOn_of_strongly_convex` assumes `∀ x, ‖T x‖ ≤ L`; taking `∀ x u, |⟪T x u u, u⟫_ℝ| ≤ L * ‖u‖ ^ 3` (which is mathematically equivalent by `abs_trilinear_le` and trivially implied by `‖T x‖ ≤ L`) avoids curried operator-norm boilerplate at call sites such as `verify/NonVacuity.lean` (lines 14322–14326).

---

### Statements Checked

#### [ConvexAnalysis/SymmetricTrilinear.lean]
- `abs_cubic_coeff_le`
- `sq_apply_le_of_nonneg`
- `abs_apply_le_of_abs_apply_self_le`
- `abs_trilinear_apply_apply_le`
- `abs_trilinear_le`

#### [ConvexAnalysis/SelfConcordant.lean]
- `localNorm`, `localNorm_nonneg`, `sq_localNorm`, `localNorm_zero`, `localNorm_smul`, `localNorm_neg`, `localNorm_sub_comm`
- `hessianForm`, `hessianForm_apply`, `abs_inner_le_localNorm_mul`, `localNorm_add_le`, `localNorm_le_mul_of_inner_le`, `localNorm_le_mul_of_apply_eq`
- `scOmega`, `scOmegaStar`, `scOmega_zero`, `scOmegaStar_zero`, `hasDerivAt_scOmega`, `hasDerivAt_scOmegaStar`, `sq_div_le_scOmega`, `sq_div_le_scOmega'`, `scOmega_nonneg`, `scOmega_pos`, `strictMonoOn_scOmega`, `scOmega_le_sq_div`, `sq_div_le_scOmegaStar`, `scOmegaStar_le_sq_div`, `scOmegaStar_nonneg`, `monotoneOn_scOmegaStar`, `mul_le_scOmega_add_scOmegaStar`, `scOmegaStar_div_one_add`, `scOmega_div_one_sub`, `isGreatest_scOmega`, `isGreatest_scOmegaStar`
- `IsSelfConcordantOn` (all 9 fields)
- `IsSelfConcordantOn.isSymmetric`, `third_apply_comm`, `hasDerivAt_inner_hessian`, `inner_third_comm`, `abs_inner_third_le`
- `IsSelfConcordantOn.localNorm_le_mul_one_add`, `localNorm_le_mul_add_smul`, `localNorm_add_smul_mul_le`, `div_one_add_le_localNorm`, `localNorm_le_div_one_sub`
- `IsSelfConcordantOn.sq_div_one_add_le_inner`, `inner_le_sq_div_one_sub`, `inner_sub_nonneg`, `apply_add_inner_le`, `add_scOmega_le`, `le_add_scOmegaStar`
- `IsSelfConcordantOn.add_mem_of_forall_le`, `mem_of_localNorm_lt`, `add_smul_mem_of_inner_eq_zero`, `inner_pos_of_forall_exists_notMem`, `inner_pos_of_isBounded`
- `IsSelfConcordantOn.hessian_comparison`, `dual_localNorm_le_div`, `mul_dual_localNorm_le`, `abs_inner_gradient_sub_le`, `exists_hessian_le_mul`, `exists_coercive`
- `IsSelfConcordantOn.mono`, `convexOn`, `of_hasDerivAt`, `const_mul`, `add`, `add_inner`, `add_quadratic`, `comp_affine`, `neg_log_sub`, `neg_log_sub_of_le`
- `isSelfConcordantOn_quadratic`, `isSelfConcordantOn_neg_log_sub_inner`, `isSelfConcordantOn_neg_log`, `isSelfConcordantOn_neg_log_sub_quadratic`, `isSelfConcordantOn_of_strongly_convex`

#### [ConvexAnalysis/SelfConcordantNewton.lean]
- `IsSelfConcordantOn.inner_eq_sq_localNorm`, `abs_inner_le`, `localNorm_step`, `step_mem`, `step_apply_le`, `dampedNewton_apply_le`
- `IsSelfConcordantOn.add_scOmega_dual_le`, `le_add_scOmegaStar_dual`, `sub_scOmegaStar_le`
- `IsSelfConcordantOn.isClosed_sublevel`, `exists_localNorm_le_of_le`, `exists_isMinOn`, `gradient_eq_zero`, `isMinOn_of_gradient_eq_zero`, `eq_of_isMinOn`, `exists_apply_eq`, `existsUnique_isMinOn`
- `exists_mul_norm_sq_le_of_inner_pos`, `IsSelfConcordantOn.existsUnique_isMinOn_of_no_line`, `localNorm_le_of_forall_inner_nonpos`
- `IsSelfConcordantOn.scOmega_decrement_le`, `decrement_div_le_localNorm`, `localNorm_le_decrement_div`, `scOmega_dist_le`, `sub_le_scOmegaStar_dist`
- `IsSelfConcordantOn.decrement_step_le`, `newton_decrement_le`, `dampedNewton_decrement_le`, `intermediateNewton_decrement_le`, `intermediateNewton_decrement_le'`, `intermediateNewton_apply_le`
- `IsScaledNewtonRun`, `IsSelfConcordantOn.exists_isScaledNewtonRun`, `IsSelfConcordantOn.newton_two_stages`, `IsSelfConcordantOn.newton_complexity`

#### [verify/NonVacuity.lean] and documentation
- `selfConcordant_sub_log` and the three `example`s (`exists_isMinOn`, `exists_isScaledNewtonRun` + `newton_complexity`, `isSelfConcordantOn_of_strongly_convex`)
- New entries in [FINDINGS.md], [README.md], and [ROADMAP.md] (item M18-L)
