# Findings

Formalizing a result means stating every hypothesis and checking every step. Along the way, the library has turned
up statements in the literature that are false as stated, gaps in published proofs, and results that hold under
weaker hypotheses than in their source. This page lists them, with links to the Lean statements in the API
documentation. Where a finding is written up in a note, the note is linked.

The page also explains why some statements of the library differ from the book they cite: an extra hypothesis
where the book's statement fails without it, a weaker one where the proof does not need the book's, a stricter
inequality where the boundary case is false. Each module docstring says how its statements relate to the cited
ones; the items below are the deviations that matter mathematically.

Most items are small, and some may be known to experts; we list what we checked, not a claim of priority.
A literature search (December 2026) for the false statements looked for errata, earlier editions, the original
sources and later uses; each entry says what it found. Entries on books that
[ReasBook](https://github.com/optpku/ReasBook), another Lean project, formalizes also say how its statement compares;
this rests on reading its statements on its version branches (`v4.30.0` where no other is named; 2026-12-26), not on
building them. Book numbers refer to the editions in `docs/references.bib`.

## Statements that are false as stated

- **Bolte–Pauwels 2021, Remark 3 (d), (e) and Theorem 9** (conservative set-valued fields, Math. Program. 188): the
  statements need local boundedness of the field.

  **Problem.** Definition 1 does not imply local boundedness, so Remark 3 (d) fails; Remark 3 (e) (the convex hull of
  a conservative field is conservative) and Theorem 9 (mini-batch stochastic gradient descent) are false without it.
  The semialgebraicity of the counterexample to Theorem 9, which the theorem requires, is checked on paper only.

  **Correct.** Potentials are still locally Lipschitz. The fix is to add local boundedness to Definition 1.

  **Lean:**
  [`not_isConservativeField_spikeField`](ConvexAnalysis/ConservativeField.lean#ConvexAnalysis.not_isConservativeField_spikeField),
  [`not_theorem9`](ConvexAnalysis/ConservativeFieldCounterexamples.lean#ConvexAnalysis.not_theorem9),
  [`IsCirculationPotential.locallyLipschitz`](ConvexAnalysis/CirculationField.lean#ConvexAnalysis.IsCirculationPotential.locallyLipschitz).

  **Note:** [aiXiv:2612.01069](https://aixiv.online/abs/2612.01069).

- **Bauschke–Combettes, Theorem 5.33 (iii)**: the distance `d_C (x n)` of a quasi-Fejér monotone sequence need not
  converge.

  **Problem.** Definition 5.32 lets the errors depend on the point of `C`, and the proof takes an infimum over `C` as
  if they did not. Counterexample: `x k = (-1)^k e k` for an orthonormal sequence `e`, even for a closed convex `C`.

  **Correct.** With errors independent of the point, or in finite dimension, the statement holds.

  **Scope.** The book's own application (the inexact Krasnosel'skiĭ–Mann iteration) is not affected.

  **Literature.** The section is new in the 2nd edition. Combettes' original (Quasi-Fejérian analysis, 2001,
  Propositions 3.3, 3.5, 3.6) claims the convergence of the distance only for errors independent of the point (his
  Types I and II; the book's definition is his Type III), and Combettes–Vũ (2013) use the infimum argument only for
  "stationarily" quasi-Fejér sequences. Arakcheev–Bauschke ([arXiv:2512.17039](https://arxiv.org/abs/2512.17039),
  Example 3.19 with Corollary 7.7) give, without saying so, a counterexample for a convex set that is not closed. We
  found no erratum and no remark on 5.33 (iii). ReasBook formalizes Definition 5.32 as printed, but Theorem 5.33 for
  errors independent of the point (`UniformQuasiFejerMonotone`), so (iii) in a corrected form; its comments do not
  mention the change, and we found no counterexample there.

  **Lean:**
  [`quasiFejerMonotone_neg_one_pow_smul_closure_convexHull`](ConvexAnalysis/QuasiFejer.lean#ConvexAnalysis.quasiFejerMonotone_neg_one_pow_smul_closure_convexHull),
  [`inexactKrasnoselskiiMann_tendsto_infDist`](ConvexAnalysis/QuasiFejer.lean#ConvexAnalysis.inexactKrasnoselskiiMann_tendsto_infDist).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Bauschke–Combettes, Proposition 6.19 (iv)** (`D = L(C)` and `span D` closed imply `0 ∈ sri (D − L(C))`): the
  statement is false.

  **Problem.** The proof uses `span (D − D) = span D`, which fails unless `0` lies in the affine hull of `D`. For a
  discontinuous linear functional `φ` (one exists on every infinite-dimensional normed space), the hyperplane `D = {φ
  = 1}` is convex and nonempty with `span D = H`, but `D − D = ker φ` is a dense proper subspace, so `0 ∉ sri (D −
  D)`.

  **Correct.** The sharp condition: for nonempty convex `D`, `0 ∈ sri (D − D)` iff `span (D − D)` is closed (for `C =
  ∅` the statement fails trivially); in finite dimension nothing changes.

  **Scope.** The error does not propagate: the book never cites (iv), and Proposition 15.24, which lists the
  conditions of Proposition 6.19 for domains, has no analogue of it.

  **Literature.** No erratum or remark found; the sharp condition is close to known descriptions of the strong
  quasi-relative interior (Zălinescu, *Convex Analysis in General Vector Spaces*, 2002). ReasBook formalizes (iv) with
  the hypothesis that `span (D − D)` is closed, the corrected form, and its docstring says that the closedness needed
  is made explicit; we found no counterexample there.

  **Lean:**
  [`zero_notMem_strongRelativeInterior_sub_of_not_continuous`](ConvexAnalysis/GeneralizedInteriors.lean#ConvexAnalysis.zero_notMem_strongRelativeInterior_sub_of_not_continuous),
  [`exists_not_continuous_of_not_finiteDimensional`](ConvexAnalysis/GeneralizedInteriors.lean#ConvexAnalysis.exists_not_continuous_of_not_finiteDimensional),
  [`Convex.zero_mem_strongRelativeInterior_sub_self_iff`](ConvexAnalysis/GeneralizedInteriors.lean#ConvexAnalysis.Convex.zero_mem_strongRelativeInterior_sub_self_iff),
  [`zero_mem_strongRelativeInterior_image_sub_image`](ConvexAnalysis/GeneralizedInteriors.lean#ConvexAnalysis.zero_mem_strongRelativeInterior_image_sub_image).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Nocedal–Wright, Theorem 3.6**, at `c₁ = 1/2`: the unit step need not eventually satisfy the sufficient decrease
  condition.

  **Problem.** For `f x = x²/2 - x⁴/4` and Newton's step `p` at `x ∈ (0, 1/2]`, `f (x + p) - f x - f' x p / 2 = -p³
  (x + p/4) > 0`. Newton's method from `x₀ = 1/2` with the steps that halve the iterates satisfies the strong Wolfe
  conditions with `c₁ = 1/2`, `c₂ = 5/8` and NW's condition (3.35), yet the unit step is never admissible.

  **Correct.** The theorem holds for `c₁ < 1/2`, under weaker hypotheses (a derivative of the gradient at `x⋆` only).

  **Literature.** The source NW name, Dennis–Moré (SIAM Review 1977, Theorem 6.4), assumes `α < 1/2`, and
  Moré–Sorensen (Newton's method, 1984) remark that `μ < 1/2` is needed; the slip is the book's. It is in no errata
  list, and we found no published counterexample at `c₁ = 1/2`.

  **Lean:**
  [`strongWolfeConditions_halving_and_not_armijoCondition_one`](ConvexAnalysis/NewtonLineSearch.lean#ConvexAnalysis.strongWolfeConditions_halving_and_not_armijoCondition_one),
  [`eventually_armijoCondition_one`](ConvexAnalysis/NewtonLineSearch.lean#ConvexAnalysis.eventually_armijoCondition_one).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Nocedal–Wright, Theorem 6.1** (SR1 on a strongly convex quadratic terminates in at most `n` steps, provided `(s
  k - H k y k)ᵀ y k ≠ 0` for all `k`): the hypothesis is vacuous, both literally and for the iterations performed.

  **Problem.** At the first `k ≤ n` at which `s k` lies in the span of the earlier steps the hereditary property gives
  `H k y k = s k`; and a unit step from `∇f k ≠ 0` to the solution has `s k = H k y k`, so the condition for all `k`
  with `∇f k ≠ 0` forces `∇f 0 = 0`. Only the reading "for the updates whose result is used" (`∇f (k + 1) ≠ 0`) is
  satisfiable, and under it the bound `n` is false: for `x² / 2` on `ℝ` from `x₀ = 1` and `H₀ = 1/2`, the first step
  gives `x₁ = 1/2` (denominator `1/8`) and the second `x₂ = 0`. With NW's convention that the update is skipped when
  `s k = H k y k`, the proof uses the nonsingularity of `H k`, which "any symmetric starting matrix" does not give and
  the update need not preserve, even from a positive definite `H₀`: for `‖x‖² / 2` on `ℝ²` from `x₀ = (1, 1)` with `H₀
  = diag (3/5, 6/5)`, the first update (denominator `-18/125`) gives a singular `H₁` with `H₁ x₁ = 0`, and the method
  stalls at `x₁ = (2/5, -1/5)`.

  **Correct.** Under the reading "for the updates whose result is used" `n + 1` steps suffice, for every symmetric `A`
  and without nonsingularity, as NW's own proof says: "the step taken at `x_n` is the Newton step, and so the next
  iterate `x_{n+1}` will be the solution, and the algorithm terminates". With NW's convention that the update is
  skipped, `n + 1` steps suffice if `H₀, …, H_n` are injective.

  **Lean:**
  [`sr1_not_forall_inner_ne_zero`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.sr1_not_forall_inner_ne_zero),
  [`sr1_eq_zero_of_inner_ne_zero`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.sr1_eq_zero_of_inner_ne_zero),
  [`sr1_iterate_one_eq_half_and_iterate_two_eq_zero`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.sr1_iterate_one_eq_half_and_iterate_two_eq_zero),
  [`sr1_quadratic_termination_of_inner_ne_zero`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.sr1_quadratic_termination_of_inner_ne_zero),
  [`sr1_iterate_succ_eq_and_inner_eq`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.sr1_iterate_succ_eq_and_inner_eq),
  [`sr1_quadratic_termination`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.sr1_quadratic_termination).
  Note: [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Nocedal–Wright, Theorem 6.6** (superlinear convergence of BFGS): the last line of the proof needs unit steps, "the
  unit step length `α_k = 1` will satisfy the Wolfe conditions near the solution", but the theorem is stated for the
  iterates of Algorithm 6.1, whose line search returns any Wolfe step with `0 < c₁ < c₂ < 1`.

  **Problem.** For `f x = x²` on `ℝ` with `B k = 2`, `p k = -x k` and `α k = 1/2`, the iterates `2⁻ᵏ` form a BFGS run
  with Wolfe steps (for `(c₁, c₂) = (1/4, 1/2)` and `(3/4, 7/8)`) that satisfies all hypotheses, including (6.52), and
  converges only linearly. Trying the unit step first, as NW recommend for implementations, does not help for `c₁ >
  1/2`: on `x²` every Armijo step satisfies `|x + α p| ≥ (2 c₁ - 1) |x|`, so no line search converges superlinearly.
  The statement also needs `∇²f (x⋆)` positive definite (the proof uses `G⋆^(-1/2)`), which "minimizer" does not give,
  even with unit steps: `f x = x⁴` satisfies Assumption 6.2 with `L = 12` on `[-1, 1]`, and BFGS in one dimension is
  the secant method for `4 x³`; with `r³ + r² = 1` (`r ≈ 0.755`), `x₀ = 1` and `B₀ = 4 / (1 - r)`, it gives `x k = rᵏ`
  and `B (k + 1) = 4 r²ᵏ (r² + r + 1)`, the unit steps are Wolfe steps for `(c₁, c₂) = (1/4, 9/10)`, (6.52) holds, and
  the convergence is only linear.

  **Correct.** The theorem holds for line searches that take the unit step when it is a Wolfe step and `c₁ < 1/2`, and
  for `∇²f (x⋆)` positive definite.

  **Scope.** The proof uses (6.52) only through the first term `M̃ k - ln m̃ k - 1` of (6.53), which is quadratic in
  the secant error, so its core needs only square-summable relative secant errors; since superlinear convergence
  implies (6.52), this covers no further runs of the theorem.

  **Lean:**
  [`not_forall_bfgs_isLittleO_sub_of_wolfeConditions`](ConvexAnalysis/QuasiNewtonSuperlinear.lean#ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_wolfeConditions),
  [`not_forall_bfgs_isLittleO_sub_of_half_lt`](ConvexAnalysis/QuasiNewtonSuperlinear.lean#ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_half_lt),
  [`not_isLittleO_of_armijoCondition_sq`](ConvexAnalysis/QuasiNewtonSuperlinear.lean#ConvexAnalysis.not_isLittleO_of_armijoCondition_sq),
  [`not_forall_bfgs_isLittleO_sub_of_quartic`](ConvexAnalysis/QuasiNewtonSuperlinear.lean#ConvexAnalysis.not_forall_bfgs_isLittleO_sub_of_quartic),
  [`bfgs_isLittleO_sub`](ConvexAnalysis/QuasiNewtonSuperlinear.lean#ConvexAnalysis.bfgs_isLittleO_sub),
  [`bfgs_isLittleO_of_summable_sq`](ConvexAnalysis/QuasiNewtonSuperlinear.lean#ConvexAnalysis.bfgs_isLittleO_of_summable_sq).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Nocedal–Wright, the remark after Theorem 18.2** (the `ℓ₁` merit function along the SQP step), a parenthetical
  remark that is imprecise.

  **Printed.** After (18.32), `μ > ‖λ_{k+1}‖∞`, NW write that the positive definiteness of `∇²ₓₓL k` "can be relaxed;
  we need only the reduced Hessian `Z kᵀ ∇²ₓₓL k Z k` to be positive definite".

  **Problem.** Read literally, with (18.32), this is false at infeasible iterates, also under LICQ and for a symmetric
  Hessian: on `ℝ²`, for `min y₂² - y₁²` subject to `y₁ = 0` at `x = (1, 0)`, the SQP step is `p = (-1, 0)` with
  `λ_{k+1} = 0`, the reduced Hessian is `2 > 0`, `μ = 1`, and `φ₁(x + t p; 1) = φ₁(x; 1) + t (1 - t)` is larger than
  `φ₁(x; 1)` for `t ∈ (0, 1)`. At `x = (δ, 0)`, `δ > 0`, the derivative along the step is `2 δ² - μ δ`, positive for
  `μ < 2 δ = 2 ‖c k‖`: the failure occurs arbitrarily close to the solution when the margin `μ - ‖λ_{k+1}‖∞` is small.

  **Correct.** The statement is true when the margin exceeds a multiple of `‖c k‖₁` (with `⟪B w, w⟫ ≥ m ‖w‖²` on the
  null space and `‖B‖ ≤ β`, the range-space part of the step contributes at most `(β²/m + β) κ² ‖c k‖₁²`), so a fixed
  margin suffices near feasibility; this is presumably the "more detailed analysis" NW have in mind, and their next
  sentence speaks of satisfying (18.32) "with some margin".

  **Scope.** Theorem 18.2 itself is correct.

  **Lean:**
  [`not_forall_l1Penalty_lt_of_reducedHessian`](ConvexAnalysis/SQP.lean#ConvexAnalysis.not_forall_l1Penalty_lt_of_reducedHessian),
  [`sqp_reflHessian`](ConvexAnalysis/SQP.lean#ConvexAnalysis.sqp_reflHessian),
  [`exists_inner_sub_mul_sum_abs_neg`](ConvexAnalysis/SQP.lean#ConvexAnalysis.exists_inner_sub_mul_sum_abs_neg),
  [`inner_sub_mul_sum_abs_neg_of_kktMatrix_of_eq_zero`](ConvexAnalysis/SQP.lean#ConvexAnalysis.inner_sub_mul_sum_abs_neg_of_kktMatrix_of_eq_zero).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Horst–Tuy, Theorem I.1**, as literally stated (a concave `f : D → ℝ` on a compact convex `D` attains its minimum
  at an extreme point): the statement fails.

  **Problem.** On the closed unit disk, `f = 0` inside and `f (e^{iθ}) = -θ/2π` on the boundary is concave without a
  minimum (Lean: `f = 0` inside and at `1`, `-(re z + 1)` elsewhere on the circle).

  **Correct.** The proof uses concavity on all of `ℝⁿ`, hence continuity; lower semicontinuity suffices, in any
  Hausdorff locally convex space.

  **Literature.** Known: Bauer's minimum principle assumes semicontinuity, and Rockafellar ([R, Section 32], pp.
  345–346) shows by an example that the statement fails without it, even for upper semicontinuous `f`; the entry
  concerns only HT's literal statement.

  **Lean:**
  [`exists_concaveOn_closedBall_forall_not_isMinOn`](ConvexAnalysis/ConcaveMinimization.lean#ConvexAnalysis.exists_concaveOn_closedBall_forall_not_isMinOn),
  [`ConcaveOn.exists_mem_extremePoints_isMinOn`](ConvexAnalysis/ConcaveMinimization.lean#ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Horst–Tuy, Proposition VII.11** (the `D`-bisection of the exact simplicial algorithm, Section VII.3.1): the
  claimed increase of `ρ(M)` can fail.

  **Printed.** For a simplex `M` that is not trivial with respect to the constraints `gᵢ (x) ≥ 0`, with test index `s`
  (the first constraint that changes sign on the vertices), HT define `ρ(M) = s + #{j | g_s(uʲ) = 0}` and claim that
  both simplices `M_v` of the `D`-bisection at the zero `v` of `g_s` on an edge satisfy `ρ(M_v) > ρ(M)` when they are
  nontrivial.

  **Problem.** The proof treats only the case in which the test index stays `s`. When it grows, the number of zeros
  can drop by more: in `ℝ³₊`, the simplex with vertices `(2, 1, 1)`, `(0, 1, 1)`, `(1, 2, 1)`, `(1, 1, 2)` and the
  constraints `x₁ ≥ 1`, `x₂ ≤ 3/2`, `x₁ ≤ 10`, `x₃ ≤ 10` has `s = 1` with two zeros, `ρ(M) = 3`, and the bisection at
  `v = (1, 1, 1)` gives two nontrivial simplices with test index `2` and no zero, `ρ(M_v) = 2`.

  **Correct.** Corollaries VII.6 and VII.7 (every chain of `D`-bisections is finite; every simplex is covered by
  finitely many trivial ones) remain true: the pair (test index, number of zeros) increases lexicographically, and at
  most `r - 2` of the `r` vertices are zeros of the test constraint, so `(r - 1) s + #zeros` increases and a chain has
  at most `(r - 1) m` steps (HT's argument, with `ρ(M) ≤ m + r`, would give `m + r`). The bound `(r - 1) m` is
  attained: in `ℝ²`, for the constraints `2⁻⁽ⁱ⁺¹⁾ - x₁ - x₂ ≥ 0`, `i = 0, …, 3`, the triangles `0`, `(a, 0)`, `(0, b)`
  with `(a, b)` running through `(1, 1)`, `(1/2, 1)`, `(1/2, 1/2)`, …, `(1/16, 1/16)` form a chain of `8 > m + r = 7`
  `D`-bisections.

  **Literature.** Found here (December 2026). A brief search found no erratum and no later discussion; HT follow
  Tuy–Horst (Math. Program. 41, 1988), of which only the abstract was available, and the idea goes back to Ban (1983,
  1986), not consulted.

  **Lean:**
  [`exists_htPotential_lt`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.exists_htPotential_lt),
  [`IsDBisection.lt_or_eq_and_lt`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.IsDBisection.lt_or_eq_and_lt),
  [`length_le_of_isDBisection`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.length_le_of_isDBisection),
  [`exists_dBisection_chain`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.exists_dBisection_chain),
  [`exists_finset_isTrivial`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.exists_finset_isTrivial).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 3).

- **Nesterov, Theorem 1.3.4** (the barrier function method: the optimal values `Ψ*_k` of the auxiliary problems
  `min_{F₀} f₀ + F / t_k` tend to the optimal value `f*` of the problem, for a barrier `F` bounded below on `F₀ = Q ∩
  int F` under the Slater condition): the optimal values need not tend to `f*`.

  **Problem.** The proof's step `lim sup Ψ*_k ≤ f*` needs `inf_{F₀} f₀ ≤ f*`, which fails when the solutions are not
  in the closure of `F₀`. For `f₀ x = -x` and `f₁ x = x (x + 1) (x - 1)² ≤ 0` on `Q = ℝ`, the feasible set is `[-1, 0]
  ∪ {1}`, `f* = -1` at the isolated point `1`, `F₀ = (-1, 0)`, the logarithmic barrier `-log (-f₁)` is nonnegative on
  `F₀`, the auxiliary minima are attained, and `Ψ*_k → inf_{F₀} f₀ = 0`. Moreover, the Slater condition (1.3.11) asks
  for `x̄ ∈ ℝⁿ`, not `x̄ ∈ Q`, so `F₀` may even be empty, while the scheme starts at `x₀ ∈ F₀`.

  **Correct.** In general `Ψ*_k → inf_{F₀} f₀` (for `f₀` bounded below on `F₀`), which is `f*` when the feasible set
  lies in the closure of `F₀`, as it does for convex `Q` and `f_j` with `F₀` nonempty; then cluster points of the
  auxiliary minimizers are global solutions.

  **Literature.** ReasBook's formalization of the book states the theorem with the optimal value on `F₀`. The closure
  condition is classical in the barrier literature (Fiacco–McCormick; Forsgren–Gill–Wright, SIAM Review 2002, Section
  3.3, with an isolated feasible minimizer as here); it is missing from Nesterov's statement only.

  **Lean:**
  [`not_tendsto_iInf_nesterovBarrier`](ConvexAnalysis/BarrierMethods.lean#ConvexAnalysis.not_tendsto_iInf_nesterovBarrier),
  [`tendsto_iInf_add_div`](ConvexAnalysis/BarrierMethods.lean#ConvexAnalysis.tendsto_iInf_add_div),
  [`tendsto_iInf_add_div_of_subset_closure`](ConvexAnalysis/BarrierMethods.lean#ConvexAnalysis.tendsto_iInf_add_div_of_subset_closure),
  [`isMinOn_of_mapClusterPt_barrier`](ConvexAnalysis/BarrierMethods.lean#ConvexAnalysis.isMinOn_of_mapClusterPt_barrier),
  [`inter_subset_closure_inter_interior`](ConvexAnalysis/BarrierMethods.lean#ConvexAnalysis.inter_subset_closure_inter_interior).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Neumaier, Lemma 4.5.6 (ii)** (the Schur complement `Σ(A) = A' - a' α⁻¹ aᵀ` in interval Gauss elimination): the
  claimed equality can fail on the diagonal.

  **Printed.** "if `⟨A⟩ = A̲` then `⟨Σ(A)⟩ = Σ(A̲)`", for every `A ∈ IRⁿˣⁿ` with `n > 1`.

  **Problem.** The proof says that the argument for (i) "holds with equality". Off the diagonal it does, but the
  diagonal entries `⟨Σ(A)⟩ᵢᵢ = mig Σ(A)ᵢᵢ` are never negative, while those of `Σ(A̲)` can be: the thin matrix `A = (1,
  -1; -1, 1/2)` has `⟨A⟩ = A = A̲` and `0 ∉ A₁₁`, but `Σ(A) = -1/2` and `⟨Σ(A)⟩ = 1/2`. (The statement also omits `0 ∉
  A₁₁`, which (i) has and without which `Σ(A)` is not defined.) A charitable reading takes the lemma in the context of
  the sentence before it, "We now show that every H-matrix has a triangular decomposition"; but (i) and (iii) state
  their own hypotheses, so (ii) reads as a claim for all `A`.

  **Correct.** If `0 ∉ A₁₁` and `⟨A⟩ = A̲`, then `⟨Σ(A)⟩ = Σ(A̲)` holds iff the diagonal of `Σ(A̲)` is nonnegative, in
  particular for H-matrices.

  **Scope.** Neumaier uses (ii) only there: the proof of (iv) cites it for the thin M-matrix `⟨A⟩`, and the equality
  clause of Alefeld's Theorem 4.5.7 concerns H-matrices; no other result is affected.

  **Lean:**
  [`comparison_schur_ne_fin_two`](ConvexAnalysis/IntervalGaussElimination.lean#ConvexAnalysis.IntervalArith.comparison_schur_ne_fin_two),
  [`comparison_schur_eq_iff`](ConvexAnalysis/IntervalGaussElimination.lean#ConvexAnalysis.IntervalArith.comparison_schur_eq_iff),
  [`IsHMatrix.comparison_schur_eq`](ConvexAnalysis/IntervalGaussElimination.lean#ConvexAnalysis.IntervalArith.IsHMatrix.comparison_schur_eq).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Neumaier, Corollary 4.4.7** (Krawczyk's first iterate and the fixed point inverse): as printed, both parts are
  false.

  **Printed.** "Let `A ∈ IRⁿˣⁿ`, `C ∈ Rⁿˣⁿ`. (i) If `A` is an H-matrix then `Cb + (I - CA)x ⊆ x` implies `Aᶠb ⊆ x`.
  (ii) If `Cb + (I - CA)x ⊆ int(x)` then `A` is an H-matrix and `Aᶠb ⊆ int(x)`."

  **Problem.** (i): for `C = 0` the hypothesis `x ⊆ x` holds for every box; `A = 1`, `b = 1`, `x = [-1, 0]` gives
  `Aᶠb = 1 ⊄ x`. (ii): the thin `A = (1, 2; 2, 1)` is not an H-matrix, but `C = A⁻¹` gives `CA = I`, and for
  `b = (1, 1)`, `x = [0, 1]²` the iterate `Cb = (1/3, 1/3)` lies in `int(x)`. The proof cites Theorems 4.3.5 and 4.4.5
  for the Krawczyk iterate, which concern `CA` and `Cb`; presumably `(CA)ᶠ(Cb)` and "`CA` is an H-matrix" are meant.

  **Literature.** Found here (December 2026).

  **Lean:**
  [`not_forall_fixedPointInv_le_of_krawczyk`](ConvexAnalysis/IntervalGaussSeidel.lean#ConvexAnalysis.IntervalArith.not_forall_fixedPointInv_le_of_krawczyk),
  [`not_forall_isHMatrix_of_krawczyk_lt`](ConvexAnalysis/IntervalGaussSeidel.lean#ConvexAnalysis.IntervalArith.not_forall_isHMatrix_of_krawczyk_lt).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 2, among the slips).

- **Neumaier, Theorem 4.5.12** (preconditioned interval Gauss elimination): the upper bound fails.

  **Printed.** "If `CA` is strictly diagonally dominant, i.e. `max_i ∑_{k≠i} |CA|ᵢₖ / ⟨CA⟩ᵢᵢ ≤ β < 1`, then `‖rad Aᴴb‖
  ≤ ‖rad (CA)ᴳ(Cb)‖ ≤ (1+β)/(1-β) ‖rad Aᴴb‖`."

  **Problem.** The upper bound fails for `C = I`, `A = ([2, 3], 1; 1, 2)`, `b = (1, 2)`: `β = 1/2`, the solution set
  is the single point `(0, 1)`, so `rad Aᴴb = 0`, but Gauss elimination gives `Aᴳb = ([-1/18, 1/20], [9/10, 10/9])`
  (checked in exact rational arithmetic). The counterexample satisfies all hypotheses (`CA` is an H-matrix, strictly
  diagonally dominant, `C` invertible). The proof replaces `CA` by `B` with `Bᵢᵢ = (CA)ᵢᵢ`, `Bᵢₖ = [-1, 1](CA)ᵢₖ`, so
  that Theorem 4.5.11 (which needs a diagonal midpoint) applies, and then cites Theorem 4.4.9; but 4.4.9 for `B`
  bounds `Bᶠ(Cb)` by the hull of `Σ(B, Cb)`, which is fat here, not by `Aᴴb`.

  **Correct.** The statement holds if, in addition, the midpoint of `CA` is diagonal (then 4.5.11 applies to `CA`
  itself). The theorem's "in particular" clause, `C = Ǎ⁻¹` with `‖|Ǎ⁻¹| rad(A)‖∞ ≤ β < 1` (24), is correct as printed:
  there `mid(CA) = I`, and (24) gives the hypothesis with the same `β`; preconditioned with `Ǎ⁻¹`, the counterexample
  gives a thin `(CA)ᴳ(Cb)`.

  **Scope.** Theorem 4.5.13 uses the same passage to `B` but survives it, since Theorem 4.4.11, applied to `B`,
  involves only `rad(Cb)` and `‖B - I‖ = ‖CA - I‖`. For the counterexample the fixed point inverse `Aᶠb` is thin, as
  Theorem 4.4.9 says; only the Gauss inverse overestimates.

  **Literature.** Found here (December 2026); a literature search (Neumaier's publication page and errata, works
  citing the book on preconditioned interval Gauss elimination) found no correction; Mayer's 2017 book was not
  consulted.

  **Lean:**
  [`not_forall_rad_gaussInv_le`](ConvexAnalysis/IntervalGaussSeidel.lean#ConvexAnalysis.IntervalArith.not_forall_rad_gaussInv_le),
  [`gaussInv_counterexample`](ConvexAnalysis/IntervalGaussSeidel.lean#ConvexAnalysis.IntervalArith.gaussInv_counterexample),
  [`hull_counterexample_le`](ConvexAnalysis/IntervalGaussSeidel.lean#ConvexAnalysis.IntervalArith.hull_counterexample_le),
  [`rad_gaussInv_le_of_mid_eq_zero`](ConvexAnalysis/IntervalGaussSeidel.lean#ConvexAnalysis.IntervalArith.rad_gaussInv_le_of_mid_eq_zero),
  [`rad_gaussInv_le_of_inv_mid`](ConvexAnalysis/IntervalGaussSeidel.lean#ConvexAnalysis.IntervalArith.rad_gaussInv_le_of_inv_mid),
  [`IsHMatrix.gaussInv_le_fixedPointInv`](ConvexAnalysis/IntervalGaussSeidel.lean#ConvexAnalysis.IntervalArith.IsHMatrix.gaussInv_le_fixedPointInv).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 2).

- **Horst–Tuy, Proposition IX.4** (an infimum `f (x) = inf_(y ∈ J) (r(y) x + s(y))` of affine functions is bounded
  below on the halfline from `x⁰` in the direction `u` if and only if `inf_y r(y) u ≥ 0`, p. 463): the statement needs
  a hypothesis on the point `x⁰`.

  **Problem.** The point `x⁰ ∈ ℝⁿ` is arbitrary, but the statement needs `f (x⁰) > -∞`. For the bilinear program `min
  x y - y` over `x, y ≥ 0`, `f (x) = inf_(y ≥ 0) (x - 1) y`, every slope in the direction `u = 1` is nonnegative, and
  `f (0) = -∞`. The proof uses `f (x⁰)` as a lower bound. The context does not assume a finite `f`: it allows
  unbounded `X` and `Y` and `f` with a domain `dom f` (pp. 449, 462).

  **Scope.** This matters in Algorithm IX.4 (Thieu's outer approximation, for unbounded `X`, `Y`), which tests
  boundedness by these slopes only: in the example Step 2a accepts `x¹ = 0` as a global solution and says that the
  linear program over `Y` "must be solvable", while the bilinear program is unbounded below (also for `X = [0, 5]`,
  with only `Y` unbounded). Checking that the minimum over `Y` is finite repairs it.

  **Literature.** A web search found no erratum or remark; the source, T. V. Thieu (Math. Program. 41, 1988), was not
  available to us.

  **Lean:**
  [`forall_le_add_smul_iff`](ConvexAnalysis/SpecialConcaveProblems.lean#ConvexAnalysis.forall_le_add_smul_iff),
  [`not_bddBelow_and_forall_nonneg`](ConvexAnalysis/SpecialConcaveProblems.lean#ConvexAnalysis.not_bddBelow_and_forall_nonneg).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).

- **Gonzaga–Karas–Vanti, Lemmas 3.3 and 4.6** (*A globally convergent filter method for nonlinear programming*, SIAM
  J. Optim. 14, 2004; numbering and text of the authors' preprint at Optimization Online, revised April 2003; the
  journal version was not available to us): the lower bound of the claimed estimate fails, and for some norms the
  upper bound too.

  **Printed.** For `z` in the compact set `X` and `z + d` in the linearized set `L(z)`, Lemma 3.3 claims `|h (z + d) -
  h z| = O(‖d‖²)`, where `h` is a norm of the vector of constraint violations.

  **Problem.** The lower bound fails, also for small `d` and `z + d ∈ X`: for the constraint `y ≥ 0` on `ℝ` and `z =
  -1`, the step `d = t ∈ [0, 1]` lies in `L(z)` and `h (z + d) - h z = -t`, a decrease of first order. Lemma 4.6, for
  the simplified tangential step (`= h x O(‖d‖) + O(‖d‖²)`), fails in the same way: `z = x = -t`, `d = t`. For an
  arbitrary norm, which (1.2) of the paper allows, the upper bound fails as well: `|a| + 2 |a - b|` for the violations
  of `y₀ ≥ 0`, `y₁ ≥ 0` on `ℝ²`.

  **Correct.** The upper bound `h (z + d) ≤ h z + O(‖d‖²)` is proved here for the `ℓ₁` norm, for `z` and `z + d` in a
  convex set on which the gradients of the constraints are Lipschitz; the argument works for every monotone norm (not
  formalized).

  **Scope.** The convergence proofs use only the upper bounds, so for the `ℓ₁` norm the convergence theorems hold, as
  proved here (not for the simplified step, which is not formalized); for norms that are not monotone we did not
  examine them.

  **Literature.** Brief web searches found no erratum; later papers on the method were not checked.

  **Lean:**
  [`not_exists_abs_l1Infeasibility_sub_le`](ConvexAnalysis/TrustRegionFilter.lean#ConvexAnalysis.not_exists_abs_l1Infeasibility_sub_le),
  [`not_exists_abs_l1Infeasibility_sub_le_mul_add`](ConvexAnalysis/TrustRegionFilter.lean#ConvexAnalysis.not_exists_abs_l1Infeasibility_sub_le_mul_add),
  [`exists_norm_not_violation_le_add_sq`](ConvexAnalysis/TrustRegionFilter.lean#ConvexAnalysis.exists_norm_not_violation_le_add_sq),
  [`l1Infeasibility_le_add_mul_sq_of_mem_linearizedSet`](ConvexAnalysis/TrustRegionFilter.lean#ConvexAnalysis.l1Infeasibility_le_add_mul_sq_of_mem_linearizedSet).

- **Nesterov, Theorem 3.2.11** (*Lectures on Convex Optimization*, 2nd ed., p. 223; the rate of the ellipsoid method
  on `Q ⊆ B(y₀, R)`): the printed bound can fail, and a corrected form holds.

  **Printed.** For `f` Lipschitz on `B(x*, R)` with constant `M` the book bounds the error `f*_{i(k)} - f*` by
  `M R τ_k` with `τ_k = (1 - 1/(n+1)²)^{k/2} (vol B(y₀, R) / vol Q)^{1/n}`.

  **Problem.** The book prints `x₀` for the center `y₀`. The proof refers to Lemma 3.2.2, Corollary 3.2.4 and Lemma
  3.2.7. Corollary 3.2.4 has the factor `D = diam Q`, and the preceding Theorem 3.2.10 has `D` both there and as the
  radius of the ball around `x*`. Here `R` is the radius of a ball around the starting point, and `B(x*, R)` need not
  contain `Q`. When it fails (in Lean). (1) In early steps the Lipschitz condition on `B(x*, R)` gives no bound of
  this form, whatever the constant: in the plane, with `R = 1`, there are a fixed `Q` and runs with convex functions
  that have the same unique minimizer `x*` and are `1`-Lipschitz on `B(x*, 1)`, for which the only feasible points
  among `y₀, …, y₇`, namely `y₂` and `y₇`, both have arbitrarily large errors. This covers `3 ≤ k ≤ 7`, also with the
  book's index, by which the minimum includes the next feasible point after the first `k` test points. (2) For the
  best of the first `k` test points, `M R` is too small even for `f` Lipschitz on the whole space: for a linear `f` on
  `Q = B(0, R)` in any dimension `n ≥ 2` and `k = 1`, the error at `y₀ = 0` is `M R`. With the book's index, (2) says
  nothing.

  **Correct.** In Lean. If `f` is convex and `M`-Lipschitz on `Q`, the best of the feasible points among the first `k`
  test points, if there is one, has an error of at most `2 M R τ_k`; no condition outside `Q` is needed. In general `V
  τ_k` holds for every `V` with `f - f* ≤ V` on `Q`, for example `V = M diam Q`. So `D` in place of `R` in both places
  also repairs the theorem. The final estimate becomes `(2 M R² / ρ) e^{-k / (2 (n+1)²)}`, and the number of steps `2
  (n+1)² ln (2 M R² / (ρ ε))` for `ε < 2 M R`: the factor `2` enters only the logarithm, so the book's conclusions on
  the complexity stand.

  When the printed form holds (for the best of the first `k` test points, hence also with the book's index). In Lean:
  with `f` Lipschitz on `B(x*, R)` only, `2 M R τ_k` is right as soon as `2 τ_k ≤ 1`. The constant `M R` is right for
  `f` Lipschitz on `Q` if `2ⁿ ρ_nᵏ ≤ (1 - 1/(n+1)²)^{nk/2}`, where `ρ_n` is the exact volume factor of one step; for
  such `k` the theorem holds as printed whenever `τ_k ≤ 1`. In the plane this means `k ≥ 10` (in Lean); for
  `n = 3, 4, 5, 10` it means `k ≥ 29, 63, 115, 807` (computed, not in Lean). Numerical evidence only: in the plane
  with `k ≤ 9`, `f` Lipschitz on `B(x*, 2R)` and the book's index, an optimization over the cuts found errors of at
  most `0.82` times the printed bound (few restarts for `k = 8, 9`). Not decided: the constant `M R` with the book's
  index for smaller `k`.

  **Literature.** The corrected form is well known. The argument by a shrunken copy of `Q` is in Nemirovski's lecture
  notes (*Information-Based Complexity of Convex Programming*, 1994/95, Lemma 2.2.1) and in Bubeck (*Convex
  Optimization: Algorithms and Complexity*, 2015, Theorems 2.1 and 2.4), with the oscillation of `f` on `Q` in place
  of `M R`. Rodomanov and Nesterov (Math. Program. 199, 2023, introduction) cite Theorem 3.2.11 for the complexity of
  the method with `M` as the Lipschitz constant on `Q`. ReasBook states the theorem with the printed constant and
  Lipschitz condition, but with the bound for the distance of the selected test point to `x*` as an additional
  hypothesis. A short web search found no erratum; earlier editions were not checked.

  **Lean:**
  [`EllipsoidMethodCounterexample.exists_forall_le`](ConvexAnalysis/EllipsoidMethodCounterexample.lean#ConvexAnalysis.EllipsoidMethodCounterexample.exists_forall_le),
  [`EllipsoidMethodCounterexample.exists_lt_sub`](ConvexAnalysis/EllipsoidMethodCounterexample.lean#ConvexAnalysis.EllipsoidMethodCounterexample.exists_lt_sub),
  [`IsEllipsoidRun.exists_sub_le_of_subset_closedBall`](ConvexAnalysis/EllipsoidMethod.lean#ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_subset_closedBall),
  [`IsEllipsoidRun.exists_sub_le`](ConvexAnalysis/EllipsoidMethod.lean#ConvexAnalysis.IsEllipsoidRun.exists_sub_le),
  [`IsEllipsoidRun.exists_le_add`](ConvexAnalysis/EllipsoidMethod.lean#ConvexAnalysis.IsEllipsoidRun.exists_le_add),
  [`IsEllipsoidRun.exists_sub_le_of_two_mul_le_one`](ConvexAnalysis/EllipsoidMethod.lean#ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_two_mul_le_one),
  [`IsEllipsoidRun.exists_sub_le_of_two_pow_mul_le`](ConvexAnalysis/EllipsoidMethod.lean#ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_two_pow_mul_le),
  [`IsEllipsoidRun.exists_sub_le_of_two_pow_mul_le_of_le_one`](ConvexAnalysis/EllipsoidMethod.lean#ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_two_pow_mul_le_of_le_one),
  [`two_sq_mul_ellipsoidRatio_two_pow_le`](ConvexAnalysis/EllipsoidMethod.lean#ConvexAnalysis.two_sq_mul_ellipsoidRatio_two_pow_le),
  [`exists_sub_le_of_localizationSet_subset`](ConvexAnalysis/CuttingPlaneSchemes.lean#ConvexAnalysis.exists_sub_le_of_localizationSet_subset).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).

- **Beck, Lemma 9.7 and Theorems 9.8, 9.12 and 9.24** (*First-Order Methods in Optimization*, Sections 9.1–9.3: the
  minimizer of `ψ + ω` exists, is unique and lies in `dom ∂ω`; so the steps of mirror descent and of mirror-C are well
  defined): the minimizer need not lie in `dom ∂ω`.

  **Printed.** The assumptions of the lemma are that `ψ` and `ω` are proper, closed and convex, that `ω` is
  differentiable over `dom ∂ω`, that `dom ψ ⊆ dom ω`, and that `ω + δ_(dom ψ)` is strongly convex.

  **Problem.** Existence and uniqueness hold, but the minimizer need not lie in `dom ∂ω`: for `ω x = x log x` on `[0,
  ∞)` and `ψ = δ_{0}` it is `0`, where `ω` has no subgradient. The proof uses the sum rule for subdifferentials
  (Theorem 3.40), which needs a common point of the relative interiors of `dom ψ` and `dom ω`; this is not assumed.
  Theorem 9.8 (`ψ` linear plus `δ_C`), Theorem 9.12 (whose conclusion contains `∇ω` at the minimizer) and Theorem 9.24
  (`ψ` linear plus `g`, here `g = δ_{0}`) fail for the same data.

  **Correct.** In Lean: the claim holds if `dom ψ` meets the interior of `dom ω`; under the assumptions on `ω` this
  says `dom ψ ∩ dom ∂ω ≠ ∅`. The condition is also necessary, since the claim puts the minimizer in this set. The norm
  plays no role in finite dimension, and any inner product will do for the proof. In Hilbert spaces it suffices that
  `ω` is continuous at a point of `dom ψ ∩ dom ω`. Theorems 9.8 and 9.24 hold with the added condition.

  **Scope.** The methods are not affected: mirror descent, mirror-C and the non-Euclidean proximal gradient method
  (Section 10.9, which uses the lemma too) start at a point of `dom ψ ∩ dom ∂ω`, and each step returns such a point
  (in Lean). Section 10.9.2, where the nonsmooth part is called `g`, claims that the method is well defined only from
  a point of `dom g ∩ dom ∂ω`, which is correct; but its assumptions do not guarantee that one exists, as the data
  above show.

  **Literature.** A short web search found no erratum; the publisher's page was not checked. Vandenberghe's lecture
  notes (ECE236C, UCLA, Spring 2022, lecture 17 on generalized distances) use the step only if, for all data, it has a
  unique minimizer in the interior of `dom ω`. ReasBook's Lean formalization of the book (branch `v4.30.0`) states
  these four results with the additional hypothesis that the relative interiors of the two domains meet, which its
  comments call needed for the sum rule; it has no counterexample.

  **Lean:**
  [`exists_isMinOn_add_subdifferential_eq_empty`](ConvexAnalysis/BregmanProx.lean#ConvexAnalysis.exists_isMinOn_add_subdifferential_eq_empty),
  [`mem_interior_iff_of_isMinOn_add`](ConvexAnalysis/BregmanProx.lean#ConvexAnalysis.mem_interior_iff_of_isMinOn_add),
  [`existsUnique_isMirrorStep_mem_interior`](ConvexAnalysis/BregmanProx.lean#ConvexAnalysis.existsUnique_isMirrorStep_mem_interior),
  [`exists_forall_isMirrorStep_mem_interior`](ConvexAnalysis/BregmanProx.lean#ConvexAnalysis.exists_forall_isMirrorStep_mem_interior),
  [`nonempty_subdifferential_of_isMinOn_add`](ConvexAnalysis/BregmanProx.lean#ConvexAnalysis.nonempty_subdifferential_of_isMinOn_add).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).

- **Beck, Theorem 14.3** (*First-Order Methods in Optimization*, Section 14.2: limit points of alternating
  minimization are coordinate-wise minima): the limit points need not be coordinate-wise minima.

  **Printed.** The assumptions are that `F` is proper, closed and continuous over its domain, that each block problem
  has a unique minimizer, and that the level sets are bounded.

  **Problem.** The conclusion can fail, even for convex `F` with two blocks: let `F = t + u + (v - s)²` for the blocks
  `(s, t)`, `(u, v)` with `t, u ≥ 0` and `v² ≤ t u`, and `F = ∞` elsewhere. The method has the iterates `(2 · 2⁻ᵏ, 1),
  (4⁻ᵏ, 2⁻ᵏ)`, which converge to `((0, 1), (0, 0))` with value `1`; changing the first block to `(0, 0)` gives the
  value `0`. There is also an example with two scalar blocks, with a nonconvex domain. The proof takes the limit in
  `F(x₁ᵏ⁺¹, x₂ᵏ, …) ≤ F(x₁, x₂ᵏ, …)` for fixed `x₁`; the right side can be `∞` for all `k` and finite at the limit.

  **Correct.** In Lean: the theorem holds if the domain of `F` is a product of sets in the blocks. More generally it
  suffices that a decrease in one block at a point of the domain gives a decrease by a fixed amount at all points of
  the domain nearby. Uniqueness is needed only at the limit point and only in the blocks other than two consecutive
  ones, so not at all for two blocks.

  **Scope.** Beck's results for `f + ∑ gᵢ` (Corollary 14.8 and Theorems 14.9, 14.11 and 14.15) are not affected, since
  their domain is a product.

  *Tseng's Theorem 4.1* (2001, J. Optim. Theory Appl. 109; read in the author's public version). It allows the value
  `∞` and assumes that `f` is continuous on the level set `X⁰` of the start, which is compact. Part (c) concludes,
  from uniqueness in the blocks `2, …, N - 1`, that the limit points of the iterates after the update of the block
  `N - 1` are coordinate-wise minima. The outcome depends on what continuity on `X⁰` means.

  - *Continuity of the restriction of `f` to `X⁰`.* Then the convex example contradicts part (c). In Lean: the
    function is lower semicontinuous and continuous on its domain, its sublevel sets are bounded, and the points after
    each update have the same limit as the iterates, which is not a coordinate-wise minimum. For two blocks the
    uniqueness condition of part (c) is empty. A product domain does not repair this reading: there is also a
    real-valued example on the whole space (in Lean), which agrees with the convex one on `X⁰` and is finite, but
    larger than `f(x⁰)`, elsewhere.
  - *Continuity at the points of `X⁰` within the domain of `f`.* The convex example contradicts part (c) as before.
    For lower semicontinuous `f` with a product domain the statement holds; up to a cyclic relabelling of the blocks
    this is the corrected theorem in Lean.
  - *Continuity at the points of `X⁰` as a function on the whole space.* Neither example contradicts the theorem. But
    Tseng's Example 6.2 applies part (c) to a function with the value `∞` off an affine set, which is not continuous
    in this sense.

  The examples say nothing against parts (a) and (b), which assume in addition that `f` is regular on `X⁰`. The convex
  example is not regular at `(s, t) = (u, v) = (1, 1)`: in the direction `((0, -2), (1, -1))` the function has the
  slope `-1`, although the slopes in the two blocks separately are `∞` and `1` (by hand, not in Lean). Tseng's
  Examples 6.2 and 6.4 have product domains and are not affected.

  The real-valued example bears on Yu's Theorem 9.9 and Corollary 9.10 in the same way: they assume continuity on the
  level set of the start, which has to be read as continuity within the domain at its points (for Theorem 9.9 by
  hand).

  **Literature.** We found no erratum and no published counterexample (web search of 2026-12-26). The corrected
  hypothesis is known: Tseng (2001, Section 5) assumes that the domain of `f₀` in `f = f₀ + ∑ fₖ` is a product
  (Assumption C2) and gets coordinate-wise minima as cluster points (Proposition 5.1) if also `f` is quasiconvex in
  each block, among other conditions. Y. Yu's lecture notes (*Alternating Minimization*, Section 9 of the notes for
  CO673/CS794, University of Waterloo, version of October 2021) assume a product domain in Theorems 9.8 and 9.9 and
  Corollary 9.10, call this assumption necessary (Alert 9.5), and also exempt two consecutive blocks from uniqueness.
  Their example, `w² + z²` on the line `w + z = 0`, shows that a coordinate-wise minimum need not be a minimum; it
  does not contradict Beck's theorem, since every point of the line is a coordinate-wise minimum. Beck names
  Bertsekas, *Nonlinear Programming*, Proposition 2.7.1, as the origin. We had no access to the book; as quoted by
  Vontobel and Koetter (arXiv:cs/0602088, Proposition 7), so at second hand, it is stated for a product of closed
  convex sets and a continuously differentiable function.

  *ReasBook* (branch `v4.30.0`) requires in its version of Theorem 14.3 uniqueness in every block and, at every point
  of the domain, that a strictly better value in one block can be approximated by competitors with finite values from
  all nearby base points, also from those outside the domain. Its comments say that this excludes domains where the
  approximation fails. It also excludes functions with a product domain, for example `a + b` on `[0, 1]²`: at `(1, 0)`
  the base points `(1, -ε)` have no competitor in the first block. We found no counterexample in its files on the
  chapter.

  **Lean:**
  [`exists_altMin_tendsto_not_isCoordMin`](ConvexAnalysis/AlternatingMinimizationExamples.lean#ConvexAnalysis.exists_altMin_tendsto_not_isCoordMin),
  [`exists_altMin_real_tendsto_not_isCoordMin`](ConvexAnalysis/AlternatingMinimizationExamples.lean#ConvexAnalysis.exists_altMin_real_tendsto_not_isCoordMin),
  [`exists_altMin_coe_tendsto_not_isCoordMin`](ConvexAnalysis/AlternatingMinimizationExamples.lean#ConvexAnalysis.exists_altMin_coe_tendsto_not_isCoordMin),
  [`isCoordMin_coneAltMin_iff`](ConvexAnalysis/AlternatingMinimizationExamples.lean#ConvexAnalysis.isCoordMin_coneAltMin_iff),
  [`tendsto_altMinIter`](ConvexAnalysis/AlternatingMinimization.lean#ConvexAnalysis.tendsto_altMinIter),
  [`IsAltMinRun.isCoordMin_of_mapClusterPt_of_eq_pi`](ConvexAnalysis/AlternatingMinimization.lean#ConvexAnalysis.IsAltMinRun.isCoordMin_of_mapClusterPt_of_eq_pi),
  [`IsAltMinRun.isCoordMin_of_mapClusterPt`](ConvexAnalysis/AlternatingMinimization.lean#ConvexAnalysis.IsAltMinRun.isCoordMin_of_mapClusterPt).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).

- **Nocedal–Wright, Exercise 9.13** (forward differences of a noisy function `f = h + φ`), a wrong constant.

  **Printed.** The exercise asks for a proof that the error in the maximum norm is at most `L_h ε + η / ε`, where
  `L_h` is a Lipschitz constant of `∇h` and `η` the supremum of `|φ|` on the box `z ≥ x`, `‖z - x‖∞ ≤ ε`.

  **Problem.** The noise enters at both points of the difference quotient, so its share can be `2 η / ε`: for `h = 0`,
  `L_h = 0` and the noise `φ = -1` at `x`, `φ = 1` elsewhere, every coordinate of the difference gradient is `2 / ε`,
  but the bound is `1 / ε`.

  **Correct.** With the factor `2` the bound holds, also with `L_h ε / 2` in place of `L_h ε`: the Lean theorem bounds
  the `i`-th coordinate and uses `∇h`, its Lipschitz condition (only relative to `x`) and the noise only on the
  segment from `x` to `x + ε eᵢ`, which lies in the box.

  **Scope.** The slip does not affect the text of the book: Lemma 9.1, on central differences, is correct, and the
  estimate (8.5) for forward differences with rounding errors has the factor `2`.

  **Literature.** Neither the authors' list of errata (May 2008) nor Carreira-Perpiñán's mentions it; no other sources
  were searched.

  **Lean:**
  [`not_forall_abs_inner_forwardDiffGradient_sub_le`](ConvexAnalysis/ImplicitFiltering.lean#ConvexAnalysis.not_forall_abs_inner_forwardDiffGradient_sub_le),
  [`exists_noise_inner_forwardDiffGradient_eq`](ConvexAnalysis/ImplicitFiltering.lean#ConvexAnalysis.exists_noise_inner_forwardDiffGradient_eq),
  [`abs_inner_forwardDiffGradient_sub_le`](ConvexAnalysis/ImplicitFiltering.lean#ConvexAnalysis.abs_inner_forwardDiffGradient_sub_le),
  [`abs_inner_centralDiffGradient_sub_le`](ConvexAnalysis/ImplicitFiltering.lean#ConvexAnalysis.abs_inner_centralDiffGradient_sub_le).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).

- **Nesterov, Theorem 4.2.3** (*Lectures on Convex Optimization*, 2nd ed.; the accelerated cubic Newton method:
  `f (x k) - f x⋆ ≤ 8 L ‖x 0 - x⋆‖³ / (k (k + 1) (k + 2))`): the printed bound is false according to a Lean proof in
  ReasBook, which we have read but not built.

  **Printed.** The bound above, for the parameters `M = 2 L`, `C = 2 (L + M) = 6 L` (4.2.45), which are derived from the
  condition (4.2.43) with the estimate `a_k^(-3/2) A_{k+1} = √2 (k + 3) / (3 √((k + 1) (k + 2))) ≥ 2/3`.

  **Problem.** The estimate holds only for `k ≤ 2`; the infimum is `√2 / 3`. With these parameters (4.2.43) fails for
  `k = 3`. The branch `book/optimization-lean432` of ReasBook (commit of 2026-12-19) proves that for a convex function
  on `ℝ²` with a `1`-Lipschitz Hessian a run of the method with the parameters of the book has at some step an error
  above the bound, even with `14` in place of `8` (`AcceleratedCubic.Excursion.Profile.printed_counterexample` and
  `counterexample`).

  **Correct.** (4.2.43) holds for all `k` iff `C ≥ 4 (L + M) = 12 L`, which gives the constant `14` instead of `8`.
  ReasBook also proves the bound with `14` for `C = 12 L`, and the bound with `8` for the method of the book in
  special cases, among them `k ≤ 7` and dimension one.

  **Scope.** The constants of Lemma 4.2.7 and Theorem 4.2.4 depend on this choice as well.

  **Literature.** The original paper (Math. Program. 112, 2008; CORE Discussion Paper 2005/68, (4.7) and Theorem 2)
  has the corrected choice and the constant `14`; the slip is in the book only. We found the failure of (4.2.43)
  independently.

  **Lean:**
  [`not_cubicWeight_condition`](ConvexAnalysis/AcceleratedCubicNewton.lean#ConvexAnalysis.not_cubicWeight_condition),
  [`forall_cubicWeight_condition_iff`](ConvexAnalysis/AcceleratedCubicNewton.lean#ConvexAnalysis.forall_cubicWeight_condition_iff),
  [`IsAcceleratedCubicNewtonRun.mul_sub_le_fourteen`](ConvexAnalysis/AcceleratedCubicNewton.lean#ConvexAnalysis.IsAcceleratedCubicNewtonRun.mul_sub_le_fourteen).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).

- **Bolte–Sabach–Teboulle 2014, Remark 3.4 (i)** (proximal alternating linearized minimization, PALM, for
  `f(x) + g(y) + H(x, y)`; Math. Program. 146; read in the authors' public version; an explanatory remark, not a
  result with a proof): bounded level sets of `f` and `g` do not give bounded iterates.

  **Printed.** The convergence theorem assumes bounded iterates. The remark lists scenarios in which the assumption
  holds, and one of them is that `f` and `g` have bounded level sets.

  **Problem.** This is not sufficient under the assumptions of the paper: `H` may tend to `-∞`, and then `f` and `g`
  can grow while the sum decreases. For `f x = x²/2`, `g y = y²/2`, `H (x, y) = √(1 + x²) - x - x²/2 + y²/2` all
  assumptions of the convergence theorem except boundedness hold, and the iterates are unbounded from every start, for
  every constant step in `(0, 1)`.

  **Correct.** The remark is right if `H` is bounded below, as for the coupling of matrix factorization, and the
  theorem itself is not affected.

  **Literature.** A similar earlier remark of Attouch, Bolte, Redont and Soubeyran on alternating minimization (Math.
  Oper. Res. 35, 2010; Remark 5 (a) in arXiv:0801.1780) has nonnegative couplings and does not have the problem. We
  found no erratum.

  **Lean:**
  [`exists_palm_forall_not_isBounded_range`](ConvexAnalysis/SemialgebraicDescent.lean#ConvexAnalysis.exists_palm_forall_not_isBounded_range),
  the corrected form
  [`isBounded_setOf_add_le`](ConvexAnalysis/SemialgebraicDescent.lean#ConvexAnalysis.isBounded_setOf_add_le) with
  [`palm_isBounded_range`](ConvexAnalysis/SemialgebraicDescent.lean#ConvexAnalysis.palm_isBounded_range).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).

## Statements that need their context

Six statements are false under one reading of their text but true when read with their context: an ambiguous
hypothesis, an assumption stated only on the preceding page, a line search rule printed without a bound that the
book requires elsewhere, an estimate that uses a property of the step it does not mention, a constant "chosen as
in" another theorem whose proof, not its statement, gives the property that is needed, and the existence of a
derivative of which the proof shows that its formula makes sense. Lean has the
counterexample to the first reading and the statement under the contextual one.

- **Nocedal–Wright, Theorem 17.3**, first part (a strict local solution `x⋆` "at which the first-order necessary
  conditions of Theorem 12.1 are satisfied, with Lagrange multipliers `λ⋆`" is a local minimizer of the `ℓ₁` penalty
  function `φ₁(·; μ)` for all `μ > ‖λ⋆‖∞`) is ambiguous, and false if these conditions are the KKT conditions, as NW
  use the phrase before Theorem 17.2 ("any KKT point (that is, a point satisfying first-order necessary conditions;
  see (12.34))").

  **Problem.** For `min -x²` subject to `x³ = 0`, `0` is the only feasible point and a KKT point with every
  multiplier, but no `φ₁(·; μ)` has a local minimum at `0`. Theorem 17.5, in contrast, states LICQ explicitly.

  **Correct.** If the phrase is read as including LICQ (the hypothesis of Theorem 12.1), the statement holds, also for
  local solutions that are not strict, with a proof by metric regularity of the active constraints.

  **Literature.** NW's source, Han–Mangasarian (1979, Theorem 4.4), assumes a constraint qualification, and the
  phenomenon, with an almost identical example, is published (Bertsekas–Ozdaglar, JOTA 2002, Example 7.3); new is at
  most the remark on NW's statement.

  **Lean:**
  [`isKKTPoint_neg_sq_and_not_isLocalMin_l1Penalty`](ConvexAnalysis/PenaltyMethods.lean#ConvexAnalysis.isKKTPoint_neg_sq_and_not_isLocalMin_l1Penalty),
  [`IsLocalMinOn.isLocalMin_l1Penalty`](ConvexAnalysis/PenaltyMethods.lean#ConvexAnalysis.IsLocalMinOn.isLocalMin_l1Penalty),
  [`IsKKTPoint.eventually_lt_l1Penalty_of_licqAt`](ConvexAnalysis/PenaltyMethods.lean#ConvexAnalysis.IsKKTPoint.eventually_lt_l1Penalty_of_licqAt).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Horst–Tuy, Proposition XI.1** (one-step optimality of the Piyavskii–Shubert method: the minimizer of the saw-tooth
  cover minimizes the worst-case error (17), (18) of the next step over the `L`-Lipschitz functions with the known
  values): true with the standing assumption of its context, false without it.

  **Problem.** The statement omits the standing assumption of the paragraph before it (p. 614), that `a` and `b` are
  among the evaluated points, which the proof (pp. 615–616) uses (the remark on p. 613 that the second and third
  points are `a` and `b` holds up to ties: after `x¹ = (a + b)/2` and `x² = a`, the cover is also minimal inside `(a,
  x¹)` if `f(a) = f(x¹) - L (x¹ - a)`). Without it the statement fails at the third point of Horst–Tuy's own Algorithm
  XI.3, which starts at the midpoint: for `f t = |t - 1/2|` on `[0, 1]`, `L = 1`, `x¹ = 1/2`, `x² = 0`, the cover has
  the unique minimizer `1`, where the worst-case error is `1/4`, while evaluating at `5/6` leaves at most `1/6`.

  **Correct.** With the assumption (from the fourth point on) the statement holds.

  **Literature.** Known in substance: Sukharev (*Minimax Models in the Theory of Numerical Methods*, 1992, Chapter 4,
  Subsection 4.2, pp. 172–173) derives the one-step optimal rule, which at an unevaluated end gap takes a point inside
  the gap (here `5/6`), and which coincides from the third step on with the polygonal method started at the endpoint
  `x₁ = 0` (his (4.11)), not with Piyavskii's rule as such.

  **Lean:**
  [`not_oneStepOptimal_third_point`](ConvexAnalysis/LipschitzOptimization.lean#ConvexAnalysis.not_oneStepOptimal_third_point),
  [`exists_error_le_of_isMinOn`](ConvexAnalysis/LipschitzOptimization.lean#ConvexAnalysis.exists_error_le_of_isMinOn),
  [`IsPiyavskiiRun.exists_error_le`](ConvexAnalysis/LipschitzOptimization.lean#ConvexAnalysis.IsPiyavskiiRun.exists_error_le).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).

- **Nocedal–Wright, Algorithm 18.3 and Theorem 18.3** (every limit point of line search SQP with the `ℓ₁` merit
  function is a KKT point): the step rule printed in the algorithm lacks a lower bound.

  **Printed.** The theorem assumes "a backtracking line search, starting from the unit steplength". The rule printed
  in Algorithm 18.3 is `α ← τ_α α` "for some `τ_α ∈ (0, τ]`".

  **Problem.** The rule printed in Algorithm 18.3 lacks the lower bound of Section 3.1, and with it the conclusion of
  Theorem 18.3 fails: for `min y² / 2` subject to `y + 7 ≥ 0` with `B k = 1/4`, `μ = 1` and any `η, τ ∈ (0, 1)`, the
  iterates `x k = 1 + τ / 2ᵏ` reject the unit step, accept the first reduced step, satisfy all other hypotheses and
  converge to `1`, while the solution is `0`. (Algorithm 15.2 has the bound: `[τ₁ α, τ₂ α]`.)

  **Correct.** NW define backtracking in Section 3.1 (Algorithm 3.1), with a fixed factor `ρ ∈ (0, 1)`, and require of
  varying factors `ρ ∈ [ρ_lo, ρ_hi]` with fixed `0 < ρ_lo < ρ_hi < 1`; with this definition the theorem is true as
  stated.

  **Scope.** The entry concerns only the printed rule of the algorithm.

  **Literature.** The authors' errata page for the second edition is empty, and M. Carreira-Perpiñán's list of errata
  has no entry on it; Powell's 1983 paper, the source of the theorem, was not available to us.

  **Lean:**
  [`exists_sqp_tendsto_forall_not_isKKTPoint`](ConvexAnalysis/LineSearchSQP.lean#ConvexAnalysis.exists_sqp_tendsto_forall_not_isKKTPoint),
  [`IsLineSearchSQPRun.exists_isKKTPoint_of_mapClusterPt`](ConvexAnalysis/LineSearchSQP.lean#ConvexAnalysis.IsLineSearchSQPRun.exists_isKKTPoint_of_mapClusterPt).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).

- **Nocedal–Wright, Section 15.6** (second-order correction), an explanatory remark, not a theorem: its condition
  alone is not enough.

  **Printed.** The correction decreases `‖c(x)‖` "to the order of" `‖x k - x⋆‖³`, "provided the primary step `p k`
  satisfies `A k p k + c(x k) = 0`".

  **Problem.** This condition alone is not enough: at `x k = x⋆` it allows every tangential `p`, and on the unit
  sphere the violation after the correction is then `‖p‖⁴ / 4`.

  **Correct.** The bound `O(‖p k‖³)` holds, for constraints with Lipschitz gradients under LICQ. It gives NW's order
  when `‖p k‖ = O(‖x k - x⋆‖)`; this holds, in finite dimension, for SQP steps near a solution with LICQ and the
  second-order sufficient conditions whose model Hessians are near `∇²ₓₓL(x⋆, λ⋆)`, the case NW may have in mind.

  **Literature.** Neither list of errata mentions it; a short web search found nothing on NW's sentence.

  **Lean:**
  [`not_exists_abs_secondOrderCorrection_le_sub`](ConvexAnalysis/MeritFunctions.lean#ConvexAnalysis.not_exists_abs_secondOrderCorrection_le_sub),
  [`exists_forall_abs_secondOrderCorrection_le`](ConvexAnalysis/MeritFunctions.lean#ConvexAnalysis.exists_forall_abs_secondOrderCorrection_le),
  [`exists_forall_norm_sqpStep_le`](ConvexAnalysis/MeritFunctions.lean#ConvexAnalysis.exists_forall_norm_sqpStep_le).

- **Nocedal–Wright, Theorem 17.6** (error bounds `M ‖λ k - λ⋆‖ / μ k` for the method of multipliers, uniformly for `μ
  k ≥ μ̄`; quoted from Bertsekas without proof): true with `μ̄` as in the proof of Theorem 17.5, false with only its
  stated property.

  **Printed.** The theorem takes `μ̄` "chosen as in" Theorem 17.5. That theorem states that `x⋆` is a strict local
  minimizer of `L_A(·, λ⋆; μ)` for all `μ ≥ μ̄`; its proof chooses `μ̄` with a positive definite Hessian of
  `L_A(·, λ⋆; μ)` (17.41).

  **Problem.** With the stated property alone the theorem fails: for `min -y² / 2 + y⁴` subject to `y = 0` and `μ̄ =
  1`, `0` is a strict minimizer of `L_A(·, 0; μ)` for all `μ ≥ 1`, but `L_A(y, 4 s³; 1) = y⁴ - 4 s³ y` has its only
  minimizer at `s`, which is not `O(s³)`. Excluding `μ = μ̄` does not help: for `μ = 1 + s²`, `L_A(y, 5 s³; μ) = y⁴ +
  s² y² / 2 - 5 s³ y` also has its only minimizer at `s`, so there are no common constants for all `μ > μ̄`.

  **Correct.** With `μ̄` as in the proof the theorem holds. For all `μ ≥ μ₁` with a fixed `μ₁ > μ̄` the theorem holds,
  with constants that depend on `μ₁`: the Hessian is positive definite for every `μ > μ̄`.

  **Literature.** Bertsekas' *Constrained Optimization and Lagrange Multiplier Methods* (1982), Proposition 2.4, has
  the positive definite Hessian at the threshold as an explicit hypothesis, which "chosen as in" Theorem 17.5 leaves
  out; NW's source, Proposition 4.2.3 of Bertsekas' *Nonlinear Programming* (1999), was not consulted. Neither list of
  errata mentions it.

  **Lean:**
  [`exists_forall_exists_lt_norm_sub_augmentedLagrangian`](ConvexAnalysis/MultiplierMethodLocal.lean#ConvexAnalysis.exists_forall_exists_lt_norm_sub_augmentedLagrangian),
  [`exists_forall_isMinOn_augmentedLagrangian`](ConvexAnalysis/MultiplierMethodLocal.lean#ConvexAnalysis.exists_forall_isMinOn_augmentedLagrangian),
  [`inner_augmentedLagrangianHessian_pos_of_isLocalMin`](ConvexAnalysis/MultiplierMethodLocal.lean#ConvexAnalysis.inner_augmentedLagrangianHessian_pos_of_isLocalMin),
  [`IsKKTPoint.exists_forall_isMinOn_augmentedLagrangian_of_isLocalMin`](ConvexAnalysis/MultiplierMethodLocal.lean#ConvexAnalysis.IsKKTPoint.exists_forall_isMinOn_augmentedLagrangian_of_isLocalMin).

  **Note:** [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).

- **Winston–Kolter 2020, Theorem 2** (*Monotone operator equilibrium networks*, arXiv:2006.08591, Section 3.5; the
  derivative of the equilibrium `z = σ(W z + U x + b)` is `(I - J W)⁻¹ J ∂(W z + U x + b)`, with `J` "the Clarke
  generalized Jacobian" of the activation): right as a statement about the formula, not about the derivative at a
  kink.

  **Printed.** The theorem adds that for strongly monotone `I - W` "this derivative always exists".

  **Problem.** Read as a statement about the equilibrium, it holds where the activation is differentiable at the
  point; there the formula is the derivative. At a kink the equilibrium is still Lipschitz, but it need not be
  differentiable: for `W = 0` and ReLU in dimension one it is `max b 0`. The generalized Jacobian of the equilibrium
  then lies in the convex hull of the matrices of the formula, over all elements `J`. For a single `J` the matrix need
  not belong to it: in an example in `ℝ³` the formula with `J = I` gives a third component `2`, where every
  generalized derivative has `1`.

  **Correct.** The proof shows that `I - J W` is invertible, so that the formula makes sense, and with this reading
  the statement is right.

  **Scope.** The paper is informal at this point; its use of the formula for training is not affected.

  **Literature.** Bolte, Le, Pauwels and Silveti-Falls (*Nonsmooth implicit differentiation for machine-learning and
  optimization*, NeurIPS 2021, arXiv:2106.04350v2, Section 3) noted before us that the theorem uses the Clarke
  Jacobian formally as a classical Jacobian, and justify the formula with conservative Jacobians (their Proposition
  3), for a path differentiable activation. The inclusion for the generalized Jacobian and the examples are what is
  added here.

  **Lean:**
  [`hasFDerivAt_of_eventually_isFixedPt_layer`](ConvexAnalysis/EquilibriumNetwork.lean#ConvexAnalysis.hasFDerivAt_of_eventually_isFixedPt_layer),
  [`clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer`](ConvexAnalysis/ConservativeJacobian.lean#ConvexAnalysis.clarkeJacobian_subset_convexHull_of_eventually_isFixedPt_layer),
  [`isFixedPt_layer_relu_and_not_differentiableAt`](ConvexAnalysis/ConservativeJacobian.lean#ConvexAnalysis.isFixedPt_layer_relu_and_not_differentiableAt),
  [`EquilibriumKink.clarkeJacobian_equilibrium_ssubset`](ConvexAnalysis/ConservativeJacobian.lean#ConvexAnalysis.EquilibriumKink.clarkeJacobian_equilibrium_ssubset).

## Gaps and slips in proofs

- **Nesterov, Theorem 1.1.2** (complexity of global optimization on a box): two repairable gaps in the textbook proof
  (overlapping closed boxes; the answer need not be a queried point), and the sharpened result that the complexity
  is exactly `(⌊L/(2ε)⌋ + 1)ⁿ`.
  ReasBook proves the upper and the lower bound in the printed form.
  Lean: [`GlobalComplexity.lean`](ConvexAnalysis/GlobalComplexity.lean).
  Note: [aiXiv:2611.03750](https://aixiv.online/abs/2611.03750).
- **Nesterov, Theorem 4.2.4** (*Lectures on Convex Optimization*, 2nd ed.; restarts of the accelerated cubic Newton
  method for strongly convex functions): the process (4.2.64) starts at `y₀ = T_L(x₀)`, and the proof by induction
  needs `‖y₀ - x⋆‖ ≤ R` (4.2.67), which is said to be true because of `‖x₀ - x⋆‖ ≤ R`. A cubic Newton step can
  increase the distance to the minimizer: for the strongly convex `f x = 81/5450 x₁² + 4959/125 x₂² + ((3/5 x₁ + 4/5
  x₂ - 41/5)⁺)³ / 6` on `ℝ²` with a `1`-Lipschitz Hessian and `x⋆ = 0`, the step from `(12, 5)` leads to `(327/25,
  1/5)`, at a distance larger than `13`. The original paper (Theorem 3 of CORE Discussion Paper 2005/68) has the same
  step. Starting the restarts at `x₀` repairs the argument, with integer stage lengths `m_k` such that `m_k (m_k + 1)
  (m_k + 2) ≥ 112 L R / (2^k σ)`; whether the bound (4.2.65) on the number of stages of the process as stated holds is
  open here. In ReasBook a text search found the restarted method, but no statement of this theorem. Found here
  (December 2026). Lean:
  [`exists_isCubicNewtonStep_norm_lt`](ConvexAnalysis/AcceleratedCubicNewton.lean#ConvexAnalysis.exists_isCubicNewtonStep_norm_lt),
  [`acceleratedCubicNewton_restart_of_strongConvex`](ConvexAnalysis/AcceleratedCubicNewton.lean#ConvexAnalysis.acceleratedCubicNewton_restart_of_strongConvex).
  Note: [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (version 4).
- **Nesterov, Lemma 5.1.2** (for a self-concordant function the third derivative is bounded by
  `2 M ‖u₁‖_x ‖u₂‖_x ‖u₃‖_x` for three different directions) is stated without proof, as it "needs some special facts
  from the theory of tri-linear symmetric forms"; the comparison of Hessians (Theorem 5.1.7) and through it the local
  convergence of Newton's method (Theorem 5.2.2) rest on it. The library proves it for symmetric trilinear forms and semidefinite seminorms on any real vector space:
  in an inner product plane, `T(u, v, v)` is a convex combination, with explicit weights, of the values of `T` on the
  diagonal at three unit vectors at mutual angles of 120 degrees. ReasBook also proves the lemma as printed, with
  another argument.
  Lean: [`abs_trilinear_le`](ConvexAnalysis/SymmetricTrilinear.lean#ConvexAnalysis.abs_trilinear_le),
  [`IsSelfConcordantOn.abs_inner_third_le`](ConvexAnalysis/SelfConcordant.lean#ConvexAnalysis.IsSelfConcordantOn.abs_inner_third_le).
- **Nocedal–Wright, Theorem 7.3** (the norms of the iterates of the CG–Steihaug method increase): the method is made
  for possibly indefinite `B`, but the proof uses the expanding subspace property (Theorem 5.2), which the book states
  for symmetric positive definite matrices. Positive curvature along the directions used before the current step is
  enough for the orthogonality relations, so the theorem holds. (If already the gradient passes the residual test, the step is
  `p_k = z_0 = 0` and the strict chain `‖z_0‖ < ‖p_k‖` does not apply.)
  Lean: [`IsCGRun.inner_r_r_eq_zero_of_pos`](ConvexAnalysis/ConjugateGradient.lean#ConvexAnalysis.IsCGRun.inner_r_r_eq_zero_of_pos),
  [`IsCGRun.strictMonoOn_norm`](ConvexAnalysis/NewtonCG.lean#ConvexAnalysis.IsCGRun.strictMonoOn_norm),
  [`IsSteihaugStep.exists_strictMonoOn_norm`](ConvexAnalysis/NewtonCG.lean#ConvexAnalysis.IsSteihaugStep.exists_strictMonoOn_norm).
- **Beck, Theorem 8.31**: at `k = 0` the weights of (b) are `0/0`, and the proof of (a) divides by `0`; the statement
  of (a) still holds there. ReasBook states (a) as printed and defines the weights of (b) separately at `k = 0`.
  Lean: [`projectedSubgradient_best_le_of_strongConvexOn`](ConvexAnalysis/ProjectedSubgradient.lean#ConvexAnalysis.projectedSubgradient_best_le_of_strongConvexOn).
  Note: [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).
- **Beck, Lemma 8.27** (bounds for `(D + ∑ 1/(n + 1)) / ∑ 1/√(n + 1)` over all `n ≤ k` and over the last half of them) lacks a
  sign condition: it is stated for every real `D`, and both parts fail for very negative `D`, for example `D = -100` with
  `k = 1` in (a) and `k = 2` in (b). In all uses in the book `D ≥ 0`, so no theorem is affected. The library proves (a) for
  `D ≥ 0` and (b) for `D ≥ -log 3`, the latter with `2 (D + log 3) / √(k + 1)` in place of `4 (D + log 3) / √(k + 2)` and for
  `k ≥ 1`. ReasBook assumes `D ≥ 0`.
  Lean: [`exists_lt_add_sum_Ico_half_div`](ConvexAnalysis/ProjectedSubgradient.lean#ConvexAnalysis.exists_lt_add_sum_Ico_half_div),
  [`mul_add_sum_div_le_of_inv_sqrt`](ConvexAnalysis/ProjectedSubgradient.lean#ConvexAnalysis.mul_add_sum_div_le_of_inv_sqrt),
  [`add_sum_Ico_half_div_le`](ConvexAnalysis/ProjectedSubgradient.lean#ConvexAnalysis.add_sum_Ico_half_div_le).
- **Beck, Theorems 3.60, 8.46 and 8.48** (separate bounds on the value and on the violation of the constraints): two
  different divisions by zero. Theorem 3.60 allows the penalty `ρ₁ = 0` if the multiplier `μ` is `0`, and `ρ₂ = 0` if `ν = 0`. Its
  hypothesis then says nothing about the violation (for `f = 0` and `ρ₁ = 0` it holds at every point), so positive penalties are
  needed for that part. In (8.79) and (8.87) only the formula fails: they divide by `α`, which is `0` if the Slater point is
  itself a solution, but the averages still satisfy the bounds with any `c > 0` in place of `α`. The library bounds
  the products `ρ₁ ‖(g y)₊‖` and `c ‖(g y)₊‖`, for every `c ≥ α`. ReasBook assumes `α > 0`.
  Lean: [`abs_sub_le_and_mul_infeasibility_le`](ConvexAnalysis/LagrangeDual.lean#ConvexAnalysis.abs_sub_le_and_mul_infeasibility_le),
  [`IsDualSubgradientRun.average_le_of_slater`](ConvexAnalysis/DualSubgradient.lean#ConvexAnalysis.IsDualSubgradientRun.average_le_of_slater),
  [`IsDualSubgradientRun.partialAverage_le_of_slater`](ConvexAnalysis/DualSubgradient.lean#ConvexAnalysis.IsDualSubgradientRun.partialAverage_le_of_slater).
- **Beck, Example 9.17** (mirror descent on the simplex): in (9.25) the entropy is `∞` outside the open orthant. This
  function is not closed, and its domain does not contain the simplex, although Assumption 9.3 requires both; the
  definition of Example 9.10, on the closed orthant, is meant. ReasBook uses the definition on the closed orthant.
  Lean: [`lowerSemicontinuous_orthantEntropy`](ConvexAnalysis/EntropicMirrorDescent.lean#ConvexAnalysis.lowerSemicontinuous_orthantEntropy),
  [`strongConvexOn_negEntropy`](ConvexAnalysis/EntropicMirrorDescent.lean#ConvexAnalysis.strongConvexOn_negEntropy).
- **Beck, Section 12.4.1** (projection onto a polyhedron `{x | A x ≤ b}` by dual proximal gradient methods): only
  `S ≠ ∅` is assumed, but the convergence theorems rest on Assumption 12.1, whose part (D) asks here for a point with
  `A x < b` in every row. A nonempty polyhedron need not have one, for example if an equation is written as two
  inequalities. The results are correct for every nonempty polyhedron: a dual solution exists by polyhedral duality. The
  strong duality theorem of the book's appendix (Theorem A.1) covers this case too, since it asks for no strict
  inequality in affine constraints.
  Lean: [`exists_dual_projection_polyhedron`](ConvexAnalysis/DualProximalGradientExamples.lean#ConvexAnalysis.exists_dual_projection_polyhedron),
  [`projection_polyhedron_rate`](ConvexAnalysis/DualProximalGradientExamples.lean#ConvexAnalysis.projection_polyhedron_rate).
- **Beck, Example 12.22** (one-dimensional total variation denoising): in (12.31) the total variation is printed with the
  differences `x_{i-1} - x_i` for `i = 1, …, n - 1`, so the first one contains `x_0`, which does not exist. The differences
  `x_i - x_{i+1}` of Section 12.4.3 are meant; the splitting in the example uses them.
  Lean: [`tv_denoising_path_rate_two`](ConvexAnalysis/DualProximalGradientExamples.lean#ConvexAnalysis.tv_denoising_path_rate_two).
- **Nocedal–Wright, Theorem 3.4** (the rate of steepest descent with exact line searches near a nondegenerate
  minimizer) is stated without proof; the library proves it, with only a derivative of the gradient at the minimizer
  and line searches over the steps `[0, 1/m]`, so `f` may be unbounded below away from the minimizer.
  Lean: [`steepestDescent_exact_eventually_sub_le`](ConvexAnalysis/LineSearchRates.lean#ConvexAnalysis.steepestDescent_exact_eventually_sub_le).
- **Nocedal–Wright, Theorem 4.6** (global convergence of trust-region methods with `η > 0`): three slips in the proof,
  none affecting the conclusion. The bound (4.34), `f (x m) - f (x (l + 1)) ≥ η c₁ ε R`, sums the radii `Δ k` along a
  path of length `R` as if `‖p k‖ ≤ Δ k`, while the theorem assumes only `‖p k‖ ≤ γ Δ k` (4.25); the correct bound has
  `R / γ`. The case split between (4.34) and (4.35) must run over the steps taken only: a rejected step with a large
  `Δ k` gives no decrease. And `R = min (ε / β₁, R₀)` may equal `R₀`, while the closed ball `B (x m, R₀)` need not lie
  in the open neighbourhood `S (R₀)` on which the gradient is Lipschitz.
  Lean: [`IsTrustRegionRun.tendsto_gradient`](ConvexAnalysis/TrustRegion.lean#ConvexAnalysis.IsTrustRegionRun.tendsto_gradient).
- **Nocedal–Wright, Theorem 4.9** (local superlinear convergence of the trust-region Newton method): two slips in
  the proof (p. 94), neither affecting the conclusion. The Taylor estimate writes the remainder as
  `½ ∫₀¹ pᵀ ∇²f (x k + t p) p dt`, while the integral form has the weight `1 - t` (and Theorem 2.1, which it cites,
  gives the mean value form); the bound `L/4 ‖p k‖³` still holds, the correct one being `L/6 ‖p k‖³`. And "we have
  from (3.33) that `‖x k + p_kᴺ - x⋆‖ = o(‖x k - x⋆‖²)`": (3.33) gives `O(‖x k - x⋆‖²)`, which is what the proof
  needs. The library's proof needs no Taylor formula.
  Lean: [`IsTrustRegionRun.convergesQSuperlinearly_of_hessian`](ConvexAnalysis/TrustRegionLocal.lean#ConvexAnalysis.IsTrustRegionRun.convergesQSuperlinearly_of_hessian).
- **Nocedal–Wright, Theorem 5.5** (Luenberger's eigenvalue bound for conjugate gradients) comes with a sketch only. It
  says that the polynomial with roots at the `k` largest eigenvalues and at `(λ₁ + λₙ₋ₖ) / 2` attains the value
  `(λₙ₋ₖ - λ₁) / (λₙ₋ₖ + λ₁)` "precisely" as its maximum on the other eigenvalues. For `k ≥ 1` and `λ₁ < λₙ₋ₖ` the
  maximum is always strictly smaller, since each factor `|1 - λ / λⱼ|` is below `1` there (for the eigenvalues
  `1, 2, 4` and `k = 1` it is `1/4 < 1/3`); the bound, which is all the theorem needs, holds. The library proves the
  theorem for any set of at most `k` eigenvalues `τ ≥ c / 2` set aside, with the others in `[a, c]`, and the
  Chebyshev rate (5.36), which NW also state without proof.
  Lean: [`IsCGRun.inner_sub_le_of_mem_or_mem_Icc`](ConvexAnalysis/ConjugateGradient.lean#ConvexAnalysis.IsCGRun.inner_sub_le_of_mem_or_mem_Icc),
  [`IsCGRun.inner_sub_le_chebyshev`](ConvexAnalysis/ConjugateGradient.lean#ConvexAnalysis.IsCGRun.inner_sub_le_chebyshev).
- **Nocedal–Wright, Theorem 5.7** (Al-Baali's theorem): the proof assumes `‖∇f (x k)‖ ≥ γ` only for large `k`
  (5.64) but uses it at all earlier iterates in (5.68), and counts `k` instead of `k + 1` terms there. The repair is
  to shrink `γ` to the minimum over the finitely many earlier gradients, which are nonzero while the method runs; the
  library adds the earlier terms as a constant instead.
  Lean: [`nonlinearCG_frequently_norm_lt`](ConvexAnalysis/NonlinearCG.lean#ConvexAnalysis.nonlinearCG_frequently_norm_lt).
- **Nocedal–Wright, Theorem 6.4** (the Broyden class with exact line searches on quadratics) is stated without
  proof. Part (ii) lists the secant equations `B k s j = y j` for `j = k - 1, …, 1`; they hold for `j = 0` as well.
  The hypothesis `φ k ≥ φᶜ` admits the degenerate value `φ k = φᶜ`, at which `B (k + 1)` is singular and the next
  direction undefined; the termination proof here assumes positive definite `B k` (given by `φ k ≥ 0`, as NW state
  in Section 6.3, or by `φ k > φᶜ`), while the hereditary secant equations and the conjugacy hold for every
  symmetric `B₀` and every `φ k` whenever the directions exist, with hypotheses only on the first `k` steps.
  Lean: [`broyden_quadratic_hereditary`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.broyden_quadratic_hereditary),
  [`broydenUpdate_apply_eq_zero`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.broydenUpdate_apply_eq_zero),
  [`broyden_quadratic_pos_of_one_add_mul_pos`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.broyden_quadratic_pos_of_one_add_mul_pos),
  [`broyden_quadratic_eq_zero`](ConvexAnalysis/QuasiNewtonUpdates.lean#ConvexAnalysis.broyden_quadratic_eq_zero).
- **Nocedal–Wright, the remark before Lemma 10.2** (the Levenberg–Marquardt subproblem): it says that when the
  Gauss–Newton step does not lie strictly inside the trust region, there is a `λ > 0` with which the solution
  satisfies `‖p‖ = Δ` and (10.33), and that the lemma verifies this; the lemma gives only `λ ≥ 0`. On the
  boundary the claim fails: if `‖p^GN‖ = Δ` and `J` has full rank, `p^GN` is the solution and `λ = 0` is its only
  multiplier (already for `J = 1`, `r = -1`, `Δ = 1` on `ℝ`). For rank-deficient `J` it fails also strictly
  outside, unless `p^GN` is the minimum-norm Gauss–Newton step: for `J = [1 0]`, `r = -1`, `Δ = 2`, the step
  `p^GN = (1, 5)` lies outside, but `(1, 0)` is a Gauss–Newton step inside, and every solution has only the
  multiplier `0`. Lemma 10.2 itself is correct. The right dichotomy: `λ > 0` iff no Gauss–Newton step lies in the
  closed trust region.
  Lean: [`levenbergMarquardt_pos_iff`](ConvexAnalysis/NonlinearLeastSquares.lean#ConvexAnalysis.levenbergMarquardt_pos_iff).
- **Nocedal–Wright, Theorem 17.1** (limits of global minimizers of the quadratic penalty function are global
  solutions): the proof starts from a global solution `x̄`, which the statement does not provide, and for an
  infeasible problem the conclusion fails: for `min 0` subject to `x² + 1 = 0`, `x = 0` minimizes `Q(·; μ)` for every
  `μ ≥ 0`. NW do consider infeasible problems: after Theorem 17.2 they write "In the case in which the nonlinear
  program (17.1) is infeasible, we often observe convergence of the quadratic-penalty method to stationary points or
  minimizers of ‖c(x)‖²". A feasible point suffices, and a global solution need not exist; the library proves the
  theorem also for inequality constraints and approximate minimizers.
  Lean: [`isMinOn_quadraticPenalty_zero_and_feasibleSet_eq_empty`](ConvexAnalysis/PenaltyMethods.lean#ConvexAnalysis.isMinOn_quadraticPenalty_zero_and_feasibleSet_eq_empty),
  [`isMinOn_of_tendsto_quadraticPenalty`](ConvexAnalysis/PenaltyMethods.lean#ConvexAnalysis.isMinOn_of_tendsto_quadraticPenalty).
- **Nocedal–Wright, Theorem 18.6** (BFGS SQP) prescribes the update "(18.16) (with `r k = s k`)"; with `r k = s k`
  the formula is not the BFGS update. Evidently `r k = y k` is meant (`θ k = 1` in Procedure 18.2, the undamped
  BFGS update "based on (18.13)" announced just before the theorem); a misprint, not formalized.
- **Nocedal–Wright, proof of Theorem 11.3 (i)** (inexact Newton methods): with `ρ (x k) ≤ 1 / (4 β⋆)` and the
  choice `η = 1 / (8 ‖J (x⋆)‖ β⋆)`, the bracket in (11.22) is at most `3/4` for `η k ≤ η`, not `1/2` as NW say;
  Q-linear convergence still follows. A slip only, corrected in the official errata of the 2nd edition (entry 44).
  Lean: [`inexactNewton_tendsto`](ConvexAnalysis/NonlinearEquations.lean#ConvexAnalysis.inexactNewton_tendsto).
  Note: [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).
- **Nocedal–Wright, Theorem 11.5** (local superlinear convergence of Broyden's method) is stated without proof under
  "the assumptions of Theorem 11.2", which do not say whether the Lipschitz part of Theorem 11.2 is meant; NW refer
  to Dennis–Schnabel (Chapter 8) and to Kelley's book, whose proofs assume a Lipschitz Jacobian. The library proves
  it for any modulus of continuity `ω` of `J` at `x⋆` (`‖J y - J x⋆‖ ≤ ω (‖y - x⋆‖)`, `ω` monotone) with the Dini
  condition `∑ k, ω (2⁻ᵏ ρ) < ∞`, which covers Lipschitz and Hölder continuity at `x⋆`: the bounded deterioration
  sums `ω (‖x k - x⋆‖)` along an error that halves at each step. In one dimension continuous differentiability
  suffices (the secant method, where `B k = J (ξ k) → J (x⋆)`); for `n ≥ 2` with a continuous Jacobian only, no
  result is known to us. A misprint: NW cite "Kelley [177, Chapter 6]" for proofs of Theorem 11.5, but Chapter 6
  of Kelley's book treats inexact Newton methods and Chapter 7 Broyden's method (NW's next sentence cites
  [177, Section 7.3]).
  Lean: [`broyden_exists_superlinear_of_summable`](ConvexAnalysis/Broyden.lean#ConvexAnalysis.broyden_exists_superlinear_of_summable),
  [`broyden_superlinear_of_modulus`](ConvexAnalysis/Broyden.lean#ConvexAnalysis.broyden_superlinear_of_modulus),
  [`broyden_exists_superlinear`](ConvexAnalysis/Broyden.lean#ConvexAnalysis.broyden_exists_superlinear).
- **Nocedal–Wright, Theorems 11.6 and 11.7** (Zoutendijk's condition and trust-region methods for nonlinear
  equations) assume `J` Lipschitz and `J` (and in 11.6 `r`) bounded on "a neighborhood `D` of the level set `L`".
  The omitted proof of 11.6 "verifies that `∇f` is Lipschitz continuous on `D`", and 11.7 is to follow from
  Theorems 4.5 and 4.6, which use a uniform neighbourhood `S (R₀)` of the level set. For a general neighbourhood
  the claim about `∇f = Jᵀ r` is false: `J` bounded on `D` makes `r` Lipschitz only along segments in `D`. An
  example on `ℝ²` (suggested by a reviewer, not formalized) has an unbounded level set and `∇f` not Lipschitz even
  on `L`: with `ε (x) = 1 / (1 + eˣ)`, `D = {y > ε (x) / 2} ∪ {y < -ε (x) / 2}`,
  `r = (1 - tanh (y - ε (x)), 0)` above and `(-1 - tanh (y + ε (x)), 0)` below (joined smoothly in between with
  `‖r‖ > 1`), the points `(x, ±ε (x))` of `L = {‖r‖ ≤ 1}` are `2 ε (x)` apart, while their gradients `(ε' (x), ∓1)`
  differ by `2`. If `L` is bounded in `ℝⁿ`, it is compact, `D` contains some `S (R₀)`, and the theorems hold as
  stated; only for an unbounded level set (or in infinite dimension) is their truth open, so this is a gap in the
  argument, not a known error in the theorems. The library assumes that `D` contains `S (R₀)`, and then needs no
  bound on `r`.
  Lean: [`summable_inner_adjoint_apply_sq_div_of_wolfeConditions`](ConvexAnalysis/NonlinearEquations.lean#ConvexAnalysis.summable_inner_adjoint_apply_sq_div_of_wolfeConditions),
  [`levenbergMarquardt_tendsto_gradient`](ConvexAnalysis/NonlinearLeastSquares.lean#ConvexAnalysis.levenbergMarquardt_tendsto_gradient).
- **Nocedal–Wright, Theorem 11.8** (local quadratic convergence of the trust-region method for nonlinear
  equations): two slips in the proof (pp. 294–295), neither affecting the conclusion. With `f = ½ ‖r‖²` (11.35),
  the bound (11.57) uses `‖r k‖ = f (x k)^{1/2}`, which is `(2 f (x k))^{1/2}` (only a constant changes); and "for
  all `k` sufficiently large, we have `ρ k > 1/4`, and so the trust region radius `Δ k` will not be increased beyond
  this point" should read "decreased", as the next sentence (`Δ k ≥ Δ K`) shows. The library derives the theorem
  from the local theory of Theorem 4.9 applied to `‖r‖² / 2`, for runs of Algorithm 11.5.
  Lean: [`IsEquationTrustRegionRun.convergesQQuadratically_of_isMinOn`](ConvexAnalysis/TrustRegionLocal.lean#ConvexAnalysis.IsEquationTrustRegionRun.convergesQQuadratically_of_isMinOn).
- **Nesterov, Section 2.2.1** (optimality of the general scheme (2.2.7), after Theorem 2.2.2): a slip in an
  intermediate display; all results stand. With `q = μ / L`, `R = ‖x0 - x*‖` and `E = e^{(k + 1) √q}`,
  `(e^{(k + 1) √q / 2} - e^{-(k + 1) √q / 2})² = (E - 1)² / E`, so (2.2.13) gives
  `f (x k) - f* ≤ 2 (4 + q) μ R² E / (3 (E - 1)²) ≤ 10 μ R² E / (3 (E - 1)²)`. The display reads
  `f (x k) - f* ≤ 10 μ R² / (3 (E - 1))`: it drops the factor `E / (E - 1)`, as if
  `(e^{s/2} - e^{-s/2})² ≥ e^s - 1`. It follows from (2.2.13) when `E ≥ 5 / (1 - q)`, so it can fail only for small
  `k`, and it does: at `k = 0`, `f x = L x² / 2` on `ℝ` with `μ = L / 100` and `x 0 = R ≠ 0` has
  `f (x 0) - f* = L R² / 2 > 10 μ R² / (3 (e^{1/10} - 1))`. The conclusions drawn from the display hold: the
  guarantee `f (x k) - f* ≤ ε` for `k > √Q ln (1 + 10 μ R² / (3 ε))` and the iteration bound (2.2.17) follow from
  (2.2.13) under (2.2.14) for every `q ∈ (0, 1]`. With `u = 10 μ R² / (3 ε) ≥ 20 / 3` and `r = √q`, the bound on `k`
  gives `E > e^r (1 + u) ≥ (1 + r) (1 + u)`, and (2.2.13) `≤ ε` follows from `E - 2 + 1/E ≥ (4 + q) u / 5`, which
  holds since `(1 + r) (1 + u) - 2 - (4 + q) u / 5 = (u / 5 - 1) + r + r u (1 - r / 5) > 0`. The library proves the
  hyperbolic bounds of Lemma 2.2.4 and Theorem 2.2.2, the corrected display and both iteration statements. ReasBook
  proves the hyperbolic bounds; we did not find the display there.
  Lean: [`not_sub_le_ten_mul_div_of_quadratic`](ConvexAnalysis/EstimateSequences.lean#ConvexAnalysis.not_sub_le_ten_mul_div_of_quadratic),
  [`IsOptimalMethodRun.sub_le_mul_exp_div`](ConvexAnalysis/EstimateSequences.lean#ConvexAnalysis.IsOptimalMethodRun.sub_le_mul_exp_div),
  [`IsOptimalMethodRun.sub_le_of_lt_mul_log`](ConvexAnalysis/EstimateSequences.lean#ConvexAnalysis.IsOptimalMethodRun.sub_le_of_lt_mul_log),
  [`IsOptimalMethodRun.sub_le_of_lt_mul_log_add`](ConvexAnalysis/EstimateSequences.lean#ConvexAnalysis.IsOptimalMethodRun.sub_le_of_lt_mul_log_add).
  Note: [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).
- **Nesterov, Theorem 3.2.7** (the lower bound `n ln (R / (2ε))` for the convex feasibility problem): the theorem
  holds, and its proof gives the larger number `n log₂ (R / (2ε))`. One slip in the description of the resisting
  oracle: the new box "is always the half of the box `B_m` which does not contain the test point", but the boxes are
  closed, so a test point on the dividing hyperplane lies in both halves. The bound is not affected, since the ball in
  Lemma 3.2.4 lies in the open box; the formal proof uses open boxes. ReasBook proves the theorem as printed, with the
  natural logarithm, also with open boxes.
  Lean: [`FeasibilityProblem.exists_forall_query_notMem`](ConvexAnalysis/FeasibilityLowerBound.lean#ConvexAnalysis.FeasibilityProblem.exists_forall_query_notMem),
  [`FeasibilityProblem.exists_forall_query_notMem_of_le_logb`](ConvexAnalysis/FeasibilityLowerBound.lean#ConvexAnalysis.FeasibilityProblem.exists_forall_query_notMem_of_le_logb).
- **Nesterov, Theorem 3.3.1 and Example 3.3.1** (the level method; the slow worst case of Kelley's method): three
  harmless slips; both results stand, with the printed iteration count. In the proof of the theorem, the condition
  `δ_(k(j)) ≤ δ_(p(j)) / (1 - α) < δ_(k(j)+1) ≡ δ_(p(j+1))` on the groups of iterations needs the index
  `k(j) - 1 = p(j + 1)`, and the group sizes add up to the number `N + 1` of the indices `0, …, N`, not to `N`. In the
  example, `f (0, x)` is said to be `1/4` for all `x` in the ball of radius `1/2`; this holds on its boundary, where the
  test points of the second stage lie. The lower bound `(1/4)^(k (√3/2)^(n-1))` holds for one choice of the minimizers
  of the models, as the construction in the book shows; its concluding sentences do not repeat this. With another choice
  the method reaches the minimizer with the third test point. ReasBook states the theorem with the length of the groups
  of iterations as a hypothesis, and the lower bound of the example for some sequence of test points, not for a run of
  the method.
  Lean: [`IsLevelRun.exists_gap_le`](ConvexAnalysis/LevelMethod.lean#ConvexAnalysis.IsLevelRun.exists_gap_le),
  [`KelleyLowerBound.exists_isKelleyRun_rpow_le`](ConvexAnalysis/KelleyLowerBound.lean#ConvexAnalysis.KelleyLowerBound.exists_isKelleyRun_rpow_le),
  [`KelleyLowerBound.exists_isKelleyRun_apply_two_eq_zero`](ConvexAnalysis/KelleyLowerBound.lean#ConvexAnalysis.KelleyLowerBound.exists_isKelleyRun_apply_two_eq_zero).
- **Nocedal–Wright, Example 13.1** (a run of the simplex method): errors in the worked numbers. The pivots and the
  points are right, and for the stated objective `-4 x₁ - 2 x₂` the example is a valid run of Bland's rule, ending at
  `(11/3, 4/3, 0, 0)` with value `-52/3`. The printed multipliers, reduced costs and objective values are those of the
  objective `-3 x₁ - 2 x₂`. At the second iteration the direction is `d = (3/4, 1/4)` for both objectives, not
  `(3/2, -1/2)` (the printed step `x₂⁺ = 4/3` fits `(3/4, 1/4)`). At the third iteration the printed `s₄ = 7/3` is wrong
  for both objectives: it is `2/3` for `-3 x₁ - 2 x₂` and `4/3` for `-4 x₁ - 2 x₂`.
  Lean: the run and the checks `nw_edgeDir₁`, `nw_reducedCost₁`, `nw_reducedCost₂` in
  [`verify/NonVacuity.lean`](verify/NonVacuity.lean) (section `SimplexMethod`).
- **Nocedal–Wright, Section 16.5** (the active-set method for convex QP): the specification of Algorithm 16.3 is
  incomplete for positive semidefinite `G`. The section treats positive semidefinite `G` and assumes `q` bounded on the
  feasible set, but solves the subproblem (16.39) "since `G` is positive definite". For positive semidefinite `G`,
  (16.39) can be unbounded below although `q` is bounded below on the feasible set: for `min x` s.t. `x ≥ 0` from
  `x₀ = 1` the working set must be empty and (16.39) is `min p` over `ℝ`; for `min x` s.t. `0 ≤ x ≤ 1` the same
  happens after the drop step from the vertex `x₀ = 1` with `W₀ = {x ≤ 1}`. Algorithm 16.3 is then not defined. A
  charitable reading: at that line NW assume `G` positive definite, and their finite-termination argument is titled
  for strictly convex QPs. In Section 16.8 they sketch the remedy for indefinite `G`: move along a non-ascent direction
  of negative curvature in the working null space until a constraint blocks, and if none does, the problem is
  unbounded. For positive semidefinite `G` the same works with a direction `d` in the working null space with
  `G d = 0` and `(G x + c)ᵀ d < 0`; since `q` is bounded below on the feasible set, some constraint blocks, which is
  presumably why NW assume boundedness. So this is a gap in the statement of the algorithm, not a wrong method. For
  positive definite `G`, or when the subproblems have solutions, and under NW's assumption `α k > 0` whenever
  `p k ≠ 0` (degenerate steps can cycle, as NW say), the method terminates at a solution. The library's step relation
  admits no step where (16.39) has no solution, so a run of it can end at a non-solution there.
  Lean: [`exists_not_isMinOn_of_forall_not_isActiveSetStep`](ConvexAnalysis/ActiveSetMethod.lean#ConvexAnalysis.exists_not_isMinOn_of_forall_not_isActiveSetStep),
  [`exists_isActiveSetStep_not_isMinOn`](ConvexAnalysis/ActiveSetMethod.lean#ConvexAnalysis.exists_isActiveSetStep_not_isMinOn),
  [`activeSet_terminates_of_exists_isEQPSolution`](ConvexAnalysis/ActiveSetMethod.lean#ConvexAnalysis.activeSet_terminates_of_exists_isEQPSolution),
  [`activeSet_terminates`](ConvexAnalysis/ActiveSetMethod.lean#ConvexAnalysis.activeSet_terminates).
- **Nocedal–Wright, Theorem 19.1** speaks of "all limit points `x̂` of `{x_k}`" for the iterates of Algorithm 19.1,
  whose index `k` counts the inner iterations too; the proof uses `E(x_k, s_k, y_k, z_k; μ_k) ≤ μ_k`, which holds
  only at the outer iterates, where the inner stop test is met, and Exercise 19.2 (b) refers to this condition, so
  the outer iterates are meant. Read for all iterates, the first claim is false: for `min 0` subject to
  `x₀ + x₁² = 0` on `ℝ²` (LICQ everywhere), the exact Hessian of the Lagrangian vanishes at the multiplier `0`, so
  (19.6) is singular but solvable, and the iterates `(1, 0), (0, 1 - δ), (δ² - 1, 1)`, with an outer iteration at
  `(δ² - 1, 1)` and `δ = 2^-(j+2)`, form a run with `μ_k → 0` whose limit point `(1, 0)` is infeasible. Taking one
  solution of the consistent system is a run of Algorithm 19.1, which says "Solve (19.6)"; NW concede that the
  matrix can be singular (Section 19.3, "Handling nonconvexity and singularity", the reason for their inertia
  correction). Whether a run in which every primal–dual matrix is nonsingular (as the inertia correction (19.25)
  would ensure) can have an infeasible limit point is not settled here. The library states the theorem for the
  outer iterates.
  Lean: [`exists_basicIP_mapClusterPt_notMem_feasibleSet`](ConvexAnalysis/InteriorPointNLP.lean#ConvexAnalysis.exists_basicIP_mapClusterPt_notMem_feasibleSet),
  [`basicIP_exists_isKKTPoint`](ConvexAnalysis/InteriorPointNLP.lean#ConvexAnalysis.basicIP_exists_isKKTPoint).
  Note: [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).
- **Neumaier, Proposition 3.1.11**, (31) there: for an interval matrix `A`, `⟨A⟩ ≥ ⟨Ǎ⟩ - rad A` "with equality
  iff `0 ∉ A_ii`" for all `i`. Read literally, the "only if" fails: for the `1 × 1` matrix `A = ([0, 2])` both sides
  are `0`. Presumably an `int` was dropped: the proof says "apply the corresponding rules for the scalar case", and
  the scalar rule (Proposition 1.6.2 (10)) reads "with equality iff `0 ∉ int(a)`", with the open interior
  `int(a) = (inf a, sup a)`. With it the statement is correct: equality holds iff `rad A_ii ≤ |Ǎ_ii|` for all `i`.
  (Neumaier's interior of an interval matrix, p. 78, keeps thin entries, so the scalar `int` is the one meant.)
  Proposition 3.7.1 (2) restates the matrix rule with "if" only, which is correct.
  Lean: [`comparison_eq_mid_sub_rad_zero_two`](ConvexAnalysis/MMatrices.lean#ConvexAnalysis.IntervalArith.comparison_eq_mid_sub_rad_zero_two),
  [`comparison_eq_iff`](ConvexAnalysis/MMatrices.lean#ConvexAnalysis.IntervalArith.comparison_eq_iff).
- **Neumaier, Example 3.6.2**: errors in the worked numbers of an example whose conclusion stands. For the tridiagonal
  matrix `A = tridiag(-1, 2, -1)` and `u_i = (i + 1)(n + 1 - i)`, the book states `A u = (n + 3, 2, …, 2, n + 3)`;
  for `n ≥ 2` the last entry is `2` (`n = 3`: `A u = (6, 2, 2)`). The vector `u_i = i (n + 1 - i) + n + 1` gives the
  stated `A u`. Either vector shows that `A` is an M-matrix.
  Lean: [`tridiagonal_mulVec_three`](ConvexAnalysis/MMatrices.lean#ConvexAnalysis.tridiagonal_mulVec_three).
- **Neumaier, Section 3.7**, after (9): "the matrix in Example 3.4.1 is diagonally dominant, and hence an M-matrix".
  Its off-diagonal entries are `[-1, 1]`, so it is not an M-matrix; "H-matrix" is evidently meant (a misprint), as
  the next paragraph says "strictly diagonally dominant, and hence an H-matrix".
  Lean: [`not_isMMatrix_butterfly`](ConvexAnalysis/MMatrices.lean#ConvexAnalysis.IntervalArith.not_isMMatrix_butterfly),
  [`isStrictlyDiagDominant_butterfly`](ConvexAnalysis/MMatrices.lean#ConvexAnalysis.IntervalArith.isStrictlyDiagDominant_butterfly).
- **Bauschke–Combettes, Proposition 6.19 (ii) (b), (c)**: the linear subspace of finite codimension must be closed,
  as in Fact 2.28, which the proof cites; the natural reading supplies the missing word. Without it the statement
  fails: the kernel of a discontinuous linear functional has codimension one, and `0 ∉ sri (ker φ)` (with `L = Id`
  and the other subspace `{0}`). With a closed subspace of finite codimension, the other subspace need not be closed.
  ReasBook states both parts with a closed subspace, the corrected form.
  Lean: [`zero_notMem_strongRelativeInterior_ker`](ConvexAnalysis/GeneralizedInteriors.lean#ConvexAnalysis.zero_notMem_strongRelativeInterior_ker),
  [`finrank_quotient_ker`](ConvexAnalysis/GeneralizedInteriors.lean#ConvexAnalysis.finrank_quotient_ker),
  [`zero_mem_strongRelativeInterior_sub_image_of_finiteDimensional_quotient`](ConvexAnalysis/GeneralizedInteriors.lean#ConvexAnalysis.zero_mem_strongRelativeInterior_sub_image_of_finiteDimensional_quotient).
- **Horst–Tuy, Theorem XI.1** (no algorithm that uses finitely many evaluations finds a global minimizer of every
  `L`-Lipschitz function on an interval): the proof (p. 605) lowers `f` between the answer `x*` and its left neighbour
  `xʲ` under the condition `f (x*) > f (xʲ) - L (xʲ - x*)`, which can never hold for `xʲ < x*`; `x* - xʲ` is meant
  (a misprint). The intended condition fails when `f` falls with slope `L` from `xʲ` to `x*`, so the proof needs a
  suitable `f`, for example a constant one. The theorem holds, also for a number of evaluations chosen by a stopping
  rule from the values seen, on `[0, 1]ⁿ`.
  Lean: [`ZeroOrder.exists_lipschitzWith_lt_output`](ConvexAnalysis/GlobalComplexity.lean#ConvexAnalysis.ZeroOrder.exists_lipschitzWith_lt_output),
  [`ZeroOrder.exists_lipschitzWith_lt_output_find`](ConvexAnalysis/GlobalComplexity.lean#ConvexAnalysis.ZeroOrder.exists_lipschitzWith_lt_output_find).
  Note: [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112).
- **Horst–Tuy, Section X.4.3** (spatial branch and bound for jointly constrained bilinear problems): the
  cross-references are shifted, with no effect on the mathematics. Algorithm X.6 cites "Proposition X.19 (i) and
  Proposition X.20" for the envelopes (meaning Propositions X.16 (i) and X.17); Proposition X.18 speaks of
  "Algorithm X.5" and "problem (91)" (meaning Algorithm X.6 and problem (94)), its proof calls itself
  "Proposition X.21", and the remark after it (p. 600) again names "Algorithm X.5".
  Lean: [`McCormick.lean`](ConvexAnalysis/McCormick.lean) (module docstring).
- **Horst–Tuy, Sections VII.1 and VII.3** (conical and simplicial subdivisions): slips with no effect on the results.
  In Example VII.2 (p. 335) the proof that the centroid of the vertices with a long edge satisfies (11) bounds every
  `‖vʲ - vⁱ‖`, `i, j ∈ I(Z)`, by `ρ δ(Z)`, which fails when `vⁱ`, `vʲ` span a longest edge; the claim holds since the
  term `j = i` vanishes. In the proof of Lemma VII.4 (p. 332), "`ρ δ(i, Z_s) > δ(Z_s)`" should read
  `δ(i, Z_s) > ρ δ(Z_s)`; in the definition of the test index (p. 354), "(21)" should read (28). In the branch and
  bound variant (p. 320), "`β(Q) > α` if and only if `μ(Q) ≤ 1`" should read `β(Q) ≥ α` (`β(Q) = α` when `μ(Q) ≤ 1`),
  and Step 2 of Algorithms VII.1* (p. 322) and VII.2 (p. 325) defines the kept cones by `β(Q) ≥ γ_k - ε` where the
  proof uses `β(Q) < γ_k - ε`. The rule (*) of Section VII.1.6 (p. 314) prescribes an ω-subdivision if
  `μ(Q*) - 1 > η_k`, the paragraph after it if `μ(Q*) - 1 ≤ η_k`; which one Tuy (1991) means was not checked. In the
  proof of Proposition VII.5 (p. 308), the eccentricity is written with the point `w = ω(Q)` where the subdivision
  point `u` is meant (its eccentricity tends to `1`, so by Lemma VII.1 the steps are eventually not bisections and
  `u = w`), and the conclusion that the limit `w*` is a vertex uses the strict convexity of the Euclidean norm without
  saying so.
  Lean: [`isUtkinPoint_farCentroid`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.isUtkinPoint_farCentroid),
  [`IsNestedSeq.diam_succ_lt_or_card_farSet_lt`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.IsNestedSeq.diam_succ_lt_or_card_farSet_lt),
  [`SimplicialSubdivision.lean`](ConvexAnalysis/SimplicialSubdivision.lean) and
  [`ConicalBranchAndBound.lean`](ConvexAnalysis/ConicalBranchAndBound.lean) (module docstrings).
- **Horst–Tuy, Proposition V.5** (the cut and split algorithm for concave minimization over a polytope is finite if the
  hyperplanes do not cut off points generated earlier, unless the incumbent is optimal): the proof (p. 210) has a gap.
  It bounds the distance from `0` to the hyperplanes `H_j` below because the half-spaces `L_j` contain the polytope
  spanned by `0`, the points `θᵢ eᵢ` and the first point `ω⁰`. As `0` is a vertex of this polytope, this does not
  follow: for all large `M` the half-space `x - M y ≤ 1` contains `0`, `e₁`, `e₂` and a given point `ω⁰` with positive
  coordinates, and its boundary is at distance `1 / √(1 + M²)`. The proposition holds: `D` has interior points (assumed
  on p. 181), so by the continuity of `f` the better point `x*` of the proof can be chosen with positive coordinates.
  The hyperplanes of the cones that contain `x*` separate it from `0`, which bounds their coefficients below as well.
  Lean: [`not_forall_dotProduct_smul_le_one`](ConvexAnalysis/ConcaveCuttingPlanes.lean#ConvexAnalysis.not_forall_dotProduct_smul_le_one).
- **Horst–Tuy, Theorem V.3** (finiteness of the facial cut algorithm, pp. 198–199): Algorithm V.2 allows the initial
  threshold `δ₀ = 0`. Then no facial cut is ever made, the algorithm is Algorithm V.1, whose finiteness needs bounded
  cuts (Theorem V.2), and the bound `‖πᵏ‖ ≤ 1 / δ` in the proof is void. With `δ₀ > 0` the theorem holds.
  Lean: [`not_forall_mem_facialCut`](ConvexAnalysis/ConcaveCuttingPlanes.lean#ConvexAnalysis.not_forall_mem_facialCut).
- **Horst–Tuy, Theorem VI.2** (outer approximation of an unbounded convex set `D`, p. 237): the hypothesis that `{f = α}`
  is bounded for some `α < f (x⁰)` admits constant functions `f`, with the empty level set, and for these the conclusion
  fails: on `D = {x > 0, x y ≥ 1}` from the quadrant with `x⁰ = (2, 2)`, every vertex of the relaxation is a minimizer,
  and the choice of the rightmost one gives the unbounded sequence `(2, 0), (4, 0), (4 + 2√3, 0), …`
  (`D = {g ≤ 0}` with the convex function `g = √((x - y)² + 4) - (x + y)`). For nonconstant
  `f` the statement is fine (in dimension one the method stops after at most two cuts); the theorem in Lean assumes that `{f ≥ α}` is bounded. The example is on paper only.
  Lean: [`isBounded_range_and_isMinOn_supportingHyperplane`](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#ConvexAnalysis.isBounded_range_and_isMinOn_supportingHyperplane),
  [`forall_mem_and_exists_lt_of_mapClusterPt`](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#ConvexAnalysis.forall_mem_and_exists_lt_of_mapClusterPt).

- **Horst–Tuy, Chapters VIII and IX** (decomposition; special problems of concave minimization): gaps and slips with no
  effect on the results. The proof of Proposition IX.2 (p. 450: a unique best response `ȳ` makes `x̄` a local minimizer)
  replaces the minimum over `Y` by the minimum over its vertices, which covers bounded `Y` only; for unbounded polyhedra
  one also needs that `F (x, ·)` stays bounded below for `x` near `x̄`, which follows from the uniqueness of `ȳ`. The proof
  of Proposition IX.8 (p. 485: the linear complementarity problem as a mixed integer program) sets
  `α = 1 / max {xᵢ, Mᵢ x + qᵢ}`, which violates the constraint `α ≤ 1` if the maximum is less than `1`;
  `1 / max {1, xᵢ, Mᵢ x + qᵢ}` works. Proposition IX.6 (a solution of the complementarity problem at an extreme point, p. 470), called
  an immediate consequence, needs the minimum principle for concave functions on unbounded sets. The proof of
  Proposition VIII.3 (p. 384) cites "Proposition VII.2" (meaning VIII.2), and the statement of Lemma VIII.1 (p. 396, headed
  "Lemma VII.1") has "If" for its left-hand side `Δf`. In (19) on p. 395 the number `ηⱼ` of the Pardalos–Rosen bound is
  printed as `min {1, |2 x̄ⱼ / βⱼ| - 1}` instead of `min {1, |2 x̄ⱼ / βⱼ - 1|}`; as printed it can be negative, and
  `0 ≤ η ≤ 1`, which the proof and the remark `σ ∈ [1/4, 1]` (p. 398) use, fails. In Section VIII.4, (26) and (27) (p. 404) and the
  master problem (pp. 405–406) have `x⁰`, `xᵏ` for the variable `x`, (28) (p. 408) has `A x + B y ≤ 0` for `≤ c`, and in the
  proof of Corollary VIII.3 (p. 410) the cuts at `(x, t) + λ (z, s)` should read `(A (x + λ z) - c) v ≤ 0` and
  `(A (x + λ z) - c) w ≤ t + λ s`.
  Lean: [`eventually_forall_le_polyhedron`](ConvexAnalysis/SpecialConcaveProblems.lean#ConvexAnalysis.eventually_forall_le_polyhedron),
  [`exists_lcp_iff_exists_mip`](ConvexAnalysis/SpecialConcaveProblems.lean#ConvexAnalysis.exists_lcp_iff_exists_mip),
  [`exists_mem_extremePoints_isComplementaritySolution`](ConvexAnalysis/SpecialConcaveProblems.lean#ConvexAnalysis.exists_mem_extremePoints_isComplementaritySolution),
  [`pardalosRosenEta_mem_Icc`](ConvexAnalysis/Decomposition.lean#ConvexAnalysis.pardalosRosenEta_mem_Icc),
  [`exists_sum_quadratic_sub_ge`](ConvexAnalysis/Decomposition.lean#ConvexAnalysis.exists_sum_quadratic_sub_ge).

- **Gonzaga–Karas–Vanti, Algorithm 3.2** (the same preprint, p. 14): the paper concludes that the inner loop of the
  optimality phase "always terminates", from `z k ∉ F̄ k` ("by construction") and a lemma for `z k` near a feasible
  nonstationary point; `F̄ k` is the region forbidden by the filter with the temporary entry
  `(f (x k) - α h (x k), (1 - α) h (x k))`. Let `p` be the projected gradient direction at `z k`. (1) At a feasible
  iterate `z k = x k`, and the temporary entry is the pair of `z k` itself, so `z k ∈ F̄ k`. If `p ≠ 0`, the loop
  terminates nevertheless, at feasible and infeasible iterates: every entry has an infeasibility above that of `z k` or
  an objective value at least `f (z k)`, and the small trial steps decrease `f`. (2) If `p = 0` and `z k` is
  infeasible, the loop need not terminate with the paper's strict test `ared > η pred`: for `min y₁² / 2` subject to
  `y₀ = 0`, `α = 1/4`, `B = 0`, `x = (4, 0)` and the acceptable point `z = (1, 0)`, every step into `L(z)` has
  `pred = 0` and `ared ≤ 0`. Algorithm 2.1 stops "with success" if `z k` is stationary, but p. 4 uses this word for
  feasible points; whether `p = 0` at an infeasible point is meant to be included is not clear from the text (the
  algorithm would then stop at an infeasible point). The convergence theorems are not affected, since the paper assumes
  infinite sequences for them. The runs in Lean use the test `ared ≥ η pred`, which accepts `d = 0` in case (2).
  Lean: [`IsProjectedGradientStep.exists_optimalityPhase`](ConvexAnalysis/TrustRegionFilter.lean#ConvexAnalysis.IsProjectedGradientStep.exists_optimalityPhase),
  [`IsProjectedGradientStep.exists_forall_acceptable`](ConvexAnalysis/TrustRegionFilter.lean#ConvexAnalysis.IsProjectedGradientStep.exists_forall_acceptable),
  [`not_mul_predictedReduction_lt_of_mem_linearizedSet`](ConvexAnalysis/TrustRegionFilter.lean#ConvexAnalysis.not_mul_predictedReduction_lt_of_mem_linearizedSet).

- **Beck, the remark before Theorem 7.14** (*First-Order Methods in Optimization*, p. 183; Fan's inequality
  `trace (X Y) ≤ ∑ᵢ λᵢ(X) λᵢ(Y)` for symmetric matrices with eigenvalues in decreasing order): the sentence says that
  equality holds if and only if `X` and `Y` are simultaneously orthogonally diagonalizable. The diagonalization must
  also put both lists of eigenvalues in the same order: for `diag(1, 0)` and `diag(0, 1)` the left side is `0` and the right
  side `1`. Theorem 7.14 itself asks for this and is correct, so nothing else in the chapter is affected.
  Lean: [`trace_mul_eq_sum_eigenvalues_iff`](ConvexAnalysis/SpectralFunction.lean#ConvexAnalysis.trace_mul_eq_sum_eigenvalues_iff),
  [`trace_mul_lt_sum_eigenvalues_diagonal`](ConvexAnalysis/SpectralFunctionExamples.lean#ConvexAnalysis.trace_mul_lt_sum_eigenvalues_diagonal).
- **Bolte–Nguyen–Peypouquet–Suter 2017, Corollary 6 (ii)** (a global error bound `dist (x, argmin f) ≤ φ (f x)` for a
  convex `f` with minimum `0` gives the global inequality `φ' (f x) ‖u‖ ≥ c` for subgradients `u`; read in the public
  version, arXiv:1510.08234v3, the published version was not compared): the condition of moderate behaviour,
  `s φ' s ≥ c φ s`, is required for `s` in `(0, r₀)`, and `r₀` is not introduced in the corollary. The paper defines moderate
  behaviour on the whole interval on which `φ` is given, here `(0, ∞)`, and with this reading the corollary is
  correct. For a fixed `r₀ > 0`, as in the local Theorem 5, the condition is too weak: for
  `f x = max (10 |x|) (100 |x| - 90)`, `φ s = s / 100 + 2 (1 - exp (-s))`, `c = 1/2` and `r₀ = 1` the conclusion fails at
  `x = 9/10`. The values of `f` that occur are what matters. Theorem 5 is not affected.
  Lean: [`exists_errorBound_moderate_near_zero_and_deriv_mul_norm_lt`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.exists_errorBound_moderate_near_zero_and_deriv_mul_norm_lt),
  [`HasSubgradientAt.le_deriv_mul_norm_of_errorBound`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.HasSubgradientAt.le_deriv_mul_norm_of_errorBound)
  (the corollary with the condition on `(0, ∞)`),
  [`ConvexFun.hasKLPropertyAt_of_errorBound`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.ConvexFun.hasKLPropertyAt_of_errorBound).

- **Clarke, Proposition 6.4.3** (*Optimization and Nonsmooth Analysis*, p. 239; exact penalties for calm problems): the statement is
  correct. The proof (p. 240) makes the points `x_k` feasible with the perturbations `p_i = max(g_i(x_k), 0)` and `q_j = |h_j(x_k)|`. Since
  the perturbed constraints are `g + p ≤ 0` and `h + q = 0`, the signs must be the opposite ones and the absolute value must be
  dropped: `p_i = -max(g_i(x_k), 0)` and `q_j = -h_j(x_k)`. The norms are the same, and the rest of the proof is unchanged.
  Lean: [`exists_mem_perturbedFeasibleSet_norm_eq`](ConvexAnalysis/ConstraintRegularity.lean#ConvexAnalysis.exists_mem_perturbedFeasibleSet_norm_eq),
  [`IsCalmProblemAt.exists_isLocalMinOn_add_mul_max`](ConvexAnalysis/CalmProblem.lean#ConvexAnalysis.IsCalmProblemAt.exists_isLocalMinOn_add_mul_max).

- **Clarke, Theorem 2.6.6** (*Optimization and Nonsmooth Analysis*, pp. 72–73; chain rule for `g ∘ F`): equality is stated for `g`
  "strictly differentiable at x". It has to be at `F(x)`, where the proof uses it; `g` need not even be defined on the space of `x`. A misprint without consequences.
  Lean: [`clarkeSubdifferentialDual_comp_eq_image_clarkeJacobian`](ConvexAnalysis/ClarkeJacobian.lean#ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_image_clarkeJacobian).
- **Clarke, Theorem 7.1.1** (same book, p. 253; the inverse function theorem for Lipschitz maps): the statement is correct. The inverse `G` is defined at the end of the proof (p. 255) on a ball `V` around `F(x₀)` and takes its
  values in the ball `x₀ + r B` on which the lower bound for `F` was shown. The neighborhood `U` on which `G(F(u)) = u` is claimed is there any neighborhood of `x₀` with `F(U) ⊆ V`. It must also lie in
  `x₀ + r B`: for a point `u ∈ U` outside this ball `G(F(u)) = u` is impossible. With this condition, which a smaller `U` satisfies, the proof is complete.
  Lean: [`exists_openPartialHomeomorph_of_bijective`](ConvexAnalysis/LipschitzInverse.lean#ConvexAnalysis.exists_openPartialHomeomorph_of_bijective).
- **Clarke, Theorem 2.5.8** (same book, pp. 68–69; interior vectors of the tangent cone): the statement is correct. In the proof, inequality (4) says for the gradients of the distance
  function near `x` only that `v · ∇d_C(y) ≤ 0`, for the one vector `v`. The integral at the end needs `w · ∇d_C(y) ≤ 0` for all `w` in `v + εB`. This follows from (3), which bounds `v · z` by `-k |z|`: near `x`
  the gradients of length 1 satisfy `v · ∇d_C(y) ≤ -k/2`, so that every `w` with `|w - v| ≤ k/2` is good enough, and `ε` has to be chosen accordingly.
  Lean: [`eventually_clarkeDeriv_infDist_nonpos`](ConvexAnalysis/ClarkeConeGeometry.lean#ConvexAnalysis.eventually_clarkeDeriv_infDist_nonpos),
  [`mem_interior_clarkeTangentCone_iff`](ConvexAnalysis/ClarkeConeGeometry.lean#ConvexAnalysis.mem_interior_clarkeTangentCone_iff).

## Weaker hypotheses than in the source

- **Nesterov, Theorems 5.1.13, 5.1.16, 5.2.1 and 5.2.2** (self-concordant functions: existence of the minimizer, local
  convergence of Newton's method): in Hilbert spaces instead of finite dimension, with a third derivative that need not
  be continuous. The standing assumption that the domain contains no line is not needed for Theorems 5.1.12, 5.2.1, 5.2.2
  and the bound (5.1.26), which only use a Newton direction, a solution `p` of `∇²f(x) p = ∇f(x)`. For existence and
  uniqueness of the minimizer it is replaced by a coercive Hessian at one point of the domain (in finite dimension, a
  domain without lines gives this); the Hessian is then coercive at every point. ReasBook proves these theorems in
  finite dimension, with a positive definite Hessian (complete on its branch `book/optimization-lean432`).
  Lean: [`IsSelfConcordantOn.existsUnique_isMinOn`](ConvexAnalysis/SelfConcordantNewton.lean#ConvexAnalysis.IsSelfConcordantOn.existsUnique_isMinOn),
  [`IsSelfConcordantOn.exists_coercive`](ConvexAnalysis/SelfConcordant.lean#ConvexAnalysis.IsSelfConcordantOn.exists_coercive).
- **Nesterov, Theorems 5.3.7–5.3.11 and Corollary 5.3.4** (self-concordant barriers): in Hilbert spaces. Inequality
  (5.3.11) holds without the assumption `⟨∇F(x), y - x⟩ ≥ 0`. The gap bound (5.3.23) on the central path holds for every
  point of the closed domain in place of the optimal value, without boundedness; (5.3.24) and Theorem 5.3.11, with an
  explicit number of steps, need a Hessian that is coercive at one point instead (in finite dimension, a domain without
  lines gives this). The comparison (5.3.17) of the Hessians with the one at the analytic center needs only that the
  center exists; in finite dimension this goes beyond bounded domains only for domains that contain lines.
  In Corollary 5.3.2 one ray `x + t h` in the domain is enough. ReasBook proves these results in finite dimension with
  the hypotheses of the book, partly with a positive definite Hessian in place of a domain without lines (complete on
  its branch `book/optimization-lean432`).
  Lean: [`IsSelfConcordantBarrier.sq_div_sub_le_inner`](ConvexAnalysis/SelfConcordantBarrier.lean#ConvexAnalysis.IsSelfConcordantBarrier.sq_div_sub_le_inner),
  [`IsSelfConcordantBarrier.localNorm_center_le`](ConvexAnalysis/SelfConcordantBarrier.lean#ConvexAnalysis.IsSelfConcordantBarrier.localNorm_center_le),
  [`IsPathFollowingRun.complexity`](ConvexAnalysis/SelfConcordantBarrier.lean#ConvexAnalysis.IsPathFollowingRun.complexity).
- **Nesterov, Theorem 5.1.14** (recession directions of self-concordant functions): the hypothesis that the line
  `x - τ h` reaches the boundary of the domain is not needed. ReasBook keeps this hypothesis.
  Lean: [`IsSelfConcordantOn.localNorm_le_of_forall_inner_nonpos`](ConvexAnalysis/SelfConcordantNewton.lean#ConvexAnalysis.IsSelfConcordantOn.localNorm_le_of_forall_inner_nonpos).
- **Nesterov, Theorem 3.3.1** (the level method): the bound holds in any real inner product space for a bounded convex
  `Q`, which need not be closed as long as the projections exist, with the infimum of the model in place of its minimum,
  and with a bound for the subgradients that the oracle returns. Subgradients of `f + ι_Q` suffice, so `f` is needed
  only on `Q`. (For ReasBook see the entry on this theorem above.)
  Lean: [`IsLevelRun.add_one_mul_sq_gap_le`](ConvexAnalysis/LevelMethod.lean#ConvexAnalysis.IsLevelRun.add_one_mul_sq_gap_le).
- **Criticality of DCA cluster points** needs only lower semicontinuity of `g` and `h`: no strong convexity,
  convexity or lower bound on `g - h`. Along a subsequence on which the primal and dual iterates both converge, the
  limit is critical in any real inner product space; a cluster point of the primal iterates is critical when the dual
  iterates are bounded and the space is proper (finite-dimensional).
  Lean: [`IsDCASeq.hasSubgradientAt_of_tendsto`](ConvexAnalysis/DCProgramming.lean#ConvexAnalysis.IsDCASeq.hasSubgradientAt_of_tendsto),
  [`IsDCASeq.exists_hasSubgradientAt_of_mapClusterPt`](ConvexAnalysis/DCProgramming.lean#ConvexAnalysis.IsDCASeq.exists_hasSubgradientAt_of_mapClusterPt).
- **Convex envelope bounds in simplicial branch and bound** (Horst–Tuy, Proposition IV.3 (40)) need only continuity
  of `f` on the initial simplex, no concavity, and the feasible set may be any closed subset.
  Lean: [`exists_isMinOn_and_tendsto_envelopeBound`](ConvexAnalysis/SimplicialBranchAndBound.lean#ConvexAnalysis.Simplicial.exists_isMinOn_and_tendsto_envelopeBound).
- **Spatial branch and bound with McCormick bounds** (Horst–Tuy, Proposition X.18, for `f (x) + ∑ i, x i y i + g (y)` with
  `f`, `g` convex on an open set containing the box and a closed convex constraint set): convergence needs only
  continuity of the non-bilinear part on the box; the feasible set may be any closed subset of the box, and the
  products any `∑ A i j x i x j`, as the McCormick gap is at most `∑ |A i j| (u i - l i) (u j - l j) / 4`.
  Horst–Tuy's proof uses the convexity of `f`, `g` only for their continuity; the convexity of `f`, `g` and of the
  constraint set is what makes the bounding subproblems convex. The Lean theorem is for best-first selection and longest-edge bisection, a special case of
  Horst–Tuy's bound-improving selection and exhaustive subdivision.
  Lean: [`exists_isMinOn_and_tendsto_mcCormick`](ConvexAnalysis/McCormick.lean#ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_mcCormick),
  [`isMinOn_of_mapClusterPt_of_le_incumbent_mcCormick`](ConvexAnalysis/McCormick.lean#ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_of_le_incumbent_mcCormick),
  [`sub_mcCormickRelaxation_le`](ConvexAnalysis/McCormick.lean#ConvexAnalysis.sub_mcCormickRelaxation_le).
- **The normal rectangular algorithm** (Horst–Tuy, Theorem VII.11 and Corollary VII.9, the method of Falk and
  Soland for separable concave minimization): Horst–Tuy assume a polytope `D` and basic optimal solutions of the
  linear programs. Convergence holds for any closed feasible set in the box and any feasible minimizer of the
  relaxation. The proof of normality (Proposition VII.17) differs from Horst–Tuy's and needs no subsequence; in the
  one-sided form used here, which agrees with Horst–Tuy's for concave summands, rule (i) needs only continuity of
  the summands and rule (ii) only the estimates (40). Horst–Tuy's proof (p. 370) treats an earlier cut point as an
  endpoint of the current edge, true only for consecutive cuts but easily repaired by nestedness, and its Lipschitz
  argument misses edges that keep an endpoint of the root edge, a minor point.
  Lean: [`isNormal_falkSoland`](ConvexAnalysis/RectangularBranchAndBound.lean#ConvexAnalysis.BranchAndBound.isNormal_falkSoland),
  [`isNormal_falkSoland_of_isMidpointRule`](ConvexAnalysis/RectangularBranchAndBound.lean#ConvexAnalysis.BranchAndBound.isNormal_falkSoland_of_isMidpointRule),
  [`exists_isMinOn_and_tendsto_falkSoland`](ConvexAnalysis/RectangularBranchAndBound.lean#ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_falkSoland),
  [`isMinOn_of_mapClusterPt_of_le_incumbent_falkSoland`](ConvexAnalysis/RectangularBranchAndBound.lean#ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_of_le_incumbent_falkSoland),
  [`exists_isMinOn_and_tendsto_falkSoland_of_isMidpointRule`](ConvexAnalysis/RectangularBranchAndBound.lean#ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_falkSoland_of_isMidpointRule).
- **Exhaustive simplicial subdivisions** (Horst–Tuy, Propositions VII.4 and VII.6, Lemmas VII.3–VII.6, stated in
  `ℝⁿ`): they hold in every real normed space, with explicit rates (the diameter shrinks by `ρ` within `n` steps
  that cut a longest edge, resp. within `(n + 1) n / 2` steps of Utkin's process), and in Proposition VII.4 the steps
  that count may replace an endpoint of a longest edge by any point satisfying (4). Only the bisection steps of
  Corollary VII.3 use an inner product.
  Lean: [`IsNestedSeq.diam_le_of_card_le`](ConvexAnalysis/SimplicialBranchAndBound.lean#ConvexAnalysis.Simplicial.IsNestedSeq.diam_le_of_card_le),
  [`IsNestedSeq.tendsto_diam`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.IsNestedSeq.tendsto_diam),
  [`IsNestedSeq.diam_add_le`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.IsNestedSeq.diam_add_le),
  [`IsNestedSeq.tendsto_diam_of_isUtkinPoint`](ConvexAnalysis/SimplicialSubdivision.lean#ConvexAnalysis.Simplicial.IsNestedSeq.tendsto_diam_of_isUtkinPoint).
- **Conical branch and bound** (Horst–Tuy, Theorem VII.3, for a polytope in `ℝⁿ` with `0` a vertex, normal subdivision
  and generators on the level surface `f = γ`): convergence holds for any compact feasible set in a real normed space,
  which need not contain the apex `0`, with `f` concave and continuous on the simplex over the root cone, and any
  feasible point of each cone in the normality condition. Stronger here: the generators stay on a fixed hyperplane
  `ℓ = 1`, and normality is the condition `IsConeNormal` for this setting (the evaluated points come close to all
  points `μ • T p i`); it holds for exhaustive subdivisions, while HT's non-exhaustive normal rules (ω-subdivision,
  Proposition VII.5) are not shown to satisfy it.
  Lean: [`exists_isMinOn_and_tendsto_conical`](ConvexAnalysis/ConicalBranchAndBound.lean#ConvexAnalysis.Conical.exists_isMinOn_and_tendsto_conical),
  [`exists_isMinOn_and_tendsto_conical_of_isExhaustive`](ConvexAnalysis/ConicalBranchAndBound.lean#ConvexAnalysis.Conical.exists_isMinOn_and_tendsto_conical_of_isExhaustive),
  [`isNormal_conicalBound`](ConvexAnalysis/ConicalBranchAndBound.lean#ConvexAnalysis.Conical.isNormal_conicalBound).
- **Concave functions along halflines** (Horst–Tuy, Proposition VI.1): a concave function that is bounded below on one
  halfline does not decrease in its direction from any point, in every real vector space, without a topology.
  Lean: [`ConcaveOn.le_apply_add_of_forall_le`](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#ConvexAnalysis.ConcaveOn.le_apply_add_of_forall_le).
- **Linear programs with a reverse convex constraint** (Horst–Tuy, Theorems IX.4, IX.5, Proposition IX.13): the
  optimality criterion needs no concavity of `f` and no polyhedron, only a convex `D` and continuity of `f` for the
  necessity, and only regularity for the sufficiency; the perturbations `ε_k` in Theorem IX.5 need not be convex; the
  regularization `f - ε (‖x‖² + 1)` works for every concave `f`, continuous or not, on every convex set with finitely
  many extreme points.
  Lean: [`isMinOn_reverseConvex_iff`](ConvexAnalysis/SpecialConcaveProblems.lean#ConvexAnalysis.isMinOn_reverseConvex_iff),
  [`isMinOn_of_mapClusterPt_reverseConvex`](ConvexAnalysis/SpecialConcaveProblems.lean#ConvexAnalysis.isMinOn_of_mapClusterPt_reverseConvex),
  [`eventually_isRegularLRCP_sub`](ConvexAnalysis/SpecialConcaveProblems.lean#ConvexAnalysis.eventually_isRegularLRCP_sub).
- **Decomposition** (Horst–Tuy, Theorems VIII.2–VIII.4): the method with the ω-subdivision converges for every closed set
  `Ω` over the box and every lower semicontinuous `g` that is bounded below on `Ω`, if the relaxed node problems have
  solutions (HT: a polyhedron and a linear `g`); with bisection, for every continuous `f` with a box relaxation whose gap
  vanishes with the diameter. The Pardalos–Rosen bound holds for any set over the box. The finiteness of Benders
  decomposition needs neither a bounded projection (HT treat unbounded ones in Section VIII.4.3) nor a lower bound of the
  value function.
  Lean: [`isMinOn_of_mapClusterPt_partialFalkSoland`](ConvexAnalysis/Decomposition.lean#ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_partialFalkSoland),
  [`isMinOn_of_mapClusterPt_partialBoxBound`](ConvexAnalysis/Decomposition.lean#ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_partialBoxBound),
  [`sub_le_mul_of_isMinOn_uniformInterpolant`](ConvexAnalysis/Decomposition.lean#ConvexAnalysis.sub_le_mul_of_isMinOn_uniformInterpolant),
  [`benders_length_le`](ConvexAnalysis/Decomposition.lean#ConvexAnalysis.benders_length_le).
- **Deeper cuts for concave minimization** (Horst–Tuy, Theorem V.4): the improved cut `∑ xᵢ / t'ᵢ ≥ 1` is valid for all
  `t'` with `F (t'ᵢ eᵢ) v ≥ α` for `v ∈ D`, `∑ vᵢ / tᵢ ≥ 1`. That `F` is affine in `v`, that
  `F u v ≥ min (f u) (f v)` and that `t'` is maximal (hence `t' ≥ t`) are not needed.
  Lean: [`one_lt_sum_repr_div_of_generating`](ConvexAnalysis/ConcaveCuttingPlanes.lean#ConvexAnalysis.one_lt_sum_repr_div_of_generating).
- **Outer approximation** (Horst–Tuy, Theorems II.1, II.2): lower semicontinuity of the objective instead of
  continuity; linearization cuts need neither compactness nor continuity of the constraint function.
  Lean: [`IsOuterApproxSeq.isMinOn_of_mapClusterPt`](ConvexAnalysis/OuterApproximation.lean#ConvexAnalysis.IsOuterApproxSeq.isMinOn_of_mapClusterPt).
- **Falk's theorem** on convex envelopes of separable functions (Horst–Tuy, Theorem IV.8): only convexity of each
  factor set and a lower bound, no compactness or semicontinuity.
  Lean: [`convexEnvelope_pi_sum`](ConvexAnalysis/ConcaveMinimization.lean#ConvexAnalysis.convexEnvelope_pi_sum).
- **KKM and Ky Fan's minimax inequality** in any real topological vector space, without the Hausdorff property
  (Granas–Dugundji assume it), and Ky Fan at a single level `c`.
  Lean: [`IsKKMMap.inter_iInter_nonempty_of_isCompact`](ConvexAnalysis/KyFan.lean#ConvexAnalysis.IsKKMMap.inter_iInter_nonempty_of_isCompact),
  [`exists_forall_le_of_isClosed_of_convex`](ConvexAnalysis/KyFan.lean#ConvexAnalysis.exists_forall_le_of_isClosed_of_convex).
- **Coercive variational inequalities**: boundedness of `{x ∈ K | ⟪F x, x - x₀⟫ < 0}` suffices, weaker than the
  coercivity of Granas–Dugundji.
  Lean: [`exists_isVISolution_of_continuousOn_of_coercive`](ConvexAnalysis/VariationalInequality.lean#ConvexAnalysis.exists_isVISolution_of_continuousOn_of_coercive).
- **Uniqueness of the antiderivative** of a subdifferential (Bauschke–Combettes, Proposition 22.19): `∂f ⊆ ∂g`
  suffices instead of `∂f = ∂g`, as in Rockafellar's proof of Theorem 24.9 on `ℝⁿ`. ReasBook proves Rockafellar's
  theorem for `∂f = ∂g` (branch `v4.26.0`); it does not cover Chapter 22 of Bauschke–Combettes.
  Lean: [`ConvexFun.exists_eq_add_const_of_subdifferential_subset`](ConvexAnalysis/CyclicMonotone.lean#ConvexAnalysis.ConvexFun.exists_eq_add_const_of_subdifferential_subset).
- **Cyclic monotonicity of linear maps**: a linear map, continuous or not, is cyclically monotone iff it is
  symmetric and positive.
  Lean: [`isCyclicallyMonotone_linearMap_iff_isPositive`](ConvexAnalysis/CyclicMonotone.lean#ConvexAnalysis.isCyclicallyMonotone_linearMap_iff_isPositive).
- **Haugazeau's strongly convergent forward–backward method** (Bauschke–Combettes, Corollary 30.12) with steps up to
  `γ L ≤ 2`; the book has `< 2`. ReasBook does not cover this chapter.
  Lean: [`IsMaximalMonotone.haugazeau_forwardBackward_tendsto`](ConvexAnalysis/Halpern.lean#ConvexAnalysis.IsMaximalMonotone.haugazeau_forwardBackward_tendsto).
- **Fixed point sets on a domain** (Bauschke–Combettes, Propositions 4.22, 4.23): closed without continuity or
  completeness; Browder's approximating curve with an anchor outside the domain. ReasBook proves both propositions with
  the hypotheses of the book.
  Lean: [`isClosed_inter_fixedPoints_of_norm_sub_le`](ConvexAnalysis/Halpern.lean#ConvexAnalysis.isClosed_inter_fixedPoints_of_norm_sub_le),
  [`tendsto_prox_inter_fixedPoints_of_eq_smul_add`](ConvexAnalysis/Halpern.lean#ConvexAnalysis.tendsto_prox_inter_fixedPoints_of_eq_smul_add).
- **Toland duality** (Bauschke–Combettes, Corollary 14.20) without properness of `g`. ReasBook states it with the
  hypotheses of the book, with `sorry` for the proof.
  Lean: [`iInf_sub_eq_iInf_fenchelConjugate_sub`](ConvexAnalysis/DCProgramming.lean#ConvexAnalysis.iInf_sub_eq_iInf_fenchelConjugate_sub).
- **The canonical d.c. program** (Horst–Tuy, Theorem X.1, necessary part): lower semicontinuity of the reverse
  convex constraint at the point, no convexity or boundedness.
  Lean: [`IsMinOn.reverseConvex_nonpos`](ConvexAnalysis/DCFunctions.lean#ConvexAnalysis.IsMinOn.reverseConvex_nonpos).
- **Newton's method** (Nocedal–Wright, Theorem 3.5): an invertible Hessian at the minimizer suffices, not a positive
  definite one, in any Banach space.
  Lean: [`norm_newtonSeq_succ_sub_le_mul_sq`](ConvexAnalysis/NewtonLineSearch.lean#ConvexAnalysis.norm_newtonSeq_succ_sub_le_mul_sq).
- **The conditional gradient gap rate** (Beck, Theorem 13.14): no minimizer needs to exist, and the feasible set need
  not be compact. ReasBook proves the theorem in the printed form, with a compact domain.
  Lean: [`condGrad_exists_condGradGap_le_of_convexOn`](ConvexAnalysis/ConditionalGradient.lean#ConvexAnalysis.condGrad_exists_condGradGap_le_of_convexOn).
- **Legendre functions** (Rockafellar, Theorems 26.1 and 26.4, Lemma 26.2), without lower semicontinuity:
  - An essentially smooth function on a normed space has no subgradients outside the interior of its domain. For lower
    semicontinuous functions on Banach spaces this is due to Bauschke, Borwein and Combettes (2001, Theorem 5.6).
  - The formula `f*(∇f(x)) = ⟨x, ∇f(x)⟩ - f(x)` holds in Hilbert spaces for a proper convex function that is
    differentiable at the interior point `x` of its domain; nothing is needed at other points.
  - The two conditions of Lemma 26.2 are equivalent at each boundary point separately, with a single interior point `a`,
    as Rockafellar's proof shows on `ℝⁿ`; here in normed spaces. The equivalence for the whole boundary in Banach spaces is
    in the same Theorem 5.6.

  On `ℝⁿ` the first two items also follow from Rockafellar's Corollary 23.5.2 and Theorems 23.5 and 25.1. ReasBook proves
  the printed results on `ℝⁿ` (branch `v4.26.0`).
  Lean: [`IsEssentiallySmooth.mem_interior_and_eq_fderiv`](ConvexAnalysis/EssentiallySmooth.lean#ConvexAnalysis.IsEssentiallySmooth.mem_interior_and_eq_fderiv),
  [`ConvexFun.fenchelConjugate_gradient`](ConvexAnalysis/LegendreFunction.lean#ConvexAnalysis.ConvexFun.fenchelConjugate_gradient),
  [`ConvexFun.tendsto_norm_fderiv_atTop_iff`](ConvexAnalysis/EssentiallySmooth.lean#ConvexAnalysis.ConvexFun.tendsto_norm_fderiv_atTop_iff).
- **Non-Euclidean and strongly convex first-order methods** (Beck, Lemmas 10.65, 10.66 and 10.70, Theorems 10.42, 10.67,
  10.71 and 10.81), for every comparison point in the rates, so no minimizer needs to exist:
  - The non-Euclidean gradient method works in every real normed space, with a direction that attains the dual norm only up
    to a factor `ρ`; an exact one need not exist in infinite dimension. In Theorem 10.71 the bound `C / k` can be replaced
    by `C / (k + 3)` for `k ≥ 1`. The recursion of Lemma 10.70 behind it does not need nonnegative terms, if the sequence
    is assumed to be nonincreasing (for nonnegative terms this follows from the recursion).
  - In Theorem 10.71 Beck bounds the distances from the points of the sublevel set to all minimizers. It suffices that each
    of these points has some minimizer, or some point with value at most `m` for a rate relative to `m`, at distance at
    most `R`. So greedy coordinate descent has the rate also for convex quadratic functions with a singular matrix, whose
    sublevel sets are unbounded. ReasBook has this weaker condition too, for the distance to the set of minimizers.
  - Theorem 10.81 holds in every real normed space, and strong convexity of `ω` and a Lipschitz gradient enter only through
    `D_f ≤ L B_ω`. This is relative smoothness, known from Bauschke, Bolte and Teboulle (2017) and Lu, Freund and Nesterov
    (2018).
  - Theorem 10.42 (V-FISTA) holds in Hilbert spaces, for every comparison point and also with a strongly convex `g`. This is
    known: Chambolle and Pock's review (*An introduction to continuous optimization for imaging*, Acta Numerica 25, 2016,
    Theorem 4.10 and Remark B.2), which Beck names as the source of his proof, works in a Hilbert or Euclidean space with
    `f` and `g` strongly convex, and its inequalities are stated for every point. Added here is only that the inequality
    of the descent lemma is needed just for the steps that are taken.

  ReasBook proves these results for minimizers and with Beck's constants (branch `v4.30.0`), the gradient method in
  normed spaces, with the weaker condition on the sublevel set in Theorem 10.71 and without the nonnegativity in
  Lemma 10.70.
  Lean: [`sub_le_div_of_descent`](ConvexAnalysis/NonEuclideanGradient.lean#ConvexAnalysis.sub_le_div_of_descent),
  [`le_div_of_sq_le_mul_sub`](ConvexAnalysis/NonEuclideanGradient.lean#ConvexAnalysis.le_div_of_sq_le_mul_sub),
  [`greedyCoordinateDescent_quadratic_sub_le`](ConvexAnalysis/NonEuclideanGradient.lean#ConvexAnalysis.greedyCoordinateDescent_quadratic_sub_le),
  [`bregmanProxGrad_sub_le`](ConvexAnalysis/BregmanProxGradient.lean#ConvexAnalysis.bregmanProxGrad_sub_le),
  [`vfista_sub_le_of_descent_of_strongConvexFun`](ConvexAnalysis/StronglyConvexFista.lean#ConvexAnalysis.vfista_sub_le_of_descent_of_strongConvexFun).
- **Mirror descent** (Beck, Lemmas 9.14 and 9.25, Theorems 9.16, 9.18, 9.26 and 9.27): in every real normed space
  instead of finite dimension, and against every point `u` of the feasible set, so no minimizer needs to exist. In
  Lemma 9.14 and Theorems 9.16 and 9.26 the number `Θ` need only bound the Bregman distance of this `u` to the start (Beck:
  of all feasible points); Theorems 9.18 and 9.27 have the distance of a minimizer already in the source. In Lemma 9.25
  and Theorem 9.27 the function `h` of the composite method need only be bounded below by some `m` at the iterates (Beck:
  `h ≥ 0`), with `h (x 0) - m` for the term `h (x 0)` there; in Theorem 9.26 `h (x 0) ≤ h (x k)` replaces
  `h ≥ 0 = h (x 0)`. ReasBook proves these results in the setting of the book.
  Lean: [`mirrorDescent_bestValue_sub_le`](ConvexAnalysis/MirrorDescent.lean#ConvexAnalysis.mirrorDescent_bestValue_sub_le),
  [`mirrorDescent_bestValue_sub_le_of_const`](ConvexAnalysis/MirrorDescent.lean#ConvexAnalysis.mirrorDescent_bestValue_sub_le_of_const),
  [`mirrorDescent_tendsto_bestValue`](ConvexAnalysis/MirrorDescent.lean#ConvexAnalysis.mirrorDescent_tendsto_bestValue),
  [`mirrorDescent_bestValue_add_sub_le`](ConvexAnalysis/MirrorDescent.lean#ConvexAnalysis.mirrorDescent_bestValue_add_sub_le),
  [`mirrorDescent_bestValue_add_sub_le_of_const`](ConvexAnalysis/MirrorDescent.lean#ConvexAnalysis.mirrorDescent_bestValue_add_sub_le_of_const),
  [`mirrorDescent_bestValue_add_sub_le_of_dynamic`](ConvexAnalysis/MirrorDescent.lean#ConvexAnalysis.mirrorDescent_bestValue_add_sub_le_of_dynamic).
- **Trust-region methods** (Nocedal–Wright, Chapter 4): the monotonicity of the dogleg path (Lemma 4.2) for
  positive semidefinite instead of positive definite `B`, given a solution of `B p = -g`; the Moré–Sorensen
  characterization of the subproblem solutions (Theorem 4.1) in every real inner product space, with a direct proof
  of the necessity instead of the Lagrange multiplier rule; the Cauchy decrease (Lemma 4.3) with `⟪B g, g⟫` in place
  of `‖B‖ ‖g‖²`.
  Lean: [`monotoneOn_norm_doglegPath`](ConvexAnalysis/TrustRegion.lean#ConvexAnalysis.monotoneOn_norm_doglegPath),
  [`isMinOn_quadraticModel_iff`](ConvexAnalysis/TrustRegion.lean#ConvexAnalysis.isMinOn_quadraticModel_iff),
  [`cauchyPoint_decrease`](ConvexAnalysis/TrustRegion.lean#ConvexAnalysis.cauchyPoint_decrease).
- **Local convergence of trust-region Newton methods** (Nocedal–Wright, Theorem 4.9 and the remark after it): for
  the superlinear rate the Hessian need only be continuous at the minimizer `x⋆` (NW: Lipschitz near `x⋆`), and the
  model Hessians need only converge to `∇²f (x⋆)`; for the quadratic rate a Lipschitz bound at `x⋆` suffices. The
  steps need not lie in the trust region (`‖p k‖ ≤ γ Δ k` suffices), any `η < 1` works (NW: `η < 1/4`), (4.20)
  may use any bound `β > 0` in place of `‖B k‖`, and the steps need only equal the Newton steps when these satisfy
  `‖p_kᴺ‖ ≤ Δ k / 2` (NW: for all large `k`); in real Hilbert spaces, and for every trust-region run that does not
  reduce the radius when `ρ k ≥ 1/4` (Algorithms 4.1 and 11.5 alike). The local convergence of the
  Levenberg–Marquardt method (Section 10.3, stated there without proof) holds for zero residuals with `J` Lipschitz
  near `x⋆` and `J x⋆` of full rank, and needs no second derivative of `r`: Q-quadratic for steps that satisfy
  (10.42) and `‖p k‖ ≤ γ Δ k` and are the Gauss–Newton steps whenever these satisfy `‖p_kᴳᴺ‖ ≤ Δ k / 2` (exact
  steps are such steps), Q-superlinear for steps with (10.42) and `‖p k‖ ≤ γ Δ k` that are close to the Gauss–Newton
  steps in the sense of (4.53).
  Lean: [`IsTrustRegionRun.convergesQSuperlinearly_of_hessian`](ConvexAnalysis/TrustRegionLocal.lean#ConvexAnalysis.IsTrustRegionRun.convergesQSuperlinearly_of_hessian),
  [`IsTrustRegionRun.convergesQQuadratically_of_hessian`](ConvexAnalysis/TrustRegionLocal.lean#ConvexAnalysis.IsTrustRegionRun.convergesQQuadratically_of_hessian),
  [`IsLocalTrustRegionRun`](ConvexAnalysis/TrustRegionLocal.lean#ConvexAnalysis.IsLocalTrustRegionRun),
  [`levenbergMarquardt_convergesQQuadratically`](ConvexAnalysis/TrustRegionLocal.lean#ConvexAnalysis.levenbergMarquardt_convergesQQuadratically),
  [`levenbergMarquardt_convergesQSuperlinearly`](ConvexAnalysis/TrustRegionLocal.lean#ConvexAnalysis.levenbergMarquardt_convergesQSuperlinearly).
- **Al-Baali's theorem for Fletcher–Reeves** (Nocedal–Wright, Theorem 5.7) without a bounded level set: a gradient
  that is Lipschitz on the level set and values bounded below along the iterates suffice, with no relation between
  `c₁` and `c₂` (NW: `c₁ < c₂`; the existence of strong Wolfe steps needs `c₁ ≤ c₂`) and no nonzero gradients.
  Besides Zoutendijk's theorem, the proof uses the bounded level set for a bound on the gradients (5.59), which is
  unnecessary because `‖∇f (x k)‖⁴` cancels in the Zoutendijk sum. The angle bounds of Lemma 5.6 hold for every
  `0 ≤ c₂ < 1` (descent needs `c₂ < 1/2`).
  Lean: [`nonlinearCG_frequently_norm_lt`](ConvexAnalysis/NonlinearCG.lean#ConvexAnalysis.nonlinearCG_frequently_norm_lt),
  [`nonlinearCG_inner_bounds`](ConvexAnalysis/NonlinearCG.lean#ConvexAnalysis.nonlinearCG_inner_bounds).
- **The Krylov subspaces of the conjugate gradient method** (Nocedal–Wright, Theorem 5.3, (5.17), (5.18)): the
  equalities `span {r₀, …, r_k} = span {p₀, …, p_k} = K(r₀; k)` hold for every `k`, also after the solution is
  reached; NW assume that `x_k` is not the solution.
  Lean: [`IsCGRun.span_r_eq_krylovSubspace_and_span_p_eq`](ConvexAnalysis/ConjugateGradient.lean#ConvexAnalysis.IsCGRun.span_r_eq_krylovSubspace_and_span_p_eq).
- **Constraint qualifications that only produce multipliers** (Nocedal–Wright, Theorems 17.5, 12.13, 12.14): NW assume
  a (local) solution at which LICQ holds and use it only to obtain KKT multipliers by Theorem 12.1; a KKT point
  suffices. In Theorem 17.5 the local solution is redundant as well (the second-order sufficient conditions imply it),
  and twice differentiability at `x⋆` suffices: for `min x² - y²` subject to `y² = 0` at `0`, LICQ fails, every `λ` is
  a multiplier and the second-order conditions hold exactly for `λ < -1`; with `λ = -2`, `L_A = x² + y² + (μ/2) y⁴`
  grows quadratically, while with `λ = 0` no `L_A(·, 0; μ)` has a local minimum at `0`. In Theorems 12.13 and 12.14
  convexity of the Lagrangian also replaces convex `f` and concave `cᵢ`: of `L(·, λ̄)` in 12.13 (which still assumes
  strict convexity of `L(·, λ̂)`), of `L(·, λ)` for every `λ` with `λᵢ ≥ 0` for the inequality constraints (equality
  multipliers free) in 12.14. This covers a constraint written twice, with non-unique multipliers, and equality
  constraints with affine `cᵢ`.
  Lean: [`IsKKTPoint.exists_forall_add_sq_le_augmentedLagrangian`](ConvexAnalysis/AugmentedLagrangian.lean#ConvexAnalysis.IsKKTPoint.exists_forall_add_sq_le_augmentedLagrangian),
  [`not_isLocalMin_augmentedLagrangian_neg_sq`](ConvexAnalysis/AugmentedLagrangian.lean#ConvexAnalysis.not_isLocalMin_augmentedLagrangian_neg_sq),
  [`IsKKTPoint.eq_of_isMinOn_nlpLagrangian`](ConvexAnalysis/Sensitivity.lean#ConvexAnalysis.IsKKTPoint.eq_of_isMinOn_nlpLagrangian),
  [`IsKKTPoint.isMaxOn_wolfeDualFeasibleSet`](ConvexAnalysis/Sensitivity.lean#ConvexAnalysis.IsKKTPoint.isMaxOn_wolfeDualFeasibleSet).
- **The projected Dennis–Moré characterization** (Nocedal–Wright, Theorem 18.5, from Boggs–Tolle–Wang; NW give no
  proof): NW assume Assumptions 18.2 (a local solution, `f` and `c` twice differentiable with Lipschitz second
  derivatives, LICQ and the second-order sufficient conditions). It suffices that the KKT matrix
  `[[∇²ₓₓL⋆, -A⋆ᵀ], [A⋆, 0]]` is nonsingular and that `∇ₓL(·, λ⋆)` and the `cᵢ` are differentiable at `x⋆`; the
  constraint gradients used in the iteration need only be continuous at `x⋆` (an approximate Jacobian), the
  multipliers `λ k` and bounds on the `B k` play no role, and the space is any real inner product space. The
  direction "superlinear ⇒ (18.63)" needs only the differentiability of `∇ₓL(·, λ⋆)` at `x⋆`. The same observation
  for Theorem 18.4 is the textbook Newton argument: the Newton–KKT iteration (18.9) converges quadratically to every
  KKT point with a nonsingular KKT matrix, but Algorithm 18.1 as stated solves the quadratic program (18.7), which
  near `x⋆` has solutions only under the second-order conditions.
  Lean: [`sqp_isLittleO_sub_iff_nullSpaceProj`](ConvexAnalysis/SQP.lean#ConvexAnalysis.sqp_isLittleO_sub_iff_nullSpaceProj),
  [`sqp_isLittleO_sub_sum_of_isLittleO_sub`](ConvexAnalysis/SQP.lean#ConvexAnalysis.sqp_isLittleO_sub_sum_of_isLittleO_sub),
  [`sqp_quadratic`](ConvexAnalysis/SQP.lean#ConvexAnalysis.sqp_quadratic).
- **Local convergence of Newton and inexact Newton methods for equations** (Nocedal–Wright, Theorems 11.2 (11.8)
  and 11.3): NW assume `r` continuously differentiable on a convex open set. For superlinear convergence of Newton's
  method and for parts (i) and (ii) of Theorem 11.3 it suffices that `r` is differentiable at the root `x⋆` and the
  map `J` used in the iteration is continuous at `x⋆` with `J x⋆` invertible (`J x` need not be a derivative at
  `x ≠ x⋆`), in any real Banach space; for part (iii), that `J` is the derivative on a ball and Lipschitz at `x⋆`.
  This is classical for Newton-like iterations `x - A(x)⁻¹ F x` with `A` continuous at `x⋆` (Ortega–Rheinboldt,
  10.2.1, in `ℝⁿ`).
  Lean: [`isLittleO_newtonMap_sub`](ConvexAnalysis/NonlinearEquations.lean#ConvexAnalysis.isLittleO_newtonMap_sub),
  [`inexactNewton_tendsto`](ConvexAnalysis/NonlinearEquations.lean#ConvexAnalysis.inexactNewton_tendsto),
  [`inexactNewton_isLittleO`](ConvexAnalysis/NonlinearEquations.lean#ConvexAnalysis.inexactNewton_isLittleO),
  [`inexactNewton_quadratic`](ConvexAnalysis/NonlinearEquations.lean#ConvexAnalysis.inexactNewton_quadratic).
- **R-linear convergence of L-BFGS** (Liu–Nocedal, *On the limited memory BFGS method for large scale optimization*,
  Theorem 6.1 of the preprint): Liu and Nocedal assume a `C²` function on `ℝⁿ` with Hessian bounds on the convex level
  set and state the rate with an unspecified factor; their proof bounds the trace and the determinant of the matrices, so
  it needs finite dimension. It suffices that `f` is differentiable and strongly convex on the level set with a cocoercive
  gradient there, in any real Hilbert space, and the factor is explicit and does not depend on the dimension: one inverse BFGS update changes the bounds `a ≤ H ≤ b` to
  `(1 / a + M)⁻¹ ≤ H⁺ ≤ (M / m) b + 1 / m` if `m ‖s‖² ≤ ⟪y, s⟫` and `‖y‖² ≤ M ⟪y, s⟫`.
  Lean: [`IsLBFGSRun.convergesRLinearly`](ConvexAnalysis/LimitedMemoryBFGS.lean#ConvexAnalysis.IsLBFGSRun.convergesRLinearly),
  with the theorem of Liu and Nocedal as the special case
  [`IsLBFGSRun.convergesRLinearly_of_hessian`](ConvexAnalysis/LimitedMemoryBFGS.lean#ConvexAnalysis.IsLBFGSRun.convergesRLinearly_of_hessian),
  [`le_inner_bfgsInvUpdate`](ConvexAnalysis/LimitedMemoryBFGS.lean#ConvexAnalysis.le_inner_bfgsInvUpdate),
  [`inner_bfgsInvUpdate_le`](ConvexAnalysis/LimitedMemoryBFGS.lean#ConvexAnalysis.inner_bfgsInvUpdate_le).
- **Dropping a constraint in the active-set method** (Nocedal–Wright, Theorem 16.5): NW conclude `a_jᵀ p > 0` and
  descent for the solution `p` of (16.43) only if `p` satisfies the second-order sufficient conditions, and use them
  only to get `pᵀ G p > 0`. Any solution `p` of (16.43) works: by linear independence of the working normals and
  `λ̂ j < 0`, `0` does not solve (16.43), so the model value `-pᵀ G p / 2` of `p` is negative, and (16.46) gives
  `a_jᵀ p > 0`. Along a solution of (16.39) that `0` does not solve, `q` decreases strictly on the whole step interval
  `[0, 1]` (Theorem 16.6 states descent for small steps). And for the method with the test "`0` solves (16.39)" (which
  coincides with NW's test "`p k = 0`" for positive definite `G`), there is no infinite run without zero steps for every
  symmetric `G`: no global positive (semi)definiteness and no linear independence of the working normals is needed
  (every step needs a solution of (16.39), so `G` is positive semidefinite on the working null spaces met). NW's
  finite-termination argument assumes a strictly convex QP. With NW's literal test the claim fails for positive
  semidefinite `G` (`G = 0`, `c = 0`, no constraints: `p k = 1`, `α k = 1` forever).
  Lean: [`inner_pos_of_isEQPSolution_erase`](ConvexAnalysis/QuadraticProgramming.lean#ConvexAnalysis.inner_pos_of_isEQPSolution_erase),
  [`IsEQPSolution.strictAntiOn`](ConvexAnalysis/QuadraticProgramming.lean#ConvexAnalysis.IsEQPSolution.strictAntiOn),
  [`not_exists_isActiveSetStep_seq`](ConvexAnalysis/ActiveSetMethod.lean#ConvexAnalysis.not_exists_isActiveSetStep_seq).
- **Convergence of interior-point methods** (Nocedal–Wright, Theorem 19.1): NW assume LICQ at the limit point. MFCQ
  suffices: the multipliers stay bounded along the iterates that approach the limit point, and it is a KKT point with
  a multiplier that is a cluster point of the multipliers. This is known in the literature on sequential
  (approximate-KKT) optimality conditions (Andreani–Martínez–Svaiter 2010, Andreani–Haeser–Martínez 2011; at a local
  minimizer, MFCQ is equivalent to a nonempty bounded set of multipliers, Gauvin 1977); the entry records only that
  NW's statement assumes more. (The smoothness hypotheses of the Lean statements are discussed in their docstrings.)
  Lean: [`MFCQAt.exists_isKKTPoint_of_ipError_le`](ConvexAnalysis/InteriorPointNLP.lean#ConvexAnalysis.MFCQAt.exists_isKKTPoint_of_ipError_le),
  [`exists_isKKTPoint_of_mapClusterPt_of_ipError_le`](ConvexAnalysis/InteriorPointNLP.lean#ConvexAnalysis.exists_isKKTPoint_of_mapClusterPt_of_ipError_le).
- **Global convergence of line search SQP** (Nocedal–Wright, Theorem 18.3): the `B k` need only be symmetric,
  positive semidefinite and bounded (NW: positive definite, which also makes the subproblems uniquely solvable and
  the line search terminate; here the run is given), the bound on the multipliers follows from `μ ≥ ‖λ k‖∞ + ρ`, and
  the compact convex region may lie in any complete inner product space. The steps `p k` need not tend to `0`; the
  proof uses only `B k p k → 0`. (The line search is the backtracking of NW's Section 3.1; see "Statements that need
  their context".)
  Lean: [`IsLineSearchSQPRun.exists_isKKTPoint_of_mapClusterPt`](ConvexAnalysis/LineSearchSQP.lean#ConvexAnalysis.IsLineSearchSQPRun.exists_isKKTPoint_of_mapClusterPt).
- **Global convergence of a filter method** (Gonzaga–Karas–Vanti, Theorems 2.7, 4.3, 4.5; preprint numbering):
  the iterates lie in a compact set that need not be convex, in any complete inner product space, and the matrices
  `B k` need not be symmetric. The convergence of the objective values (Theorem 4.3, assumed there: (H5), (H6)) does
  not use the efficiency condition (H6) of the optimality phase. The modified filter rule works with any margin
  `θ (h (x k))`, `θ ≥ 0`, `θ t = o(√t)`, that is bounded below by positive numbers away from `0`, instead of
  `min (h²) ε`. That a given cluster point is a KKT point (Theorem 4.5) needs the Mangasarian–Fromovitz condition only
  at this point; the paper assumes it at all feasible cluster points (H3).
  Lean: [`IsFilterRun.exists_tendsto_objective`](ConvexAnalysis/FilterGlobalConvergence.lean#ConvexAnalysis.IsFilterRun.exists_tendsto_objective),
  [`IsTrustRegionFilterRun.exists_mapClusterPt_isKKTPoint`](ConvexAnalysis/TrustRegionFilter.lean#ConvexAnalysis.IsTrustRegionFilterRun.exists_mapClusterPt_isKKTPoint),
  [`IsTrustRegionFilterRun.exists_isKKTPoint_of_mapClusterPt`](ConvexAnalysis/TrustRegionFilter.lean#ConvexAnalysis.IsTrustRegionFilterRun.exists_isKKTPoint_of_mapClusterPt).
- **Incremental and dual projected subgradient methods** (Beck, Theorem 8.30, Lemma 8.39, Theorem 8.40, Lemma 8.45,
  Theorems 8.46 and 8.48, Corollary 8.49). The `O(1 / √k)` rates over the last half of the iterates (Theorems 8.30, 8.40 (b)
  and 8.48) hold from `k = 1` and with about half of the constant. The incremental method may take the components in a
  different order in each cycle, with a constant of its own for each; the bounds are needed only along the run, and the estimates
  compare with every point of the set, not only with minimizers (the last is also in Bertsekas' survey,
  [arXiv:1507.01030](https://arxiv.org/abs/1507.01030), Proposition 3.1). The bounds for the dual method need no primal
  solution, no minimizer of the Lagrangian for multipliers off the run and no topology on the space. The basic bound (Lemma
  8.45) holds for all nonnegative steps, over any range of iterates and for every feasible point in place of a solution, with
  `‖λ‖² + ρ²` in place of `(‖λ‖ + ρ)²`; the rates (Theorems 8.46 and 8.48) are for steps of the order `1 / √(n + 1)`, as in the
  book, and bound the error of the value from both sides. For constant steps, averages over all iterates are due to Nedić
  and Ozdaglar (2009).
  Lean: [`projectedSubgradient_bestValue_sub_le_of_bounded`](ConvexAnalysis/ProjectedSubgradient.lean#ConvexAnalysis.projectedSubgradient_bestValue_sub_le_of_bounded),
  [`IsIncrementalSubgradientRun.norm_sub_sq_le`](ConvexAnalysis/IncrementalSubgradient.lean#ConvexAnalysis.IsIncrementalSubgradientRun.norm_sub_sq_le),
  [`IsIncrementalSubgradientRun.bestValue_sub_le_of_bounded`](ConvexAnalysis/IncrementalSubgradient.lean#ConvexAnalysis.IsIncrementalSubgradientRun.bestValue_sub_le_of_bounded),
  [`IsDualSubgradientRun.sub_add_mul_infeasibility_le`](ConvexAnalysis/DualSubgradient.lean#ConvexAnalysis.IsDualSubgradientRun.sub_add_mul_infeasibility_le),
  [`IsDualSubgradientRun.partialAverage_le_of_slater`](ConvexAnalysis/DualSubgradient.lean#ConvexAnalysis.IsDualSubgradientRun.partialAverage_le_of_slater).
- **Dual proximal gradient methods** (Beck, Chapter 12). In Hilbert spaces, and without the condition on relative interiors
  (Assumption 12.1 (D)) wherever no dual solution occurs: the duality gap is zero and the primal sequences of both methods
  converge in norm even if the dual problem has no solution, for example for the projection onto two discs that touch, from
  a point off the line through their centers. The
  rates of the dual values (Theorems 12.4 and 12.9) hold against every point, not only against a dual solution, and the
  primal–dual relation (Lemma 12.7) for every primal point. For the projection onto a polyhedron (Section 12.4.1), also as
  an intersection of half-spaces (Example 12.11), the rates hold for every nonempty polyhedron. For total variation the
  constants are explicit, and any graph is allowed. We do not claim that these forms are new: for the unaccelerated method
  Combettes, Dũng and Vũ (2010) prove convergence in norm in Hilbert spaces, with an `sri` condition; they allow steps
  up to twice as long and summable errors, and the dual sequence converges weakly.
  Lean: [`StrongConvexFun.exists_iSup_fenchelDual_eq`](ConvexAnalysis/DualProximalGradient.lean#ConvexAnalysis.StrongConvexFun.exists_iSup_fenchelDual_eq),
  [`StrongConvexFun.mul_norm_sq_add_fenchelDual_le`](ConvexAnalysis/DualProximalGradient.lean#ConvexAnalysis.StrongConvexFun.mul_norm_sq_add_fenchelDual_le),
  [`IsDualProxGradRun.fenchelDual_le`](ConvexAnalysis/DualProximalGradient.lean#ConvexAnalysis.IsDualProxGradRun.fenchelDual_le),
  [`IsFastDualProxGradRun.fenchelDual_le`](ConvexAnalysis/DualProximalGradient.lean#ConvexAnalysis.IsFastDualProxGradRun.fenchelDual_le),
  [`IsDualProxGradRun.tendsto`](ConvexAnalysis/DualProximalGradient.lean#ConvexAnalysis.IsDualProxGradRun.tendsto),
  [`IsFastDualProxGradRun.tendsto`](ConvexAnalysis/DualProximalGradient.lean#ConvexAnalysis.IsFastDualProxGradRun.tendsto),
  [`projection_polyhedron_rate`](ConvexAnalysis/DualProximalGradientExamples.lean#ConvexAnalysis.projection_polyhedron_rate),
  [`projection_iInter_tendsto`](ConvexAnalysis/DualProximalGradientExamples.lean#ConvexAnalysis.projection_iInter_tendsto),
  [`exists_dual_projection_iInter_halfSpace`](ConvexAnalysis/DualProximalGradientExamples.lean#ConvexAnalysis.exists_dual_projection_iInter_halfSpace),
  [`tv_denoising_rate`](ConvexAnalysis/DualProximalGradientExamples.lean#ConvexAnalysis.tv_denoising_rate).
- **Alternating minimization** (Beck, Corollary 14.8, Theorems 14.9, 14.11 and 14.15, Lemma 11.17). For `f + ∑ gᵢ` the
  functions `gᵢ` need not be continuous on their domains, and in Corollary 14.8 uniqueness is needed only at the limit point
  and not in two consecutive blocks. In Theorem 14.9 a convex `f` that is differentiable within the domain suffices, in
  place of a continuously differentiable one, provided that `f + ∑ gᵢ` is lower semicontinuous. The rates hold against
  every comparison point, in Hilbert spaces for `p` blocks and in normed spaces for two, with better constants: for the
  iterate `k + 1` the bound `2 L p (p - 1) R² / (k + 2)` for `p` blocks, and `2 min(L₁ R₁², L₂ R₂²) / (k + 4)` for two (with
  the second block of the start minimal for the first, as in Beck), each without the term
  `(1/2)^((k - 1)/2) (F(x⁰) - F*)`. For `p` blocks `R` bounds the distances to one point here; with distances to
  the set of minimizers a term of this kind remains. We do not claim that these constants are new.
  ReasBook proves the rates with Beck's constants.
  Lean: [`IsAltMinRun.isMinOn_of_mapClusterPt`](ConvexAnalysis/AlternatingMinimization.lean#ConvexAnalysis.IsAltMinRun.isMinOn_of_mapClusterPt),
  [`IsAltMinRun.isCoordMin_coe_add_sum_of_mapClusterPt`](ConvexAnalysis/AlternatingMinimization.lean#ConvexAnalysis.IsAltMinRun.isCoordMin_coe_add_sum_of_mapClusterPt),
  [`IsAltMinRun.hasSubgradientAt_of_mapClusterPt`](ConvexAnalysis/AlternatingMinimization.lean#ConvexAnalysis.IsAltMinRun.hasSubgradientAt_of_mapClusterPt),
  [`IsAltMinRun.apply_succ_le_add`](ConvexAnalysis/AlternatingMinimization.lean#ConvexAnalysis.IsAltMinRun.apply_succ_le_add),
  [`IsAltMinRun.apply_le_add_max`](ConvexAnalysis/AlternatingMinimization.lean#ConvexAnalysis.IsAltMinRun.apply_le_add_max),
  [`IsAltMinPairRun.apply_succ_le_add`](ConvexAnalysis/AlternatingMinimization.lean#ConvexAnalysis.IsAltMinPairRun.apply_succ_le_add),
  [`le_max_of_sq_succ_le_mul_sub`](ConvexAnalysis/NonEuclideanGradient.lean#ConvexAnalysis.le_max_of_sq_succ_le_mul_sub).
- **The ergodic rate of ADMM** (Beck, Theorem 15.4, for the method with proximal terms). The theorem is correct as printed,
  with both constants. In Hilbert spaces, the upper bound for the value holds against every feasible point, without a solution
  or a multiplier, and with `γ = 0` in the constant of (15.13), that is with `‖y⁰‖²` in place of `(γ + ‖y⁰‖)²`. The bound
  for the residual and the lower bound for the value, which has the same constant as (15.13), need a Kuhn–Tucker point;
  for the residual, `(γ - ‖y*‖) ‖A x̄ + B z̄ - c‖` is bounded for every `γ ≥ 0`, so that `γ > ‖y*‖` suffices. Closedness of
  the functions and the condition on relative interiors serve only to obtain a multiplier, and the solvability of the
  subproblems only to obtain a run. We do not claim that any of this is new: He and Yuan (2012) have bounds against arbitrary
  points in the form of a variational inequality, Gao and Zhang (2017) the factor `γ - ‖y*‖`, and Shefi and Teboulle
  (2014), whose paper we have not read, treat a class of methods that contains this one.
  Lean: [`IsProxADMMRun.average_le_of_feasible`](ConvexAnalysis/ADMMErgodic.lean#ConvexAnalysis.IsProxADMMRun.average_le_of_feasible),
  [`IsProxADMMRun.sub_mul_norm_average_le`](ConvexAnalysis/ADMMErgodic.lean#ConvexAnalysis.IsProxADMMRun.sub_mul_norm_average_le),
  [`IsProxADMMRun.average_le_and_le_and_mul_norm_le`](ConvexAnalysis/ADMMErgodic.lean#ConvexAnalysis.IsProxADMMRun.average_le_and_le_and_mul_norm_le),
  [`IsProxADMMRun.average_add_inner_sub_inner_le`](ConvexAnalysis/ADMMErgodic.lean#ConvexAnalysis.IsProxADMMRun.average_add_inner_sub_inner_le),
  [`exists_isMaxOn_admmDual_of_intrinsicInterior`](ConvexAnalysis/ADMMErgodic.lean#ConvexAnalysis.exists_isMaxOn_admmDual_of_intrinsicInterior).
- **Spectral functions** (Beck, Theorems 7.15, 7.17, 7.18, 7.26, 7.28 and 7.29). For a permutation symmetric `f`, the
  conjugate formula needs no properness, `f ∘ λ` is convex iff `f` is, without closedness (this is Davis' theorem of
  1957), and lower semicontinuous iff `f` is, without convexity. The formula for the proximal operator needs no
  closedness. For nonconvex `f` and every diagonalization `X = U diag(v) Uᵀ`, with the eigenvalues in any order,
  `U diag(p) Uᵀ` is a proximal point at `X` iff `p` is one of `f` at `v`; for proper `f`, every proximal point has this
  form for some diagonalization of `X`, which depends on the point if eigenvalues are repeated. The same holds for
  functions of the singular values, where the diagonal may also have negative entries. None of this is new; for proximal
  points of nonconvex functions see Drusvyatskiy and Paquette (2018), who also treat other normal decompositions.
  Beck's Definition 7.1 includes properness in the symmetry of a function, so Theorem 7.9 (the conjugate is
  symmetric again) needs a function with a proper conjugate, unlike `-‖x‖²`; the later results are not affected.
  Lean: [`IsPermSymmetric.fenchelConjugate_comp_eigenvalueVector`](ConvexAnalysis/SpectralFunction.lean#ConvexAnalysis.IsPermSymmetric.fenchelConjugate_comp_eigenvalueVector),
  [`IsPermSymmetric.convexFun_comp_eigenvalueVector_iff`](ConvexAnalysis/SpectralFunction.lean#ConvexAnalysis.IsPermSymmetric.convexFun_comp_eigenvalueVector_iff),
  [`IsPermSymmetric.lowerSemicontinuous_comp_eigenvalueVector_iff`](ConvexAnalysis/SpectralFunction.lean#ConvexAnalysis.IsPermSymmetric.lowerSemicontinuous_comp_eigenvalueVector_iff),
  [`IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff`](ConvexAnalysis/SpectralFunction.lean#ConvexAnalysis.IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff),
  [`IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff_exists`](ConvexAnalysis/SpectralFunction.lean#ConvexAnalysis.IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff_exists),
  [`IsPermSymmetric.prox_comp_eigenvalueVector`](ConvexAnalysis/SpectralFunction.lean#ConvexAnalysis.IsPermSymmetric.prox_comp_eigenvalueVector),
  [`IsAbsPermSymmetric.fenchelConjugate_comp_singularValueVector`](ConvexAnalysis/SingularValueFunction.lean#ConvexAnalysis.IsAbsPermSymmetric.fenchelConjugate_comp_singularValueVector),
  [`IsAbsPermSymmetric.convexFun_comp_singularValueVector_iff`](ConvexAnalysis/SingularValueFunction.lean#ConvexAnalysis.IsAbsPermSymmetric.convexFun_comp_singularValueVector_iff),
  [`IsAbsPermSymmetric.lowerSemicontinuous_comp_singularValueVector_iff`](ConvexAnalysis/SingularValueFunction.lean#ConvexAnalysis.IsAbsPermSymmetric.lowerSemicontinuous_comp_singularValueVector_iff),
  [`IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff`](ConvexAnalysis/SingularValueFunction.lean#ConvexAnalysis.IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff),
  [`IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff_exists`](ConvexAnalysis/SingularValueFunction.lean#ConvexAnalysis.IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff_exists),
  [`IsAbsPermSymmetric.prox_comp_singularValueVector`](ConvexAnalysis/SingularValueFunction.lean#ConvexAnalysis.IsAbsPermSymmetric.prox_comp_singularValueVector),
  [`fenchelConjugate_apply_linearIsometryEquiv`](ConvexAnalysis/NormalDecomposition.lean#ConvexAnalysis.fenchelConjugate_apply_linearIsometryEquiv).
- **Li–Pong 2018, Theorems 3.1 and 3.3 and Corollary 3.1** (the Kurdyka–Łojasiewicz exponent of a minimum of finitely
  many functions and of a block separable sum; read in arXiv:1602.02915v6, the published version was not compared): lower semicontinuity, for the exponent at a point only there, is enough.
  The paper assumes also that the minimum, or every term of the sum, is continuous on the domain of its limiting
  subdifferential. The exponent `0` is allowed for sums as well, all rules hold in infinite-dimensional spaces, and they
  come with constants. For minima, PaperLib
  ([formal-papers](https://github.com/google-deepmind/formal-papers), `PolyhedralQuadraticKL.lean`) had already proved the rule with
  lower semicontinuity alone.
  Lean: [`HasKLExponentAtWith.iInf`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.HasKLExponentAtWith.iInf),
  [`HasKLExponent.iInf`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.HasKLExponent.iInf),
  [`HasKLExponentAtWith.sum_piLp_of_le_half`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.HasKLExponentAtWith.sum_piLp_of_le_half),
  [`HasKLExponentAtWith.sum_piLp_of_half_le`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.HasKLExponentAtWith.sum_piLp_of_half_le),
  [`HasKLExponentAt.sum_piLp`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.HasKLExponentAt.sum_piLp),
  [`HasKLExponent.sum_piLp`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.HasKLExponent.sum_piLp).
  In finite dimension the functions of a minimum need not have subgradients where they are finite:
  [`HasKLExponent.iInf_of_nonneg`](ConvexAnalysis/KLCalculus.lean#ConvexAnalysis.HasKLExponent.iInf_of_nonneg).
- **Li–Pong 2018, Corollary 5.1 (i)** (the exponent `1/2` for the minimum of finitely many functions `h (A x) + P_i x` with
  polyhedral `P_i`; read in arXiv:1602.02915v6, the published version was not compared): `h` need not be differentiable; it is
  enough that `h` is convex, lower semicontinuous and strongly convex near every point of its domain, which is then open. The paper assumes also that `h` is twice continuously
  differentiable and that the minimum is continuous on the domain of its limiting subdifferential. Here `h` and `A` may depend on `i`, and `x`
  may range over a Hilbert space, if the range of every `A` has finite dimension. For one function `h (A x) + P x`, lower
  semicontinuity of `h` and completeness of the space are not needed either.
  Lean: [`IsPolyhedralFun.hasKLExponent_comp_add`](ConvexAnalysis/KLPolyhedral.lean#ConvexAnalysis.IsPolyhedralFun.hasKLExponent_comp_add),
  [`hasKLExponent_iInf_comp_add`](ConvexAnalysis/KLPolyhedral.lean#ConvexAnalysis.hasKLExponent_iInf_comp_add).
- **Rockafellar–Wets, Proposition 10.5** (*Variational Analysis*, third printing; subgradients of a separable sum
  `f_1(x_1) + … + f_m(x_m)` of lower semicontinuous functions): the book assumes `df_i(x_i)(0) = 0` for every `i`. For the
  two formulas `∂f(x) = ∂f_1(x_1) × … × ∂f_m(x_m)`, for regular and for general subgradients, this is not needed, and the
  one for regular subgradients holds without lower semicontinuity. The condition does not follow from the others: it fails
  for `-√|x|` at `0`. The other parts of the proposition (horizon subgradients, subderivatives) are not formalized.
  Lean: [`hasFrechetSubgradientAt_sum_piLp_iff`](ConvexAnalysis/LimitingCalculus.lean#ConvexAnalysis.hasFrechetSubgradientAt_sum_piLp_iff),
  [`mem_limitingSubdifferential_sum_piLp_iff`](ConvexAnalysis/LimitingCalculus.lean#ConvexAnalysis.mem_limitingSubdifferential_sum_piLp_iff).
- **Attouch–Bolte–Svaiter 2013, Example 5.4 (a)** (the proximal gradient method for `‖A x - b‖²/2 + λ ‖x‖₀`, `λ > 0`; read in the
  authors' public version): the iterates need not be assumed bounded, and for steps `γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`, the condition
  `γ₁ ‖A‖² < 1` with the operator norm suffices. The convergence is linear, and the limit is a local minimizer. Much of this
  is known. Lu (*Iterative hard thresholding methods for l₀ regularized convex cone programming*, Theorem 3.3 in arXiv:1211.0056)
  has the convergence to a local minimizer without boundedness, for a constant step and convex functions in place of least
  squares; by its proof the support is constant from some index on, from which a linear rate for least squares follows. For the
  constraint `‖x‖₀ ≤ s` (iterative hard thresholding) Beck and Eldar (arXiv:1203.4580, Theorems 3.1 and 3.2) show that cluster
  points are fixed points of the method, and convergence if every `s` columns of `A` are linearly independent; Vu and Raich
  (arXiv:2112.11760, Section IV-B) give the asymptotic linear rate near a limit with exactly `s` nonzero entries and
  independent columns, and report a linear rate in the work of Blumensath and Davies (2008), which we could not read. Here
  there is no condition on `A`, the limit may have fewer than `s` nonzero entries and is then a global minimizer, the steps may
  vary, and any function of the set of nonzero entries can take the place of `λ ‖x‖₀`.
  Lean: [`proxGrad_leastSquares_add_card_exists_forall_le_pow`](ConvexAnalysis/SparseLeastSquares.lean#ConvexAnalysis.proxGrad_leastSquares_add_card_exists_forall_le_pow),
  [`proxGrad_leastSquares_add_nonzeroIndices_exists_forall_le_pow`](ConvexAnalysis/SparseLeastSquares.lean#ConvexAnalysis.proxGrad_leastSquares_add_nonzeroIndices_exists_forall_le_pow),
  [`iterativeHardThresholding_exists_forall_le_pow`](ConvexAnalysis/SparseLeastSquares.lean#ConvexAnalysis.iterativeHardThresholding_exists_forall_le_pow).
- **Bauschke–Combettes, Fact 15.25** (Fenchel–Rockafellar duality with a polyhedral `g`, also with a polyhedral `f`), and results
  that rest on it, among them Theorems 15.27 (ii), (iii) and 16.47 (ii), (iii), Corollaries 15.28 (ii) and 16.53 (ii), Theorem 27.2
  (b), (c). The book assumes that `K` has finite dimension, in the second case also `H`, and in general that `f` is proper and lower
  semicontinuous. Its proof (pp. 256–257) applies Rockafellar's Theorem 31.1 on `K` to `g` and the function `y ↦ inf {f x | L x = y}`.
  Neither this argument nor condition (a) of Theorem 31.1 uses the lower semicontinuity of `f`, so for finite-dimensional `K` that
  hypothesis can be dropped from the first case by reading the book's own proof; for sums in finite dimension Rockafellar's Theorems
  20.1 and 23.8 do not have it either. For a polyhedral `g` and a convex `f` the library adds that `K` may have infinite dimension and that
  `f` may take the value `-∞`. The reason is that a polyhedral function is described by finitely many inequalities, and the separation takes
  place in the space of their values. For two polyhedral functions the library also allows `H` and `K` of infinite dimension, but this is
  not new: it follows from theorems in locally convex Hausdorff spaces, applied on `H × K` to the polyhedral function
  `(x, y) ↦ f x + g y` and the graph of `A`, a closed subspace. Duality with an attained dual value follows from Theorems 3.1 and 5.3 of Luan and
  Yao (*Generalized polyhedral convex optimization problems*, J. Global Optim. 75 (2019), numbers of arXiv:1709.10227v1), or from
  weak duality if the primal value is `-∞`; the formula for the subdifferential follows from Theorem 4.17 of Luan, Yao and Yen
  (*On some generalized polyhedral convex constructions*, numbers of arXiv:1705.06892v1). Similarly, Corollaries 16.48 (iv) and 16.50 (v) (relative interiors, finite dimension) hold
  without lower semicontinuity; this is Rockafellar's Theorem 23.8.
  Lean: [`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun`](ConvexAnalysis/PolyhedralQualification.lean#ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun),
  [`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun`](ConvexAnalysis/PolyhedralQualification.lean#ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun),
  [`subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun`](ConvexAnalysis/PolyhedralCalculus.lean#ConvexAnalysis.subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun),
  [`subdifferential_add_of_intrinsicInterior`](ConvexAnalysis/PolyhedralCalculus.lean#ConvexAnalysis.subdifferential_add_of_intrinsicInterior).
- **Rockafellar, Corollaries 19.3.2 and 19.3.3** (sums and strong separation of polyhedral convex sets), and in the same way
  Theorem 19.6 and Corollaries 19.7.1 and 32.3.3 and, for nonempty sets, Theorem 19.7 (closed convex hull of a union, generated cones,
  concave minimum). The book works in `ℝⁿ` throughout, so this is a wider setting and no gap in the book. If polyhedral sets are given by
  finitely many continuous linear functionals, the results hold in infinite-dimensional spaces, where the sum of two closed convex sets need not
  be closed. The reason is that finitely many such sets are preimages of polyhedral sets under one continuous linear map onto some `ℝᵐ`; the
  book's theorems are then applied there. Strong separation needs only Farkas' lemma for the inequalities. Except for the concave
  minimum this is known: Luan, Yao and Yen (*On some generalized polyhedral convex constructions*, Proposition 2.11, Corollary 2.14,
  Theorem 2.15 and Proposition 2.18 in arXiv:1705.06892v1) prove it for sums, strong separation, the closed convex hull of a union and the
  generated cone in locally convex Hausdorff spaces, the first three also if one of the sets is only polyhedral in a wider sense, that is,
  the intersection of a polyhedral set with a closed affine subspace. The theorem of Minkowski and Weyl itself does not extend in this way:
  a point is polyhedral only in finite dimension.
  Lean: [`IsPolyhedralSet.add`](ConvexAnalysis/PolyhedralSet.lean#ConvexAnalysis.IsPolyhedralSet.add),
  [`IsPolyhedralSet.exists_le_lt_le_of_disjoint`](ConvexAnalysis/PolyhedralSeparation.lean#ConvexAnalysis.IsPolyhedralSet.exists_le_lt_le_of_disjoint),
  [`exists_surjective_forall_eq_preimage`](ConvexAnalysis/PolyhedralSet.lean#ConvexAnalysis.exists_surjective_forall_eq_preimage),
  [`IsPolyhedralSet.closure_convexHull_iUnion`](ConvexAnalysis/PolyhedralSet.lean#ConvexAnalysis.IsPolyhedralSet.closure_convexHull_iUnion),
  [`IsPolyhedralSet.closure_hull_of_nonempty`](ConvexAnalysis/PolyhedralSet.lean#ConvexAnalysis.IsPolyhedralSet.closure_hull_of_nonempty),
  [`IsPolyhedralSet.hull_of_zero_mem`](ConvexAnalysis/PolyhedralSet.lean#ConvexAnalysis.IsPolyhedralSet.hull_of_zero_mem),
  [`ConcaveOn.exists_isMinOn_of_isPolyhedralSet_of_forall_bddBelow`](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#ConvexAnalysis.ConcaveOn.exists_isMinOn_of_isPolyhedralSet_of_forall_bddBelow),
  [`isPolyhedralSet_singleton_iff`](ConvexAnalysis/PolyhedralSet.lean#ConvexAnalysis.isPolyhedralSet_singleton_iff).
- **Rockafellar, Corollaries 19.3.4, 20.1.1 and 31.2.1, Theorem 23.10** (infimal convolution, primal solutions, local structure), the last two
  corollaries only in the case that all functions are polyhedral. Again the book works in `ℝⁿ`, and this is a wider setting and no gap. In every
  real normed space the infimal convolution of two polyhedral functions is polyhedral and attained if one value is finite. In every real inner
  product space the subdifferential is the convex hull of the active slopes plus the cone of the active constraints. In every real Hilbert space
  the directional derivative is polyhedral, and if the domains of the conjugates of two polyhedral functions meet, then `f □ g = (f* + g*)*`. If `f` and
  `g` are polyhedral functions on real Hilbert spaces and the dual problem of `inf_x f x + g (A x)` is feasible, the primal value is attained and
  equal to the dual value; here the conjugates need not be polyhedral, so the proof goes through the value function `v ↦ inf_x f x + g (A x + v)`.
  The statements on infimal convolutions, subdifferentials and directional derivatives are known in locally convex Hausdorff spaces: Luan, Yao and Yen
  (arXiv:1705.06892v1, Proposition 3.12, Theorems 4.14 and 3.9). The attainment is not stated there, but it follows at once from the equality of
  epigraphs in their proof of Proposition 3.12. The two statements on conjugates follow from known results as well. The formula
  `f □ g = (f* + g*)*` follows from the same proposition by the Fenchel–Moreau theorem, since a proper polyhedral function is lower
  semicontinuous. The attained primal value follows, if the primal problem is feasible, from Theorem 5.7 of Luan and Yao (*Generalized polyhedral
  convex optimization problems*, J. Global Optim. 75 (2019), numbers of arXiv:1709.10227v1), applied on `H × K` to `(x, y) ↦ f x + g y` and
  the graph of `A`. If it is not feasible, both values are `+∞`; this case is not in the theorem, but the separation in their proof of
  Theorem 5.3 gives it. Conjugates of polyhedral functions, polars of polyhedral sets and subdifferentials are not polyhedral in infinite dimension; in a wider
  sense (finitely many inequalities and a closed affine subspace) they are, by Theorem 4.12 and Propositions 4.11 and 4.15 of arXiv:1705.06892v1. Images under general
  linear maps need a target of finite dimension.
  Lean: [`IsPolyhedralFun.infimalConvolution`](ConvexAnalysis/PolyhedralImage.lean#ConvexAnalysis.IsPolyhedralFun.infimalConvolution),
  [`IsPolyhedralFun.exists_infimalConvolution_eq_add`](ConvexAnalysis/PolyhedralImage.lean#ConvexAnalysis.IsPolyhedralFun.exists_infimalConvolution_eq_add),
  [`subdifferential_eq_convexHull_add_hull`](ConvexAnalysis/PolyhedralConjugate.lean#ConvexAnalysis.subdifferential_eq_convexHull_add_hull),
  [`IsPolyhedralFun.supportFunction_subdifferential`](ConvexAnalysis/PolyhedralConjugate.lean#ConvexAnalysis.IsPolyhedralFun.supportFunction_subdifferential),
  [`infimalConvolution_eq_fenchelConjugate_add_of_isPolyhedralFun_of_isPolyhedralFun`](ConvexAnalysis/PolyhedralDualQualification.lean#ConvexAnalysis.infimalConvolution_eq_fenchelConjugate_add_of_isPolyhedralFun_of_isPolyhedralFun),
  [`exists_add_comp_eq_iSup_of_isPolyhedralFun_of_isPolyhedralFun`](ConvexAnalysis/PolyhedralDualQualification.lean#ConvexAnalysis.exists_add_comp_eq_iSup_of_isPolyhedralFun_of_isPolyhedralFun),
  [`isPolyhedralFun_fenchelConjugate_zero_iff`](ConvexAnalysis/PolyhedralConjugate.lean#ConvexAnalysis.isPolyhedralFun_fenchelConjugate_zero_iff),
  [`isPolyhedralFun_iInf_image_zero_iff`](ConvexAnalysis/PolyhedralImage.lean#ConvexAnalysis.isPolyhedralFun_iInf_image_zero_iff).
- **Rockafellar, Theorems 9.1, 9.2, 20.3 and 27.3** (closed images and sums, attained infima, existence of minimizers). The results are correct as
  printed. The versions here put the separate polyhedral cases into one statement; both reduce to the printed theorems, and what is gained is a
  hypothesis that is checked on the polyhedral set only. All spaces on which the sets and functions live have finite dimension. *Images:* let `P` be a polyhedral set, `C` a closed convex set and
  `A` a linear map. The image `A (P ∩ C)` is closed if every common direction of recession `d` of `P` and `C` with `A d = 0` satisfies
  `-d ∈ rec C`; nothing is asked of `-d ∈ rec P`. With `P` the whole space this is Theorem 9.1; for `P × E`, `E × C` and `(x, y) ↦ x + y` it is
  Theorem 20.3, from which it also follows. In the same way Theorem 9.2 holds for `f + g` with a proper lower semicontinuous convex `f` and a polyhedral `g`, if
  `A d = 0` and `rec f d + rec g d ≤ 0` imply `rec f (-d) ≤ rec g d`. *Minimizers:* in the polyhedral case of Theorem 27.3
  the book asks that the function is constant, on the whole space and in both senses, along each common direction of recession. It suffices that a real valued
  function, convex and lower semicontinuous on a nonempty polyhedral set only, is constant on the set along those directions of recession of the set along which it never
  increases there. An example is `max (-x, 0)` on `[0, ∞)`. The proof passes to a quotient space, where the theorem of the book applies.
  We do not claim that these versions are new; the literature was not searched systematically.
  Lean: [`IsPolyhedralSet.isClosed_image_inter`](ConvexAnalysis/Closedness.lean#ConvexAnalysis.IsPolyhedralSet.isClosed_image_inter),
  [`ConvexFun.exists_eq_iInf_image_add`](ConvexAnalysis/ClosednessFunctions.lean#ConvexAnalysis.ConvexFun.exists_eq_iInf_image_add),
  [`ConvexOn.exists_isMinOn_of_isPolyhedralSet`](ConvexAnalysis/ExistenceMinimizers.lean#ConvexAnalysis.ConvexOn.exists_isMinOn_of_isPolyhedralSet).
- **Rockafellar, Corollaries 6.5.1 and 6.5.2, Theorems 18.3, 18.5 and 19.1** (relative interiors, faces, extreme points). The results are correct as
  printed; the book works in `ℝⁿ`, so most of this is a wider setting and no gap. *Relative interiors:* Corollary 6.5.2 states `ri C₂ ⊆ ri C₁` for a
  convex `C₂ ⊆ cl C₁` that is not contained in the relative boundary of `C₁`. Convexity of `C₂` is not needed: a relative interior point of `C₂` lies between
  a point of `C₂ ∩ ri C₁` and another point of `C₂`. The part of Corollary 6.5.1 on relative interiors and the description of the
  relative interior of a polyhedron hold in every real topological vector space. *Faces:* the description of the faces of `conv V + cone U` holds in every
  real vector space; as in the book, `V` and `U` are arbitrary. For an extreme direction `d` in Corollary 18.3.1, only half-lines in the direction `d` must
  not contain unbounded sets of points of `V`; the book asks this of all half-lines in the set. Polyhedral sets have finitely many faces, all exposed and polyhedral, in every dimension.
  This is known: Luan, Yao and Yen (*On some generalized polyhedral convex constructions*, Theorem 2.4 in arXiv:1705.06892v1) prove in locally convex Hausdorff spaces
  that there are finitely many faces and that the nonempty ones are exposed; their proof writes each face with some of the inequalities as equations, so that
  it is polyhedral. The converse in Theorem 19.1 needs finite dimension, since a point has finitely many faces; in infinite dimension, their Theorem 2.6 gives
  polyhedral sets in the wider sense above, for closed convex sets with a relative interior point. *Extreme points:* for Theorem 18.5 and its corollaries only the affine hull of the set
  must have finite dimension, in any Hausdorff topological vector space. We do not claim that these versions are new; the last one is a reduction to `ℝⁿ`, and
  Minkowski's theorem for sets with a finite-dimensional span is also in PaperLib.
  Lean: [`Convex.intrinsicInterior_subset_intrinsicInterior`](ConvexAnalysis/RelativeInterior.lean#ConvexAnalysis.Convex.intrinsicInterior_subset_intrinsicInterior),
  [`Convex.intrinsicInterior_inter_affineSubspace`](ConvexAnalysis/RelativeInterior.lean#ConvexAnalysis.Convex.intrinsicInterior_inter_affineSubspace),
  [`intrinsicInterior_setOf_forall_le`](ConvexAnalysis/RelativeInterior.lean#ConvexAnalysis.intrinsicInterior_setOf_forall_le),
  [`IsExtreme.eq_convexHull_add_hull`](ConvexAnalysis/Faces.lean#ConvexAnalysis.IsExtreme.eq_convexHull_add_hull),
  [`IsPolyhedralSet.finite_setOf_isExtreme`](ConvexAnalysis/Faces.lean#ConvexAnalysis.IsPolyhedralSet.finite_setOf_isExtreme),
  [`IsPolyhedralSet.isExposed`](ConvexAnalysis/Faces.lean#ConvexAnalysis.IsPolyhedralSet.isExposed),
  [`Convex.eq_convexHull_extremePoints_add_hull_extremeDirections`](ConvexAnalysis/MinkowskiTheorem.lean#ConvexAnalysis.Convex.eq_convexHull_extremePoints_add_hull_extremeDirections),
  [`isPolyhedralSet_iff_finite_setOf_isExtreme`](ConvexAnalysis/MinkowskiTheorem.lean#ConvexAnalysis.isPolyhedralSet_iff_finite_setOf_isExtreme).
- **Clarke, Theorems 6.1.1 and 6.1.3, Proposition 6.3.1** (multiplier rule, Slater's condition). The results are correct as printed; the chapter assumes a closed set
  `C` in a Banach space and functions that are Lipschitz near every point of `C`. The multiplier rule needs only that `C` is complete near the point, in a normed space, and that the
  functions are Lipschitz near the point; the factor `k` may equal the Lipschitz constant (Remark 6.1.2 has `k` above it). Completeness cannot be dropped: for the dense set
  `C = {0} ∪ {p | p₂ ≠ 0}` in the plane, `min p₁` subject to `p₂ = 0` has only the multiplier `0`. Without equality constraints the separated form
  (Remark 6.1.2) holds for every set `C` in every normed space: the maximum of `f - f x` and the constraints has a local minimum over `C`, and the stationarity condition
  and the max rule apply. In Slater's condition the set need not be closed nor the space complete, and only the constraints active at the point need be convex and strict at a common point; the
  others need only be Lipschitz near the point. (If all constraints are convex, strictness of the active ones is no weaker: it gives a point where all are strict.) These are small extensions by known
  arguments; OptimizationDynamics has the case without equalities under a descent direction, also for any set. We do not claim that they are new.
  Lean: [`IsLocalMinOn.exists_isClarkeMultiplier`](ConvexAnalysis/ClarkeMultiplierRule.lean#ConvexAnalysis.IsLocalMinOn.exists_isClarkeMultiplier),
  [`exists_multiplier_of_eventually_exists_le`](ConvexAnalysis/ClarkeMultiplierRule.lean#ConvexAnalysis.exists_multiplier_of_eventually_exists_le),
  [`eq_zero_of_fritzJohn_of_not_isComplete`](ConvexAnalysis/ClarkeMultiplierRule.lean#ConvexAnalysis.eq_zero_of_fritzJohn_of_not_isComplete),
  [`exists_fritzJohn_dual_of_inequalities`](ConvexAnalysis/ClarkeMultiplierRule.lean#ConvexAnalysis.exists_fritzJohn_dual_of_inequalities),
  [`noAbnormalMultiplierAt_of_slater`](ConvexAnalysis/ClarkeMultiplierRule.lean#ConvexAnalysis.noAbnormalMultiplierAt_of_slater).
- **Clarke, Propositions 6.4.3 and 6.4.4, Theorems 6.5.2 and 6.6.1** (calm problems, perturbed constraints, value functions; of 6.5.2 the case without abnormal multipliers and its Corollaries 1, 2, 3 and 5).
  The results are correct as printed. Clarke assumes a closed set `C` and, for all of them except 6.4.3, finite dimension, because he derives them from the generalized gradient of a value function.
  *Theorem 6.6.1 and Corollary 5:* with Ekeland's principle for the residual of the constraints they hold in every normed space if `C` is complete near the point; for 6.6.1 this gives an estimate for all points of
  `C` near `x`, not only for `x`. Completeness cannot be dropped: for the rational numbers as `C` and the constraint `y = 0` there is no abnormal multiplier, but `y + q = 0` has no solution in `C` for irrational `q`; for
  `C = {0} ∪ {p | p₂ ≠ 0}` in the plane and `p₂ = 0` the error bound without perturbation fails. *Proposition 6.4.4:* it holds in Banach spaces for every set `C`, since calmness passes to the closure of `C`.
  *Theorem 6.5.2 and Corollaries 1 to 3*, without abnormal multipliers: they hold in Banach spaces for every set `C`, if the perturbed problems have solutions in a compact part of `C`, as in Hypothesis 6.5.1.
  *Proposition 6.4.3* needs nothing of the objective if the constraints are continuous at the point within `C`, and nothing of the constraints if the objective is bounded below near the point on `C`; without both it is false.
  Everywhere `k` may equal the Lipschitz constant. We do not claim that this is new: Burke
  (*Calmness and exact penalization*, SIAM J. Control Optim. 29, 1991) establishes the equivalence of calmness and exact penalization, and metric regularity is a classical subject also for Lipschitz data
  and in Banach spaces (Ioffe, *Metric regularity: a survey*, J. Aust. Math. Soc., 2016). A short search in December 2026 read only abstracts and did not compare the hypotheses.
  Lean: [`NoAbnormalMultiplierAt.exists_dist_le`](ConvexAnalysis/ConstraintRegularity.lean#ConvexAnalysis.NoAbnormalMultiplierAt.exists_dist_le),
  [`not_eventually_nonempty_perturbedFeasibleSet`](ConvexAnalysis/ConstraintRegularity.lean#ConvexAnalysis.not_eventually_nonempty_perturbedFeasibleSet),
  [`not_exists_dist_le_of_not_isComplete`](ConvexAnalysis/ConstraintRegularity.lean#ConvexAnalysis.not_exists_dist_le_of_not_isComplete),
  [`IsLocalMinOn.isCalmProblemAt`](ConvexAnalysis/CalmProblem.lean#ConvexAnalysis.IsLocalMinOn.isCalmProblemAt),
  [`IsCalmProblemAt.exists_isLocalMinOn_add_mul_max`](ConvexAnalysis/CalmProblem.lean#ConvexAnalysis.IsCalmProblemAt.exists_isLocalMinOn_add_mul_max),
  [`isCalmProblemAt_and_not_isLocalMin`](ConvexAnalysis/CalmProblem.lean#ConvexAnalysis.isCalmProblemAt_and_not_isLocalMin),
  [`IsCalmProblemAt.exists_isClarkeMultiplier_one`](ConvexAnalysis/CalmProblem.lean#ConvexAnalysis.IsCalmProblemAt.exists_isClarkeMultiplier_one),
  [`HasCompactSolutions.exists_lipschitzOnWith_perturbedValue`](ConvexAnalysis/PerturbedValue.lean#ConvexAnalysis.HasCompactSolutions.exists_lipschitzOnWith_perturbedValue),
  [`HasCompactSolutions.clarkeSubdifferential_perturbedValue_eq`](ConvexAnalysis/PerturbedValue.lean#ConvexAnalysis.HasCompactSolutions.clarkeSubdifferential_perturbedValue_eq),
  [`HasCompactSolutions.hasStrictFDerivAt_perturbedValue`](ConvexAnalysis/PerturbedValue.lean#ConvexAnalysis.HasCompactSolutions.hasStrictFDerivAt_perturbedValue).
- **Clarke, Theorems 2.4.7, 2.4.8 and 2.5.8** (sublevel sets, hypertangents; with their corollaries). The results are correct as printed, for Banach spaces and, in Section 2.5, for closed sets in `ℝⁿ`.
  *Theorem 2.4.7* and its two corollaries need no completeness. The theorem and Corollary 1 hold for finitely many inequalities on an arbitrary set `C`, if some vector of the tangent cone of `C` is a strict descent direction of all active
  constraints. Corollary 2, on differentiable functions with positively independent derivatives, is proved for the whole space, where such a direction exists by a theorem of the alternative; inactive constraints are allowed. *Theorem 2.4.8* holds in every topological vector space, and in its corollary the normal vectors may converge pointwise along any filter, without a bound. *Theorem 2.5.8* holds for every set in finite dimension:
  the distance function sees only the closure. Its first corollary, hypertangents are the interior of the tangent cone, needs the set to be closed near the point (the rational numbers have no hypertangents); for other sets it describes
  the hypertangents of the closure. These are small extensions by the same arguments; PaperLib has the inclusion for normal vectors with one inequality on an arbitrary set. We do not claim that they are new.
  Lean: [`mem_clarkeTangentCone_of_forall_clarkeDeriv_le`](ConvexAnalysis/ClarkeSublevelSet.lean#ConvexAnalysis.mem_clarkeTangentCone_of_forall_clarkeDeriv_le),
  [`exists_of_mem_clarkeNormalConeDual_inequalities`](ConvexAnalysis/ClarkeSublevelSet.lean#ConvexAnalysis.exists_of_mem_clarkeNormalConeDual_inequalities),
  [`clarkeNormalConeDual_inequalities_of_hasStrictFDerivAt`](ConvexAnalysis/ClarkeSublevelSet.lean#ConvexAnalysis.clarkeNormalConeDual_inequalities_of_hasStrictFDerivAt),
  [`hypertangentCone_eq_interior`](ConvexAnalysis/ClarkeHypertangent.lean#ConvexAnalysis.hypertangentCone_eq_interior),
  [`mem_clarkeNormalConeDual_of_tendsto`](ConvexAnalysis/ClarkeHypertangent.lean#ConvexAnalysis.mem_clarkeNormalConeDual_of_tendsto),
  [`mem_interior_clarkeTangentCone_iff`](ConvexAnalysis/ClarkeConeGeometry.lean#ConvexAnalysis.mem_interior_clarkeTangentCone_iff),
  [`hypertangentCone_closure`](ConvexAnalysis/ClarkeConeGeometry.lean#ConvexAnalysis.hypertangentCone_closure),
  [`hypertangentCone_range_ratCast`](ConvexAnalysis/ClarkeHypertangent.lean#ConvexAnalysis.hypertangentCone_range_ratCast).
- **Clarke, Proposition 2.6.4, Theorems 2.6.6 and 6.6.1** (generalized Jacobians; solvability of equations, with a step in the proof of Theorem 7.1.1). *Null sets:* on p. 71 Clarke leaves open whether the generalized
  Jacobian changes if the points of a null set are left out in its definition, and phrases his results so that it does not matter. It does not change. This is known: Fabian and Preiss (1987) prove it,
  and Nazarov et al. (arXiv:2509.15368, Lemma 31) credit an earlier proof to Warga (1981; not read by us). *Chain rule:* the corollary to Theorem 2.6.6 is about the images `A v` of vectors. The inclusion holds for the
  matrices themselves, with the convex hull of the products, and with equality for a strictly differentiable outer map. PaperLib has both too. *Inverse functions:* injective elements of the Jacobian are enough
  for the lower bound `m ‖y - z‖ ≤ ‖F y - F z‖`, surjective ones for solvability with a linear estimate from every point near `x`, also between spaces of different dimension
  (Clarke's corollary to Theorem 6.6.1 has nonsingular matrices and the point `x` only). The hypothesis of Theorem 7.1.1 itself is not weakened. We do not claim that this is new.
  Lean: [`clarkeJacobian_eq_convexHull_jacobianLimits`](ConvexAnalysis/ClarkeJacobian.lean#ConvexAnalysis.clarkeJacobian_eq_convexHull_jacobianLimits),
  [`clarkeJacobian_comp_subset`](ConvexAnalysis/ClarkeJacobian.lean#ConvexAnalysis.clarkeJacobian_comp_subset),
  [`clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer`](ConvexAnalysis/ClarkeJacobian.lean#ConvexAnalysis.clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer),
  [`exists_forall_mul_norm_sub_le`](ConvexAnalysis/LipschitzInverse.lean#ConvexAnalysis.exists_forall_mul_norm_sub_le),
  [`exists_eq_and_norm_sub_le_of_surjective`](ConvexAnalysis/LipschitzInverse.lean#ConvexAnalysis.exists_eq_and_norm_sub_le_of_surjective).
