import ConvexAnalysis
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Non-vacuity witnesses

Lean's kernel checks proofs, not whether the hypotheses of a theorem can hold. This file applies
the main theorems of the library to concrete data, so that the kernel checks that their
hypotheses are satisfiable together; each `example` proves the conclusion in a concrete case.
`verify/Vacuity.lean` complements it with a scan of all theorems for hypotheses that cheap
automation refutes. CI runs `lake env lean verify/NonVacuity.lean`.

The data are simple on purpose: `ℝ`, `ℝ²` or `EuclideanSpace ℝ (Fin n)`; `x²` with gradient `2 x`
and `L = 2`, which is `2`-strongly convex; the indicator `ι_[0,1]` and its projection; `|x|`; a
ReLU network on `ℝ²` with the weights `[[1, -1], [2, 1/2]]`; the weight `W = ½ id`, for which
`I - W` is `½`-strongly monotone; iterates defined by recursion, so that the iteration hypotheses
hold by definition. Step sizes are chosen at the edge of the allowed range where this is cheap
(gradient descent with `γ (L + μ) = 2`, ISTA with `γ L = 1`); Newton–Kantorovich is applied with
`β L η = 1/4 < 1/2`.

## Coverage

Every file of the library is covered, by an example below or by a concrete theorem of the library
itself. Witnesses that the library already contains are cited, not repeated:
* `ConvexAnalysis.isConservativeField_relu`, `ConvexAnalysis.isProxActivation_relu` and the other
  `isProxActivation_*` lemmas are witnesses of the predicates `IsConservativeField`, `IsProx` and
  `IsProxActivation`; `ConvexAnalysis.BranchAndBound.isRun_lipschitz` of `IsRun`;
  `ConvexAnalysis.isCirculationConservative_spikeField` and
  `ConvexAnalysis.isCirculationConservative_sgdField` of `IsCirculationConservative` and
  `IsCirculationPotential`.
* `ConservativeFieldCounterexamples`: its theorems are statements about concrete fields and
  iterates (`ConvexAnalysis.not_theorem9` collects the hypotheses of Theorem 9 of Bolte and
  Pauwels for them).
* Verified computation (`IntervalArithmetic`, `IntervalDyadic`, `IntervalDerivative`,
  `IntervalNewton`, `HansenSengupta`, `IntervalBranchAndBound`, `ComplexRoots`, `IntervalTactic`,
  `NetworkVerification`): the theorems of `ComputerAssistedProofs.lean`, `IntervalTacticTests.lean`
  and of the namespace `ConvexAnalysis.ToyClassifier` in `NetworkVerification.lean` apply the
  soundness theorems of the tests to concrete functions, and the proofs of these apply the
  real-valued theorems
  (`existsUnique_eq_zero_of_krawczyk_subset_interior`,
  `RatArithExpr.existsUnique_eq_zero_of_krawczykTest`,
  `RatArithExpr.existsUnique_eq_zero_of_hansenSenguptaTest`,
  `RatArithExpr.exists_isMinOn_of_minimumTest`, `RatArithExpr.eval_lt_of_strictUpperBoundTest`,
  `RatArithExpr.forall_exists_ne_zero_of_exclusionTest`,
  `GaussRat.exists_roots_eq_of_rootsTest_of_toPoly_eq`,
  `GaussRat.exists_eval_eq_zero_of_rootDiscTest_of_toPoly_eq`,
  `layeredNetwork_lt_of_ibpRobustTest`, `layeredNetwork_lt_of_lipschitzRobustTest`); so their
  hypotheses are satisfied by the data there.

Covered here, by file (main statements of the module docstrings): `ADMM` (`admm_exists_tendsto`),
`ADMMStep` (`admm_exists_tendsto_of_lt_goldenRatio`,
`admm_exists_tendsto_of_injective_of_lt_goldenRatio`, `admm_exists_tendsto_of_injective`, with
`τ = 3/2`, `τ = 1` and nontrivial iterates),
`ADMMErgodic` (`exists_isProxADMMRun_linearizedProx` and
`IsProxADMMRun.average_le_and_le_and_mul_norm_le_of_linearizedProx` with `P = Q = id`,
`admm_average_le_and_le_and_mul_norm_le`, `exists_isProxADMMRun_of_mul_norm_sq_le`,
`isProxADMMRun_linearizedProx_iff`, `exists_kkt_of_intrinsicInterior`,
`IsProxADMMRun.average_le_and_le_and_mul_norm_le_of_intrinsicInterior`),
`ADMMErgodicExamples` (`leastSquares_add_l1_average_sub_le_of_start`,
`nuclearNorm_add_l1_average_sub_le`),
`AbsoluteContinuity` (`LocallyLipschitz.comp_absolutelyContinuousOnInterval`,
`eq_of_ae_hasFDerivAt_zero`), `AcceleratedVariants` (`ista_rate_backtrack`,
`fista_rate_backtrack_beckTeboulle` with steps found by backtracking from `1 > 1 / L` with
`β = 1/3`, where at `x₀ = 1` the first step backtracks (`backtrack_sqDecrease_one`), and
`ista_rate_backtrack_of_trial` with the fixed trial step `1`; `fista_rate_of_weights`,
`nesterovSecond_rate`, `threeSequence_rate_of_weights` with the steps `1/4, 1/8, 1/8, …` below
`1 / L`, so that the iterates do not reach the minimizer in one step; `threeSequence_rate` with
`L = 4`), `ActiveSetMethod` (on [NW, Example 16.4]: the run from `W₀ = {3, 5}` with two drop
steps, a blocked move and the stopping test, `not_isActiveSetStep_of_nonneg`,
`IsActiveSetState.isQPKKTPoint`, `IsQPKKTPoint.isMinOn`; the first steps from the alternative
starts `W₀ = {3}` and `W₀ = ∅`; a degenerate move with `α = 0` from a state; the solution as
a state for `E = {1}`; `activeSet_terminates`, and through it
`activeSet_terminates_of_exists_isEQPSolution`, and `activeSet_run_terminates` for
`min x² + 2 x` s.t. `x ≥ 0` from `x₀ = 1`, with a blocked step `α = 1/2`), `AlphaBB` (for
`x³ - x` on `Fin 1 → ℝ`: `convexOn_alphaBB_of_mem_matrixIcc` on every box with the scaled
Gerschgorin parameter of the interval Hessian `[6 l, 6 u]`,
`convexOn_alphaBB_of_mem_matrixIcc_of_le` with `α = 3` on `[-1, 1]`, the maximal separation `3`
at the center, `alphaBBBound_le_cons`, and `isRun_alphaBB`, `exists_isMinOn_and_tendsto_alphaBB`,
`exists_incumbent_sub_bound_le_alphaBB` with the Gerschgorin parameters of the boxes; αBB
strictly below the McCormick envelope of `x₀ x₁` at `(0, 1/2)`), `Algorithms`
(`ista_rate`,
`ista_norm_sub_sq_le_of_strongConvexOn`, `fista_rate`, `lipschitzWith_iff_norm_le`), `Averaged`
(`IsAveraged.comp`), `AugmentedLagrangian` (for [NW, Example 12.1]:
`IsKKTPoint.exists_forall_add_sq_le_augmentedLagrangian`; for `min x₁² - x₂²` subject to
`x₂² = 0` on `ℝ²`, where LICQ fails, with `λ = -2`: the same; for `min x` subject to `x = 1` with
`μ k = k + 1`, and for `min x²` subject to `x = 1` with `μ k = k + 1`, `λ 0 = 0` and genuine
multiplier updates: `exists_isKKTPoint_of_tendsto_augmentedLagrangian`), `BallArithmetic`
(`Ball.radius_mul_le_of_forall_mul_mem_Icc`), `BarrierMethods` (the barrier `x - μ log x` of
`min x` s.t. `x ≥ 0` with minimizer `μ`: `gradient_logBarrier_eq_zero_iff`,
`exists_isKKTPoint_of_norm_gradient_logBarrier_le` with `x k = μ k = 4⁻ᵏ`,
`le_add_card_mul_of_gradient_logBarrier_eq_zero` (sharp at `0`); `exists_isMinOn_logBarrier` on
`[0, 1]`; `tendsto_iInf_add_div_of_subset_closure` and `isMinOn_of_mapClusterPt_barrier` for
`min x` on `[0, ∞)` with the barrier `1 / x` and the minimizers `1 / (k + 1)`;
`tendsto_penaltyMethod` for `min x²` s.t. `x = 1`; `inter_subset_closure_inter_interior` for
`[0, 1]`; `not_tendsto_iInf_nesterovBarrier` is a concrete theorem), `Basic`
(`ConvexFun.add`, `ConvexFun.eq_bot_of_lowerSemicontinuous`), `BasicFeasible` (on
[NW, Example 13.1]: `mem_extremePoints_lp_iff_exists_isLPBasis`, `exists_isLPBasis_isMinOn`),
`BestApproximation`
(`dykstra_tendsto`, `haugazeau_prox_convexIndicator_tendsto`, `vonNeumann_tendsto`), `Box`
(`diam_Icc_sInf_sSup`), `BranchAndBound` (`IsRun.exists_isMinOn_and_tendsto`,
`isNormal_lipschitzBound`; the rates and the cut-off list through the examples of
`IntervalGlobalOptimization`; `IsNormal` and `IsRun.isConsistentRun_of_isNormal` through
`RectangularBranchAndBound`), `Broyden`
(`broyden_superlinear` for the run `broydenSeq` on `x + x³ = 0` from `1/40` with `B₀ = J 0`, and
on `ℝ²` for `(u + v², v) = 0` from `(0, 1/50)` with `B₀ = [[1, 1/20], [1/20, 1]] ≠ J 0`;
`broyden_exists_superlinear`, which applies `broyden_exists_superlinear_of_summable`), `Brouwer`
(`exists_isFixedPt_Icc`),
`Clarke`, `ClarkeBanach`, `ClarkeDeriv`, `ClarkeGradientLimits`, `ClarkeRegular`
(`clarkeSubdifferential_add_eq_of_clarkeRegularAt`, `zero_mem_clarkeSubdifferential_of_isLocalMin`,
`exists_mem_clarkeSubdifferentialDual_eq`, `exists_mem_openSegment_le_clarkeDeriv`,
`clarkeSubdifferential_eq_convexHull_gradientLimits`, `clarkeRegularAt_iSup`,
`ClarkeRegularAt.add`), `ClusterPoints` (`isConnected_setOf_mapClusterPt`, with the PALM
iterates), `Cocoercive` (`gradientDescent_norm_sub_le_of_strongConvexOn`,
`ConvexOn.isAveraged_proxGradStep`, `forwardBackward_norm_sub_le_of_strongConvexOn`,
`convexOn_div_two_mul_norm_sq_sub_iff`, `norm_sq_le_two_mul_mul_sub_of_isMinOn`),
`ConcaveMinimization` (`ConcaveOn.exists_mem_extremePoints_isMinOn` for `-t²` on `[-1, 2]`,
`ConcaveOn.exists_mem_isMinOn_convexHull` for `-‖x‖²` on a triangle, `convexEnvelope_Icc` for
`-t²` on `[0, 1]`, `convexEnvelope_pi_Icc_sum` for `-x₀² - x₁²` on the unit square,
`exists_convexEnvelope_convexHull_eq_sum_mul` for `-‖x‖²` at the center of the square),
`ConcaveCuttingPlanes` (`one_lt_sum_repr_div_of_generating_concavityCut` for `F u v = -⟪u, v⟫` on a
polygon with a point below the level `α`; `not_forall_dotProduct_smul_le_one` for constant cuts;
`isExtremeFaceRel_zeroFace_iff` for the vertex `1` of `[0, 1]`; `not_forall_mem_facialCut` with one
facial cut), `ConcaveSuccessiveApproximation`
(`isBounded_range_and_isMinOn_supportingHyperplane` for the infinite run `diskX`,
`forall_mem_and_exists_lt_of_mapClusterPt` for `{x² ≤ y}`, `isMinOn_of_isMinOn_weightSet`,
`outerApprox_length_le` with a direction and a point, `annexation_length_le` and
`polyhedralUnderestimation_length_le` with one step),
`ConcavityCuts` (`isValidCut_concavityCut` for `-‖x‖²` at the vertex `0` of the quadrant of `ℝ²`,
`isValidCut_concavityCut_of_recession` for `-x₀²`, constant along `e₁`, `isValidCut_of_le_apply`
for the quadrant spanned by three directions, `isMinOn_of_apply_sub_le_one` for `-t²` on `[0, 1]`),
`ConditionalGradient` (for `x² - x` on `[0, 1]`, with the generalized steps of `g = -x`:
`condGrad_rate` with the steps `2 / (k + 2)` from `0`, iterates `0, 1, 1/3, 2/3, …`, and with exact
line search; `condGrad_exists_condGradGap_le_of_convexOn`; `condGrad_tendsto_condGradGap_zero` and,
at a cluster point from compactness, `condGrad_hasSubgradientAt_of_mapClusterPt` with the adaptive
steps for `L = 4`, iterates `1/2 - 2^(-(k + 1))`; for `‖y - (2, 0)‖² / 2` on the unit disk of `ℝ²`
(`isStronglyConvexSet_closedBall`, `isMinOn_inner_closedBall`) with adaptive steps from `(0, 1)`:
`condGrad_sub_le_pow_mul_of_isStronglyConvexSet`), `ConicalBranchAndBound`
(`exists_isMinOn_and_tendsto_thoaiTuy` and `isNormal_conicalBound` for `-‖x‖²` on a triangle in
the cone spanned by `e₀`, `e₁`; `linearIndependent_of_affineIndependent` and
`sum_smul_mem_convexHull_insert_zero_iff` for `e₀`, `e₁`), `Conjugate`
(`isMinOn_fenchelConjugate_add_comp_neg_of_hasSubgradientAt`), `ConjugateCalculus`
(`fenchelConjugate_add_eq_infimalConvolution_of_continuousAt`), `ConjugateGradient` (an exact
run of the conjugate gradient method for `A = [[2, 1], [1, 2]]`, `b = (1, 0)` from `0`, which
solves the system in `2` steps, `IsCGRun.apply_eq_of_finrank_le`, with conjugate directions and
orthogonal residuals, also as a conjugate direction method in
`conjugateDirection_apply_finrank_eq` and `conjugateDirection_isMinOn`; along it Luenberger's bound
`IsCGRun.inner_sub_le_of_mem_or_mem_Icc`, attained at the first step, and the Chebyshev bound
`IsCGRun.inner_sub_le_chebyshev` with the eigenvalues in `[1, 3]`; `IsCGRun.apply_eq_of_card_le`
for `diag (1, 1, 2)` on `ℝ³` with the run `cgState`, which terminates in `2 < 3` steps;
Luenberger's bound with the large eigenvalue `s = {4}` and `IsCGRun.inner_sub_le_eigenvalues` for
`diag (1, 2, 4)`, with the example `1/4 < 1/3` against NW's sketch of Theorem 5.5),
`CirculationField`
(`IsCirculationPotential.locallyLipschitz`, `IsCirculationPotential.sub_eq_integral`,
`IsCirculationPotential.hasDerivAt_comp`, `isConservativeField_iff_isCirculationConservative`,
for the fields `sgdField`, `spikeField` and the ReLU field), `ConservativeField`
(`IsConservativeField.add`, `PathDifferentiable.sub_eq_sub_of_subset`), `Continuity`
(`ConvexFun.continuousAt_of_mem_interior`), `ConvergenceRates` (`2⁻ᵏ` converges Q-linearly with
factor `1/2` but not Q-superlinearly; `2^(-2ᵏ)` converges Q-quadratically, hence with Q-order
`3/2`, Q-superlinearly, R-quadratically, R-superlinearly and R-linearly with factor `1/10`;
`convergesQQuadratically_of_forall_le`, `convergesWithQOrder_of_forall_le` and the index shift
`convergesQQuadratically_comp_add_iff` for the same sequence; the counterexamples
`exists_convergesRLinearly_not_convergesQLinearly` and
`exists_convergesQLinearly_not_convergesQLinearly_map` are concrete),
`ConvergenceRateBridges` (`newtonSeq_convergesQQuadratically` and
`newtonSeq_convergesQQuadratically_gradient` for Newton's method on `x² / 2 + x⁴ / 4` from `1/4`;
`IsDampedNewtonRun.convergesRQuadratically_sub_iInf` and `IsDampedNewtonRun.convergesRQuadratically`
for damped Newton on `x²` from `1`),
`CubicNewton` (`cubicNewton_rate`, with steps from
`exists_isCubicNewtonStep`), `CyclicMonotone` (`isMaximalMonotone_rightAngleRotation` and
`not_isNCyclicallyMonotone_three_rightAngleRotation`, `not_isParamonotone_rightAngleRotation`
for multiplication by `I` on `ℂ`; `ConvexFun.isMaximalCyclicallyMonotone_subdifferential` and
`isMaximalCyclicallyMonotone_iff_exists_eq_subdifferential` for `∂ι_[0,1]`;
`isCyclicallyMonotone_linearMap_iff_isPositive` for `x ↦ 2 x`;
`ConvexFun.rockafellarFunction_subdifferential` recovering `x²`;
`isCyclicallyMonotone_iff_isMonotoneOp_real` with
`IsCyclicallyMonotone.exists_subset_subdifferential` for the floor function;
`IsMaximalMonotone.exists_eq_subdifferential_real` for `x ↦ 2 x`;
`isCyclicallyMonotone_iff_isPositive` for the matrices `[[2, 1], [1, 2]]` and `[[0, -1], [1, 0]]`;
`IsMaximalMonotone.isParamonotone` for `∂ι_[0,1]`;
`ConvexFun.exists_eq_add_const_of_subdifferential_eq` for `x²` and `x² + 1`),
`DCFunctions` (`ContDiffOn.isDC` for `x³` on `[-1, 1]`, `IsDC.sup`, `IsDC.sub`;
`IsMinOn.reverseConvex_binding` and `IsMinOn.reverseConvex_nonpos` for the canonical d.c. program
`min x` on `[0, 1] ∩ {x² ≥ 1/4}`), `DCProgramming` (for `x² - |x|`:
`iInf_sub_eq_iInf_fenchelConjugate_sub`, also for `ι_[0,1] - |x|`,
`isMinOn_sub_iff_epsSubdifferential_subset` at the minimizer `1/2`, and the DCA from `2` with
`IsDCASeq.sub_add_le`; `IsDCASeq.exists_hasSubgradientAt_of_mapClusterPt` for the DCA run
`1 + 2⁻ᵏ` of `x² - (x² / 2 + |x|)`, which never stops),
`Decomposition` (a Benders cut for `min y`, `y ≥ x`; the Pardalos–Rosen bound attained at `1 / 8`,
and `sub_le_mul_of_isMinOn_of_le_sq` with two cells; branch and bound for `-x² + y`, with
bisection and with the ω-subdivision),
`Ekeland` (`exists_forall_le_add_norm_gradient_le`),
`EpsSubdifferential` (`HasEpsSubgradientAt.exists_mem_subdifferential_norm_sub_le`, with a proper
`ε`-subgradient), `EquilibriumNetwork` (`existsUnique_isFixedPt_layer`,
`lipschitzWith_of_forall_isFixedPt_layer`, `forwardBackward_tendsto_of_isFixedPt_layer`),
`EstimateSequences` (`constantStep_sub_le` for the constant step scheme III on `x²` with `μ = 2`,
`L = 8`; `exists_isOptimalMethodRun` with `γ 0 = 3 L + μ` and `IsOptimalMethodRun.sub_le_div_sq`,
and `IsOptimalMethodRun.sub_le_of_lt_mul_log_add` (2.2.17) with `ε = 1/2`, `k = 8`, which applies
the hyperbolic bounds `prod_le_div_sinh_sq` and `sub_le_div_sinh_sq`;
`isEstimatingSequence_estimateSeq` for `IsEstimatingSequence` with `α k = 1/2`;
`not_sub_le_ten_mul_div_of_quadratic` is itself concrete), `Fejer`
(`krasnoselskiiMann_exists_tendsto`, `IsAveraged.picard_exists_tendsto`), `FenchelMoreau`
(`ConvexFun.fenchelConjugate_fenchelConjugate_eq`), `FenchelRockafellar`
(`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`), `FilterMethods` (a filter update,
`not_isFilterAcceptable_maratos` on `ℝ²`, and `tendsto_zero_of_envelopeAcceptable` for a
sequence that needs both alternatives of the envelope), `FiniteSum`
(`subdifferential_sum_of_mem_interior`), `FistaConvergence`
(`fista_exists_tendsto_toWeakSpace_beckTeboulle`, `acceleratedGradient_exists_tendsto`),
`GlobalComplexity` (`ZeroOrder.isLeast_pow_of_two_mul_le`;
`ZeroOrder.exists_lipschitzWith_lt_output` and `ZeroOrder.exists_lipschitzWith_lt_output_find`
for `centerMethod`), `Gradient`
(`StrongConvexOn.add_hasGradientWithinAt_add_le`), `HairyBall`
(`exists_mem_sphere_eq_zero_of_odd_finrank`, with a tangent rotation field on `S²`), `Halpern`
(`exists_isFixedPt_of_lipschitzOnWith_of_mapsTo` for `1 - x` on `[0, 1]`; `halpern_tendsto` with
`t n = 1 / (n + 2)` for the reflection of `ℝ²` in a line, whose fixed points are the line;
`halpern_tendsto_of_tendsto_div` for the same reflection; `halpern_tendsto_of_mapsTo` on
`D = [0, 2]` with anchor `2` for a map nonexpansive on `D` but not on `ℝ`;
`tendsto_prox_fixedPoints_of_eq_smul_add` with the curve `1 + ε` for the projection onto `[0, 1]`
and anchor `2`; `tendsto_prox_inter_fixedPoints_of_eq_smul_add` on `D = [0, 2]` with the anchor
`3 ∉ D`; `tendsto_norm_atTop_of_eq_smul_add` for `x + 1`;
`halpern_sum_prox_convexIndicator_tendsto` for `[0, 1]` and `[1/2, 2]`;
`IsMaximalMonotone.haugazeau_forwardBackward_tendsto` for `∂ι_[0,1]` and `max (x - 1/2) 0` with
the step `γ = 2 / L`, zeros `[0, 1/2]`; `haugazeau_forwardBackward_tendsto` for `⟪e₀, x⟫²` on `ℝ²`
with the step `γ = 2 / L`, minimizers a line),
`Hemicontinuity` (`IsLocallyBoundedClosedGraph.image2`), `InfimalConvolution`
(`fenchelConjugate_infimalConvolution`), `InteriorPointLP` (on `min x₁ + 2 x₂` s.t.
`x₁ + x₂ = 1`, `x ≥ 0`: the central point `((2/3, 1/3), 0, (1, 2))`, a step of Algorithm 14.2
with `γ = σ = 1/2` and unit step, a step with `γ = 3/4`, `σ = 1/4` where the neighborhood binds
at `α = 5/6`, `IsLongStep.dualityMeasure_le`, `IsLongStepMax.dualityMeasure_le`,
`longStepMax_dualityMeasure_le`, `longStep_exists_mapClusterPt`,
`longStep_isMinOn_of_mapClusterPt_fst_snd` and `longStep_exists_mapClusterPt_of_rank_eq` on a run
from `exists_seq_isLongStepMax` with `σ ∈ [1/4, 3/4]`, the failure of the largest step for
`σ = 0`, `shortStep_dualityMeasure_le` on a run from `exists_seq_isShortStep`,
`existsUnique_isCentralPathPoint`), `InteriorPointQP` (on `min ½ x₁² + x₂` s.t. `x ≥ 0`
with the singular `G = diag (1, 0)`: a step with `Δyᵀ Δλ = 1/16 > 0`, `IsQPLongStepMax` and
`IsQPLongStep` with `γ = σ = 1/2`, `qpLongStepMax_dualityMeasure_le`,
`qpLongStep_exists_mapClusterPt_of_ker` and `qpLongStep_isMinOn_of_mapClusterPt` on a run from
`exists_seq_isQPLongStepMax` with `qpLongStep_value_le`, a run of `IsQPLongStepMin`, the
increase of `r_d` for `αp ≠ αd`, a binding fraction-to-the-boundary step, the central point,
`existsUnique_qpNewton_iff`, `existsUnique_isQPCentralPathPoint_iff`, `isMinOn_qpBarrier_iff`,
both directions of the KKT form; on `min ½ x₁²` s.t. `x₁ ≥ 0` with `ker G ∩ ker A ≠ 0`, cluster
points of `(y, λ)` and the failing side of `exists_isQPDirection_qpResidual_iff`; and on the data
of `exists_qpWideNbhd_dualityMeasure_lt` an `IsQPLongStepMax` step where the decrease binds at
`α = 512/2089`), `InteriorPointNLP` (on `min x` s.t. `x ≥ 0` with the central path `x = s = μ`,
`z = 1`: `LICQAt.exists_isKKTPoint_of_ipError_le`,
`exists_isKKTPoint_of_mapClusterPt_of_ipError_le` under MFCQ, an `IsIPStep` with `W = 0` and
unit steps, and `basicIP_exists_isKKTPoint` on a run of Algorithm 19.1 with `σ = 1/2`,
`τ = 9/10`; `basicIP_waechterBiegler` on a run from `exists_seq_of_forall_exists` with matrices
for which `pₓ = 1` solves (19.6); `exists_basicIP_mapClusterPt_notMem_feasibleSet` is a concrete
theorem), `IntervalLinearSystems` and `MMatrices` (on [Neumaier, Examples 3.4.1 and 3.4.2]: the
Oettli–Prager test for a solution and a non-solution, an interval M-matrix (so regular, inverse
positive and an H-matrix) with the inverse bounds of Theorem 3.6.5 and its hull from
`IsInversePositive.isLeast_of_signMatrix_mulVec_eq` and `isGreatest_of_signMatrix_mulVec_eq`,
`IsHMatrix.abs_inv_le_div`, a strictly diagonally dominant H-matrix that is not an M-matrix,
`IsHMatrix.solutionSet_subset_box_krawczykInverse` on the butterfly, a regular thin matrix that is
not an H-matrix, `isHMatrix_of_matrixScaledNorm_lt_one`, `fst_hull` and `snd_hull`,
`isHMatrix_iff_mid` (⇐) on the butterfly matrix, `IsMMatrix.sub_iff` for `2 I - (0, 1; 1, 0)`,
`IsRegular.isHMatrix_of_isLowerTriangular` on a regular triangular interval matrix, Kuttler's
theorem (⇐) and `isLeast_isGreatest_of_nonneg` on an inverse positive interval matrix whose
endpoints are not Z-matrices, and Example 3.6.2 for `n = 3`;
`not_convex_solutionSet_butterfly`, `not_isMMatrix_butterfly` and `tridiagonal_mulVec_three` are
concrete theorems), `IntervalPreconditioning` (a strongly regular matrix that is not an H-matrix,
with Theorem 4.1.11 and the radius bound (17) of Theorem 4.2.6 for `β = 1/10`, Theorem 4.1.12 for
its midpoint matrix and for a proper interval submatrix with another midpoint and an interval
right-hand side, Theorem 4.1.2 with `C' ≠ I`, Example 4.1.8 (regular, not strongly regular),
Corollary 4.1.6 (i) and (ii) on Example 3.4.2, the enclosure of the hull by every Krawczyk iterate
there, and Theorem 4.2.4 and (16') with the preconditioner `C = I ≠ Ǎ⁻¹`),
`IntervalGaussElimination` (triangular decompositions of a 2 × 2 H-matrix that is not an
M-matrix and of a 3 × 3 tridiagonal interval M-matrix, with Alefeld's bound and the enclosure of
concrete solutions, Barth–Nuding with its three equality cases, Lemma 4.5.6 (ii) (corrected) on an
H-matrix that is not an M-matrix, Proposition 4.5.4 on a matrix with and a regular thin matrix
without decomposition, and Theorem 4.5.1 (iv) on Example 3.6.2),
`IntervalGlobalOptimization` (for `x * x - x` on `[0, 2]`: the natural interval extension has
order `1` in the width form with `C = 5`, hence a modulus in the endpoint form,
`sub_inclusionBound_le` gives the rate `20 / (k + 1)`,
`exists_lt_incumbent_sub_inclusionBound_le` the iteration bound for `ε = 1/10`; for
`(x * x - 1)²` on `[-2, 2]` with the two minimizers `±1`:
`exists_isMinOn_and_tendsto_intervalCutoffList` keeps both in every list and converges to them in
the Hausdorff distance, and `cutoffList` and `cutoffNodes` are `IsCutoffList`s; for `x²` on
`[0, 1]` with the derivative enclosure `X + X`: the mean value form is isotone, of order `2`, and
`sub_meanValueBound_le` gives the rate `8 / (k + 1)²`; `exists_isRun_not_tendsto_hausdorffDist`
is a concrete theorem with an isotone inclusion function of order `1`), `IterateConvergence`
(`forwardBackward_exists_tendsto_toWeakSpace`, `gradientDescent_exists_tendsto_toWeakSpace`),
`KKM` (`IsKKMMap.convexHull_inter_iInter_nonempty`), `KKT` (`exists_kkt_of_isMinOn_of_convex`,
with an active constraint and a Slater point), `KakutaniFanGlicksberg`
(`exists_mem_self_of_isClosed_graph`), `Kantorovich` (`newton_kantorovich`),
`KurdykaLojasiewicz` (with `|x|` and `‖x‖² / 2` on `ℝ` and the proximal iterates `2⁻ᵏ` of
`‖x‖² / 2`: `isKLFunction_norm`, `isKLFunction_norm_sq`,
`IsCompact.exists_isDesingularizing_of_hasKLPropertyAt`,
`HasKLPropertyAt.summable_norm_sub_of_descent`, `HasKLPropertyAt.tendsto_of_descent`,
`HasKLPropertyAt.isCriticalPoint_of_descent`, `proximalPoint_exists_tendsto_of_isKLFunction`,
`proximalPoint_tendsto_of_hasKLPropertyAt`; a staircase without the KL property at `0`),
`KyFan` (`exists_forall_le_of_lowerSemicontinuousOn_of_quasiconcaveOn` for
`φ x y = (y - 1/2) (x - y)` on `[0, 1]`, `exists_mem_self_of_isOpen_fiber` for
`T x = ball (1 - x) (1/2)`, `exists_isFixedPt_of_isCompact_of_exists_add_smul_mem` for the non-self
map `2 - 3 x` on `[0, 1]`),
`Lasso` (`ista_rate_lasso`, `fista_rate_lasso` for `min (x₁ + x₂ - 1)² / 2 + ‖x‖₁ / 2` on `ℝ²`,
whose minimizers are not `0`, where `A = ⟪(1, 1), ·⟫` has rank one, so one step does not solve
the problem),
`LeraySchauder` (Schaefer's theorem `exists_isFixedPt_of_continuous_of_isBounded_setOf_eq_smul`
for `cos` and for the unbounded `1 - x`; the Leray–Schauder alternative
`exists_isFixedPt_of_isBounded_setOf_eq_smul` for `1 / (1 + x)` on `[0, ∞)`; Rothe's condition
`exists_isFixedPt_of_forall_apply_le` for `(1 - x) / 2` on `[-1, 1]`; Altman's condition
`exists_isFixedPt_of_forall_sq_le` for `(1 + x) / 3` in `C = [0, ∞)`;
`exists_isFixedPt_or_exists_norm_eq_smul` for the constant `2`;
`exists_eq_sub_smul_of_forall_norm_le` for `x / 2 + 1`),
`LimitingSubdifferential` (with `-|x|`, `|x|` and their separable sum on `ℝ²`:
`frechetSubdifferential_coe_of_hasGradientAt`, `ConvexFun.limitingSubdifferential_eq`,
`IsLocalMin.isCriticalPoint`, `clarkeSubdifferential_eq_convexHull_limitingSubdifferential`,
`limitingSubdifferential_add_coe_of_hasGradientAt`, `mem_limitingSubdifferential_prod_iff`,
`LowerSemicontinuous.exists_isProxAt_const_mul`,
`LowerSemicontinuous.isCompact_setOf_isProxAt_const_mul`,
`IsProxAt.hasFrechetSubgradientAt_const_mul`, `isCompact_limitingSubdifferential`,
`mem_limitingSubdifferential_prod_add_iff`; the proximal points of `-|x|` at `0` are `±1`),
`LineSearch` (with `x²` on `ℝ`: the strong Wolfe step `1/2` from `1` along `-1`,
`exists_Ioo_strongWolfeConditions`; Armijo backtracking from the trial step `1` with `β = 1/3`,
where the step `1` is rejected (`backtrack_armijo_sq_one`), in `steepestDescent_armijo_summable`,
`steepestDescent_armijo_rate` and `steepestDescent_armijo_rate_of_le`; Zoutendijk's theorem with
the angle condition, `tendsto_gradient_of_wolfeConditions`, for the Wolfe steps `1/2` and the
iterates `2⁻ᵏ`), `LineSearchRates` (`quadratic_steepestDescent_rate` for `Q = diag (1, 3)` on
`ℝ²` with the zigzag iterates `2⁻ᵏ (1, (-1)ᵏ / 3)`, which attain the rate `1/4`;
`steepestDescent_armijo_linear_rate_of_strongConvexOn` with backtracking and
`steepestDescent_exact_linear_rate_of_strongConvexOn` for `x²`; a Goldstein step,
`exists_goldsteinConditions` and `tendsto_gradient_of_goldsteinConditions` for `x²`;
`steepestDescent_exact_eventually_sub_le` for `x² / 2 + x⁴ / 4` and, with the zigzag iterates, on
`diag (1, 3)`; `steepestDescent_exact_linear_rate` on `diag (1, 3)`; `hasGradientAt_quadratic`),
`LinearProgramming`
(`exists_lp_strong_duality`), `LipschitzCertificate` (`norm_layeredNetwork_sub_le_of_isProx`),
`LipschitzOptimization` (the run `1/2, 0, 1, 1/3, 1/3, …` of Piyavskii's algorithm for
`|t - 1/3|` on `[0, 1]` with `L = 1`, with the tooth formula at its fourth point, in
`IsPiyavskiiRun.tendsto_bound`, `tendsto_incumbent`, `isMinOn_of_mapClusterPt`,
`isMinOn_of_mapClusterPt_of_incumbent`,
`exists_incumbent_sub_bound_le` and the corrected Proposition XI.1,
`IsPiyavskiiRun.exists_error_le`;
a run with `L = 2` from `exists_isPiyavskiiRun` in `IsPiyavskiiRun.mapClusterPt_of_isMinOn`;
the counterexamples
`exists_isPiyavskiiRun_not_mapClusterPt` and `not_oneStepOptimal_third_point` are concrete),
`MaxRule` (`subdifferential_iSup_of_finiteDimensional`), `McCormick` (the convex and concave
envelopes of `x y` on the unit square at `(3/4, 1/2)` and in `Fin 2 → ℝ`, the maximal gap `1/4` at
the center (also of the concave envelope), the envelopes of `-2 x y` and of `-x₀²`, the
monotonicity of relaxation bounds, the vertex property of `min x y` over `[-1, 1]²` (also at
extreme points), `isBoxRelaxation_mcCormick`, and `isRun_mcCormick`,
`exists_isMinOn_and_tendsto_mcCormick`, `isMinOn_of_mapClusterPt_mcCormick`,
`isMinOn_of_mapClusterPt_of_le_incumbent_mcCormick` (the incumbent points),
`exists_incumbent_sub_bound_le_mcCormick` for `x₀ + x₀ x₁` on `[-1, 1]²`), `Minty`
(`IsMaximalMonotone.isFirmlyNonexpansive_resolventMap`), `MonotoneOperator`
(`IsMonotoneOp.isMaximalMonotone_of_continuous`), `MonotoneSum` (`IsMaximalMonotone.add`),
`MoreauEnvelope` (`ConvexFun.lipschitzWith_gradient_moreauEnvelope`), `Nash`
(`IsNashEquilibrium.expectedPayoff_update_single_eq`), `NewtonLineSearch`
(`tendsto_newtonSeq_of_mul_le_half`, `norm_newtonSeq_succ_sub_le_mul_sq` and
`norm_apply_newtonSeq_succ_le` for `x² / 2 + x⁴ / 4` from `1/4`, and for these iterates
`isLittleO_sub_of_newton` and `eventually_strongWolfeConditions_one_of_newton`; along the Newton run
of `strongWolfeConditions_halving_and_not_armijoCondition_one` for `x² / 2 - x⁴ / 4` the unit step
is eventually admissible in `eventually_armijoCondition_one` (`c₁ = 1/4`),
`eventually_strongWolfeConditions_one` and `eventually_goldsteinConditions_one`, and never for
`c₁ = 1/2`; `modifiedNewton_tendsto_gradient_of_wolfeConditions` for `x²`),
`NonlinearEquations` (for `x + x³ = 0`: `exists_forall_newtonSeq_superlinear`,
`inexactNewton_tendsto` with `η = 1/4`, `inexactNewton_quadratic_of_lt_one` with `η = 1/2`,
`inexactNewton_tendsto_of_lt_one` with `η = 3/4`, and
for `diag (1, 4)` with `η = 1/2`, where `κ η = 2`; for
`r = id` along `x k = (1/2) ^ 2 ^ k` with `η k = ‖r (x k)‖`: `inexactNewton_isLittleO`,
`inexactNewton_quadratic`; for `r = id` with the damped Newton steps `x k = 2⁻ᵏ`, Wolfe steps
`α = 1/2`: `inexactNewton_summable_and_tendsto_of_wolfeConditions`),
`NonlinearCG` (a Fletcher–Reeves run for `x² / 2` with iterates `4⁻ᵏ` and strong Wolfe steps,
`c₂ = 1/4` and `c₁ = 1/8` or `c₁ = 1/2 > c₂`, in `fletcherReeves_frequently_norm_lt`; steepest
descent with a restart at every step in `frequently_norm_lt_of_frequently_eq_neg`),
`NonlinearLeastSquares` (for the residual `r (y) = (y, y²)` from `ℝ` to `ℝ²`: a Gauss–Newton run
from `1` with Wolfe steps and iterates `2⁻ᵏ` in `gaussNewton_tendsto_gradient`, the unit steps from
`1/2` in `gaussNewton_tendsto_of_eq_zero`, and a Levenberg–Marquardt run (an accepted step to the
solution, then rejected zero steps) in `levenbergMarquardt_tendsto_gradient`,
`levenbergMarquardt_tendsto_gradient_of_isBounded` and `levenbergMarquardt_frequently_norm_lt`; for
`(y, 1/8 + y²)`, a nonzero residual with `σ = 1/4`, the unit steps from `1/4` in
`gaussNewton_mem_closedBall_and_norm_sub_le` and `gaussNewton_tendsto`; for `r (y) = y` a
Levenberg–Marquardt run with iterates `2⁻ᵏ` that never reaches the solution; for the Rosenbrock
residual at `(0, 1)` its Jacobian (`hasFDerivAt_rosR`), the gradient, the Gauss–Newton step with
`isMinOn_univ_norm_apply_add_sq_iff`, `gaussNewton_inner_neg`, `gaussNewton_angle`, and the
Levenberg–Marquardt step for `λ = 100` with `isMinOn_closedBall_norm_apply_add_sq_of_add_smul_eq`,
`eq_levenbergMarquardtStep_of_pos`, `levenbergMarquardt_pos_iff` and
`strictAntiOn_Ici_norm_levenbergMarquardtStep`; against NW's remark before Lemma 10.2, a boundary
Gauss–Newton step and a rank-deficient `A = [1 0]` with a Gauss–Newton step outside the trust
region, where every multiplier is `0`), `NonlinearProgramming` (with
[NW, Example 12.1], `min x₁ + x₂` on the circle `‖x‖² = 2`; [NW, Example 12.9], whose Hessian of
the Lagrangian is indefinite; an affine constraint with a Slater point; `x ≥ 0` written twice
(MFCQ but not LICQ, a segment of multipliers); the cusp of [NW, Section 12.6] (Abadie but no other
constraint qualification); and a degenerate problem without KKT multipliers:
`IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt`, `IsLocalMinOn.exists_isKKTPoint_of_linearCQAt`,
`IsLocalMinOn.exists_isKKTPoint_of_abadieCQAt`, `abadieCQAt_iff`,
`IsLocalMinOn.nonempty_and_isCompact_setOf_isKKTPoint_of_mfcqAt`, `mfcqAt_of_slater`,
`IsKKTPoint.isMinOn_of_convex`, `mem_posTangentConeAt_iff_exists_seq_div`,
`IsLocalMinOn.fderiv_fderiv_nlpLagrangian_nonneg`, `IsKKTPoint.eventually_lt`), `NonsmoothBackprop`
(`ae_forall_hasFDerivAt_layeredNetwork_relu`), `OuterApproximation`
(`isOuterApproxSeq_linearizationCut` and `isMinOn_of_mapClusterPt_kelley` for Kelley's method on
`{x² ≤ 1}` with `f = -x` from `[-2, 2]`, whose iterates are Newton's for `x² = 1`;
`isMinOn_of_mapClusterPt_projectionCut` and `isMinOn_of_mapClusterPt_supportingHyperplane`
(`K = {0}`) for the unit disk of `ℝ²` with `f z = -z₀` and the run `x k = (1, 3⁻ᵏ)`), `PALM` (with
the indicator `ι` of the nonconvex set
`{-1, 1}`, the coupling `(x - y)² / 2` on `ℝ²` and the PALM iterates `(1, -1), (-1, -1), …`, and
`x² / 2 + ι` on `ℝ` with the proximal gradient iterates `0, -1, -1, …`, both KL functions since
their domains are discrete (`hasKLPropertyAt_of_eventually_eq_top`); and the smooth KL function
`(x - y)² / 2` with a line of critical points, the PALM iterates
`(-1/3 + (4/3) 4⁻ᵏ, -1/3 - (2/3) 4⁻ᵏ)` and the gradient iterates `(1/2 + 2⁻ᵏ/2, 1/2 - 2⁻ᵏ/2)`:
`palm_exists_tendsto_of_isKLFunction`, `palm_const_exists_tendsto_of_isKLFunction`,
`palm_isCriticalPoint_of_mapClusterPt`, `palm_exists_eq_of_mapClusterPt`,
`palm_isConnected_setOf_mapClusterPt`, `palm_tendsto_of_hasKLPropertyAt`, `palm_tendsto_norm_sub`,
`exists_isPALMSeq`, `isConnected_setOf_mapClusterPt`, `proxGrad_exists_tendsto_of_isKLFunction`,
`proxGrad_isCriticalPoint_of_mapClusterPt`, `proxGrad_exists_eq_of_mapClusterPt`,
`proxGrad_isConnected_setOf_mapClusterPt`), `PenaltyMethods` (for `min x` subject to `x = 1`
with the minimizers `1 - 1 / (k + 1)` of `Q(·; k + 1)`: `isMinOn_of_tendsto_quadraticPenalty`,
`exists_isKKTPoint_of_tendsto_quadraticPenalty_univ`; for [NW, Example 12.1] with `μ = 1`:
`IsKKTPoint.exists_forall_add_sq_le_l1Penalty`, `IsLocalMinOn.isLocalMin_l1Penalty`,
`IsKKTPoint.eventually_lt_l1Penalty_of_licqAt`, `IsDirStationaryAt.exists_isKKTPoint_l1Penalty`;
for `min x` subject to `x - 1 ≥ 0` ([NW, Example 17.2]):
`IsDirStationaryAt.exists_isKKTPoint_l1Penalty`, `isDirStationaryAt_l1Infeasibility`),
`PoincareMiranda` (`exists_mem_Icc_eq_zero_real`), `Polar`
(`prox_convexIndicator_add_prox_convexIndicator_polarCone`),
`PolyhedralDuality` (`exists_kkt_of_isMinOn_of_affine`), `PolyhedronVertices`
(`ConcaveOn.exists_mem_extremePoints_isMinOn_lp` for `min (x₀, 1)` on a half-line in `ℝ²`),
`ProjectedSubgradient` (for `-x` on
`[0, 1]`: `projectedSubgradient_polyak_exists_tendsto` and `projectedSubgradient_polyak_best_le`
with Polyak's step from `0`, `projectedSubgradient_best_le_of_const` and
`projectedSubgradient_centerMass_le_of_mul_norm_eq_inv_sqrt` from `1/2`, where the projection is
active, and `projectedSubgradient_le` with iterates defined by `prox ι01`; Polyak's step with
active projections in `ℝ²` for `-a` on `{a + b ≤ 1, b ≥ 0}` from `(0, 1)`
(`projectedSubgradient_polyak_exists_tendsto`); for `x²` on `[1, 2]` with the steps
`2 / (σ (k + 1))`, `σ = 2`, from `2`, where every step leaves `[1, 2]`:
`projectedSubgradient_best_le_and_norm_sub_le_of_strongConvexOn`,
`projectedSubgradient_centerMass_le_of_strongConvexOn`; the unconstrained method
`subgradientMethod_le`, `subgradientMethod_tendsto_inf'_of_tendsto_zero` with the steps
`1 / (2 (k + 2))` for `x²`, `exists_subgradientMethod_le_of_mul_norm_eq_const` with the iterates
`(-1)ᵏ` of `|x|` and with the iterates `10, 9, …, 0, 0, …` of `|x|`, which reach the minimizer),
`PrimalDual`
(`chambollePock_exists_tendsto`), `Prox` (`ConvexFun.isFirmlyNonexpansive_prox`), `ProxActivation`
(`IsProx.euclideanSpace`), `ProxCalculus`
(`ConvexFun.prox_const_mul_add_smul_prox_fenchelConjugate`, `ConvexFun.prox_add_mul_norm_sub_sq`,
also with `l = -1/2`, a nonconvex perturbation), `QuadraticProgramming` (on [NW, Example 16.4]:
`inner_pos_of_isEQPSolution_erase` ([NW, Theorem 16.5]) at `x⁰ = (2, 0)`,
`IsQPStepLength.isGreatest`; with `E = {1}`: `isMinOn_qpFeasibleSet_iff`,
`IsLocalMinOn.exists_isQPKKTPoint`; on `ℝ²` with the singular `G = diag (1, 0)`, where
[NW]'s second-order condition fails: `inner_pos_of_isEQPSolution_erase`; on `min x² + 2 x` s.t.
`x ≥ 0`: `isEQPSolution_of_sum_eq`, `IsEQPSolution.unique`), `QuasiNewton` (one BFGS step on
`ℝ²` from
`B = id` with `s = (1, 0)`, `y = (2, 1)`: `inner_bfgsUpdate_apply_self_pos`,
`bfgsUpdate_apply_self`, `det_bfgsUpdate`; `bfgs_tendsto_of_strongConvexOn` for `x²` on `ℝ` from
`B 0 = id` with the Wolfe steps `1/4, 1/2, 1/2, …` and the iterates `2⁻ᵏ` (in one dimension BFGS
is the secant method), and for `x₁² + 2 x₂²` on `ℝ²` from `(1, 1)` with `B 0 = id` and exact line
searches, which reach the minimizer after two steps and stay there (a zero gradient is allowed);
`isLittleO_sub_iff_dennisMore_of_injective` and `dennisMore_of_isLittleO_sub` for `G = id` on `ℝ²`
with `B k = diag (1 + 2⁻ᵏ, 2)`, which converges superlinearly although `B k` does not converge to
`id`), `QuasiNewtonUpdates` (DFP, SR1 with skipping and the Broyden class with `φ = 1/2` on `ℝ²`
from `B = id` with `s = (1, 0)`, `y = (2, 1)`; the singular Broyden update at `φᶜ = -4` and a
positive definite one at `φ = -2`; `sr1_quadratic_termination` and
`sr1_quadratic_termination_of_inner_ne_zero` for `x² / 2` from `H 0 = 1/2`, which needs
`n + 1 = 2` steps; `broyden_quadratic_eq` and `broyden_quadratic_eq_zero` with `φ = 0` (BFGS,
via `broyden_quadratic_pos`) and `φ = 1` (DFP, via `broyden_quadratic_pos_of_one_add_mul_pos`)
for exact two-step runs on `ℝ²`, which end with `B 2 = diag (2, 4)`), `QuasiNewtonSuperlinear`
(`bfgs_isLittleO_of_summable_sq` on `ℝ` with `y k = 1 + 1 / (k + 1)`, whose secant errors are
square-summable but not summable; `bfgs_isLittleO_sub` for `x²` from `x 0 = 1`, `B 0 = 1`, where
the unit step is rejected once; the counterexamples `not_forall_bfgs_isLittleO_sub_of_*` are
concrete theorems of the library), `QuasiFejer` (`inexactKrasnoselskiiMann_exists_tendsto` with
errors `1 / (k + 1)²`,
and with `t k = 1 / (k + 2)`, `e k = 1 / (k + 1)`, `∑ ‖e k‖ = ∞` (as in [BC, Remark 5.35]),
`IsAveraged.inexactKrasnoselskiiMann_exists_tendsto` with `α = 1/2` and `ρ k = 3/2 ∈ (1, 2]`,
`inexactKrasnoselskiiMann_quasiFejerMonotone` for a run that is not Fejér monotone,
`quasiFejerMonotone_neg_one_pow_smul_closure_convexHull` in `ℓ²`),
`RadiiPolynomial` (`existsUnique_eq_zero_of_radii_polynomial_real`, for `√2`),
`RectangularBranchAndBound` (on [HT, Example VII.2], `f = -x₁² - 4 x₂²` on a pentagon in
`[0, 8] × [0, 4]`: the first bound `-104` at `(7, 3)`, the minimum `-85` there, the gaps `7` and
`12` at `(7, 3)`, so that every ω-subdivision cuts along the second coordinate, the maximal gap
`32` at the center; `exists_isMinOn_and_tendsto_falkSoland` for the run `isRun_falkSoland` with
`falkSolandRule`, and `exists_isMinOn_and_tendsto_kalantariRosen` for the best-first run with
`midpointRule` and the estimates (49)), `Recession`
(`ConvexFun.exists_isMinOn_of_isBounded_setOf_le`), `Schauder`
(`exists_isFixedPt_of_isClosed_of_convex_of_mapsTo_isCompact`), `Sensitivity` (for
[NW, Example 12.1], and for `min x` subject to `x - 1 ≥ 0` with an active inequality:
`IsKKTPoint.exists_hasFDerivAt_nlpLocalValue`; for `min x²` subject to `x - 1 ≥ 0` with `λ = 2`:
`IsKKTPoint.nlpDual_eq`, `IsKKTPoint.eq_of_isMinOn_nlpLagrangian`,
`IsKKTPoint.isMaxOn_wolfeDualFeasibleSet`; with the constraint stated twice, LICQ failing and
`λ̄ = (1, 1) ≠ λ̂ = (2, 0)`: `IsKKTPoint.eq_of_isMinOn_nlpLagrangian`,
`IsKKTPoint.eq_of_le_of_isMinOn_nlpLagrangian`, `eq_of_isMinOn_nlpLagrangian`,
`IsKKTPoint.isMaxOn_wolfeDualFeasibleSet`), `SimplexMethod` (on [NW, Example 13.1]: the run of
Bland's rule with `IsBlandPivot` at both pivots and the optimality test, `bland_terminates`,
`simplex_terminates` with a proof that the example is nondegenerate,
`exists_isLPBasis_reducedCost_nonneg`; a degenerate Bland pivot with step length `0` and
`bland_terminates` on that program; an unbounded program with `not_bddBelow_of_edgeDir_nonneg`,
`not_exists_vecMul_le_of_edgeDir_nonneg` and `not_isBlandStep_of_test`; `phaseOne` has no
hypotheses), `Simplex`
(`exists_isFixedPt_stdSimplex`), `SimplicialBranchAndBound` (`isExhaustive_bisectionSet`,
`diam_bisectionSet_le`, `isGLB_envelopeBound`, and `exists_isMinOn_and_tendsto_envelopeBound` with
`isRun_envelopeBound` for `-‖x‖²` on a triangle and on two of its vertices, a nonconvex set with
infeasible simplices), `SimplicialSubdivision` (`IsNestedSeq.tendsto_diam_of_isUtkinPoint`,
`IsNestedSeq.diam_add_le_of_isUtkinPoint` and `IsNestedSeq.tendsto_diam` for the process of
[HT, Example VII.2] on a triangle, and `isExhaustive_radialTree_utkinWeights` for its tree;
`IsDBisection.lt_or_eq_and_lt` on the counterexample to [HT, Proposition VII.11];
`exists_dBisection_chain` with `length_le_of_isDBisection`), `SmoothConvex`
(`strongConvexOn_iff_mul_norm_sub_sq_le_inner`,
`strictConvexOn_of_inner_sub_sub_pos`),
`SmoothLowerBound` (`LowerBound.exists_le_sub_le_of_fista`), `Smoothing`
(`norm_gradient_nesterovSmoothing_sub_le`), `SmoothingComplexity` (`sfista_complexity_huber`),
`SpecialConcaveProblems` (`exists_mem_extremePoints_isMinOn_polyhedron_prod` with an unbounded
factor; `eventually_forall_le_convexHull` at a local, not global minimizer of a bilinear program on
the unit square, `eventually_forall_le_polyhedron` for `Y = [0, ∞)`; `forall_le_add_smul_iff` with
infinitely many functions; the linear complementarity problem `M = 1`, `q = (-1, 1)`;
`isMinOn_reverseConvex_iff`, `isMinOn_of_mapClusterPt_reverseConvex`, `eventually_isRegularLRCP_sub`
for a problem that is not regular, and `exists_isMinOn_reverseConvex_edge` on the unit square),
`Splitting` (`douglasRachford_exists_tendsto_toWeakSpace`), `SQP` (for [NW, Example 12.1]:
`IsKKTPoint.sqp_quadratic`; an SQP step at the infeasible point `(-2, -2)`:
`isMinOn_quadraticModel_of_kktMatrix`, `sqp_hasDerivAt_l1Penalty`,
`inner_sub_mul_sum_abs_neg_of_kktMatrix`; a quasi-Newton SQP run on `ℝ²` for `min ‖y‖² / 2`
subject to `y₁ = 0` with `B k = [[1, 1], [1, 1 + 1/(k + 1)]]` and iterates `(0, 1/(k + 1)!)`, where
the projected Dennis–Moré condition holds and the unprojected one fails: `isInvertible_kktMatrix`,
`sqp_isLittleO_sub_iff_nullSpaceProj`), `MeritFunctions` (for [NW, Example 15.4] on `ℝ²`:
`maratos_merit_lt` at `(3/5, 4/5)`, `IsKKTPoint.exists_forall_l1Penalty_secondOrderCorrection_lt`,
`exists_forall_l1Penalty_resolvedStep_lt`,
`IsKKTPoint.exists_forall_add_sq_le_fletcherPenalty`; `isExactMeritFunction_l1Penalty` and
`isExactMeritFunction_l2Penalty` for `min y² / 2` subject to `y = 1`), `LineSearchSQP` (for
`min y² / 2` subject to `y ≥ 1` from the infeasible point `-2`, with a run that rejects a unit
step: `exists_isLineSearchSQPRun_of_state` and
`IsLineSearchSQPRun.exists_isKKTPoint_of_mapClusterPt`),
`ActiveSetIdentification` (for `min y₁ + y₂` subject to `2 - ‖y‖² ≥ 0` and `3 + y₁ + y₂ ≥ 0` on
`ℝ²`, where at the solution `(-1, -1)` one constraint is active and one inactive:
`IsKKTPoint.exists_forall_eventually_sqpSubproblem`, and for the runs given by
`IsKKTPoint.sqp_quadratic_of_strictComplementarity` the theorems
`eventually_activeSet_linearized_eq` and
`IsKKTPoint.sqp_isLittleO_sub_iff_nullSpaceProj_activeSet`, and
`IsKKTPoint.sqp_quadratic_of_forall_norm_le`), `MultiplierMethodLocal` (for
[NW, Example 12.1]: `exists_forall_isMinOn_augmentedLagrangian` with `μ̄ = 1`,
`IsKKTPoint.exists_forall_isMinOn_augmentedLagrangian_of_isLocalMin` for every `μ₁ > 1` and
`IsKKTPoint.exists_forall_methodOfMultipliers` with a constant penalty parameter, from every `λ₀`),
`CuttingPlaneSchemes` (`exists_sub_le_mul_rpow_of_measure_le` with `θ = 1/2` for two bisection steps
on `[-1, 1]`; the theorems on `IsCuttingPlaneRun` through the ellipsoid method), `EllipsoidMethod`
(a run from `exists_isEllipsoidRun` for a linear function on a disk in the plane, and
`IsEllipsoidRun.exists_le_add` for it; the printed bound of [Nesterov, Theorem 3.2.11] for
`k ≥ 10`), `EllipsoidMethodCounterexample` (`EllipsoidMethodCounterexample.exists_lt_sub`),
`NonsmoothLowerBound` (`NonsmoothLowerBound.exists_forall_le_sub_and_exists_sub_le` for a run of the
subgradient method in `ℝ⁴`, `NonsmoothLowerBound.exists_forall_le_sub_of_strongConvexOn` on `ℓ²`),
`CuttingPlaneModel` (a run of Kelley's method for `|y|` on `[-1, 1]` from `exists_isKelleyRun`, with
`IsKelleyRun.tendsto_gap` and `IsKelleyRun.exists_isMinOn_of_finite`), `KelleyLowerBound`
(`KelleyLowerBound.exists_isKelleyRun_rpow_le` for `E = ℝ³` and
`KelleyLowerBound.exists_isKelleyRun_bestValue_eq_one` for `E = ℓ²`), `LevelMethod` (a run for
`|y|` on `[-1, 1]` from `exists_isLevelRun` with `IsLevelRun.gap_le_two_mul_div_sqrt`, and
`NonsmoothLowerBound.exists_forall_isLevelRun` in `ℝ⁴`),
`BregmanDistance` and `BregmanProx` (with `y² / 2` on `[-1, 1]`: `exists_forall_isMirrorStep`,
`bregmanDist_half_norm_sq`; `nonempty_subdifferential_of_isMinOn_add_of_mem_interior` for
`x log x` on `[0, 1]` at its minimizer `e⁻¹`; `existsUnique_isMirrorStep_mem_interior` for
`g = -log`, whose domain is not closed), `MirrorDescent`
(`mirrorDescent_bestValue_add_sub_le_of_dynamic` for
`|y| + |y|` with one summand kept in the step, `mirrorDescent_tendsto_bestValue` for `|y|`, and
the other rates through the entropic method), `EntropicMirrorDescent` (for `|y 0 - 1/4|` on the
simplex of `ℝ²` from `(1/2, 1/2)`: `entropicDescent_bestValue_sub_le_of_const`,
`entropicDescent_average_sub_le_of_const`, `entropicDescent_bestValue_sub_le_of_dynamic` and
`projectedSubgradient_simplex_bestValue_sub_le`; one explicit update; Pinsker's inequality for
`(1, 0)`; `multiplicativeWeights_regret_le_sqrt` for alternating losses;
`exists_forall_isMirrorStep_negEntropy` on a part of the simplex),
`EssentiallySmooth`, `LegendreFunction` and `LegendreExamples` (for the entropy `x log x`:
`ConvexFun.isEssentiallySmooth_iff_forall_subsingleton`, `IsLegendre.bijOn_gradient`,
`IsLegendre.bregmanDist_eq_bregmanDist_fenchelConjugate`,
`IsEssentiallyStrictlyConvex.bregmanDist_eq_zero_iff` at the boundary point `0`, and
`IsEssentiallySmooth.existsUnique_isMirrorStep` on the simplex; the boundary slopes and
`IsEssentiallySmooth.infimalConvolution` for the Burg entropy; the steps without strong convexity
`IsLegendre.existsUnique_isMirrorStep` for the Burg entropy with constraint sets and
`IsLegendre.existsUnique_isMirrorStep_of_isCofinite` for the entropy; `bijective_gradient_iff`,
`isHomeomorph_gradient_iff`,
`isCofinite_iff_tendsto_norm_gradient` and `IsEssentiallySmooth.iInf_fiber` for `‖x‖² / 2` on the
plane; the library proves that these functions are Legendre functions, and that `x² / 2` on
`[0, ∞)` is not),
`NonEuclideanGradient` (`greedyCoordinateDescent_quadratic_sub_le` for `a² + a c + c²` in the `ℓ₁`
norm with the radius of `sum_abs_sub_le_sqrt_of_le_dotProduct_mulVec`, and for the singular form
`(a + c)² / 2` with a comparison point that depends on `z`; `tendsto_norm_zero_of_descent` and
`IsNonEuclideanGradientRun.sub_le` for a run from `exists_isNonEuclideanGradientRun` with
precision `1/2` for `z²`), `BregmanProxGradient` (for `y² / 4` relative to `y² / 2` with `L = 1`,
`μ = 1/2`: `bregmanProxGrad_pow_sub_one_mul_le`, `bregmanProxGrad_sub_le_pow`,
`bregmanProxGrad_sub_le_div_pow_sub_one`, `bregmanProxGrad_sub_le_sub_mul_div`,
`bregmanProxGrad_bregmanDist_le_pow`, and `bregmanProxGrad_exists_tendsto` with
`tendsto_bregmanDist_of_continuousWithinAt`; with `L = 1/2`,
`bregmanProxGrad_sub_le_of_backtrack` and `bregmanProxGrad_sub_le_of_backtrack_norm`; runs from
`IsLegendre.exists_forall_isMirrorStep_of_isCofinite` for the entropy and from
`IsEssentiallySmooth.exists_forall_isMirrorStep_of_isBounded` for `y² / 2`),
`BregmanProxGradientExamples` (`exponentiatedGradient_sub_le`,
`exponentiatedGradient_exists_tendsto` and `exponentiatedGradient_sub_le_of_uniform` for quadratic
functions on the simplex of `ℝ²`; `negEntropyProxGrad_sub_le` and
`negEntropyProxGrad_exists_tendsto` on the part `a ≥ 1/2` of it, with a run from
`exists_forall_isMirrorStep_negEntropy`; `poissonBurg_sub_le` for `a + c - log (a + c)`),
`SeparableSum`, `DualProximalGradient` and `DualProximalGradientExamples` (denoising of
`(3, 0, 0)` with `τ = 1`, minimizer `(2, 1/2, 1/2)`, with the runs defined by recursion:
`tv_denoising_path_rate`, `tv_denoising_path_rate_fast`, `tv_denoising_path_rate_two`;
`projection_polyhedron_rate` with `exists_dual_projection_polyhedron` for two half-planes, and
`projection_iInter_rate_fast` with `exists_dual_projection_iInter_halfSpace` for the same;
`l1_comp_rate` for `z² - 3 z + |z|` with `strongConvexFun_quadratic` and
`hasSubgradientAt_quadratic_iff`;
`projection_iInter_tendsto` for two discs that touch, where the qualification condition fails;
`IsFastDualProxGradRun.norm_sub_sq_le_sum` for `(x - 3)² / 2 + |x| + |x - 1|` with a run from
`StrongConvexFun.exists_isFastDualProxGradRun`),
`StronglyConvexFista` (`vfista_sub_le` and `vfista_norm_sq_le` for `x² + ι_[0,1]` with `L = 8`,
`μ = 2`; `vfista_sub_le_of_strongConvexFun` for `x² + x²` with `L = 14`; `vfista_rate_lasso` on
`ℝ¹`),
`PositiveSpanning` (`exists_cosineMeasureGe_of_finite` for the three simplex directions of the
plane), `PatternSearch` (for `y²` on `ℝ`: a run from `exists_isPatternSearchRun` with
`IsPatternSearchRun.frequently_norm_gradient_lt` and `IsPatternSearchRun.exists_isMinOn_tendsto`;
coordinate search for `‖y‖²` on `ℝ²`), `SimplexGradient` (`norm_simplexGradient_sub_le` and
`norm_forwardDiffGradient_sub_le` for `y²`), `ImplicitFiltering`
(`implicitFiltering_tendsto_gradient` with the noise `y²` for `y > 0`), `ConjugateDirectionSearch`
(`IsConjugateDirectionSearch.map_eq_of_forall_ne_zero`, `map_eq_of_linearIndependent` and
`map_eq_of_eq` for an explicit run on `ℝ²`),
`FeasibilityLowerBound`
(`FeasibilityProblem.exists_forall_query_notMem` for four queries in the plane),
`SriQualification` (on the segment `[0, 1] × {0}` of the Euclidean plane, where both domains have
empty interior and `0 ∉ core`: Attouch–Brézis
`fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_strongRelativeInterior`, the sum rules
`subdifferential_add_of_zero_mem_strongRelativeInterior` (also for the different segment
`[-1/2, 1/2] × {0}`), `subdifferential_add_of_intrinsicInterior`,
`subdifferential_sum_range_of_zero_mem_strongRelativeInterior` and
`subdifferential_sum_range_of_intrinsicInterior` (three functions),
`ConvexFun.nonempty_subdifferential_of_mem_strongRelativeInterior` at the midpoint, the exact
infimal convolution `ι_segE □ ι_segE`
(`exists_infimalConvolution_eq_add_of_zero_mem_strongRelativeInterior`), the cone form
`exists_neg_fenchelConjugate_eq_iInf_of_zero_mem_strongRelativeInterior_sub_cone`; with the
non-surjective `t ↦ (t, 0)`:
`subdifferential_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior` and
`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior`; the
library's `exists_fenchelConjugate_add_ne_infimalConvolution` shows that the `sri` condition cannot
be weakened to closedness of the cone, and
`exists_fenchelConjugate_add_ne_infimalConvolution_of_not_finiteDimensional` on `ℓ²` that lower
semicontinuity cannot be dropped),
`StochasticGradient` (SGD on `x²` on
`ℝ` with the noisy gradients `2 x k + ξ (k + 1)` for independent fair signs `ξ k = ±1` on the
product of fair coins, with their natural filtration, from `x 0 = 1`: unbiasedness through
`IsSGDSeq.condExp_inner_sub_ae_eq` and `IsSGDSeq.condExp_inner_gradient_ae_eq`; for the steps
`1 / (4 + k)`, `IsSGDSeq.two_mul_sum_mul_integral_sub_le`, `IsSGDSeq.integral_average_sub_le`,
`IsSGDSeq.integral_norm_sub_sq_le_div_of_strongConvexOn`, `IsSGDSeq.ae_tendsto_of_strongConvexOn`
and `IsSGDSeq.ae_frequently_lt_of_hasSubgradientAt` (almost sure results through the
Robbins–Siegmund lemma), `IsSGDSeq.integral_sub_le_div_of_polyakLojasiewicz`,
`IsSGDSeq.frequently_integral_norm_sq_lt` and `IsSGDSeq.tendsto_sum_mul_integral_norm_sq_div`; for
the step `1/4`, `IsSGDSeq.integral_sub_le_of_polyakLojasiewicz_of_const`,
`IsSGDSeq.integral_sub_le_of_strongConvexOn_of_const` and
`IsSGDSeq.sum_integral_norm_sq_le_of_const`), `StronglyConvexLowerBound`
(`LowerBound.exists_le_sub_of_mem_span_lp` on `ℓ²` with `μ = 1`, `L = 4`, applied to gradient
descent; `LowerBound.exists_le_sub_le_of_constantStep` with the right shift of `ℓ²`, applied to
the scheme III run on the worst function),
`SubdifferentialCalculus`
(`subdifferential_max_of_eq`), `Subgradient` (`isMinOn_add_of_zero_mem_subdifferential_add`,
`subdifferential_abs_zero`, `subdifferential_norm_of_ne_zero`),
`SubgradientExistence` (`ConvexFun.nonempty_subdifferential_of_mem_interior`), `SumRule`
(`subdifferential_add_of_mem_interior`), `TrustRegion` (for `g = (3, 4)` and `B = diag (1, 2)`
on `ℝ²`: the Cauchy point `(-3/5, -4/5)` for `Δ = 1` with `cauchyPoint_decrease`; the full step
as dogleg step for `Δ = 4` (`isDoglegStep_of_norm_le`) and boundary dogleg steps for `Δ = 1` and,
on the second segment, `Δ = 7/2` (`exists_isDoglegStep_norm_eq`, `IsDoglegStep.decrease`); the
singular `B = diag (1, 0)` with a boundary dogleg step and a model constant on the second segment;
`isMinOn_quadraticModel_iff` with `λ = 2` for the indefinite `diag (-1, 2)`; a run of Algorithm
4.1 for `x²` through every branch (a rejected Cauchy step with `B = 0` and `ρ = 0`, an accepted
boundary step that doubles the radius, interior steps), in
`IsTrustRegionRun.tendsto_gradient` (`η = 1/8`) and `IsTrustRegionRun.frequently_norm_lt`
(`η = 0`)), `TrustRegionLocal` (the trust-region Newton run from `1` for `y² / 2 + y⁴ / 4` with
Newton steps and constant radius `2`, in `IsTrustRegionRun.convergesQSuperlinearly_of_hessian`
and, as dogleg and as exact steps, `IsTrustRegionRun.convergesQQuadratically_of_isDoglegStep` and
`IsTrustRegionRun.convergesQQuadratically_of_isMinOn`; a run of Algorithm 11.5
(`IsEquationTrustRegionRun`) for `r (y) = y + y³` from `1` with exact Gauss–Newton steps, which
never reaches the root, in `IsEquationTrustRegionRun.isLocalTrustRegionRun`,
`levenbergMarquardt_convergesQQuadratically`, `levenbergMarquardt_convergesQSuperlinearly`,
`levenbergMarquardt_convergesQQuadratically_of_isMinOn` and
`IsEquationTrustRegionRun.convergesQQuadratically_of_isMinOn`),
`TrustRegionFilter` and `FilterGlobalConvergence` (a run for `min y₁² / 2`, `y₀ = 0`, `y₁ ≥ 0` on
`ℝ²` from an infeasible point to the solution `0`, at which the inequality is active, with an
`h`-iteration first and a rejected trial step in every iteration, in
`IsTrustRegionFilterRun.exists_mapClusterPt_isKKTPoint` and
`IsTrustRegionFilterRun.exists_isKKTPoint_of_mapClusterPt`;
`IsProjectedGradientStep.exists_forall_acceptable` at a feasible point,
`IsProjectedGradientStep.exists_optimalityPhase` at an infeasible one, and the example without
termination), `TsengPeacemanRachford` (`projectedTseng_tendsto_sub`,
`peacemanRachford_tendsto_of_uniformlyMonotone`), `Tychonoff`
(`exists_isFixedPt_of_convex_of_mapsTo_isCompact_of_locallyConvexSpace`), `UniformConvexFun`
(`UniformConvexFun.existsUnique_isMinOn_of_coe_le`), `UniformConvexity`
(`StrongConvexFun.existsUnique_isMinOn`,
`IsMaximalMonotone.existsUnique_mem_of_isStronglyMonotone`,
`QuasiconvexOn.inner_sub_nonpos_of_hasGradientAt` for the nonconvex `x³`),
`VariationalInequality` (`exists_isVISolution_of_isCompact` for `x - 1/2` on `[0, 1]`, with the
solution `1/2` and `IsVISolution.isMintySolution`; `exists_isVISolution_of_continuousOn_of_coercive`
for `x + 1` on `[0, ∞)`; `exists_isVISolution_of_monotoneOn_of_coercive` for the monotone, not
strongly monotone `x³ - 1` on `[0, ∞)`; `exists_isVISolution_of_monotoneOn_of_isBounded` for
`x - (2, 0)` on the unit disk of `ℝ²`; `existsUnique_isVISolution_of_stronglyMonotoneOn` for
`x - 1` on `[0, ∞)`; `exists_isFixedPt_of_lipschitzOnWith_of_exists_add_smul_mem` for the
non-self map `2 - x` on `[0, 1]`; `surjective_of_monotone_of_coercive` for `x + x³`;
`existsUnique_le_of_isCoercive` for `a x y = 2 x y` on `[1, 2]` with `l x = 3 x` (interior
solution) and `l x = 5 x` (boundary solution)),
`WeakConvergence` (`ConvexFun.isMinOn_of_tendsto_toWeakSpace`), `Yosida`
(`IsMaximalMonotone.lipschitzWith_yosidaApprox`), `NormalDecomposition`, `SpectralFunction` and
`SpectralFunctionExamples` (with a non-diagonal orthogonal matrix `U` and the eigenvalues `25, -25`,
`3, 0`, `50, 25` and `25, 25`: `prox_convexIndicator_posSemidef`,
`prox_convexIndicator_posSemidef_eq_iff`, `prox_convexIndicator_spectahedron`,
`prox_const_mul_logDetBarrier`, `prox_const_mul_iSup_eigenvalueVector`,
`prox_const_mul_sum_abs_eigenvalueVector`, `fenchelConjugate_logDetBarrier_of_posDef`, and
`IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff` and
`IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff_exists` for the nonconvex set of singular
matrices;
these apply `isNormalDecomposition_eigenvalueVector`), `SingularValueFunction` and
`SingularValueFunctionExamples` (for a `2 × 3` matrix with the singular values `30, 15`:
`prox_const_mul_nuclearNorm`, also for the zero matrix with an empty decomposition,
`proxGradStep_mul_nuclearNorm`, `ista_rate_nuclearNorm`, `ista_rate_matrixCompletion`,
`exists_equiv_singularValueVector_eq`,
`prox_convexIndicator_singularValueVector_le`, `prox_const_mul_iSup_singularValueVector`,
`fenchelConjugate_nuclearNorm`, `norm_sub_mul_diagonal_mul_transpose_le_of_rank_le`).

Not covered: the other main statements of the module docstrings. Most of them share their hypotheses
with a covered theorem of the same file (corollaries, the `_toWeakSpace` and norm forms, special
cases), or have only hypotheses on generic data in Mathlib's standard notions. Theorems with
specific, interacting hypotheses that are not covered yet include `intervalNewton_tendsto_diam`,
`peacemanRachford_tendsto_of_isFixedPt_layer` and the damped projection for equilibrium networks,
the `Polar` results on cones other than `[0, ∞)`, and the lower bounds of `GlobalComplexity` for
general methods. Some witnesses are degenerate where a nondegenerate one would cost much more: ADMM
with `f = g = 0` and `A = B = id`, `exists_isFixedPt_stdSimplex` with the identity,
`eq_of_ae_hasFDerivAt_zero` with a constant function, `PathDifferentiable.sub_eq_sub_of_subset` with
`f = g`, `ConvexFun.eq_bot_of_lowerSemicontinuous` with the constant `⊥`, `subgradientMethod_le`
with the steps `1/2, 0, 0, …`, `fista_rate` with the weights `t k = 1` (so `y = x`, the proximal
gradient method), and `exists_kkt_of_isMinOn_of_affine` without convex constraints (`ι = Fin 0`).
-/

open ConvexAnalysis Set Filter
open scoped Pointwise

noncomputable section

namespace NonVacuity

/-! ### Shared data -/

/-- The indicator of `[0, 1]`, a proper lower semicontinuous convex function on `ℝ`. -/
abbrev ι01 : ℝ → EReal := convexIndicator (Icc 0 1)

/-- `ι_[0,1]` is convex. -/
theorem ι01_convex : ConvexFun ι01 := convexFun_convexIndicator_iff.2 (convex_Icc 0 1)

/-- `ι_[0,1]` is lower semicontinuous. -/
theorem ι01_lsc : LowerSemicontinuous ι01 := lowerSemicontinuous_convexIndicator_iff.2 isClosed_Icc

/-- `ι_[0,1]` is proper. -/
theorem ι01_proper : IsProper ι01 := isProper_convexIndicator_iff.2 (nonempty_Icc.2 zero_le_one)

/-- `ι_[0,1] 0 = 0`. -/
theorem ι01_zero : ι01 0 = ((0 : ℝ) : EReal) := by
  simp

/-- `x ↦ x²` is convex on `ℝ`. -/
theorem sq_convex : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) := even_two.convexOn_pow

/-- The gradient of `x ↦ x²` is `x ↦ 2 x`. -/
theorem sq_hasGradientAt (x : ℝ) : HasGradientAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x).hasGradientAt

/-- `x ↦ 2 x` is `2`-Lipschitz. -/
theorem two_mul_lipschitz (x y : ℝ) : ‖2 * x - 2 * y‖ ≤ 2 * ‖x - y‖ := by
  rw [← mul_sub, norm_mul]; norm_num

/-- `x ↦ x²` is `2`-strongly convex. -/
theorem sq_strongConvex : StrongConvexOn univ 2 (fun x : ℝ ↦ x ^ 2) := by
  refine strongConvexOn_iff_convex.2 ?_
  have e : (fun x : ℝ ↦ x ^ 2 - 2 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    funext x; simp
  rw [e]; exact convexOn_const 0 convex_univ

/-- `0` minimizes `x² + ι_[0,1]`. -/
theorem isMinOn_sq_ι01 : IsMinOn (fun w : ℝ ↦ ((w ^ 2 : ℝ) : EReal) + ι01 w) univ 0 :=
  fun w _ ↦ by
    simp only [mem_ofPred_eq, ι01_zero]
    norm_num
    exact add_nonneg (EReal.coe_nonneg.2 (sq_nonneg w)) (convexIndicator_nonneg _ _)

/-- `0` is a subgradient of `ι_[0,1]` at `0`. -/
theorem ι01_hasSubgradientAt : HasSubgradientAt ι01 0 0 :=
  hasSubgradientAt_zero_iff.2 ⟨by simp [effectiveDomain], by simp, fun y _ ↦ by
    simpa using convexIndicator_nonneg _ y⟩

/-- `0` is a subgradient of `x²` at `0`. -/
theorem sq_hasSubgradientAt : HasSubgradientAt (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) 0 0 :=
  hasSubgradientAt_coe_iff.2 fun y ↦ by simp; positivity

/-- `0` minimizes `x²`. -/
theorem isMinOn_sq : IsMinOn (fun y : ℝ ↦ y ^ 2) univ 0 := fun y _ ↦ by simp; positivity

/-- The projection onto `[0, 1]` as a proximal point. -/
theorem ι01_prox_hasSubgradientAt (x : ℝ) : HasSubgradientAt ι01 (x - prox ι01 x) (prox ι01 x) :=
  ι01_convex.hasSubgradientAt_prox ι01_lsc ι01_proper x

/-- The projection onto `[0, 1]` is firmly nonexpansive. -/
theorem ι01_firmlyNonexpansive : IsFirmlyNonexpansive (prox ι01) :=
  ι01_convex.isFirmlyNonexpansive_prox ι01_lsc ι01_proper

/-- `0` is a fixed point of the projection onto `[0, 1]`. -/
theorem ι01_prox_zero : prox ι01 0 = 0 :=
  HasSubgradientAt.prox_eq (by simpa using ι01_hasSubgradientAt)

/-- The Beck–Teboulle weights. -/
def btWeights : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + √(1 + 4 * btWeights k ^ 2)) / 2

/-- FISTA as one sequence of pairs `(x k, y k)`. -/
def fistaSeq (step : ℝ → ℝ) (t : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, x₀)
  | k + 1 =>
    let x := step (fistaSeq step t x₀ k).2
    (x, x + ((t k - 1) / t (k + 1)) • (x - (fistaSeq step t x₀ k).1))

/-- `∂ι_[0,1]` is maximally monotone. -/
theorem ι01_maximalMonotone : IsMaximalMonotone (subdifferential ι01) :=
  ι01_convex.isMaximalMonotone_subdifferential ι01_lsc ι01_proper

/-- `x²` is lower semicontinuous as an `EReal`-valued function. -/
theorem sq_lsc : LowerSemicontinuous fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal) :=
  Continuous.lowerSemicontinuous_coe (continuous_pow 2)

/-- `x²` is proper. -/
theorem sq_proper : IsProper fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal) :=
  isProper_coe _

/-- `x²` is `2`-strongly convex as an `EReal`-valued function. -/
theorem sq_strongConvexFun : StrongConvexFun 2 fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal) :=
  strongConvexFun_coe_iff.2 sq_strongConvex

/-- `0 ∈ ∂ι_[0,1] 0 + ∂(x²) 0`. -/
theorem zero_mem_add : (0 : ℝ) ∈ subdifferential ι01 0 +
    subdifferential (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) 0 :=
  ⟨0, ι01_hasSubgradientAt, 0, sq_hasSubgradientAt, by simp⟩

/-- The projection onto `[0, 1]` maps into `[0, 1]`. -/
theorem prox_mem_Icc (x : ℝ) : prox ι01 x ∈ Icc (0 : ℝ) 1 := by
  simpa [effectiveDomain_convexIndicator] using
    (ι01_convex.hasSubgradientAt_prox ι01_lsc ι01_proper x).mem_effectiveDomain

/-! ### `Algorithms` -/

/-- ISTA for `x² + ι_[0,1]` on `ℝ` with step `1/2`. -/
example (x₀ : ℝ) (N : ℕ) :=
  ista_rate (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2) (g := ι01) (γ := 1 / 2)
    sq_convex sq_hasGradientAt two_mul_lipschitz ι01_convex ι01_lsc ι01_proper (by norm_num)
    (by norm_num) (x := fun k ↦ (proxGradStep (fun x ↦ 2 * x) ι01 (1 / 2))^[k] x₀)
    (fun _ ↦ Function.iterate_succ_apply' _ _ _) ι01_zero N

/-- The linear rate for the `2`-strongly convex `x²`. -/
example (x₀ : ℝ) (N : ℕ) :=
  ista_norm_sub_sq_le_of_strongConvexOn (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2)
    (g := ι01) (γ := 1 / 2) (μ := 2) sq_strongConvex
    sq_hasGradientAt two_mul_lipschitz ι01_convex ι01_lsc ι01_proper (by norm_num) (by norm_num)
    (x := fun k ↦ (proxGradStep (fun x ↦ 2 * x) ι01 (1 / 2))^[k] x₀)
    (fun _ ↦ Function.iterate_succ_apply' _ _ _) isMinOn_sq_ι01 N

/-- FISTA with the weights `t k = 1`. -/
example (x₀ : ℝ) (N : ℕ) :=
  fista_rate (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2) (g := ι01)
    sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz ι01_convex ι01_lsc ι01_proper
    (x := fun k ↦ (proxGradStep (fun x ↦ 2 * x) ι01 2⁻¹)^[k] x₀)
    (y := fun k ↦ (proxGradStep (fun x ↦ 2 * x) ι01 2⁻¹)^[k] x₀) (t := fun _ ↦ 1) rfl
    (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) rfl (fun _ ↦ Function.iterate_succ_apply' _ _ _)
    (fun k ↦ by simp) ι01_zero isMinOn_sq_ι01 N

/-- The subgradient method for `|x|`, from `1` with step `1/2` and then `0`. -/
example (N : ℕ) :=
  subgradientMethod_le (f := fun x : ℝ ↦ |x|) (x := fun k ↦ if k = 0 then 1 else 1 / 2)
    (u := fun _ ↦ 1) (t := fun k ↦ if k = 0 then 1 / 2 else 0) (G := 1)
    (fun k ↦ hasSubgradientAt_coe_iff.2 fun y ↦ by
      split_ifs <;> simp [abs_of_pos] <;> linarith [le_abs_self y])
    (fun k ↦ by rcases k with _ | k <;> norm_num)
    (fun k ↦ by split_ifs <;> norm_num) (fun k ↦ by simp) 0 N

/-! ### `AcceleratedVariants` -/

/-- The sufficient decrease condition for `x²`, `g = ι_[0,1]`, at `x`. -/
abbrev sqDecrease (x : ℝ) : ℝ → Prop :=
  ProxGradSufficientDecrease (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) ι01 x

/-- A subgradient of `ι_[0,1]` at `p ∈ [0, 1]`: a normal vector. -/
theorem ι01_hasSubgradientAt_of {p u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h : ∀ y ∈ Icc (0 : ℝ) 1, (y - p) * u ≤ 0) : HasSubgradientAt ι01 u p := by
  rw [hasSubgradientAt_iff_of_eq_coe (r := 0) (by simp [convexIndicator_of_mem hp])]
  intro y
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · have h1 : ι01 y = ((0 : ℝ) : EReal) := by simp [convexIndicator_of_mem hy]
    rw [h1, EReal.coe_le_coe_iff, zero_add, RCLike.inner_apply, conj_trivial]
    linarith [h y hy]
  · have h1 : ι01 y = ⊤ := convexIndicator_of_notMem hy
    rw [h1]
    exact le_top

/-- The proximal gradient step for `x² + ι_[0,1]` with step `τ` at `x` is `p` if `p ∈ [0, 1]` and
`x - 2 τ x - p` is normal to `[0, 1]` at `p`. -/
theorem sq_proxGradStep_eq {τ x p : ℝ} (hτ : 0 < τ) (hp : p ∈ Icc (0 : ℝ) 1)
    (h : ∀ y ∈ Icc (0 : ℝ) 1, (y - p) * (x - τ * (2 * x) - p) ≤ 0) :
    proxGradStep (fun x ↦ 2 * x) ι01 τ x = p := by
  refine (ι01_convex.prox_const_mul_eq_iff ι01_lsc ι01_proper hτ).2
    (ι01_hasSubgradientAt_of hp fun y hy ↦ ?_)
  have := h y hy
  simp only [smul_eq_mul]
  have e : (y - p) * (τ⁻¹ * (x - τ * (2 * x) - p)) = τ⁻¹ * ((y - p) * (x - τ * (2 * x) - p)) := by
    ring
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hτ.le) this

/-- **Backtracking backtracks**: at `1`, the step `1 > 1 / L` fails the sufficient decrease
condition for `x² + ι_[0,1]` (the step goes to `0`), and the next trial step `1/3` passes it. -/
theorem backtrack_sqDecrease_one : backtrack (sqDecrease 1) 1 (1 / 3) = 1 / 3 := by
  have h0 : ¬ sqDecrease 1 (1 * (1 / 3) ^ 0) := by
    have hp : proxGradStep (fun x ↦ 2 * x) ι01 (1 * (1 / 3) ^ 0) 1 = 0 :=
      sq_proxGradStep_eq (by norm_num) (by simp) fun y hy ↦ by norm_num; nlinarith [hy.1]
    simp only [sqDecrease, ProxGradSufficientDecrease, hp]
    norm_num
  have h1 : sqDecrease 1 (1 * (1 / 3) ^ 1) := by
    have hp : proxGradStep (fun x ↦ 2 * x) ι01 (1 * (1 / 3) ^ 1) 1 = 1 / 3 :=
      sq_proxGradStep_eq (by norm_num) (by norm_num) fun y _ ↦ by norm_num
    simp only [sqDecrease, ProxGradSufficientDecrease, hp]
    norm_num
  have hm : sInf {i : ℕ | sqDecrease 1 (1 * (1 / 3) ^ i)} = 1 := by
    refine le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.2 fun h ↦ h0 ?_)
    have := Nat.sInf_mem (s := {i : ℕ | sqDecrease 1 (1 * (1 / 3) ^ i)}) ⟨1, h1⟩
    rwa [h] at this
  rw [backtrack, hm]
  norm_num

/-- The proximal gradient method with backtracking for `x² + ι_[0,1]`, as one sequence of pairs
`(x k, γ k)`. -/
noncomputable def istaBacktrack (τ β x₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, backtrack (sqDecrease x₀) τ β)
  | k + 1 =>
    let x := proxGradStep (fun x ↦ 2 * x) ι01 (istaBacktrack τ β x₀ k).2
      (istaBacktrack τ β x₀ k).1
    (x, backtrack (sqDecrease x) (istaBacktrack τ β x₀ k).2 β)

/-- The proximal gradient method with backtracking from the step `1`, with `β = 1/3` (the first
step backtracks, `backtrack_sqDecrease_one`). -/
example (x₀ : ℝ) (N : ℕ) :=
  ista_rate_backtrack (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2) (g := ι01)
    sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz ι01_convex ι01_lsc ι01_proper
    (τ := 1) (β := 1 / 3) one_pos (by norm_num) (by norm_num)
    (γ := fun k ↦ (istaBacktrack 1 (1 / 3) x₀ k).2) (x := fun k ↦ (istaBacktrack 1 (1 / 3) x₀ k).1)
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) ι01_zero N

/-- The proximal gradient method for `x² + ι_[0,1]` with backtracking restarted at the trial step
`1` in every iteration. -/
noncomputable def istaRestart (β x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => proxGradStep (fun x ↦ 2 * x) ι01
    (backtrack (sqDecrease (istaRestart β x₀ k)) 1 β) (istaRestart β x₀ k)

/-- Backtracking from the fixed trial step `1` with `β = 1/3` (steps may grow again). -/
example (x₀ : ℝ) (N : ℕ) :=
  ista_rate_backtrack_of_trial (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2)
    (g := ι01) sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz ι01_convex ι01_lsc
    ι01_proper (τ := 1) (β := 1 / 3) one_pos (by norm_num) (by norm_num) (σ := fun _ ↦ 1)
    (γ := fun k ↦ backtrack (sqDecrease (istaRestart (1 / 3) x₀ k)) 1 (1 / 3))
    (x := istaRestart (1 / 3) x₀) (fun _ ↦ rfl) (fun _ ↦ min_le_left _ _) (fun _ ↦ rfl)
    ι01_zero N

/-- FISTA with backtracking for `x² + ι_[0,1]`, as one sequence of triples `(x k, y k, γ k)`. -/
noncomputable def fistaBacktrack (t : ℕ → ℝ) (τ β x₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (x₀, x₀, backtrack (sqDecrease x₀) τ β)
  | k + 1 =>
    let x := proxGradStep (fun x ↦ 2 * x) ι01 (fistaBacktrack t τ β x₀ k).2.2
      (fistaBacktrack t τ β x₀ k).2.1
    let y := x + ((t k - 1) / t (k + 1)) • (x - (fistaBacktrack t τ β x₀ k).1)
    (x, y, backtrack (sqDecrease y) (fistaBacktrack t τ β x₀ k).2.2 β)

/-- FISTA with backtracking from the step `1`, `β = 1/3` and the Beck–Teboulle weights. -/
example (x₀ : ℝ) (N : ℕ) :=
  fista_rate_backtrack_beckTeboulle (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2)
    (g := ι01) sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz ι01_convex ι01_lsc
    ι01_proper (τ := 1) (β := 1 / 3) one_pos (by norm_num) (by norm_num) (t := btWeights)
    (γ := fun k ↦ (fistaBacktrack btWeights 1 (1 / 3) x₀ k).2.2)
    (x := fun k ↦ (fistaBacktrack btWeights 1 (1 / 3) x₀ k).1)
    (y := fun k ↦ (fistaBacktrack btWeights 1 (1 / 3) x₀ k).2.1) rfl (fun _ ↦ rfl) rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (fun _ ↦ rfl) ι01_zero isMinOn_sq_ι01 N

/-- FISTA with variable steps `step k` and momentum coefficients `m k`, as one sequence of pairs
`(x k, y k)`. -/
noncomputable def fistaSeqSteps (step : ℕ → ℝ → ℝ) (m : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, x₀)
  | k + 1 =>
    let x := step k (fistaSeqSteps step m x₀ k).2
    (x, x + m k • (x - (fistaSeqSteps step m x₀ k).1))

/-- The steps `1/4, 1/8, 1/8, …`, below `1 / L` for `L = 2`, so that the iterates for `x²` do not
reach `0` in one step. -/
def quarterEighth (k : ℕ) : ℝ := if k = 0 then 1 / 4 else 1 / 8

/-- The steps `1/4, 1/8, 1/8, …` are positive. -/
theorem quarterEighth_pos (k : ℕ) : 0 < quarterEighth k := by
  unfold quarterEighth; split_ifs <;> norm_num

/-- The steps `1/4, 1/8, 1/8, …` are at most `1 / L` for `L = 2`. -/
theorem quarterEighth_mul_le (k : ℕ) : quarterEighth k * 2 ≤ 1 := by
  unfold quarterEighth; split_ifs <;> norm_num

/-- The steps `1/4, 1/8, 1/8, …` are nonincreasing. -/
theorem quarterEighth_succ_le (k : ℕ) : quarterEighth (k + 1) ≤ quarterEighth k := by
  simp only [quarterEighth, Nat.add_one_ne_zero, ↓reduceIte]
  split_ifs <;> norm_num

/-- The weights `θ k = 2 / (k + 2)`. -/
noncomputable def twoDiv (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

/-- FISTA with the steps `1/4, 1/8, 1/8, …` and the weights `θ k = 2 / (k + 2)`. -/
example (x₀ : ℝ) (N : ℕ) :=
  fista_rate_of_weights (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2) (g := ι01)
    sq_convex sq_hasGradientAt two_mul_lipschitz ι01_convex ι01_lsc ι01_proper
    (γ := quarterEighth) (θ := twoDiv)
    (x := fun k ↦ (fistaSeqSteps (fun k ↦ proxGradStep (fun x ↦ 2 * x) ι01 (quarterEighth k))
      (fun k ↦ twoDiv (k + 1) * ((twoDiv k)⁻¹ - 1)) x₀ k).1)
    (y := fun k ↦ (fistaSeqSteps (fun k ↦ proxGradStep (fun x ↦ 2 * x) ι01 (quarterEighth k))
      (fun k ↦ twoDiv (k + 1) * ((twoDiv k)⁻¹ - 1)) x₀ k).2)
    quarterEighth_pos quarterEighth_mul_le (by norm_num [twoDiv]) two_div_add_two_pos_le_one
    (two_div_weights_le (fun k ↦ (quarterEighth_pos k).le) quarterEighth_succ_le) rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) ι01_zero isMinOn_sq_ι01 N

/-- Nesterov's second method for `x² + ι_[0,1]` with steps `γ k` and weights `θ k`, as one
sequence of pairs `(x k, z k)`. -/
noncomputable def nesterovSecondSeq (γ θ : ℕ → ℝ) (x₀ z₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, z₀)
  | k + 1 =>
    let p := nesterovSecondSeq γ θ x₀ z₀ k
    let z := prox (fun w ↦ ((γ k / θ k : ℝ) : EReal) * ι01 w)
      (p.2 - (γ k / θ k) • (2 * ((1 - θ k) • p.1 + θ k • p.2)))
    ((1 - θ k) • p.1 + θ k • z, z)

/-- Nesterov's second method with the steps `1/4, 1/8, 1/8, …` and `θ k = 2 / (k + 2)`. -/
example (x₀ z₀ : ℝ) (N : ℕ) :=
  nesterovSecond_rate (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2) (g := ι01)
    sq_convex sq_hasGradientAt two_mul_lipschitz ι01_convex ι01_lsc ι01_proper
    (γ := quarterEighth) (θ := twoDiv)
    (x := fun k ↦ (nesterovSecondSeq quarterEighth twoDiv x₀ z₀ k).1)
    (z := fun k ↦ (nesterovSecondSeq quarterEighth twoDiv x₀ z₀ k).2)
    (y := fun k ↦ (1 - twoDiv k) • (nesterovSecondSeq quarterEighth twoDiv x₀ z₀ k).1 +
      twoDiv k • (nesterovSecondSeq quarterEighth twoDiv x₀ z₀ k).2)
    quarterEighth_pos quarterEighth_mul_le (by norm_num [twoDiv]) two_div_add_two_pos_le_one
    (two_div_weights_le (fun k ↦ (quarterEighth_pos k).le) quarterEighth_succ_le) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ι01_zero isMinOn_sq_ι01 N

/-- The three-sequence form for `x² + ι_[0,1]` with steps `γ k` and `θ k = 2 / (k + 2)`, as one
sequence of pairs `(x k, z k)`. -/
noncomputable def threeSeq (γ : ℕ → ℝ) (x₀ z₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, z₀)
  | k + 1 =>
    let p := threeSeq γ x₀ z₀ k
    let x := proxGradStep (fun x ↦ 2 * x) ι01 (γ k) ((1 - twoDiv k) • p.1 + twoDiv k • p.2)
    (x, p.1 + (twoDiv k)⁻¹ • (x - p.1))

/-- The three-sequence form with the steps `1/4, 1/8, 1/8, …` and `θ k = 2 / (k + 2)`. -/
example (x₀ z₀ : ℝ) (N : ℕ) :=
  threeSequence_rate_of_weights (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2)
    (g := ι01) sq_convex sq_hasGradientAt two_mul_lipschitz ι01_convex ι01_lsc ι01_proper
    (γ := quarterEighth) (θ := twoDiv)
    (x := fun k ↦ (threeSeq quarterEighth x₀ z₀ k).1)
    (z := fun k ↦ (threeSeq quarterEighth x₀ z₀ k).2)
    (y := fun k ↦ (1 - twoDiv k) • (threeSeq quarterEighth x₀ z₀ k).1 +
      twoDiv k • (threeSeq quarterEighth x₀ z₀ k).2)
    quarterEighth_pos quarterEighth_mul_le (by norm_num [twoDiv]) two_div_add_two_pos_le_one
    (two_div_weights_le (fun k ↦ (quarterEighth_pos k).le) quarterEighth_succ_le) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ι01_zero isMinOn_sq_ι01 N

/-- `x ↦ 2 x` is also `4`-Lipschitz. -/
theorem two_mul_lipschitz_four (x y : ℝ) : ‖2 * x - 2 * y‖ ≤ 4 * ‖x - y‖ :=
  (two_mul_lipschitz x y).trans (by nlinarith [norm_nonneg (x - y)])

/-- The three-sequence form with `L = 4`, step `1/4` and `θ k = 2 / (k + 2)`. -/
example (x₀ z₀ : ℝ) (N : ℕ) :=
  threeSequence_rate (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 4) (g := ι01)
    sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz_four ι01_convex ι01_lsc ι01_proper
    (x := fun k ↦ (threeSeq (fun _ ↦ 4⁻¹) x₀ z₀ k).1)
    (z := fun k ↦ (threeSeq (fun _ ↦ 4⁻¹) x₀ z₀ k).2)
    (y := fun k ↦ (1 - twoDiv k) • (threeSeq (fun _ ↦ 4⁻¹) x₀ z₀ k).1 +
      twoDiv k • (threeSeq (fun _ ↦ 4⁻¹) x₀ z₀ k).2)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) ι01_zero isMinOn_sq_ι01 N

/-! ### `ADMM` -/

/-- ADMM for `f = g = 0`, `A = B = id`, `c = 0`, started at `0`. -/
example :=
  admm_exists_tendsto (H := ℝ) (G := ℝ) (K := ℝ) (f := 0) (g := 0) (x := 0) (z := 0) (y := 0)
    (A := ContinuousLinearMap.id ℝ ℝ) (B := ContinuousLinearMap.id ℝ ℝ) (c := 0) (ρ := 1)
    convexFun_zero convexFun_zero one_pos
    (fun k w _ ↦ by simp; exact_mod_cast (by positivity : (0 : ℝ) ≤ 2⁻¹ * w ^ 2))
    (fun k w _ ↦ by simp; exact_mod_cast (by positivity : (0 : ℝ) ≤ 2⁻¹ * w ^ 2)) (fun k ↦ by simp)
    (xs := 0) (zs := 0) (ys := 0)
    (by simp [hasSubgradientAt_zero_iff, effectiveDomain, isMinOn_iff])
    (by simp [hasSubgradientAt_zero_iff, effectiveDomain, isMinOn_iff]) (by simp)

/-! ### `ADMMStep` -/

section ADMMStep

/-- The objective `(x - a)² / 2`. -/
abbrev sqHalf (a : ℝ) : ℝ → EReal := fun u ↦ (((u - a) ^ 2 / 2 : ℝ) : EReal)

/-- `(x - a)² / 2` is convex on `ℝ`: `x ↦ x²` translated and scaled. -/
theorem convexOn_sq_sub_div (a : ℝ) : ConvexOn ℝ univ (fun u : ℝ ↦ (u - a) ^ 2 / 2) := by
  have h := (sq_convex.translate_right (-a)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [preimage_univ] at h
  convert h using 1
  ext u
  simp only [Function.comp_apply, smul_eq_mul]
  ring

/-- `(x - a)² / 2` is continuous, so lower semicontinuous. -/
theorem sqHalf_lsc (a : ℝ) : LowerSemicontinuous (sqHalf a) :=
  Continuous.lowerSemicontinuous_coe (by fun_prop)

/-- The pairs `(z k, y k)` of ADMM with `ρ = 1` and dual step `τ ρ = τ` for
`min (x - 1)² / 2 + z² / 2` subject to `x - z = 0` (`A = id`, `B = -id`, `c = 0`), started at
`(0, 0)`: `x (k + 1) = (1 + z k - y k) / 2`, `z (k + 1) = (x (k + 1) + y k) / 2`,
`y (k + 1) = y k + τ (x (k + 1) - z (k + 1))`. -/
def admmZY (τ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    (((1 + (admmZY τ k).1 - (admmZY τ k).2) / 2 + (admmZY τ k).2) / 2,
      (admmZY τ k).2 + τ * ((1 + (admmZY τ k).1 - (admmZY τ k).2) / 2 -
        ((1 + (admmZY τ k).1 - (admmZY τ k).2) / 2 + (admmZY τ k).2) / 2))

/-- The `x`-iterates of the same ADMM run. -/
def admmX (τ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + (admmZY τ k).1 - (admmZY τ k).2) / 2

/-- The dynamics are not trivial: `(x 1, z 1, y 1) = (1/2, 1/4, 3/8)` for `τ = 3/2`. -/
example : admmX (3 / 2) 1 = 1 / 2 ∧ admmZY (3 / 2) 1 = (1 / 4, 3 / 8) := by
  norm_num [admmX, admmZY]

/-- The `x`-steps of `admmX`, `admmZY`. -/
theorem admmX_isMinOn (τ : ℝ) (k : ℕ) :
    IsMinOn (fun u ↦ sqHalf 1 u + ((1 / 2 * ‖ContinuousLinearMap.id ℝ ℝ u +
      (-ContinuousLinearMap.id ℝ ℝ) (admmZY τ k).1 - 0 + (1 : ℝ)⁻¹ • (admmZY τ k).2‖ ^ 2 : ℝ) :
        EReal)) univ (admmX τ (k + 1)) := fun u _ ↦ by
  simp only [mem_ofPred_eq, admmX, ContinuousLinearMap.id_apply, neg_apply, sub_zero, inv_one,
    one_smul, Real.norm_eq_abs, sq_abs]
  norm_cast
  nlinarith [sq_nonneg (u - (1 + (admmZY τ k).1 - (admmZY τ k).2) / 2)]

/-- The `z`-steps of `admmX`, `admmZY`. -/
theorem admmZY_isMinOn (τ : ℝ) (k : ℕ) :
    IsMinOn (fun v ↦ sqHalf 0 v + ((1 / 2 * ‖ContinuousLinearMap.id ℝ ℝ (admmX τ (k + 1)) +
      (-ContinuousLinearMap.id ℝ ℝ) v - 0 + (1 : ℝ)⁻¹ • (admmZY τ k).2‖ ^ 2 : ℝ) : EReal)) univ
      (admmZY τ (k + 1)).1 := fun v _ ↦ by
  simp only [mem_ofPred_eq, admmX, admmZY, ContinuousLinearMap.id_apply, neg_apply, sub_zero,
    inv_one, one_smul, Real.norm_eq_abs, sq_abs]
  norm_cast
  nlinarith [sq_nonneg (v - ((1 + (admmZY τ k).1 - (admmZY τ k).2) / 2 + (admmZY τ k).2) / 2)]

/-- The multiplier steps of `admmX`, `admmZY`, with `τ ρ = τ`. -/
theorem admmZY_snd (τ : ℝ) (k : ℕ) :
    (admmZY τ (k + 1)).2 = (admmZY τ k).2 + (τ * 1 : ℝ) • (ContinuousLinearMap.id ℝ ℝ
      (admmX τ (k + 1)) + (-ContinuousLinearMap.id ℝ ℝ) (admmZY τ (k + 1)).1 - 0) := by
  simp only [admmX, admmZY, ContinuousLinearMap.id_apply, neg_apply, sub_zero, smul_eq_mul]
  ring

/-- `3/2 < (1 + √5) / 2`. -/
theorem three_halves_lt_goldenRatio : (3 / 2 : ℝ) < (1 + √5) / 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5,
    Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) < 5)]

open scoped InnerProduct in
/-- `(1/2, 1/2, 1/2)` is a Kuhn–Tucker point of `min (x - 1)² / 2 + z² / 2` subject to
`x - z = 0`. -/
theorem admmEx_kkt :
    HasSubgradientAt (sqHalf 1) (-(((ContinuousLinearMap.id ℝ ℝ)†) (1 / 2))) (1 / 2) ∧
      HasSubgradientAt (sqHalf 0) (-(((-ContinuousLinearMap.id ℝ ℝ)†) (1 / 2))) (1 / 2) := by
  constructor <;> refine hasSubgradientAt_coe_iff.2 fun w ↦ ?_ <;> simp [RCLike.inner_apply] <;>
    nlinarith [sq_nonneg (w - 1 / 2)]

/-- **ADMM with dual step `3/2 ρ`** on `ℝ`: the multipliers converge, the residuals tend to `0`
and the values converge to the optimum. -/
example :=
  admm_exists_tendsto_of_lt_goldenRatio (f := sqHalf 1) (g := sqHalf 0) (x := admmX (3 / 2))
    (z := fun k ↦ (admmZY (3 / 2) k).1) (y := fun k ↦ (admmZY (3 / 2) k).2)
    (A := ContinuousLinearMap.id ℝ ℝ) (B := -ContinuousLinearMap.id ℝ ℝ) (c := 0) (ρ := 1)
    (τ := 3 / 2) (convexFun_coe_iff.2 (convexOn_sq_sub_div 1))
    (convexFun_coe_iff.2 (convexOn_sq_sub_div 0)) one_pos (by norm_num) three_halves_lt_goldenRatio
    (admmX_isMinOn _) (admmZY_isMinOn _) (admmZY_snd _) admmEx_kkt.1 admmEx_kkt.2 (by simp)

/-- **Convergence of the primal ADMM iterates** with dual step `3/2 ρ` on `ℝ`, `A = id`,
`B = -id` injective. -/
example :=
  admm_exists_tendsto_of_injective_of_lt_goldenRatio (f := sqHalf 1) (g := sqHalf 0)
    (x := admmX (3 / 2)) (z := fun k ↦ (admmZY (3 / 2) k).1) (y := fun k ↦ (admmZY (3 / 2) k).2)
    (A := ContinuousLinearMap.id ℝ ℝ) (B := -ContinuousLinearMap.id ℝ ℝ) (c := 0) (ρ := 1)
    (τ := 3 / 2) (convexFun_coe_iff.2 (convexOn_sq_sub_div 1))
    (convexFun_coe_iff.2 (convexOn_sq_sub_div 0)) (sqHalf_lsc 1) (sqHalf_lsc 0)
    Function.injective_id neg_injective one_pos (by norm_num) three_halves_lt_goldenRatio
    (admmX_isMinOn _) (admmZY_isMinOn _) (admmZY_snd _) admmEx_kkt.1 admmEx_kkt.2 (by simp)

/-- The dynamics for `τ = 1`: `(x 1, z 1, y 1) = (1/2, 1/4, 1/4)`. -/
example : admmX 1 1 = 1 / 2 ∧ admmZY 1 1 = (1 / 4, 1 / 4) := by
  norm_num [admmX, admmZY]

/-- **Convergence of the primal ADMM iterates** for the classical dual step `ρ` (`τ = 1`, the case
`τ ≤ 1` of the Lyapunov constants) on `ℝ`. -/
example :=
  admm_exists_tendsto_of_injective (f := sqHalf 1) (g := sqHalf 0) (x := admmX 1)
    (z := fun k ↦ (admmZY 1 k).1) (y := fun k ↦ (admmZY 1 k).2)
    (A := ContinuousLinearMap.id ℝ ℝ) (B := -ContinuousLinearMap.id ℝ ℝ) (c := 0) (ρ := 1)
    (convexFun_coe_iff.2 (convexOn_sq_sub_div 1)) (convexFun_coe_iff.2 (convexOn_sq_sub_div 0))
    (sqHalf_lsc 1) (sqHalf_lsc 0) Function.injective_id neg_injective one_pos
    (admmX_isMinOn _) (admmZY_isMinOn _) (fun k ↦ by rw [admmZY_snd 1 k, one_mul])
    admmEx_kkt.1 admmEx_kkt.2 (by simp)

end ADMMStep

/-! ### `ADMMErgodic` and `ADMMErgodicExamples` -/

section ADMMErgodic

open Finset in
/-- **A run with nonzero proximal terms**, and its rate: the linearized ADMM for
`min (x - 1)² / 2 + z² / 2` subject to `x - z = 0` with `ρ = 1`, `α = β = 2`, so that `P = Q = id`,
from `(0, 0, 0)`. With `γ = 1 = 2 |ys|` the constant is `δ = (7 / 4) / (2 (N + 1))`. -/
example : linearizedProx (ContinuousLinearMap.id ℝ ℝ) 1 2 ≠ 0 ∧ ∃ x z y : ℕ → ℝ,
    IsProxADMMRun (sqHalf 1) (sqHalf 0) (ContinuousLinearMap.id ℝ ℝ)
      (-ContinuousLinearMap.id ℝ ℝ) 0 1 (linearizedProx (ContinuousLinearMap.id ℝ ℝ) 1 2)
      (linearizedProx (-ContinuousLinearMap.id ℝ ℝ) 1 2) x z y ∧ ∀ N : ℕ,
    let xa := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x (k + 1)
    let za := (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), z (k + 1)
    sqHalf 1 xa + sqHalf 0 za ≤ sqHalf 1 (1 / 2) + sqHalf 0 (1 / 2) +
      ((7 / 4 / (2 * (N + 1)) : ℝ) : EReal) ∧ |xa - za| ≤ 2 * (7 / 4 / (2 * (N + 1))) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) h
    norm_num [linearizedProx] at this
  obtain ⟨x, z, y, hx, hz, hy, h⟩ := exists_isProxADMMRun_linearizedProx
    (convexFun_coe_iff.2 (convexOn_sq_sub_div 1)) (isProper_coe _) (sqHalf_lsc 1)
    (convexFun_coe_iff.2 (convexOn_sq_sub_div 0)) (isProper_coe _) (sqHalf_lsc 0)
    (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) 1 two_pos two_pos 0 0 0 0
  refine ⟨x, z, y, h, fun N ↦ ?_⟩
  have h1 := h.average_le_and_le_and_mul_norm_le_of_linearizedProx
    (convexFun_coe_iff.2 (convexOn_sq_sub_div 1)) (convexFun_coe_iff.2 (convexOn_sq_sub_div 0))
    one_pos (by norm_num) (by norm_num) admmEx_kkt.1 admmEx_kkt.2 (by simp) (γ := 1)
    (by norm_num) N
  have e : (2 * ‖(1 / 2 : ℝ) - x 0‖ ^ 2 - 1 * ‖ContinuousLinearMap.id ℝ ℝ (1 / 2 - x 0)‖ ^ 2 +
      2 * ‖(1 / 2 : ℝ) - z 0‖ ^ 2 + (1 : ℝ)⁻¹ * (1 + ‖y 0‖) ^ 2) = 7 / 4 := by
    norm_num [hx, hz, hy]
  rw [e] at h1
  refine ⟨h1.1, ?_⟩
  simpa [← sub_eq_add_neg] using h1.2.2

/-- **The explicit steps of the linearized ADMM** (`isProxADMMRun_linearizedProx_iff`) for the same
data: every run satisfies them. -/
example {x z y : ℕ → ℝ} (h : IsProxADMMRun (sqHalf 1) (sqHalf 0) (ContinuousLinearMap.id ℝ ℝ)
      (-ContinuousLinearMap.id ℝ ℝ) 0 1 (linearizedProx (ContinuousLinearMap.id ℝ ℝ) 1 2)
      (linearizedProx (-ContinuousLinearMap.id ℝ ℝ) 1 2) x z y) :=
  (isProxADMMRun_linearizedProx_iff (convexFun_coe_iff.2 (convexOn_sq_sub_div 1))
    (isProper_coe _) (sqHalf_lsc 1) (convexFun_coe_iff.2 (convexOn_sq_sub_div 0)) (isProper_coe _)
    (sqHalf_lsc 0) two_pos two_pos).1 h

/-- **The rate of ADMM** (`admm_average_le_and_le_and_mul_norm_le`) for the iterates `admmX 1`,
`admmZY 1`. -/
example := admm_average_le_and_le_and_mul_norm_le (f := sqHalf 1) (g := sqHalf 0) (x := admmX 1)
    (z := fun k ↦ (admmZY 1 k).1) (y := fun k ↦ (admmZY 1 k).2)
    (A := ContinuousLinearMap.id ℝ ℝ) (B := -ContinuousLinearMap.id ℝ ℝ) (c := 0) (ρ := 1)
    (convexFun_coe_iff.2 (convexOn_sq_sub_div 1)) (convexFun_coe_iff.2 (convexOn_sq_sub_div 0))
    one_pos (admmX_isMinOn _) (admmZY_isMinOn _) (fun k ↦ by rw [admmZY_snd 1 k, one_mul])
    admmEx_kkt.1 admmEx_kkt.2 (by simp) (γ := 1) (by norm_num)

/-- **Runs of ADMM without proximal terms exist** (`exists_isProxADMMRun_of_mul_norm_sq_le`), since
`‖u‖² ≤ ‖A u‖²` for `A = id` and `B = -id`; here for `f = |·|`, `g = ι_[0,1]`. -/
example : ∃ x z y : ℕ → ℝ, x 0 = 5 ∧ z 0 = 7 ∧ y 0 = -3 ∧
    IsProxADMMRun (fun u : ℝ ↦ ((‖u‖ : ℝ) : EReal)) (convexIndicator (Icc (0 : ℝ) 1))
      (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) 0 1 0 0 x z y :=
  exists_isProxADMMRun_of_mul_norm_sq_le (convexFun_coe_iff.2 (convexOn_norm convex_univ))
    (isProper_coe _) (Continuous.lowerSemicontinuous_coe continuous_norm)
    (convexFun_convexIndicator_iff.2 (convex_Icc 0 1))
    (isProper_convexIndicator_iff.2 ⟨0, by simp⟩)
    (lowerSemicontinuous_convexIndicator_iff.2 isClosed_Icc)
    ContinuousLinearMap.isPositive_zero.isSymmetric ContinuousLinearMap.isPositive_zero.isSymmetric
    one_pos (fun u ↦ by simp) one_pos (fun v ↦ by simp) 0 5 7 (-3)

/-- The domain of a real function has the interior point `1/2` relative to its affine hull. -/
theorem half_mem_intrinsicInterior_sqHalf (a : ℝ) :
    (1 / 2 : ℝ) ∈ intrinsicInterior ℝ (effectiveDomain (sqHalf a)) := by
  refine interior_subset_intrinsicInterior ?_
  rw [show effectiveDomain (sqHalf a) = univ from eq_univ_of_forall fun _ ↦ EReal.coe_lt_top _,
    interior_univ]
  exact mem_univ _

/-- **A multiplier exists for the solution `(1/2, 1/2)`** (`exists_kkt_of_intrinsicInterior`). -/
example := exists_kkt_of_intrinsicInterior (convexFun_coe_iff.2 (convexOn_sq_sub_div 1))
    (isProper_coe _) (sqHalf_lsc 1) (convexFun_coe_iff.2 (convexOn_sq_sub_div 0)) (isProper_coe _)
    (sqHalf_lsc 0) (half_mem_intrinsicInterior_sqHalf 1) (half_mem_intrinsicInterior_sqHalf 0)
    (A := ContinuousLinearMap.id ℝ ℝ) (B := -ContinuousLinearMap.id ℝ ℝ) (c := 0) (by simp)
    (by simp) (isMinOn_add_of_eq_of_kkt admmEx_kkt.1 admmEx_kkt.2 (by simp))

/-- **The rate under Beck's assumptions**
(`IsProxADMMRun.average_le_and_le_and_mul_norm_le_of_intrinsicInterior`) for the same ADMM run. -/
example := (isProxADMMRun_zero_iff.2 ⟨admmX_isMinOn 1, admmZY_isMinOn 1,
    fun k ↦ by rw [admmZY_snd 1 k, one_mul]⟩).average_le_and_le_and_mul_norm_le_of_intrinsicInterior
    (convexFun_coe_iff.2 (convexOn_sq_sub_div 1))
    (isProper_coe _) (sqHalf_lsc 1) (convexFun_coe_iff.2 (convexOn_sq_sub_div 0)) (isProper_coe _)
    (sqHalf_lsc 0) one_pos ContinuousLinearMap.isPositive_zero ContinuousLinearMap.isPositive_zero
    (half_mem_intrinsicInterior_sqHalf 1) (half_mem_intrinsicInterior_sqHalf 0) (by simp)
    (by simp) (isMinOn_add_of_eq_of_kkt admmEx_kkt.1 admmEx_kkt.2 (by simp))
    (isMaxOn_admmDual_of_kkt admmEx_kkt.1 admmEx_kkt.2 (by simp)).1 le_rfl

/-- Sequences given by three steps, each of which uses the newest values, exist. -/
theorem exists_alternating_iterates {α β γ : Type*} (X : α → β → γ → α) (Z : α → γ → β)
    (Y : α → β → γ → γ) (a : α) (b : β) (c : γ) : ∃ (x : ℕ → α) (z : ℕ → β) (y : ℕ → γ),
      x 0 = a ∧ z 0 = b ∧ y 0 = c ∧ (∀ k, x (k + 1) = X (x k) (z k) (y k)) ∧
        (∀ k, z (k + 1) = Z (x (k + 1)) (y k)) ∧
          ∀ k, y (k + 1) = Y (x (k + 1)) (z (k + 1)) (y k) := by
  let S : α × β × γ → α × β × γ := fun s ↦ (X s.1 s.2.1 s.2.2, Z (X s.1 s.2.1 s.2.2) s.2.2,
    Y (X s.1 s.2.1 s.2.2) (Z (X s.1 s.2.1 s.2.2) s.2.2) s.2.2)
  have hs : ∀ k, S^[k + 1] (a, b, c) = S (S^[k] (a, b, c)) :=
    fun k ↦ Function.iterate_succ_apply' S k _
  exact ⟨fun k ↦ (S^[k] (a, b, c)).1, fun k ↦ (S^[k] (a, b, c)).2.1,
    fun k ↦ (S^[k] (a, b, c)).2.2, rfl, rfl, rfl, fun k ↦ by simp only [hs, S],
    fun k ↦ by simp only [hs, S], fun k ↦ by simp only [hs, S]⟩

/-- **The rate for `min ‖T x - b‖² / 2 + ‖D x‖₁`** (`leastSquares_add_l1_average_sub_le_of_start`)
for arbitrary `T`, `b`, `D`, with `ρ = 1`, `α = ‖T‖² + ‖D‖² + 1`, from `x 0 = 0`. -/
example (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4))
    (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 3), x 0 = 0 ∧
      let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ ‖T v - b‖ ^ 2 / 2 + 1 * ∑ i, |D v i|
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (N : ℕ),
        F ((N + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1), x (k + 1)) - F u ≤
          ((‖T‖ ^ 2 + ‖D‖ ^ 2 + 1) * ‖u - x 0‖ ^ 2 + Fintype.card (Fin 2) * 1 ^ 2 / 1) /
            (2 * (N + 1)) := by
  obtain ⟨x, z, y, hx0, hz0, hy0, hx, hz, hy⟩ := exists_alternating_iterates
    (fun (x : EuclideanSpace ℝ (Fin 3)) (z y : EuclideanSpace ℝ (Fin 2)) ↦
      x - (‖T‖ ^ 2 + ‖D‖ ^ 2 + 1)⁻¹ • (T.adjoint (T x - b) + D.adjoint (y + (1 : ℝ) • (D x - z))))
    (fun x y ↦ WithLp.toLp 2 fun i ↦ softThreshold (1 / 1) (D x i + y i / 1))
    (fun x z y ↦ y + (1 : ℝ) • (D x - z)) 0 0 0
  exact ⟨x, hx0, leastSquares_add_l1_average_sub_le_of_start zero_le_one one_pos (by positivity)
    (by linarith) hx hz hy (by rw [hz0, hx0, map_zero]) hy0⟩

end ADMMErgodic

/-! ### `AbsoluteContinuity` -/

/-- `|·|` after the identity on `[0, 1]`. -/
example :=
  LocallyLipschitz.comp_absolutelyContinuousOnInterval (F := fun x : ℝ ↦ ‖x‖)
    lipschitzWith_one_norm.locallyLipschitz
    ((LipschitzWith.id (X := ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := 1))

/-- A locally Lipschitz function with derivative `0` everywhere. -/
example :=
  eq_of_ae_hasFDerivAt_zero (E := ℝ) MeasureTheory.volume (h := fun _ ↦ 1)
    (LipschitzWith.const 1).locallyLipschitz (Eventually.of_forall fun x ↦ hasFDerivAt_const 1 x)

/-! ### `AlphaBB` -/

section AlphaBB

open Topology BranchAndBound Box

/-- The objective `x³ - x` on `Fin 1 → ℝ`. -/
def abbF (y : Fin 1 → ℝ) : ℝ := y 0 ^ 3 - y 0

/-- The coordinate of `Fin 1 → ℝ` as a continuous linear functional. -/
noncomputable abbrev abbP : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- The derivative of `x³ - x`. -/
theorem abbF_hasFDerivAt (x : Fin 1 → ℝ) :
    HasFDerivAt abbF ((3 * x 0 ^ 2 - 1) • abbP) x := by
  have h0 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0) abbP x := hasFDerivAt_apply 0 x
  have h := (h0.pow 3).sub h0
  have e : abbF = (fun y : Fin 1 → ℝ ↦ y 0 ^ 3) - fun y ↦ y 0 := rfl
  rw [e]
  convert h using 1
  ext v
  simp
  ring

/-- The second derivative of `x³ - x`. -/
theorem abbF_hasFDerivAt' (x : Fin 1 → ℝ) :
    HasFDerivAt (fun y : Fin 1 → ℝ ↦ (3 * y 0 ^ 2 - 1) • abbP)
      (((6 * x 0) • abbP).smulRight abbP) x := by
  have h0 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0) abbP x := hasFDerivAt_apply 0 x
  have h1 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ 3 * y 0 ^ 2 - 1) ((6 * x 0) • abbP) x := by
    have h := ((h0.pow 2).const_mul 3).sub_const 1
    convert h using 1
    ext v
    simp
    ring
  exact h1.smul_const abbP

/-- On every box `B`, the interval Hessian `[6 B.1 0, 6 B.2 0]` of `x³ - x` contains its
Hessians. -/
theorem abbF_hessian_mem {B : (Fin 1 → ℝ) × (Fin 1 → ℝ)} {x : Fin 1 → ℝ} (hx : x ∈ Icc B.1 B.2) :
    Matrix.of (fun i j ↦ ((6 * x 0) • abbP).smulRight abbP (Pi.single i 1) (Pi.single j 1)) ∈
      matrixIcc !![6 * B.1 0] !![6 * B.2 0] :=
  mem_matrixIcc.2 fun i j ↦ by
    fin_cases i
    fin_cases j
    have h1 := hx.1 0
    have h2 := hx.2 0
    simp
    constructor <;> linarith

/-- A `1 × 1` matrix is symmetric. -/
theorem abb_isSymm (c : ℝ) : (!![c] : Matrix (Fin 1) (Fin 1) ℝ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i; fin_cases j; rfl

/-- **Rigorous αBB for `x³ - x`**: on every box `B`, the αBB underestimator with the scaled
Gerschgorin parameter of the interval Hessian `[6 B.1 0, 6 B.2 0]` is convex. -/
example (B : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    ConvexOn ℝ (Icc B.1 B.2) (alphaBB abbF
      (gerschgorinAlpha !![6 * B.1 0] !![6 * B.2 0] fun _ ↦ 1) B.1 B.2) :=
  convexOn_alphaBB_of_mem_matrixIcc (convex_Icc _ _)
    (fun x _ ↦ (abbF_hasFDerivAt x).hasFDerivWithinAt)
    (fun x _ ↦ (abbF_hasFDerivAt' x).hasFDerivWithinAt)
    (fun _ hx ↦ abbF_hessian_mem hx) (abb_isSymm _) (abb_isSymm _) (fun _ ↦ one_pos) le_rfl

/-- The uniform parameter `α = 3 = -(-6) / 2` from the Gerschgorin bound `-6` of the interval
Hessian `[-6, 6]` makes the αBB underestimator of `x³ - x` on `[-1, 1]` convex. -/
example : ConvexOn ℝ (Icc (fun _ ↦ -1) fun _ ↦ 1)
    (alphaBB abbF (fun _ ↦ 3) (fun _ ↦ -1) fun _ ↦ 1) :=
  convexOn_alphaBB_of_mem_matrixIcc_of_le (H₁ := !![-6]) (H₂ := !![6]) (m := -6) (convex_Icc _ _)
    (fun x _ ↦ (abbF_hasFDerivAt x).hasFDerivWithinAt)
    (fun x _ ↦ (abbF_hasFDerivAt' x).hasFDerivWithinAt)
    (fun _ hx ↦ by simpa using abbF_hessian_mem (B := ((fun _ ↦ -1), fun _ ↦ 1)) hx)
    (abb_isSymm _) (abb_isSymm _) (fun i ↦ by fin_cases i; simp) fun _ ↦ by norm_num

/-- The maximal separation of the αBB underestimator of `x³ - x` on `[-1, 1]` with `α = 3`,
`3 · 2² / 4 = 3`, at the center `0`. -/
example : abbF (midpoint ℝ (fun _ ↦ -1) fun _ ↦ 1) -
    alphaBB abbF (fun _ ↦ 3) (fun _ ↦ -1) (fun _ ↦ 1) (midpoint ℝ (fun _ ↦ -1) fun _ ↦ 1) = 3 := by
  rw [sub_alphaBB_midpoint]
  norm_num

/-- αBB is strictly below the McCormick envelope of `x₀ x₁` on `[0, 1]²` at `(0, 1/2)`: there
the envelope is `0` and the αBB underestimator with `α = 1/2` is `-1/8`. -/
example : alphaBB (fun y : Fin 2 → ℝ ↦ y 0 * y 1) (fun _ ↦ 1 / 2) 0 1 ![0, 1 / 2] = -1 / 8 ∧
    convexEnvelope (Icc 0 1) (fun y : Fin 2 → ℝ ↦ y 0 * y 1) ![0, 1 / 2] = 0 := by
  refine ⟨by norm_num [alphaBB, Fin.sum_univ_two], ?_⟩
  rw [convexEnvelope_apply_mul_apply (by decide)
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩]
  norm_num [mcCormickLower]

/-- The product `x₀ x₁` on `Fin 2 → ℝ`. -/
def abbG (y : Fin 2 → ℝ) : ℝ := y 0 * y 1

/-- The coordinates of `Fin 2 → ℝ` as continuous linear functionals. -/
noncomputable abbrev abbQ (k : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k

/-- The derivative of `x₀ x₁`. -/
theorem abbG_hasFDerivAt (x : Fin 2 → ℝ) :
    HasFDerivAt abbG (x 0 • abbQ 1 + x 1 • abbQ 0) x :=
  (hasFDerivAt_apply 0 x).mul (hasFDerivAt_apply 1 x)

/-- The second derivative of `x₀ x₁`. -/
theorem abbG_hasFDerivAt' (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 • abbQ 1 + y 1 • abbQ 0)
      ((abbQ 0).smulRight (abbQ 1) + (abbQ 1).smulRight (abbQ 0)) x :=
  ((hasFDerivAt_apply 0 x).smul_const (abbQ 1)).add ((hasFDerivAt_apply 1 x).smul_const (abbQ 0))

/-- The Hessian `!![0, 1; 1, 0]` of `x₀ x₁`. -/
def abbH : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The Hessian is symmetric. -/
theorem abbH_isSymm : abbH.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

/-- The Hessian matrix of `x₀ x₁` lies in the (degenerate) interval matrix `[abbH, abbH]`. -/
theorem abbG_hessian_mem :
    Matrix.of (fun i j ↦ ((abbQ 0).smulRight (abbQ 1) + (abbQ 1).smulRight (abbQ 0))
      (Pi.single i 1) (Pi.single j 1)) ∈ matrixIcc abbH abbH :=
  mem_matrixIcc.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [abbH]

/-- The scaled Gerschgorin parameters of `!![0, 1; 1, 0]` with the scaling `d = (1, 2)` are
`(1, 1/4)`: the off-diagonal terms `|1| · 2 / 1` and `|1| · 1 / 2` enter. -/
theorem abbG_gerschgorinAlpha : gerschgorinAlpha abbH abbH ![1, 2] = ![1, 1 / 4] := by
  funext i
  fin_cases i <;>
    norm_num [gerschgorinAlpha, abbH, Finset.sum_erase_eq_sub, Fin.sum_univ_two]

/-- **Scaled Gerschgorin parameters in two variables**: the αBB underestimator of `x₀ x₁` on
`[0, 1] × [0, 2]` with the parameters `(1, 1/4)` of the scaling `d = (1, 2)` by the edge lengths
is convex. -/
example : ConvexOn ℝ (Icc 0 ![1, 2]) (alphaBB abbG ![1, 1 / 4] 0 ![1, 2]) :=
  convexOn_alphaBB_of_mem_matrixIcc (d := ![1, 2]) (convex_Icc _ _)
    (fun x _ ↦ (abbG_hasFDerivAt x).hasFDerivWithinAt)
    (fun x _ ↦ (abbG_hasFDerivAt' x).hasFDerivWithinAt) (fun _ _ ↦ abbG_hessian_mem)
    abbH_isSymm abbH_isSymm (fun i ↦ by fin_cases i <;> norm_num) abbG_gerschgorinAlpha.le

/-- Gerschgorin's eigenvalue bound for `!![0, 1; 1, 0]`, whose eigenvalue `1` has the
eigenvector `(1, 1)`: the bound `-1 = 0 - |1|` is at most `1`. -/
example : (-1 : ℝ) ≤ 1 :=
  le_of_hasEigenvalue_of_mem_matrixIcc (H := abbH) (H₁ := abbH) (H₂ := abbH)
    (mem_matrixIcc.2 fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, 1])
      ⟨by
        rw [Module.End.mem_eigenspace_iff]
        funext i
        fin_cases i <;> simp [abbH],
       by simp⟩)
    fun i ↦ by fin_cases i <;> norm_num [abbH, Finset.sum_erase_eq_sub, Fin.sum_univ_two]

/-- With the scaling by the box widths, the αBB underestimators of `x₀ x₁` with the scaled
Gerschgorin parameters of `!![0, 1; 1, 0]` are a box relaxation on `[0, 1]²` with a quadratic
gap. -/
example : IsBoxRelaxation abbG 0 1
    (fun B ↦ alphaBB abbG (gerschgorinAlpha abbH abbH (B.2 - B.1)) B.1 B.2)
    fun t ↦ (∑ i, (max 0 (-abbH i i) +
      ∑ j ∈ Finset.univ.erase i, max |abbH i j| |abbH i j|)) / 8 * t ^ 2 :=
  isBoxRelaxation_alphaBB_gerschgorinAlpha_sub (G₁ := fun _ ↦ abbH) (G₂ := fun _ ↦ abbH)
    (fun _ _ _ ↦ mem_matrixIcc.2 fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
    fun _ _ _ ↦ mem_matrixIcc.2 fun _ _ ↦ ⟨le_rfl, le_rfl⟩

/-- The box `[-1, 1]` in `Fin 1 → ℝ` is nonempty. -/
theorem abb_hab : (fun _ : Fin 1 ↦ (-1 : ℝ)) ≤ fun _ ↦ 1 := fun _ ↦ by norm_num

/-- The scaled Gerschgorin parameters of the boxes. -/
noncomputable def abbα (B : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ :=
  gerschgorinAlpha !![6 * B.1 0] !![6 * B.2 0] fun _ ↦ 1

/-- On the subboxes of `[-1, 1]`, the interval Hessians lie in that of the root. -/
theorem abb_mem {B : (Fin 1 → ℝ) × (Fin 1 → ℝ)} (hB : B.1 ≤ B.2)
    (hBab : Icc B.1 B.2 ⊆ Icc (fun _ ↦ -1) fun _ ↦ 1) :
    !![6 * B.1 0] ∈ matrixIcc !![-6] !![6] ∧ !![6 * B.2 0] ∈ matrixIcc !![-6] !![6] := by
  obtain ⟨h1, h2⟩ := (Icc_subset_Icc_iff hB).1 hBab
  have a1 := h1 0
  have a2 := h2 0
  have a3 := hB 0
  constructor <;> refine mem_matrixIcc.2 fun i j ↦ ?_ <;> fin_cases i <;> fin_cases j <;>
    simp at a1 a2 ⊢ <;> constructor <;> linarith

/-- The αBB underestimators of `x³ - x` with the parameters `abbα` are a box relaxation. -/
theorem abbR : IsBoxRelaxation abbF (fun _ ↦ -1) (fun _ ↦ 1)
    (fun B ↦ alphaBB abbF (abbα B) B.1 B.2)
    fun t ↦ (∑ i, gerschgorinAlpha !![-6] !![6] (fun _ ↦ 1) i) / 4 * t ^ 2 :=
  isBoxRelaxation_alphaBB_gerschgorinAlpha (fun _ ↦ zero_le_one)
    (fun _ hB hBab ↦ (abb_mem hB hBab).1) fun _ hB hBab ↦ (abb_mem hB hBab).2

/-- The centers of the boxes of the bisection tree of `[-1, 1]`. -/
noncomputable def abbPt (p : List Bool) : Fin 1 → ℝ :=
  midpoint ℝ (bisectionTree (fun _ ↦ -1) (fun _ ↦ 1) p).1
    (bisectionTree (fun _ ↦ -1) (fun _ ↦ 1) p).2

/-- The centers lie in their boxes. -/
theorem abbPt_mem (p : List Bool) :
    abbPt p ∈ bisectionSet (fun _ ↦ -1) (fun _ ↦ 1) p ∩ Icc (fun _ ↦ -1) fun _ ↦ 1 :=
  ⟨midpoint_mem_Icc (bisectionTree_fst_le_snd abb_hab p),
    bisectionSet_subset abb_hab p (midpoint_mem_Icc (bisectionTree_fst_le_snd abb_hab p))⟩

/-- `x³ - x` is continuous. -/
theorem abbF_continuousOn : ContinuousOn abbF (Icc (fun _ ↦ -1) fun _ ↦ 1) :=
  (((continuous_apply 0).pow 3).sub (continuous_apply 0)).continuousOn

/-- **αBB branch and bound** for `x³ - x` on `[-1, 1]`, with the scaled Gerschgorin parameters
of the interval Hessians of the boxes, evaluating at the centers: the αBB bounds and the
incumbent values converge to the minimum. -/
example := exists_isMinOn_and_tendsto_alphaBB
  (isRun_alphaBB (α := abbα) (fun _ ↦ gerschgorinAlpha_nonneg _ _ _) abb_hab subset_rfl
    ⟨_, left_mem_Icc.2 abb_hab⟩ abbF_continuousOn (pt := abbPt) fun p _ ↦ abbPt_mem p)
  abbR (tendsto_alphaBBGap _) abb_hab subset_rfl isClosed_Icc abbF_continuousOn

/-- **Rigorous αBB branch and bound** for `x³ - x` on `[-1, 1]` with the scaling by the box
widths: every node relaxation is a convex underestimator, and the method converges. -/
example := convexOn_and_exists_isMinOn_and_tendsto_alphaBB
  (G₁ := fun B ↦ !![6 * B.1 0]) (G₂ := fun B ↦ !![6 * B.2 0]) (d := fun B ↦ B.2 - B.1)
  (isRun_alphaBB (fun _ ↦ gerschgorinAlpha_nonneg _ _ _) abb_hab subset_rfl
    ⟨_, left_mem_Icc.2 abb_hab⟩ abbF_continuousOn (pt := abbPt) fun p _ ↦ abbPt_mem p)
  abb_hab subset_rfl isClosed_Icc (fun x _ ↦ (abbF_hasFDerivAt x).hasFDerivWithinAt)
  (fun x _ ↦ (abbF_hasFDerivAt' x).hasFDerivWithinAt) (fun _ _ hy ↦ abbF_hessian_mem hy)
  (fun _ ↦ abb_isSymm _) (fun _ ↦ abb_isSymm _)
  (fun p i ↦ sub_pos.2 (bisectionTree_fst_lt_snd (fun _ ↦ by norm_num) p i))
  (isBoxRelaxation_alphaBB_gerschgorinAlpha_sub (H₁ := !![-6]) (H₂ := !![6])
    (fun _ hB hBab ↦ (abb_mem hB hBab).1) fun _ hB hBab ↦ (abb_mem hB hBab).2)
  (tendsto_alphaBBGap _)

/-- The stopping test of the αBB run with `ε = 1/10` holds after finitely many steps. -/
example := exists_incumbent_sub_bound_le_alphaBB
  (isRun_alphaBB (α := abbα) (fun _ ↦ gerschgorinAlpha_nonneg _ _ _) abb_hab subset_rfl
    ⟨_, left_mem_Icc.2 abb_hab⟩ abbF_continuousOn (pt := abbPt) fun p _ ↦ abbPt_mem p)
  abbR (tendsto_alphaBBGap _) abb_hab subset_rfl abbF_continuousOn
  (by norm_num : (0 : ℝ) < 1 / 10)

/-- On the αBB run with the constant parameter `3`, the bounds of the selected nodes increase. -/
example := monotone_alphaBBBound
  (isRun_alphaBB (α := fun _ _ ↦ 3) (fun _ _ ↦ by norm_num) abb_hab subset_rfl
    ⟨_, left_mem_Icc.2 abb_hab⟩ abbF_continuousOn (pt := abbPt) fun p _ ↦ abbPt_mem p)
  (fun _ _ ↦ by norm_num) abb_hab abbF_continuousOn fun _ _ ↦ le_rfl

end AlphaBB

/-! ### `Averaged` -/

/-- The projection onto `[0, 1]` is `1/2`-averaged, so its square is `2/3`-averaged. -/
example :=
  IsAveraged.comp (isFirmlyNonexpansive_iff_isAveraged_half.1 ι01_firmlyNonexpansive)
    (isFirmlyNonexpansive_iff_isAveraged_half.1 ι01_firmlyNonexpansive)

/-! ### `BallArithmetic` -/

/-- The product of `[1/2, 3/2]` with itself lies in `[1/4, 9/4]`. -/
example :=
  Ball.radius_mul_le_of_forall_mul_mem_Icc ⟨(1 : ℝ), 1 / 2⟩ ⟨1, 1 / 2⟩ (l := 1 / 4) (u := 9 / 4)
    fun x hx y hy ↦ by
      simp only [Ball.mem_iff, Real.norm_eq_abs, abs_le] at hx hy
      norm_num at hx hy
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

/-! ### `Basic` -/

/-- `x² + ι_[0,1]` is convex. -/
example :=
  ConvexFun.add (convexFun_coe_iff.2 sq_convex) ι01_convex fun _ ↦ EReal.bot_lt_coe _

/-- The constant `⊥` is `⊥` on its domain. -/
example :=
  ConvexFun.eq_bot_of_lowerSemicontinuous (E := ℝ) convexFun_bot (y := 0) (z := 1)
    lowerSemicontinuousAt_const rfl (by simp [effectiveDomain])

/-! ### `BestApproximation` -/

/-- Dykstra's iteration for `C = [0, 1]`, `D = [1/2, 2]`, as one sequence of triples
`(x k, p k, q k)`. -/
def dykstraSeq (C D : Set ℝ) (x₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (x₀, 0, 0)
  | k + 1 =>
    let s := dykstraSeq C D x₀ k
    let y := prox (convexIndicator D) (s.1 + s.2.1)
    let x := prox (convexIndicator C) (y + s.2.2)
    (x, s.1 + s.2.1 - y, y + s.2.2 - x)

/-- Dykstra's algorithm for `[0, 1]` and `[1/2, 2]`. -/
example (x₀ : ℝ) :=
  let C : Set ℝ := Icc 0 1
  let D : Set ℝ := Icc (1 / 2) 2
  dykstra_tendsto (C := C) (D := D) (convex_Icc _ _) isClosed_Icc (convex_Icc _ _) isClosed_Icc
    ⟨1, by norm_num [C, D]⟩ (x := fun k ↦ (dykstraSeq C D x₀ k).1)
    (y := fun k ↦ prox (convexIndicator D) ((dykstraSeq C D x₀ k).1 + (dykstraSeq C D x₀ k).2.1))
    (p := fun k ↦ (dykstraSeq C D x₀ k).2.1) (q := fun k ↦ (dykstraSeq C D x₀ k).2.2)
    rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Haugazeau's method for the two sets `[0, 1]` and `[1/2, 2]`. -/
example (x₀ : ℝ) :=
  let C : Fin 2 → Set ℝ := ![Icc 0 1, Icc (1 / 2) 2]
  haugazeau_prox_convexIndicator_tendsto (C := C) (fun i ↦ by fin_cases i <;> exact convex_Icc _ _)
    (fun i ↦ by fin_cases i <;> exact isClosed_Icc) ⟨1, by simp [C, Fin.forall_fin_two]; norm_num⟩
    (x := fun n ↦ Nat.rec x₀ (fun n xn ↦ haugazeauQ x₀ xn
      (prox (convexIndicator (C (Fin.ofNat 2 n))) xn)) n) (fun _ ↦ rfl)

/-- Von Neumann's alternating projections onto two lines in the plane. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) :=
  let U := ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let V := ℝ ∙ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
  vonNeumann_tendsto U V (x := fun k ↦ (fun z ↦ U.starProjection (V.starProjection z))^[k] x₀)
    (fun _ ↦ Function.iterate_succ_apply' _ _ _)

/-! ### `Box` -/

/-- The interval hull of the unit square. -/
example := diam_Icc_sInf_sSup (s := Icc (0 : Fin 2 → ℝ) 1) (Metric.isBounded_Icc 0 1)

/-! ### `Brouwer` -/

/-- `x ↦ 1 - x` on the unit square. -/
example :=
  exists_isFixedPt_Icc (a := (0 : Fin 2 → ℝ)) (b := 1) zero_le_one (f := fun x ↦ 1 - x)
    (continuous_const.sub continuous_id).continuousOn
    fun x hx ↦ ⟨by simpa using hx.2, by simpa using hx.1⟩

/-! ### `Clarke`, `ClarkeBanach`, `ClarkeDeriv`, `ClarkeGradientLimits`, `ClarkeRegular` -/

/-- `|x|` is `1`-Lipschitz. -/
theorem norm_lipschitzOnWith : LipschitzOnWith 1 (fun x : ℝ ↦ ‖x‖) univ :=
  lipschitzWith_one_norm.lipschitzOnWith

/-- `|x|` is Clarke regular. -/
theorem norm_clarkeRegularAt (x : ℝ) : ClarkeRegularAt (fun x : ℝ ↦ ‖x‖) x :=
  clarkeRegularAt_of_convexOn (convexOn_norm convex_univ) continuous_norm.continuousAt

/-- The sum rule for `|x| + |x|`, at `0`. -/
example :=
  clarkeSubdifferential_add_eq_of_clarkeRegularAt (f := fun x : ℝ ↦ ‖x‖) (g := fun x ↦ ‖x‖)
    (x := 0) univ_mem norm_lipschitzOnWith univ_mem norm_lipschitzOnWith (norm_clarkeRegularAt 0)
    (norm_clarkeRegularAt 0)

/-- Fermat's rule for `|x|` at `0`. -/
example := zero_mem_clarkeSubdifferential_of_isLocalMin (f := fun x : ℝ ↦ ‖x‖) (x := 0)
  (Eventually.of_forall fun y ↦ by simp)

/-- The Clarke derivative of `|x|` at `0` is attained. -/
example := exists_mem_clarkeSubdifferentialDual_eq (f := fun x : ℝ ↦ ‖x‖) (x := 0) univ_mem
  norm_lipschitzOnWith

/-- Lebourg's mean value theorem for `|x|` on `[-1, 1]`. -/
example := exists_mem_openSegment_le_clarkeDeriv (f := fun x : ℝ ↦ ‖x‖) (x := -1) (y := 1)
  fun _ _ ↦ ⟨1, univ, univ_mem, norm_lipschitzOnWith⟩

/-- Clarke's gradient formula for `|x|` at `0`, with the null set `{0}`. -/
example := clarkeSubdifferential_eq_convexHull_gradientLimits (f := fun x : ℝ ↦ ‖x‖) (x := 0)
  (μ := MeasureTheory.volume) univ_mem norm_lipschitzOnWith (S := {0}) Real.volume_singleton

/-- `|x| = max x (-x)` is regular. -/
example (x : ℝ) := clarkeRegularAt_iSup (x := x) (F := ![fun y ↦ y, fun y ↦ -y])
  (fun i ↦ by fin_cases i <;> simp <;> fun_prop) fun i _ ↦ by
    fin_cases i
    · exact clarkeRegularAt_of_convexOn (f := fun y : ℝ ↦ y) (convexOn_id convex_univ)
        continuous_id.continuousAt
    · exact clarkeRegularAt_of_convexOn (f := fun y : ℝ ↦ -y) (concaveOn_id convex_univ).neg
        continuous_neg.continuousAt

/-- `|x| + |x|` is regular. -/
example (x : ℝ) := ClarkeRegularAt.add (f := fun x : ℝ ↦ ‖x‖) (g := fun x ↦ ‖x‖) univ_mem
  norm_lipschitzOnWith univ_mem norm_lipschitzOnWith (norm_clarkeRegularAt x)
  (norm_clarkeRegularAt x)

/-! ### `Cocoercive` -/

/-- Gradient descent for `x²` with the longest step `γ = 2 / (L + μ) = 1/2`. -/
example (x₀ : ℝ) (N : ℕ) :=
  gradientDescent_norm_sub_le_of_strongConvexOn (L := 2) (γ := 1 / 2) (f := fun x : ℝ ↦ x ^ 2)
    (f' := fun x ↦ 2 * x) (μ := 2) (x := fun k ↦ (fun x ↦ x - (1 / 2 : ℝ) • (2 * x))^[k] x₀)
    sq_strongConvex sq_hasGradientAt two_mul_lipschitz (by norm_num) le_rfl (by norm_num)
    (by norm_num) (fun _ ↦ Function.iterate_succ_apply' _ _ _) isMinOn_sq N

/-- The proximal gradient step for `x² + ι_[0,1]` with step `1/2` is `2/3`-averaged. -/
example := ConvexOn.isAveraged_proxGradStep (L := 2) (γ := 1 / 2) (f := fun x : ℝ ↦ x ^ 2)
  (f' := fun x ↦ 2 * x) sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz ι01_convex
  ι01_lsc ι01_proper (by norm_num) (by norm_num)

/-- The linear rate of forward-backward for `x² + ι_[0,1]` with step `1/2`. -/
example (x₀ : ℝ) (N : ℕ) :=
  forwardBackward_norm_sub_le_of_strongConvexOn (L := 2) (γ := 1 / 2) (f := fun x : ℝ ↦ x ^ 2)
    (f' := fun x ↦ 2 * x) (μ := 2) (g := ι01)
    (x := fun k ↦ (proxGradStep (fun x ↦ 2 * x) ι01 (1 / 2))^[k] x₀)
    sq_strongConvex sq_hasGradientAt two_mul_lipschitz (by norm_num) le_rfl ι01_convex ι01_lsc
    ι01_proper (by norm_num) (by norm_num) (fun _ ↦ Function.iterate_succ_apply' _ _ _)
    isMinOn_sq_ι01 N

/-! ### `ConcaveMinimization`, `SimplicialBranchAndBound` -/

section ConcaveMinimization

open Topology BranchAndBound Simplicial

/-- `-t²` is concave on `ℝ`. -/
theorem concaveOn_neg_sq : ConcaveOn ℝ univ fun t : ℝ ↦ -t ^ 2 :=
  (Even.convexOn_pow even_two).neg

/-- `-‖x‖²` is concave on the Euclidean plane. -/
theorem concaveOn_neg_norm_sq : ConcaveOn ℝ univ fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2 :=
  (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).neg

/-- [HT, Theorem I.1][HT]: `-t²` attains its minimum over `[-1, 2]` at an extreme point. -/
example : ∃ x ∈ (Icc (-1 : ℝ) 2).extremePoints ℝ, IsMinOn (fun t : ℝ ↦ -t ^ 2) (Icc (-1) 2) x :=
  (concaveOn_neg_sq.subset (subset_univ _) (convex_Icc _ _)).exists_mem_extremePoints_isMinOn
    ((by fun_prop : Continuous fun t : ℝ ↦ -t ^ 2).lowerSemicontinuous.lowerSemicontinuousOn _)
    isCompact_Icc ⟨0, by norm_num, by norm_num⟩

/-- The triangle with the vertices `0`, `e₀`, `e₁` in the Euclidean plane. -/
def triangle : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- `-‖x‖²` attains its minimum over the triangle at a vertex ([HT, Section IV.4.2][HT]). -/
example : ∃ v ∈ range triangle, IsMinOn (fun x ↦ -‖x‖ ^ 2) (convexHull ℝ (range triangle)) v :=
  (concaveOn_neg_norm_sq.subset (subset_univ _) (convex_convexHull ℝ _)
    ).exists_mem_isMinOn_convexHull (finite_range _) (range_nonempty _)

/-- The convex envelope of `-t²` on `[0, 1]` is the secant `-t` ([HT, Theorem IV.7][HT]). -/
example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    convexEnvelope (Icc 0 1) (fun s : ℝ ↦ -s ^ 2) t = -t := by
  rw [convexEnvelope_Icc zero_lt_one (concaveOn_neg_sq.subset (subset_univ _) (convex_Icc _ _))
    ht]
  ring

/-- The convex envelope of `-x₀² - x₁²` on the unit square is `-x₀ - x₁`
([HT, Theorem IV.8][HT]). -/
example {x : Fin 2 → ℝ} (hx : x ∈ Icc 0 1) :
    convexEnvelope (Icc 0 1) (fun y : Fin 2 → ℝ ↦ ∑ i, -y i ^ 2) x = ∑ i, -x i := by
  rw [convexEnvelope_pi_Icc_sum (a := 0) (b := 1) (fun _ ↦ by simp)
    (fun _ ↦ concaveOn_neg_sq.subset (subset_univ _) (convex_Icc _ _)) hx]
  simp

/-- The bisection tree of the triangle is exhaustive ([HT, Proposition IV.2][HT]), with
diameters at most `(√3 / 2) ^ (k / 2)` times the initial one at depth `k`. -/
example (p : List Bool) : IsExhaustive (bisectionSet triangle) ∧
    Metric.diam (bisectionSet triangle p) ≤
      (√3 / 2) ^ (p.length / 2) * Metric.diam (range triangle) :=
  ⟨isExhaustive_bisectionSet triangle, diam_bisectionSet_le triangle p⟩

/-- **Simplicial branch and bound** with the convex envelope bound for `-‖x‖²` on the triangle,
evaluating `f` at the first vertex of every selected simplex: the bounds and the incumbent values
converge to the minimum. -/
example : ∃ z ∈ convexHull ℝ (range triangle),
    IsMinOn (fun x ↦ -‖x‖ ^ 2) (convexHull ℝ (range triangle)) z ∧
    Tendsto (fun k ↦ envelopeBound (convexHull ℝ (range triangle)) (fun x ↦ -‖x‖ ^ 2) triangle
      (bestFirstPrunedNode (convexHull ℝ (range triangle)) (fun x ↦ -‖x‖ ^ 2)
        (bisectionSet triangle)
        (envelopeBound (convexHull ℝ (range triangle)) (fun x ↦ -‖x‖ ^ 2) triangle)
        (fun p ↦ bisectionTree triangle p 0) k)) atTop (𝓝 (-‖z‖ ^ 2)) ∧
    Tendsto (bestValue (fun x ↦ -‖x‖ ^ 2) fun k ↦ bisectionTree triangle
      (bestFirstPrunedNode (convexHull ℝ (range triangle)) (fun x ↦ -‖x‖ ^ 2)
        (bisectionSet triangle)
        (envelopeBound (convexHull ℝ (range triangle)) (fun x ↦ -‖x‖ ^ 2) triangle)
        (fun p ↦ bisectionTree triangle p 0) k) 0) atTop (𝓝 (-‖z‖ ^ 2)) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2 := by fun_prop
  have hvert : ∀ p, bisectionTree triangle p 0 ∈ bisectionSet triangle p :=
    fun p ↦ subset_convexHull ℝ _ (mem_range_self 0)
  exact exists_isMinOn_and_tendsto_envelopeBound
    (isRun_envelopeBound subset_rfl (range_nonempty _ |>.mono (subset_convexHull ℝ _))
      (bddBelow_of_continuousOn hc.continuousOn)
      fun p _ ↦ ⟨hvert p, bisectionSet_subset triangle p (hvert p)⟩)
    subset_rfl ((finite_range _).isCompact_convexHull ℝ).isClosed hc.continuousOn

/-- The vertices `e₀` and `e₁` of the triangle: a closed, nonconvex feasible set, smaller than the
triangle, so that some simplices of the tree are infeasible and are deleted. -/
def twoPoints : Set (EuclideanSpace ℝ (Fin 2)) := {triangle 1, triangle 2}

open Classical in
/-- A point of `twoPoints` in every simplex of the bisection tree that meets it. -/
def twoPointsPt (p : List Bool) : EuclideanSpace ℝ (Fin 2) :=
  if h : (bisectionSet triangle p ∩ twoPoints).Nonempty then h.some else 0

theorem twoPoints_subset : twoPoints ⊆ convexHull ℝ (range triangle) := by
  rintro _ (rfl | rfl) <;> exact subset_convexHull ℝ _ (mem_range_self _)

/-- **Simplicial branch and bound** with the convex envelope bound for `-‖x‖²` on the nonconvex
set `twoPoints` in the triangle, with deletion by bound and by infeasibility. -/
example := exists_isMinOn_and_tendsto_envelopeBound
  (isRun_envelopeBound twoPoints_subset ⟨_, Or.inl rfl⟩
    (bddBelow_of_continuousOn (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2)
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2).continuousOn)
    (pt := twoPointsPt) fun p h ↦ by
      rw [twoPointsPt, dite_eq_left_of_eq_true (eq_true h)]
      exact h.some_mem)
  twoPoints_subset ((finite_singleton _).insert _).isClosed
  (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2).continuousOn

/-- The convex envelope bound of a concave function on a simplex of the tree that meets
`twoPoints` is the value of a linear program. -/
example (p : List Bool) (hne : (bisectionSet triangle p ∩ twoPoints).Nonempty) :=
  isGLB_envelopeBound (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2)
    (concaveOn_neg_norm_sq.subset (subset_univ _) (convex_convexHull ℝ _)) hne

/-- The unit square with the vertices `0`, `e₀`, `e₁`, `e₀ + e₁`. -/
def square : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1]

/-- [HT, Theorem IV.6][HT] on the square, which is not a simplex: at its center, the convex
envelope of `-‖x‖²` is attained by some weights on the vertices. -/
example := exists_convexEnvelope_convexHull_eq_sum_mul
  (concaveOn_neg_norm_sq.subset (subset_univ _) (convex_convexHull ℝ (range square)))
  ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self 1))
    (subset_convexHull ℝ _ (mem_range_self 2)) (midpoint_mem_segment (square 1) (square 2)))

end ConcaveMinimization

/-! ### `Conjugate`, `ConjugateCalculus` -/

/-- Fenchel duality for `ι_[0,1] + x²` at `x = 0`, `w = 0`. -/
example := isMinOn_fenchelConjugate_add_comp_neg_of_hasSubgradientAt (f := ι01)
  (g := fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (ContinuousLinearMap.id ℝ ℝ) (x := 0) (w := 0)
  (by simpa using ι01_hasSubgradientAt) (by simpa using sq_hasSubgradientAt)

/-- The conjugate of `x² + ι_[0,1]` is an infimal convolution. -/
example := fenchelConjugate_add_eq_infimalConvolution_of_continuousAt
  (f := fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (g := ι01) (convexFun_coe_iff.2 sq_convex) ι01_convex
  (x₀ := 0) (by simp [effectiveDomain]) (by simp [effectiveDomain])
  (continuous_coe_real_ereal.comp (continuous_pow 2)).continuousAt

/-! ### `ConservativeField` -/

/-- The sum of two ReLU fields (`ConvexAnalysis.isConservativeField_relu` is itself a witness of
`ConvexAnalysis.IsConservativeField`). -/
example := IsConservativeField.add (isConservativeField_relu 0) (isConservativeField_relu 1)

/-- Two path differentiable functions with nested Clarke subdifferentials. -/
example := PathDifferentiable.sub_eq_sub_of_subset ⟨_, isConservativeField_relu 0⟩
  ⟨_, isConservativeField_relu 0⟩ fun _ ↦ subset_rfl

/-! ### `CirculationField` -/

/-- Potentials of a field that is conservative in the sense of circulations are locally
Lipschitz: the field of the counterexample to Theorem 9 of Bolte and Pauwels, which is not locally
bounded. -/
example : LocallyLipschitz sgdPotential :=
  isCirculationPotential_sgdField.locallyLipschitz isCirculationConservative_sgdField

/-- The potential along the segment from `0` to `(0, 1)`, which runs inside the half-line where
`sgdField` has two values. -/
example := isCirculationPotential_sgdField.sub_eq_integral isCirculationConservative_sgdField
  (absolutelyContinuousOnInterval_add_smul (0 : EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace.single 1 1) 0 1)

/-- The chain rule from vanishing circulations, for the spike field. -/
example {γ : ℝ → ℝ} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :=
  isCirculationPotential_spikeField.hasDerivAt_comp isCirculationConservative_spikeField hγ

/-- The ReLU field is conservative in the sense of circulations, with potential ReLU. -/
example := isConservativeField_iff_isCirculationConservative.1 (isConservativeField_relu 0)

/-! ### `Continuity` -/

/-- `ι_[0,1]` is continuous at `1/2`. -/
example := ConvexFun.continuousAt_of_mem_interior (x := (1 / 2 : ℝ)) ι01_convex
  (by rw [effectiveDomain_convexIndicator, interior_Icc]; norm_num)

/-! ### `CubicNewton` -/

/-- The derivative of `x ↦ 2 x`. -/
theorem two_mul_hasFDerivAt (x : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ 2 * x) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x :=
  (hasFDerivAt_id x).const_mul (2 : ℝ)

/-- A cubic Newton step for `x²`, chosen by `ConvexAnalysis.exists_isCubicNewtonStep`. -/
def cubicStep (x : ℝ) : ℝ :=
  (exists_isCubicNewtonStep (f := fun x : ℝ ↦ x ^ 2) (g := fun x ↦ 2 * x)
    (A := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (M := 1) sq_hasGradientAt
    two_mul_hasFDerivAt one_pos x).choose

/-- The cubic Newton method for `x²` with `L = 0`, `M = 1`. -/
example (x₀ : ℝ) (N : ℕ) :=
  cubicNewton_rate (f := fun x : ℝ ↦ x ^ 2) (g := fun x ↦ 2 * x)
    (A := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (L := 0) (M := 1)
    (x := fun k ↦ (fun x ↦ x + cubicStep x)^[k] x₀)
    (h := fun k ↦ cubicStep ((fun x ↦ x + cubicStep x)^[k] x₀))
    (m := 0) (F := univ) sq_hasGradientAt
    two_mul_hasFDerivAt (by simp) (by simp) le_rfl
    zero_le_one one_pos (fun _ ↦ Function.iterate_succ_apply' _ _ _)
    (fun k ↦ (exists_isCubicNewtonStep (f := fun x : ℝ ↦ x ^ 2) (g := fun x ↦ 2 * x)
      (A := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (M := 1) sq_hasGradientAt
      two_mul_hasFDerivAt one_pos _).choose_spec)
    (fun k ↦ sq_nonneg _) N

/-! ### `CyclicMonotone` -/

section CyclicMonotone

attribute [local instance] Complex.finrank_real_complex_fact

/-- The rotation by `π / 2` in `ℂ`, multiplication by `I`, is maximally monotone but not
`3`-cyclically monotone. -/
example : IsMaximalMonotone (fun z : ℂ ↦ {Complex.orientation.rightAngleRotation z}) ∧
    ¬ IsNCyclicallyMonotone 3 (fun z : ℂ ↦ {Complex.orientation.rightAngleRotation z}) ∧
    ∀ z, Complex.orientation.rightAngleRotation z = Complex.I * z :=
  ⟨isMaximalMonotone_rightAngleRotation _, not_isNCyclicallyMonotone_three_rightAngleRotation _,
    Complex.rightAngleRotation⟩

/-- Rockafellar's antiderivative of `∂(x²)` from the base point `(0, 0)` is `x²`. -/
example : rockafellarFunction (subdifferential fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) 0 0 =
    fun y ↦ ((y ^ 2 : ℝ) : EReal) := by
  rw [(convexFun_coe_iff.2 sq_convex).rockafellarFunction_subdifferential sq_lsc sq_proper
    sq_hasSubgradientAt]
  funext y
  simp

/-- The floor function is monotone on `ℝ`, hence cyclically monotone, and contained in the
subdifferential of a proper lower semicontinuous convex function. -/
example : ∃ f : ℝ → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
    ∀ x, {(⌊x⌋ : ℝ)} ⊆ subdifferential f x := by
  refine IsCyclicallyMonotone.exists_subset_subdifferential
    (isCyclicallyMonotone_iff_isMonotoneOp_real.2 (isMonotoneOp_singleton_iff.2 fun x y ↦ ?_))
  have h : ∀ {a b : ℝ}, a ≤ b → (⌊a⌋ : ℝ) ≤ ⌊b⌋ := fun hab ↦ Int.cast_le.2 (Int.floor_mono hab)
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total x y with hxy | hxy
  · nlinarith [h hxy]
  · nlinarith [h hxy]

/-- `x ↦ {2 x}` is maximally monotone on `ℝ`, hence a subdifferential. -/
example : ∃ f : ℝ → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
    (fun x : ℝ ↦ ({2 * x} : Set ℝ)) = subdifferential f :=
  IsMaximalMonotone.exists_eq_subdifferential_real
    (IsMonotoneOp.isMaximalMonotone_of_continuous (B := fun x : ℝ ↦ 2 * x)
      (isMonotoneOp_singleton_iff.2 fun x y ↦ by simp; nlinarith [sq_nonneg (x - y)])
      (by fun_prop))

/-- The symmetric positive matrix `[[2, 1], [1, 2]]` is cyclically monotone; the rotation
`[[0, -1], [1, 0]]` is not. -/
example : IsCyclicallyMonotone (fun x : EuclideanSpace ℝ (Fin 2) ↦
      {(Matrix.toEuclideanLin (𝕜 := ℝ) !![2, 1; 1, 2]).toContinuousLinearMap x}) ∧
    ¬ IsCyclicallyMonotone (fun x : EuclideanSpace ℝ (Fin 2) ↦
      {(Matrix.toEuclideanLin (𝕜 := ℝ) !![0, -1; 1, 0]).toContinuousLinearMap x}) := by
  rw [isCyclicallyMonotone_iff_isPositive, isCyclicallyMonotone_iff_isPositive]
  simp only [LinearMap.isPositive_toContinuousLinearMap_iff, Matrix.isPositive_toEuclideanLin_iff]
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  · intro h
    have := congrFun (congrFun h.1 0) 1
    simp at this
    norm_num at this

/-- Multiplication by `I` on `ℂ` is not paramonotone. -/
example : ¬ IsParamonotone (fun z : ℂ ↦ {Complex.orientation.rightAngleRotation z}) :=
  not_isParamonotone_rightAngleRotation _

/-- `∂ι_[0,1]` is maximally cyclically monotone, and by Rockafellar's theorem it is the
subdifferential of a proper lower semicontinuous convex function. -/
example : IsMaximalCyclicallyMonotone (subdifferential ι01) ∧
    ∃ f : ℝ → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
      subdifferential ι01 = subdifferential f :=
  have h := ι01_convex.isMaximalCyclicallyMonotone_subdifferential ι01_lsc ι01_proper
  ⟨h, isMaximalCyclicallyMonotone_iff_exists_eq_subdifferential.1 h⟩

/-- The linear map `x ↦ 2 x` on `ℝ` is cyclically monotone (no continuity is used). -/
example : IsCyclicallyMonotone fun x : ℝ ↦ {((2 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) x} := by
  refine (isCyclicallyMonotone_linearMap_iff_isPositive ((2 : ℝ) • LinearMap.id)).2
    ((LinearMap.isPositive_iff _).2 ⟨fun x y ↦ ?_, fun x ↦ ?_⟩)
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right]
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    positivity

/-- `∂ι_[0,1]` is maximally monotone and `3`-cyclically monotone, hence paramonotone. -/
example : IsParamonotone (subdifferential ι01) :=
  ι01_maximalMonotone.isParamonotone (isCyclicallyMonotone_subdifferential ι01 3)

/-- `x²` and `x² + 1` have the same subdifferential, so they differ by a constant. -/
example : ∃ c : ℝ, ∀ x : ℝ, ((x ^ 2 + 1 : ℝ) : EReal) = ((x ^ 2 : ℝ) : EReal) + c := by
  have h : subdifferential (fun x : ℝ ↦ ((x ^ 2 + 1 : ℝ) : EReal)) =
      subdifferential fun x ↦ ((x ^ 2 : ℝ) : EReal) := funext fun x ↦ by
    simp_rw [EReal.coe_add]
    exact subdifferential_add_const _ 1 x
  exact (convexFun_coe_iff.2 (sq_convex.add_const 1)).exists_eq_add_const_of_subdifferential_eq
    (Continuous.lowerSemicontinuous_coe (by fun_prop))
    (isProper_coe _) (convexFun_coe_iff.2 sq_convex) sq_lsc
    sq_proper h

end CyclicMonotone

/-! ### `Ekeland` -/

/-- Ekeland's principle for `x²` with `ε = 1`. -/
example := exists_forall_le_add_norm_gradient_le (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  ⟨0, by rintro _ ⟨y, rfl⟩; positivity⟩ one_pos

/-! ### `EpsSubdifferential` -/

/-- `1` is a `1/4`-subgradient of `x²` at `0`, but not a subgradient. -/
theorem sq_hasEpsSubgradientAt :
    HasEpsSubgradientAt (1 / 4) (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) 1 0 :=
  ⟨by simp [effectiveDomain], by simp, fun y ↦ by
    have : y - 1 / 4 ≤ y ^ 2 := by nlinarith [sq_nonneg (y - 1 / 2)]
    simpa using (EReal.coe_le_coe_iff.2 this)⟩

/-- The Brøndsted–Rockafellar theorem for `x²` with `μ = 1`. -/
example := HasEpsSubgradientAt.exists_mem_subdifferential_norm_sub_le
  (convexFun_coe_iff.2 sq_convex) sq_lsc
  sq_hasEpsSubgradientAt one_pos

/-! ### `EquilibriumNetwork` -/

/-- The weight `W = ½ id` on `ℝ`: `I - W = ½ id` is strongly monotone with `m = ½`. -/
abbrev halfW : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

/-- `I - W` is `½`-strongly monotone. -/
theorem halfW_monotone (v : ℝ) : 1 / 2 * ‖v‖ ^ 2 ≤ inner ℝ (v - halfW v) v := by
  simp [sq]; ring_nf; rfl

/-- A monotone equilibrium layer with the projection onto `[0, 1]` has a unique fixed point. -/
example (c : ℝ) :=
  existsUnique_isFixedPt_layer ι01_firmlyNonexpansive (by norm_num : (0 : ℝ) < 1 / 2)
    halfW_monotone c

/-- The equilibrium is a Lipschitz function of the input. -/
example := lipschitzWith_of_forall_isFixedPt_layer (U := ContinuousLinearMap.id ℝ ℝ) (b := 0)
  ι01_firmlyNonexpansive (by norm_num : (0 : ℝ) < 1 / 2) halfW_monotone
  (z := fun x ↦ (existsUnique_isFixedPt_layer ι01_firmlyNonexpansive (by norm_num : (0 : ℝ) < 1 / 2)
    halfW_monotone (ContinuousLinearMap.id ℝ ℝ x + 0)).exists.choose)
  fun x ↦ (existsUnique_isFixedPt_layer ι01_firmlyNonexpansive (by norm_num : (0 : ℝ) < 1 / 2)
    halfW_monotone _).exists.choose_spec

/-- Forward-backward splitting converges to the equilibrium, with step
`α = 1 < 2 m / ‖I - W‖² = 4`. -/
example (c x₀ : ℝ) :=
  let zs := (existsUnique_isFixedPt_layer ι01_firmlyNonexpansive (by norm_num : (0 : ℝ) < 1 / 2)
    halfW_monotone c).exists.choose
  forwardBackward_tendsto_of_isFixedPt_layer (T := subdifferential ι01) (R := prox ι01)
    (Rα := prox ι01) (W := halfW) (c := c) (zs := zs) (m := 1 / 2) (α := 1)
    (x := fun k ↦ (fun x ↦ prox ι01 (x - (1 : ℝ) • (x - halfW x - c)))^[k] x₀)
    (isMonotoneOp_subdifferential _) ι01_prox_hasSubgradientAt one_pos
    (by
      have : ‖ContinuousLinearMap.id ℝ ℝ - halfW‖ = 1 / 2 := by
        rw [show ContinuousLinearMap.id ℝ ℝ - halfW = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ by
          ext; simp; norm_num, norm_smul, ContinuousLinearMap.norm_id]
        norm_num
      rw [this]; norm_num)
    (fun y ↦ Set.mem_smul_set.2 ⟨_, ι01_prox_hasSubgradientAt y, one_smul _ _⟩) halfW_monotone
    (existsUnique_isFixedPt_layer ι01_firmlyNonexpansive (by norm_num : (0 : ℝ) < 1 / 2)
      halfW_monotone c).exists.choose_spec
    (fun _ ↦ Function.iterate_succ_apply' _ _ _)

/-! ### `Fejer` -/

/-- The Krasnosel'skiĭ–Mann iteration with `t k = 1/2` for the projection onto `[0, 1]`. -/
example (x₀ : ℝ) := krasnoselskiiMann_exists_tendsto (T := prox ι01) (t := fun _ ↦ 1 / 2)
  (x := fun k ↦ (fun x ↦ x + (1 / 2 : ℝ) • (prox ι01 x - x))^[k] x₀)
  ι01_firmlyNonexpansive.lipschitzWith ⟨0, ι01_prox_zero⟩ (fun _ ↦ by norm_num)
  (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num))
  (fun _ ↦ Function.iterate_succ_apply' _ _ _)

/-- The Picard iteration of the `½`-averaged projection onto `[0, 1]`. -/
example (x₀ : ℝ) := IsAveraged.picard_exists_tendsto (T := prox ι01)
  (x := fun k ↦ (prox ι01)^[k] x₀)
  (isFirmlyNonexpansive_iff_isAveraged_half.1 ι01_firmlyNonexpansive) ⟨0, ι01_prox_zero⟩
  (fun _ ↦ Function.iterate_succ_apply' _ _ _)

/-! ### `QuasiFejer` -/

/-- The inexact Krasnosel'skiĭ–Mann iteration for the projection onto `[0, 1]` with `t k = 1/2`
and the errors `e k = 1 / (k + 1)²`. -/
def inexactKMSeq (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => inexactKMSeq x₀ k +
      (1 / 2 : ℝ) • (prox ι01 (inexactKMSeq x₀ k) + 1 / ((k : ℝ) + 1) ^ 2 - inexactKMSeq x₀ k)

/-- `∑ c ‖1 / (k + 1)²‖ < ∞`. -/
theorem summable_mul_norm_inv_sq (c : ℝ) :
    Summable fun k : ℕ ↦ c * ‖1 / ((k : ℝ) + 1) ^ 2‖ := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine (h.mul_left c).congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  push_cast
  ring

/-- The inexact Krasnosel'skiĭ–Mann iteration with `t k = 1/2` and errors `1 / (k + 1)²` for the
projection onto `[0, 1]`. -/
example (x₀ : ℝ) := inexactKrasnoselskiiMann_exists_tendsto (T := prox ι01)
  (t := fun _ ↦ 1 / 2) (e := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2) (x := inexactKMSeq x₀)
  ι01_firmlyNonexpansive.lipschitzWith ⟨0, ι01_prox_zero⟩ (fun _ ↦ by norm_num)
  (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num))
  (summable_mul_norm_inv_sq _) (fun _ ↦ rfl)

/-- The relaxed inexact iteration of the `½`-averaged projection onto `[0, 1]` with `ρ k = 3/2`,
in the range `(1, 2]` that the nonexpansive case does not cover. -/
example (x₀ : ℝ) := IsAveraged.inexactKrasnoselskiiMann_exists_tendsto (T := prox ι01)
  (α := 1 / 2) (ρ := fun _ ↦ 3 / 2) (e := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2)
  (x := fun k ↦ Nat.rec x₀
    (fun k y ↦ y + (3 / 2 : ℝ) • (prox ι01 y + 1 / ((k : ℝ) + 1) ^ 2 - y)) k)
  (isFirmlyNonexpansive_iff_isAveraged_half.1 ι01_firmlyNonexpansive) ⟨0, ι01_prox_zero⟩
  (fun _ ↦ by norm_num)
  (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num))
  (summable_mul_norm_inv_sq _) (fun _ ↦ rfl)

/-- `∑ 1 / (k + m + 1) = ∞`. -/
theorem not_summable_one_div_add (m : ℕ) : ¬ Summable fun k : ℕ ↦ 1 / ((k : ℝ) + m + 1) := by
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff (m + 1)).1 ?_)
  refine h.congr fun k ↦ ?_
  push_cast
  ring

/-- The phenomenon of [BC, Remark 5.35] with simpler data: for `t k = 1 / (k + 2)` and errors
`e k = 1 / (k + 1)`, the errors are not summable, but `∑ t k ‖e k‖ < ∞` and
`∑ t k (1 - t k) = ∞`, so the inexact iteration for the projection onto `[0, 1]` converges. -/
example (x₀ : ℝ) :
    (∃ z ∈ Function.fixedPoints (prox ι01), Tendsto (fun k ↦ Nat.rec (motive := fun _ ↦ ℝ) x₀
      (fun k y ↦ y + (1 / ((k : ℝ) + 2)) • (prox ι01 y + 1 / ((k : ℝ) + 1) - y)) k)
        atTop (nhds z)) ∧
      ¬ Summable fun k : ℕ ↦ ‖1 / ((k : ℝ) + 1)‖ := by
  refine ⟨inexactKrasnoselskiiMann_exists_tendsto (T := prox ι01)
    (t := fun k ↦ 1 / ((k : ℝ) + 2)) (e := fun k ↦ 1 / ((k : ℝ) + 1))
    ι01_firmlyNonexpansive.lipschitzWith ⟨0, ι01_prox_zero⟩
    (fun k ↦ ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩)
    ?_ ?_ (fun _ ↦ rfl), ?_⟩
  · refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ ?_).1 fun h ↦ ?_
    · have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
      exact mul_nonneg (by positivity) (by linarith)
    refine not_summable_one_div_add 1 ((h.mul_left 2).of_nonneg_of_le (fun k ↦ by positivity)
      fun k ↦ ?_)
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [div_le_iff₀ (by positivity)]
    field_simp
    push_cast
    nlinarith
  · refine (summable_mul_norm_inv_sq 1).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · refine fun h ↦ not_summable_one_div_add 0 (h.congr fun k ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    push_cast
    ring

/-- The inexact iteration from `x₀ = 1` is quasi-Fejér monotone but not Fejér monotone with
respect to `[0, 1]`, the fixed points: its first step moves from `1` to `3/2`. -/
example : QuasiFejerMonotone (inexactKMSeq 1) (Function.fixedPoints (prox ι01)) ∧
    ¬ FejerMonotone (inexactKMSeq 1) (Function.fixedPoints (prox ι01)) := by
  have h1 : prox ι01 1 = 1 := prox_convexIndicator_of_mem (by norm_num)
  refine ⟨inexactKrasnoselskiiMann_quasiFejerMonotone ι01_firmlyNonexpansive.lipschitzWith
    (t := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (summable_mul_norm_inv_sq _) (fun _ ↦ rfl),
    fun h ↦ ?_⟩
  have h := h 1 h1 0
  simp [inexactKMSeq, h1] at h
  norm_num at h

/-- In `ℓ²`, the sequence `(-1)ᵏ eₖ` of signed unit vectors is quasi-Fejér monotone with respect
to the closed convex hull of `{0} ∪ {eⱼ}`, while its distance to this set does not converge. -/
example := quasiFejerMonotone_neg_one_pow_smul_closure_convexHull
  (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal

/-! ### `FenchelMoreau`, `FenchelRockafellar`, `FiniteSum`, `InfimalConvolution` -/

/-- `ι_[0,1]** = ι_[0,1]`. -/
example :=
  ConvexFun.fenchelConjugate_fenchelConjugate_eq ι01_convex ι01_lsc (convexIndicator_ne_bot _)

/-- Fenchel–Rockafellar duality for `ι_[0,1] + x²`. -/
example := exists_neg_fenchelConjugate_sub_eq_iInf_add_comp (f := ι01)
  (g := fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) ι01_convex (convexFun_coe_iff.2 sq_convex)
  (ContinuousLinearMap.id ℝ ℝ) (x₀ := 0) (by simp [effectiveDomain]) (M := 1)
  ((((continuous_pow 2).tendsto (0 : ℝ)).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) ^ 2 < 1))).mono fun _ hz ↦ EReal.coe_le_coe_iff.2 hz)

/-- The sum rule for `ι_[0,1] + x²`, at an interior point. -/
example := subdifferential_sum_of_mem_interior (s := Finset.univ)
  (f := ![ι01, fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)])
  (fun i _ ↦ by fin_cases i; exacts [ι01_convex, convexFun_coe_iff.2 sq_convex]) (x₀ := 1 / 2)
  (fun i _ ↦ by
    fin_cases i
    · simp [effectiveDomain]; norm_num
    · exact EReal.coe_lt_top _) 0
  (fun i _ hi ↦ by
    fin_cases i
    · simp at hi
    · show (1 / 2 : ℝ) ∈ interior (effectiveDomain (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)))
      rw [show effectiveDomain (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) = univ from
        eq_univ_of_forall fun y ↦ EReal.coe_lt_top _, interior_univ]
      trivial)

/-- The conjugate of the infimal convolution of `ι_[0,1]` and `x²`. -/
example := fenchelConjugate_infimalConvolution (f := ι01) (g := fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal))
  ⟨0, by simp [effectiveDomain]⟩ ⟨0, by simp [effectiveDomain]⟩

/-! ### `FistaConvergence` -/

/-- FISTA with the Beck–Teboulle weights for `x² + ι_[0,1]` converges weakly. -/
example (x₀ : ℝ) :=
  fista_exists_tendsto_toWeakSpace_beckTeboulle (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
    (L := 2) (g := ι01)
    (x := fun k ↦ (fistaSeq (proxGradStep (fun x ↦ 2 * x) ι01 2⁻¹) btWeights x₀ k).1)
    (y := fun k ↦ (fistaSeq (proxGradStep (fun x ↦ 2 * x) ι01 2⁻¹) btWeights x₀ k).2)
    (t := btWeights) sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz ι01_convex ι01_lsc
    ι01_proper rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) isMinOn_sq_ι01

/-- The accelerated gradient method for `x²` with `t k = (k + 2) / 2` converges. -/
example (x₀ : ℝ) :=
  acceleratedGradient_exists_tendsto (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (L := 2)
    (t := fun k ↦ (k + 2) / 2)
    (x := fun k ↦ (fistaSeq (fun y ↦ y - 2⁻¹ • (2 * y)) (fun k ↦ (k + 2) / 2) x₀ k).1)
    (y := fun k ↦ (fistaSeq (fun y ↦ y - 2⁻¹ • (2 * y)) (fun k ↦ (k + 2) / 2) x₀ k).2)
    sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz
    (fun k ↦ by rw [le_div_iff₀ two_pos]; linarith [k.cast_nonneg (α := ℝ)])
    (fun k ↦ by push_cast; nlinarith)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop |>.atTop_div_const two_pos)
    (fun _ ↦ rfl) (fun _ ↦ rfl) isMinOn_sq

/-! ### `GlobalComplexity` -/

/-- The exact complexity for `L = 1`, `ε = 1/4` on `[0, 1]`. -/
example := ZeroOrder.isLeast_pow_of_two_mul_le (ι := Fin 1) 1 (ε := 1 / 4) (by norm_num)
  (by norm_num)

/-- **[HT, Theorem XI.1]** for the method that answers with the centre, after three queries. -/
example := ZeroOrder.exists_lipschitzWith_lt_output (ι := Fin 1) ZeroOrder.centerMethod one_pos 3

/-- **[HT, Theorem XI.1] with a stopping rule**: stop once three values are known. -/
example := ZeroOrder.exists_lipschitzWith_lt_output_find (ι := Fin 1) ZeroOrder.centerMethod
  one_pos (fun h ↦ 3 ≤ h.length) fun f ↦ ⟨3, by simp⟩

/-! ### `Gradient` -/

/-- The strong convexity inequality for `x²`. -/
example (x y : ℝ) := StrongConvexOn.add_hasGradientWithinAt_add_le sq_strongConvex (mem_univ x)
  (mem_univ y) (HasFDerivAt.hasFDerivWithinAt (sq_hasGradientAt x))

/-! ### `HairyBall` -/

/-- The rotation `(x₀, x₁, x₂) ↦ (-x₁, x₀, 0)` on the sphere in `ℝ³` is tangent. -/
example := exists_mem_sphere_eq_zero_of_odd_finrank (E := EuclideanSpace ℝ (Fin 3))
  (by simp; decide) (v := fun x ↦ WithLp.toLp 2 ![-x 1, x 0, 0]) (by fun_prop)
  fun x _ ↦ by simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-! ### `Halpern` -/

/-- The weights `t n = 1 / (n + 2)` of Halpern's iteration. -/
abbrev halpernWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

/-- `1 / (n + 2) ∈ [0, 1]`. -/
theorem halpernWeight_mem (n : ℕ) : halpernWeight n ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩

/-- `1 / (n + 2) → 0`. -/
theorem halpernWeight_tendsto : Tendsto halpernWeight atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine (h.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  simp only [Function.comp_apply, halpernWeight]
  push_cast
  ring_nf

/-- `∑ 1 / (n + 2) = ∞`. -/
theorem halpernWeight_sum :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, halpernWeight k) atTop atTop := by
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (halpernWeight_mem k).1).1
    fun h ↦ not_summable_one_div_add 1 (h.congr fun k ↦ ?_)
  simp only [halpernWeight]
  push_cast
  ring_nf

/-- `∑ |1 / (n + 3) - 1 / (n + 2)| < ∞`. -/
theorem halpernWeight_summable :
    Summable fun n ↦ |halpernWeight (n + 1) - halpernWeight n| := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.of_nonneg_of_le (fun n ↦ abs_nonneg _) fun n ↦ ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [halpernWeight]
  push_cast
  rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg]; gcongr; linarith),
    div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith

/-- `(1 / (n + 2)) / (1 / (n + 3)) → 1`. -/
theorem halpernWeight_ratio :
    Tendsto (fun n ↦ halpernWeight n / halpernWeight (n + 1)) atTop (nhds 1) := by
  have h : Tendsto (fun n : ℕ ↦ 1 + halpernWeight n) atTop (nhds 1) := by
    simpa using halpernWeight_tendsto.const_add 1
  refine h.congr fun n ↦ ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [halpernWeight]
  push_cast
  field_simp
  ring

/-- The **Browder–Göhde–Kirk theorem** for `1 - x` on `[0, 1]`. -/
example : ∃ x ∈ Icc (0 : ℝ) 1, Function.IsFixedPt (fun x ↦ 1 - x) x :=
  exists_isFixedPt_of_lipschitzOnWith_of_mapsTo (convex_Icc 0 1) isClosed_Icc
    (Metric.isBounded_Icc 0 1) (nonempty_Icc.2 zero_le_one)
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq, show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]
      simp).lipschitzOnWith
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Halpern's iteration with `t n = 1 / (n + 2)` for the reflection of `ℝ²` in a line, whose
fixed points are the line: it converges in norm to the projection of the anchor onto the line
(the Picard iteration of a reflection does not converge). -/
example (u x₀ : EuclideanSpace ℝ (Fin 2)) :=
  let K := ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  halpern_tendsto (T := K.reflection) (u := u) (t := halpernWeight)
    (x := fun n ↦ Nat.rec x₀ (fun n y ↦ halpernWeight n • u + (1 - halpernWeight n) •
      K.reflection y) n)
    K.reflection.lipschitzWith ⟨0, by simp [Function.mem_fixedPoints, Function.IsFixedPt]⟩
    halpernWeight_mem halpernWeight_tendsto halpernWeight_sum halpernWeight_summable
    fun _ ↦ rfl

/-- The fixed points of the reflection in a closed subspace `K` are the points of `K`. -/
example (K : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) [K.HasOrthogonalProjection] :
    Function.fixedPoints K.reflection = K :=
  Set.ext fun _ ↦ K.reflection_eq_self_iff _

/-- Halpern's iteration under Xu's condition for the reflection of `ℝ²` in a line. -/
example (u x₀ : EuclideanSpace ℝ (Fin 2)) :=
  let K := ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  halpern_tendsto_of_tendsto_div (T := K.reflection) (u := u) (t := halpernWeight)
    (x := fun n ↦ Nat.rec x₀ (fun n y ↦ halpernWeight n • u + (1 - halpernWeight n) •
      K.reflection y) n)
    K.reflection.lipschitzWith ⟨0, by simp [Function.mem_fixedPoints, Function.IsFixedPt]⟩
    halpernWeight_mem halpernWeight_tendsto halpernWeight_sum halpernWeight_ratio fun _ ↦ rfl

/-- A map of `ℝ` that is nonexpansive on `D = [0, 2]`, where it is the projection onto `[0, 1]`,
but not on `ℝ`. -/
abbrev bentProj (x : ℝ) : ℝ := max (min x 1) (3 * x - 6)

/-- On `[0, 2]`, `bentProj` is `min x 1`. -/
theorem bentProj_eqOn : EqOn bentProj (fun x ↦ min x 1) (Icc 0 2) := fun x hx ↦
  max_eq_left (by simp only [le_min_iff]; constructor <;> linarith [hx.2])

/-- `bentProj` is nonexpansive on `[0, 2]`. -/
theorem bentProj_lipschitzOnWith : LipschitzOnWith 1 bentProj (Icc 0 2) := fun x hx y hy ↦ by
  rw [bentProj_eqOn hx, bentProj_eqOn hy]
  exact LipschitzWith.min_const LipschitzWith.id 1 x y

/-- `bentProj` maps `[0, 2]` to itself. -/
theorem bentProj_mapsTo : MapsTo bentProj (Icc 0 2) (Icc 0 2) := fun x hx ↦ by
  rw [bentProj_eqOn hx]
  exact ⟨le_min hx.1 zero_le_one, (min_le_right _ _).trans one_le_two⟩

/-- `bentProj` is not nonexpansive on `ℝ`. -/
theorem bentProj_not_lipschitzWith : ¬ LipschitzWith 1 bentProj := fun h ↦ by
  have := h.dist_le_mul 3 4
  norm_num [bentProj, Real.dist_eq] at this

/-- Halpern's iteration on `D = [0, 2]` for `bentProj`, nonexpansive only on `D`, whose fixed
points in `D` are `[0, 1]`, with anchor `2`. -/
example (x₀ : ℝ) (hx₀ : x₀ ∈ Icc (0 : ℝ) 2) :=
  halpern_tendsto_of_mapsTo (D := Icc 0 2) (T := bentProj) (u := 2) (t := halpernWeight)
    (x := fun n ↦ Nat.rec x₀ (fun n y ↦ halpernWeight n • (2 : ℝ) + (1 - halpernWeight n) •
      bentProj y) n)
    (convex_Icc 0 2) isClosed_Icc bentProj_lipschitzOnWith bentProj_mapsTo
    ⟨0, by norm_num, by simp [Function.mem_fixedPoints, Function.IsFixedPt, bentProj]⟩
    (by norm_num) hx₀
    halpernWeight_mem halpernWeight_tendsto halpernWeight_sum halpernWeight_summable fun _ ↦ rfl

/-- The projection of `1 + ε` onto `[0, 1]` is `1` for `ε ≥ 0`. -/
theorem prox_ι01_one_add {ε : ℝ} (hε : 0 ≤ ε) : prox ι01 (1 + ε) = 1 := by
  refine (Convex.prox_convexIndicator_eq_iff (convex_Icc 0 1) isClosed_Icc
    (nonempty_Icc.2 zero_le_one)).2 ⟨by norm_num, fun y hy ↦ ?_⟩
  simp only [add_sub_cancel_left, RCLike.inner_apply, conj_trivial]
  nlinarith [hy.2]

/-- **Browder's approximating curve** for the projection onto `[0, 1]` and the anchor `2`: the
points `z ε = 1 + ε` satisfy `z ε = 2 ε + (1 - ε) P (z ε)` and tend to `P 2 = 1`. -/
example : Tendsto (fun ε : ℝ ↦ 1 + ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have h := tendsto_prox_fixedPoints_of_eq_smul_add (T := prox ι01) (u := 2)
    (z := fun ε ↦ 1 + ε)
    (Convex.lipschitzWith_prox_convexIndicator (convex_Icc 0 1) isClosed_Icc
      (nonempty_Icc.2 zero_le_one))
    ⟨0, prox_convexIndicator_of_mem (by norm_num)⟩
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
      rw [prox_ι01_one_add hε.le, smul_eq_mul, smul_eq_mul]
      ring)
  have h2 : prox (convexIndicator (Icc (0 : ℝ) 1)) 2 = 1 := by
    simpa [one_add_one_eq_two] using prox_ι01_one_add zero_le_one
  rwa [Convex.fixedPoints_prox_convexIndicator (convex_Icc 0 1) isClosed_Icc
    (nonempty_Icc.2 zero_le_one), h2] at h

/-- Without fixed points the approximating curve is unbounded: for the translation `x + 1` and
the anchor `0`, `z ε = (1 - ε) / ε`. -/
example := tendsto_norm_atTop_of_eq_smul_add (T := fun x : ℝ ↦ x + 1) (u := 0)
  (z := fun ε ↦ (1 - ε) / ε) (LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq])
  (Set.eq_empty_of_forall_notMem fun x hx ↦ by
    simp [Function.mem_fixedPoints, Function.IsFixedPt] at hx)
  (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [hε.ne']
    ring)

/-- The curve on `D = [0, 2]` for `bentProj` with the anchor `3 ∉ D`: `z ε = 1 + 2 ε ∈ D` for
`ε ≤ 1/2`. -/
example := tendsto_prox_inter_fixedPoints_of_eq_smul_add (D := Icc 0 2) (T := bentProj) (u := 3)
  (z := fun ε ↦ 1 + 2 * ε) (convex_Icc 0 2) isClosed_Icc bentProj_lipschitzOnWith bentProj_mapsTo
  ⟨0, by norm_num, by simp [Function.mem_fixedPoints, Function.IsFixedPt, bentProj]⟩
  (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hD : 1 + 2 * ε ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
    refine ⟨hD, ?_⟩
    rw [bentProj_eqOn hD]
    simp only [smul_eq_mul]
    rw [min_eq_right (by linarith [hε.1])]
    ring)

/-- Halpern's iteration with the average of the projections onto `[0, 1]` and `[1/2, 2]`
[BC, Example 30.4], anchor `2`. -/
example (x₀ : ℝ) :=
  let C : Fin 2 → Set ℝ := ![Icc 0 1, Icc (1 / 2) 2]
  halpern_sum_prox_convexIndicator_tendsto (C := C) (ω := fun _ ↦ 1 / 2) (u := 2)
    (t := halpernWeight)
    (x := fun n ↦ Nat.rec x₀ (fun n y ↦ halpernWeight n • (2 : ℝ) + (1 - halpernWeight n) •
      ∑ i, (1 / 2 : ℝ) • prox (convexIndicator (C i)) y) n)
    (fun i ↦ by fin_cases i <;> exact convex_Icc _ _)
    (fun i ↦ by fin_cases i <;> exact isClosed_Icc) ⟨1, by simp [C, Fin.forall_fin_two]; norm_num⟩
    (fun _ ↦ by norm_num) (by norm_num)
    halpernWeight_mem halpernWeight_tendsto halpernWeight_sum halpernWeight_summable fun _ ↦ rfl

/-- The cocoercive map `max (x - 1/2) 0`. -/
theorem halfRelu_cocoercive (x y : ℝ) :
    ‖max (x - 1 / 2) 0 - max (y - 1 / 2) 0‖ ^ 2 ≤
      1 * inner ℝ (max (x - 1 / 2) 0 - max (y - 1 / 2) 0) (x - y) := by
  simp only [Real.norm_eq_abs, sq_abs, one_mul, RCLike.inner_apply, conj_trivial]
  rcases le_total (x - 1 / 2) 0 with hx | hx <;> rcases le_total (y - 1 / 2) 0 with hy | hy <;>
    simp only [max_eq_right, max_eq_left, hx, hy] <;> nlinarith

/-- The strongly convergent forward–backward method for `A = ∂ι_[0,1]` and the cocoercive
`B x = max (x - 1/2) 0` at the longest step `γ = 2 / L = 2`; the zeros of `A + B` are
`[0, 1/2]`. -/
example (x₀ : ℝ) :=
  IsMaximalMonotone.haugazeau_forwardBackward_tendsto (L := 1) (γ := 2)
    (A := subdifferential ι01) (B := fun x ↦ max (x - 1 / 2) 0)
    (x := fun n ↦ Nat.rec x₀ (fun n y ↦ haugazeauQ x₀ y ((2 : ℝ)⁻¹ • (y +
      forwardBackwardStep (subdifferential ι01) (fun x ↦ max (x - 1 / 2) 0) 2 y))) n)
    ι01_maximalMonotone zero_le_one halfRelu_cocoercive two_pos (by norm_num) (xs := 0)
    (by simpa using Set.add_mem_add (show (0 : ℝ) ∈ subdifferential ι01 0 from
      ι01_hasSubgradientAt) (mem_singleton_self (max ((0 : ℝ) - 1 / 2) 0))) fun _ ↦ rfl

/-- The first coordinate vector of `ℝ²`. -/
abbrev e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The gradient of `x ↦ ⟪e₀, x⟫²` is `2 ⟪e₀, x⟫ e₀`. -/
theorem sqCoord_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x ↦ inner ℝ e₀ x ^ 2) ((2 * inner ℝ e₀ x) • e₀) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((innerSL ℝ e₀).hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
  ext y
  simp

/-- `x ↦ ⟪e₀, x⟫²` is convex. -/
theorem sqCoord_convex : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ e₀ x ^ 2) := by
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (innerₛₗ ℝ e₀)
  rw [preimage_univ] at h
  exact h

/-- The gradient of `x ↦ ⟪e₀, x⟫²` is `2`-Lipschitz. -/
theorem sqCoord_lipschitz (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖(2 * inner ℝ e₀ x) • e₀ - (2 * inner ℝ e₀ y) • e₀‖ ≤ 2 * ‖x - y‖ := by
  rw [← sub_smul, norm_smul, show ‖e₀‖ = 1 by simp, mul_one, ← mul_sub, ← inner_sub_right,
    norm_mul, Real.norm_two]
  gcongr
  simpa using norm_inner_le_norm (𝕜 := ℝ) e₀ (x - y)

/-- The strongly convergent forward–backward method [BC, Example 30.13] for
`f x = ⟪e₀, x⟫²` on `ℝ²` and `g = 0`, at the longest step `γ = 2 / L = 1`; the minimizers form
the line `⟪e₀, x⟫ = 0`. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) :=
  let g : EuclideanSpace ℝ (Fin 2) → EReal := convexIndicator univ
  haugazeau_forwardBackward_tendsto (L := 2) (γ := 1) (f := fun x ↦ inner ℝ e₀ x ^ 2)
    (f' := fun x ↦ (2 * inner ℝ e₀ x) • e₀) (g := g)
    (x := fun n ↦ Nat.rec x₀ (fun n y ↦ haugazeauQ x₀ y
      ((2 : ℝ)⁻¹ • (y + proxGradStep (fun x ↦ (2 * inner ℝ e₀ x) • e₀) g 1 y))) n)
    sqCoord_convex sqCoord_hasGradientAt (by norm_num) sqCoord_lipschitz
    (convexFun_convexIndicator_iff.2 convex_univ)
    (lowerSemicontinuous_convexIndicator_iff.2 isClosed_univ)
    (isProper_convexIndicator_iff.2 univ_nonempty) one_pos (by norm_num) (xs := 0)
    (fun w _ ↦ by
      simp only [g, mem_ofPred_eq, convexIndicator_of_mem (mem_univ _), inner_zero_right]
      norm_num
      exact EReal.coe_nonneg.2 (sq_nonneg _)) fun _ ↦ rfl

/-! ### `Hemicontinuity`, `KakutaniFanGlicksberg` -/

/-- The sum of two ReLU fields has a locally bounded closed graph. -/
example :=
  IsLocallyBoundedClosedGraph.image2 (isConservativeField_relu 0).toIsLocallyBoundedClosedGraph
  (isConservativeField_relu 1).toIsLocallyBoundedClosedGraph (· + ·) continuous_add

/-- Kakutani's theorem for `Φ x = [x / 2, 1]` on `[0, 1]`. -/
example := exists_mem_self_of_isClosed_graph (K := Icc (0 : ℝ) 1) isCompact_Icc (convex_Icc 0 1)
  (nonempty_Icc.2 zero_le_one) (Φ := fun x ↦ Icc (x / 2) 1)
  (fun x hx y hy ↦ ⟨by linarith [hx.1, hy.1], hy.2⟩)
  (fun x hx ↦ nonempty_Icc.2 (by linarith [hx.2]))
  (fun _ _ ↦ convex_Icc _ _)
  ((isClosed_Icc.preimage continuous_fst).inter ((isClosed_le (continuous_fst.div_const 2)
    continuous_snd).inter (isClosed_le continuous_snd continuous_const)))

/-! ### `BranchAndBound` -/

/-- The Lipschitz branch and bound method for `‖x‖` on the unit square: a run, with all
hypotheses of `ConvexAnalysis.BranchAndBound.IsRun.exists_isMinOn_and_tendsto`. -/
example :=
  let a : Fin 2 → ℝ := 0
  let b : Fin 2 → ℝ := 1
  have hab : a ≤ b := zero_le_one
  have hf : LipschitzOnWith 1 (fun x : Fin 2 → ℝ ↦ ‖x‖) (Icc a b) :=
    lipschitzWith_one_norm.lipschitzOnWith
  (BranchAndBound.isRun_lipschitz (K := 1) hab).exists_isMinOn_and_tendsto
    (BranchAndBound.isSubdivision_bisectionSet hab) (BranchAndBound.isExhaustive_bisectionSet hab)
    (BranchAndBound.isLowerBound_lipschitzBound hab hf)
    (BranchAndBound.isConsistent_lipschitzBound hab hf) isCompact_Icc
    hf.continuousOn.lowerSemicontinuousOn

/-- The Lipschitz bounds on the bisection tree of the unit square are normal for the centers. -/
example :=
  have hf : LipschitzOnWith 1 (fun x : Fin 2 → ℝ ↦ ‖x‖) (Icc 0 1) :=
    lipschitzWith_one_norm.lipschitzOnWith
  BranchAndBound.isNormal_lipschitzBound (a := 0) (b := 1) zero_le_one hf

/-! ### `IterateConvergence` -/

/-- Forward-backward splitting for `x² + ι_[0,1]` with step `γ = 1/2`, `γ L = 1 < 2`. -/
example (x₀ : ℝ) := forwardBackward_exists_tendsto_toWeakSpace (f := fun x : ℝ ↦ x ^ 2)
  (f' := fun x ↦ 2 * x) (L := 2) (g := ι01) (γ := 1 / 2)
  (x := fun k ↦ (proxGradStep (fun x ↦ 2 * x) ι01 (1 / 2))^[k] x₀)
  sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz ι01_convex ι01_lsc ι01_proper
  (by norm_num) (by norm_num) (fun _ ↦ Function.iterate_succ_apply' _ _ _) isMinOn_sq_ι01

/-- Gradient descent for `x²` with step `γ = 3/4`, `γ L = 3/2 < 2`. -/
example (x₀ : ℝ) := gradientDescent_exists_tendsto_toWeakSpace (f := fun x : ℝ ↦ x ^ 2)
  (f' := fun x ↦ 2 * x) (L := 2) (γ := 3 / 4)
  (x := fun k ↦ (fun x ↦ x - (3 / 4 : ℝ) • (2 * x))^[k] x₀)
  sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz (by norm_num) (by norm_num)
  (fun _ ↦ Function.iterate_succ_apply' _ _ _) isMinOn_sq

/-! ### `KKM` -/

/-- The sets `{p | 1/2 ≤ p i}` form a KKM map on the vertices of the simplex in `ℝ²`. -/
example := IsKKMMap.convexHull_inter_iInter_nonempty (a := fun i : Fin 2 ↦ Pi.single i (1 : ℝ))
  (F := fun i ↦ {p : Fin 2 → ℝ | 1 / 2 ≤ p i})
  (isKKMMap_single_iff.2 fun p ⟨hp0, hp1⟩ ↦ by
    simp only [Fin.sum_univ_two] at hp1
    by_cases h : 1 / 2 ≤ p 0
    · exact ⟨0, by linarith, h⟩
    · exact ⟨1, by linarith, show 1 / 2 ≤ p 1 by linarith⟩)
  fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-! ### `KyFan` -/

section KyFan

open Metric Function Bornology

/-- **Ky Fan's minimax inequality** for `φ x y = (y - 1/2) (x - y)` on `[0, 1]`. -/
example : ∃ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, (y - 1 / 2) * (x - y) ≤ 0 :=
  exists_forall_le_of_lowerSemicontinuousOn_of_quasiconcaveOn isCompact_Icc (convex_Icc 0 1)
    (nonempty_Icc.2 zero_le_one) (φ := fun x y ↦ (y - 1 / 2) * (x - y))
    (fun x _ ↦ (by fun_prop : Continuous fun y : ℝ ↦ (y - 1 / 2) * (x - y)).continuousOn
      |>.lowerSemicontinuousOn)
    (fun y _ ↦ by
      rcases le_total 0 (y - 1 / 2) with h | h
      · exact ((show Monotone fun x : ℝ ↦ (y - 1 / 2) * (x - y) from fun a b hab ↦ by
          dsimp only; nlinarith).monotoneOn _).quasiconcaveOn (convex_Icc 0 1)
      · exact ((show Antitone fun x : ℝ ↦ (y - 1 / 2) * (x - y) from fun a b hab ↦ by
          dsimp only; nlinarith).antitoneOn _).quasiconcaveOn (convex_Icc 0 1))
    fun x _ ↦ by simp

/-- The **Fan–Browder theorem** for `T x = ball (1 - x) (1/2)` on `[0, 1]`. -/
example : ∃ x ∈ Icc (0 : ℝ) 1, x ∈ ball (1 - x) (1 / 2) :=
  exists_mem_self_of_isOpen_fiber isCompact_Icc (convex_Icc 0 1) (nonempty_Icc.2 zero_le_one)
    (T := fun x ↦ ball (1 - x) (1 / 2))
    (fun x hx ↦ ⟨1 - x, mem_ball_self (by norm_num), by constructor <;> linarith [hx.1, hx.2]⟩)
    (fun x _ ↦ (convex_ball _ _).inter (convex_Icc 0 1))
    fun y _ ↦ ⟨ball (1 - y) (1 / 2), isOpen_ball, by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_ball, Real.dist_eq]
      rw [show y - (1 - x) = x - (1 - y) by ring]⟩

/-- **Fan's fixed point theorem** for the map `2 - 3 x` on `[0, 1]`, which is not a self-map of
`[0, 1]` but points into it (`x + (2 - 4 x) / 4 = 1/2`); the fixed point is `1/2`. -/
example : ∃ x ∈ Icc (0 : ℝ) 1, IsFixedPt (fun x ↦ 2 - 3 * x) x :=
  exists_isFixedPt_of_isCompact_of_exists_add_smul_mem isCompact_Icc (convex_Icc 0 1)
    (nonempty_Icc.2 zero_le_one) (by fun_prop) fun x _ _ ↦
      ⟨1 / 4, by norm_num, by rw [smul_eq_mul]; constructor <;> linarith⟩

end KyFan

/-! ### `KKT` -/

/-- Minimize `x²` subject to `1 - x ≤ 0`: the constraint is active at the minimizer `1`, and
`z = 2` is a Slater point. -/
example := exists_kkt_of_isMinOn_of_convex (H := ℝ) (ι := Fin 1) (f₀ := fun x ↦ x ^ 2)
  (g := fun _ x ↦ 1 - x) (C := univ) convex_univ sq_convex (continuous_pow 2)
  (fun _ ↦ (convexOn_const 1 convex_univ).sub (concaveOn_id convex_univ)) (fun _ ↦ by fun_prop)
  ⟨2, mem_univ _, fun _ ↦ by norm_num⟩ (x := 1) (mem_univ _) (fun _ ↦ by norm_num)
  (fun y hy ↦ by have := hy.2 0; show (1 : ℝ) ^ 2 ≤ y ^ 2; nlinarith)

/-! ### `Kantorovich` -/

/-- The derivative of `x ↦ x² / 2 - 1/4`. -/
def kantDeriv (x : ℝ) : ℝ →L[ℝ] ℝ := x • ContinuousLinearMap.id ℝ ℝ

/-- The Newton–Kantorovich theorem for `x² / 2 - 1/4` from `x₀ = 1`: `β = 1`, `η = 1/4`, `L = 1`,
`β L η = 1/4 ≤ 1/2`. -/
example := newton_kantorovich (F := fun x : ℝ ↦ x ^ 2 / 2 - 1 / 4) (F' := kantDeriv) (x₀ := 1)
  (D := univ) (η := 1 / 4) (β := 1) (L := 1)
  ⟨ContinuousLinearEquiv.refl ℝ ℝ, by ext; simp [kantDeriv]⟩
  (by simp [kantDeriv]) (by simp [kantDeriv]; norm_num) zero_le_one (by norm_num)
  (subset_univ _)
  (fun x _ ↦ by
    have := ((hasDerivAt_pow 2 x).div_const 2 |>.sub_const (1 / 4)).hasFDerivAt.hasFDerivWithinAt
      (s := univ)
    convert this using 1
    ext; simp [kantDeriv])
  (fun x _ y _ ↦ by simp [kantDeriv, ← sub_smul, norm_smul])

/-! ### `RadiiPolynomial` -/

/-- `√2` by the radii polynomial approach: `f x = x² - 2` near `x₀ = 3/2` with `a = 1/3`,
`r = 1/10`, `Y = 1/12`, `Z = 1/15`. -/
example := existsUnique_eq_zero_of_radii_polynomial_real (f := fun x ↦ x ^ 2 - 2)
  (f' := fun x ↦ 2 * x) (x₀ := 3 / 2) (r := 1 / 10) (a := 1 / 3) (Y := 1 / 12) (Z := 1 / 15)
  (fun x _ ↦ by simpa using ((hasDerivAt_pow 2 x).sub_const 2).hasDerivWithinAt)
  (by norm_num [abs_of_pos])
  (fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hx
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith)
  (by norm_num) (by norm_num)

/-! ### `LeraySchauder` -/

section LeraySchauder

open Metric Function Bornology

/-- **Schaefer's theorem**: `cos` has a fixed point. -/
example : ∃ x, Real.cos x = x := by
  obtain ⟨x, hx⟩ := exists_isFixedPt_of_continuous_of_isBounded_setOf_eq_smul Real.continuous_cos
    (fun _ _ ↦ ⟨Icc (-1) 1, isCompact_Icc, fun x _ ↦ ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩⟩)
    ((isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset fun x ⟨t, ht, hx⟩ ↦ by
      rw [mem_closedBall, dist_zero_right, hx, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ht.1]
      nlinarith [Real.abs_cos_le_one x, ht.2, abs_nonneg (Real.cos x)])
  exact ⟨x, hx⟩

/-- **Schaefer's theorem** for the unbounded map `1 - x` on `ℝ` (bounded sets go to bounded, hence
compact, sets); the fixed point is `1/2`. -/
example : ∃ x : ℝ, IsFixedPt (fun x ↦ 1 - x) x :=
  exists_isFixedPt_of_continuous_of_isBounded_setOf_eq_smul (by fun_prop)
    (fun S hS ↦ by
      obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall 0).1 hS
      refine ⟨closedBall 1 r, isCompact_closedBall _ _, fun x hx ↦ ?_⟩
      have := hr hx
      rw [mem_closedBall, Real.dist_eq, sub_zero] at this
      rw [mem_closedBall, Real.dist_eq, show 1 - x - 1 = -x by ring, abs_neg]
      exact this)
    ((isBounded_Icc (0 : ℝ) 1).subset fun x ⟨t, ht, hx⟩ ↦ by
      rw [smul_eq_mul] at hx
      have hx' : x = t / (1 + t) := by
        rw [eq_div_iff (by linarith [ht.1])]
        linear_combination hx
      rw [hx']
      constructor
      · exact div_nonneg ht.1.le (by linarith [ht.1])
      · rw [div_le_one (by linarith [ht.1])]
        linarith)

/-- The **Leray–Schauder alternative** on `[0, ∞)`: `1 / (1 + x)` has a fixed point there. -/
example : ∃ x ∈ Ici (0 : ℝ), 1 / (1 + x) = x := by
  obtain ⟨x, hx, hfx⟩ := exists_isFixedPt_of_isBounded_setOf_eq_smul (convex_Ici (0 : ℝ))
    (mem_Ici.2 le_rfl) (f := fun x ↦ 1 / (1 + x))
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun x (hx : 0 ≤ x) ↦ (show (0 : ℝ) < 1 + x by linarith).ne')
    (fun S hS _ ↦ ⟨Icc 0 1, isCompact_Icc, fun y hy ↦ mem_Ici.2 hy.1, fun x hx ↦ by
      have : (0 : ℝ) ≤ x := hS hx
      exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩⟩)
    ((isBounded_Icc (0 : ℝ) 1).subset fun x ⟨hx, t, ht, hxt⟩ ↦ by
      simp only [mem_Ici] at hx
      rw [smul_eq_mul] at hxt
      refine ⟨hx, ?_⟩
      rw [hxt]
      have : 1 / (1 + x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith [ht.1, ht.2, show 0 ≤ 1 / (1 + x) by positivity])
  exact ⟨x, hx, hfx⟩

/-- **Rothe's condition** with the absolute value: `(1 - x) / 2` has a fixed point in `[-1, 1]`
(it is `1/3`). -/
example : ∃ x ∈ univ ∩ closure (univ ∩ ball (0 : ℝ) 1), IsFixedPt (fun x ↦ (1 - x) / 2) x := by
  have hD : univ ∩ closure (univ ∩ ball (0 : ℝ) 1) ⊆ Icc (-1) 1 := fun x hx ↦ by
    have := closure_ball_subset_closedBall (by simpa using hx.2)
    rwa [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
  refine exists_isFixedPt_of_forall_apply_le (L := Icc 0 1) convex_univ isOpen_ball
    ⟨mem_univ _, mem_ball_self one_pos⟩ (by fun_prop) isCompact_Icc (subset_univ _)
    (fun x hx ↦ ?_) (p := fun x ↦ |x|) abs_nonneg (fun x ↦ abs_eq_zero.1)
    (fun t ht x ↦ by rw [smul_eq_mul, abs_mul, abs_of_pos ht]) fun x _ hxO ↦ ?_
  · obtain ⟨h1, h2⟩ := hD hx
    exact ⟨by linarith, by linarith⟩
  · rw [mem_ball, Real.dist_eq, sub_zero, not_lt] at hxO
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_sub (1 : ℝ) x, abs_one (α := ℝ)]

/-- **Altman's condition** and the nonlinear alternative in the convex set `C = [0, ∞) ≠ ℝ`, with
`U = [0, 1)`: `(1 + x) / 3` has a fixed point in `[0, 1]` (it is `1/2`). -/
example : ∃ x ∈ Ici (0 : ℝ) ∩ closure (Ici 0 ∩ ball 0 1), IsFixedPt (fun x ↦ (1 + x) / 3) x := by
  have hD : Ici (0 : ℝ) ∩ closure (Ici 0 ∩ ball 0 1) ⊆ Icc 0 1 := fun x hx ↦ by
    have := closure_ball_subset_closedBall (closure_mono inter_subset_right hx.2)
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
    exact ⟨hx.1, this.2⟩
  refine exists_isFixedPt_of_forall_sq_le (L := Icc 0 1) (convex_Ici 0) isOpen_ball
    ⟨mem_Ici.2 le_rfl, mem_ball_self one_pos⟩ (by fun_prop) isCompact_Icc
    (fun y hy ↦ mem_Ici.2 hy.1) (fun x hx ↦ ?_) (p := fun x ↦ |x|) (fun x ↦ abs_eq_zero.1)
    (fun t ht x ↦ by rw [smul_eq_mul, abs_mul, abs_of_pos ht]) fun x hx hxO ↦ ?_
  · obtain ⟨h1, h2⟩ := hD hx
    exact ⟨by linarith, by linarith⟩
  · rw [mem_ball, Real.dist_eq, sub_zero, not_lt] at hxO
    have h0 : (0 : ℝ) ≤ x := hx.1
    rw [abs_of_nonneg h0] at hxO
    simp only [sq_abs]
    nlinarith

/-- The **nonlinear alternative** on `closedBall 0 1` for the constant `2`, where the second
alternative holds (`1 = (1/2) • 2`). -/
example : (∃ x ∈ closedBall (0 : ℝ) 1, IsFixedPt (fun _ ↦ (2 : ℝ)) x) ∨
    ∃ x : ℝ, ‖x‖ = 1 ∧ ∃ t ∈ Ioo (0 : ℝ) 1, x = t • (fun _ ↦ (2 : ℝ)) x :=
  exists_isFixedPt_or_exists_norm_eq_smul one_pos continuousOn_const (isCompact_singleton (x := 2))
    fun _ _ ↦ rfl

/-- [Granas–Dugundji, Theorem (6.5.6)][GranasDugundji2003] for `f x = x / 2 + 1` (quasinorm
`1/2`) and `μ = 1`: `y = x - f x` is solvable for every `y`. -/
example (y : ℝ) : ∃ x : ℝ, y = x - (1 : ℝ) • (x / 2 + 1) :=
  exists_eq_sub_smul_of_forall_norm_le (f := fun x : ℝ ↦ x / 2 + 1) (by fun_prop)
    (fun S hS ↦ by
      obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall 0).1 hS
      refine ⟨closedBall 1 r, isCompact_closedBall _ _, fun x hx ↦ ?_⟩
      have := hr hx
      rw [mem_closedBall, Real.dist_eq, sub_zero] at this
      rw [mem_closedBall, Real.dist_eq, show x / 2 + 1 - 1 = x / 2 by ring, abs_div, abs_two]
      linarith [abs_nonneg x])
    (q := 1 / 2) (fun c hc ↦ ⟨1 / (c - 1 / 2), fun x hx ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at *
      rw [div_le_iff₀ (by linarith)] at hx
      have := abs_add_le (x / 2) 1
      rw [abs_div, abs_two, abs_one] at this
      nlinarith⟩)
    (by norm_num) y

end LeraySchauder

/-! ### `LimitingSubdifferential` -/

/-- `-|x|`, a nonconvex function with `∂̂ = ∅` and `∂_L = {-1, 1}` at `0`. -/
abbrev negAbs : ℝ → EReal := fun y ↦ ((-|y| : ℝ) : EReal)

/-- `-|x|` is continuous. -/
theorem negAbs_continuous : Continuous negAbs :=
  continuous_coe_real_ereal.comp continuous_abs.neg

/-- The gradient of `-|x|` is `-1` at `x > 0`. -/
theorem negAbs_hasGradientAt_pos {t : ℝ} (ht : 0 < t) :
    HasGradientAt (fun y : ℝ ↦ -|y|) (-1) t :=
  HasDerivAt.hasGradientAt' (g := fun y : ℝ ↦ -|y|) (hasDerivAt_abs_pos ht).neg

/-- The gradient of `-|x|` is `1` at `x < 0`. -/
theorem negAbs_hasGradientAt_neg {t : ℝ} (ht : t < 0) :
    HasGradientAt (fun y : ℝ ↦ -|y|) 1 t := by
  have h : HasDerivAt (fun y : ℝ ↦ -|y|) (-(-1)) t := (hasDerivAt_abs_neg ht).neg
  rw [neg_neg] at h
  exact h.hasGradientAt'

/-- The inner product on `ℝ` is the product. -/
theorem inner_real (a b : ℝ) : inner ℝ a b = a * b := by simp [RCLike.inner_apply, mul_comm]

/-- `∂̂(-|·|) 0 = ∅`: no Fréchet subgradient at the kink. -/
theorem frechetSubdifferential_negAbs_zero : frechetSubdifferential negAbs 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun u hu ↦ ?_
  rw [mem_frechetSubdifferential, hasFrechetSubgradientAt_coe_iff] at hu
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hu (1 / 2) (by norm_num))
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have h1 := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ2]; linarith)
  have h2 := hball (y := -(δ / 2))
    (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ2]; linarith)
  simp only [abs_zero, neg_zero, sub_zero, zero_add, Real.norm_eq_abs, abs_neg,
    abs_of_pos hδ2, inner_real] at h1 h2
  nlinarith

open Topology in
/-- `∂_L(-|·|) 0 = {-1, 1}`: the limits of the gradients `∓1` on both sides. -/
theorem limitingSubdifferential_negAbs_zero : limitingSubdifferential negAbs 0 = {-1, 1} := by
  ext u
  constructor
  · rintro ⟨-, -, xs, us, -, -, hus, hlim⟩
    have hmem : ∀ k, us k ∈ ({-1, 1} : Set ℝ) := by
      intro k
      have hk : us k ∈ frechetSubdifferential (fun y : ℝ ↦ ((-|y| : ℝ) : EReal)) (xs k) := hus k
      rcases lt_trichotomy (xs k) 0 with h | h | h
      · rw [frechetSubdifferential_coe_of_hasGradientAt (negAbs_hasGradientAt_neg h)] at hk
        exact Or.inr hk
      · rw [h, frechetSubdifferential_negAbs_zero] at hk
        exact absurd hk (notMem_empty _)
      · rw [frechetSubdifferential_coe_of_hasGradientAt (negAbs_hasGradientAt_pos h)] at hk
        exact Or.inl hk
    exact (toFinite _).isClosed.mem_of_tendsto hlim (Eventually.of_forall hmem)
  · rintro (rfl | rfl)
    · refine mem_limitingSubdifferential_of_tendsto_of_frechet (l := 𝓝[>] (0 : ℝ)) (xs := id)
        (us := fun _ ↦ -1) (EReal.coe_lt_top _) (EReal.bot_lt_coe _) nhdsWithin_le_nhds
        ((negAbs_continuous.tendsto 0).mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact HasGradientAt.hasFrechetSubgradientAt (negAbs_hasGradientAt_pos ht)
    · refine mem_limitingSubdifferential_of_tendsto_of_frechet (l := 𝓝[<] (0 : ℝ)) (xs := id)
        (us := fun _ ↦ 1) (EReal.coe_lt_top _) (EReal.bot_lt_coe _) nhdsWithin_le_nhds
        ((negAbs_continuous.tendsto 0).mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact HasGradientAt.hasFrechetSubgradientAt (negAbs_hasGradientAt_neg ht)

/-- `|x|` as an `EReal`-valued function. -/
abbrev absE : ℝ → EReal := fun y ↦ ((|y| : ℝ) : EReal)

/-- `|x|` is continuous. -/
theorem absE_continuous : Continuous absE := continuous_coe_real_ereal.comp continuous_abs

/-- `∂_L |·| 0 = [-1, 1]`, through the convex case. -/
theorem limitingSubdifferential_absE_zero : limitingSubdifferential absE 0 = Icc (-1) 1 := by
  have h : ConvexOn ℝ univ (fun x : ℝ ↦ ‖x‖) := convexOn_norm convex_univ
  have hconv : ConvexFun absE := convexFun_coe_iff.2 (by simpa only [Real.norm_eq_abs] using h)
  rw [hconv.limitingSubdifferential_eq]
  ext u
  rw [mem_subdifferential, hasSubgradientAt_coe_iff, mem_Icc]
  simp only [abs_zero, sub_zero, zero_add, inner_real]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    norm_num at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ y
    calc y * u ≤ |y * u| := le_abs_self _
      _ = |u| * |y| := by rw [abs_mul, mul_comm]
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right (abs_le.2 ⟨h1, h2⟩) (abs_nonneg _)
      _ = |y| := one_mul _

/-- `0` is a critical point of `|x|`, by Fermat's rule. -/
example : IsCriticalPoint absE 0 :=
  IsLocalMin.isCriticalPoint (Eventually.of_forall fun y ↦ by simp) (EReal.coe_lt_top _)
    (EReal.bot_lt_coe _)

/-- `-|x|` is `1`-Lipschitz. -/
theorem negAbs_lipschitz : LipschitzWith 1 fun y : ℝ ↦ -|y| :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using abs_abs_sub_abs_le_abs_sub y x

/-- Clarke's generalized gradient of `-|x|` at `0` is `conv {-1, 1}`. -/
example : clarkeSubdifferential (fun y : ℝ ↦ -|y|) 0 = convexHull ℝ {-1, 1} := by
  rw [clarkeSubdifferential_eq_convexHull_limitingSubdifferential univ_mem
    negAbs_lipschitz.lipschitzOnWith, limitingSubdifferential_negAbs_zero]

/-- The sum rule with the smooth function `x²`: `∂_L(-|x| + x²) 0 = {-1, 1}`. -/
example : limitingSubdifferential (fun y ↦ negAbs y + ((y ^ 2 : ℝ) : EReal)) 0 = {-1, 1} := by
  rw [limitingSubdifferential_add_coe_of_hasGradientAt negAbs
    (Eventually.of_forall sq_hasGradientAt) (continuous_const.mul continuous_id).continuousAt,
    limitingSubdifferential_negAbs_zero]
  simp

/-- A separable sum on `ℝ × ℝ` with the `L²` norm: `∂_L(-|x| + |y|) (0, 0) = {-1, 1} × [-1, 1]`. -/
example (w : WithLp 2 (ℝ × ℝ)) :
    w ∈ limitingSubdifferential (fun z : WithLp 2 (ℝ × ℝ) ↦ negAbs z.fst + absE z.snd) 0 ↔
      w.fst ∈ ({-1, 1} : Set ℝ) ∧ w.snd ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_limitingSubdifferential_prod_iff (negAbs_continuous.lowerSemicontinuous _)
    (absE_continuous.lowerSemicontinuous _)]
  simp [limitingSubdifferential_negAbs_zero, limitingSubdifferential_absE_zero]

/-- `-|x| ≥ -1 - x² / 4`. -/
theorem negAbs_ge (y : ℝ) : ((-1 - 1 / 4 * ‖y‖ ^ 2 : ℝ) : EReal) ≤ negAbs y := by
  rw [EReal.coe_le_coe_iff, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|y| / 2 - 1), sq_abs y]

/-- The proximal points of `-|x|` at `0` are `-1` and `1`. -/
theorem setOf_isProxAt_negAbs : {p | IsProxAt negAbs p 0} = {-1, 1} := by
  ext p
  simp only [mem_ofPred_eq, IsProxAt, sub_zero, Real.norm_eq_abs, sq_abs, ← EReal.coe_add,
    EReal.coe_le_coe_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    have h1 := h 1
    norm_num at h1
    have : |p| = 1 := by nlinarith [sq_abs p, abs_nonneg p, sq_nonneg (|p| - 1)]
    rcases (abs_eq zero_le_one).1 this with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (rfl | rfl) y <;> norm_num <;> nlinarith [sq_abs y, sq_nonneg (|y| - 1)]

/-- The proximal points of `γ (-|x|)` exist and form a compact set (`γ = 1/2`, `b = 1/4`). -/
example : (∃ p, IsProxAt (fun y ↦ ((1 / 2 : ℝ) : EReal) * negAbs y) p 0) ∧
    IsCompact {p | IsProxAt (fun y ↦ ((1 / 2 : ℝ) : EReal) * negAbs y) p 0} :=
  ⟨LowerSemicontinuous.exists_isProxAt_const_mul negAbs_continuous.lowerSemicontinuous
      ⟨0, EReal.coe_lt_top _⟩ negAbs_ge (by norm_num) (by norm_num) 0,
    LowerSemicontinuous.isCompact_setOf_isProxAt_const_mul negAbs_continuous.lowerSemicontinuous
      ⟨0, EReal.coe_lt_top _⟩ negAbs_ge (by norm_num) (by norm_num) 0⟩

/-- With `γ = 1` (`2 γ b = 1/2 < 1`), the set of proximal points `{-1, 1}` of `-|x|` at `0` is
nonempty and compact by the general theorem, and `0 - 1 ∈ ∂̂(-|·|) 1` at the proximal point `1`. -/
example : IsCompact {p | IsProxAt negAbs p 0} ∧
    HasFrechetSubgradientAt negAbs (0 - 1) 1 :=
  ⟨LowerSemicontinuous.isCompact_setOf_isProxAt negAbs_continuous.lowerSemicontinuous
      ⟨0, EReal.coe_lt_top _⟩
      negAbs_ge (by norm_num) 0,
    IsProxAt.hasFrechetSubgradientAt ⟨0, EReal.coe_lt_top _⟩ (EReal.bot_lt_coe _)
      (show (1 : ℝ) ∈ {p | IsProxAt negAbs p 0} by simp [setOf_isProxAt_negAbs])⟩

/-- The proximal points of `γ (-|x|)` satisfy `(x - p) / γ ∈ ∂̂(-|·|) p`. -/
example (p : ℝ) (h : IsProxAt (fun y ↦ ((1 / 2 : ℝ) : EReal) * negAbs y) p 0) :
    HasFrechetSubgradientAt negAbs ((1 / 2 : ℝ)⁻¹ • (0 - p)) p :=
  h.hasFrechetSubgradientAt_const_mul ⟨0, EReal.coe_lt_top _⟩ (EReal.bot_lt_coe _) (by norm_num)

/-- `∂_L(-|·|) 0` is compact, as for every function Lipschitz near the point. -/
example : IsCompact (limitingSubdifferential negAbs 0) :=
  isCompact_limitingSubdifferential univ_mem negAbs_lipschitz.lipschitzOnWith

/-- A separable sum with the coupling term `‖z‖²` (BST's `Ψ = f + g + H`), at `0`, where
`∇‖·‖² = 0`. -/
example (w : WithLp 2 (ℝ × ℝ)) :
    w ∈ limitingSubdifferential
        (fun z : WithLp 2 (ℝ × ℝ) ↦ negAbs z.fst + absE z.snd + ((‖z‖ ^ 2 : ℝ) : EReal)) 0 ↔
      w.fst ∈ ({-1, 1} : Set ℝ) ∧ w.snd ∈ Icc (-1 : ℝ) 1 := by
  have hΦ : ContDiffAt ℝ 1 (fun z : WithLp 2 (ℝ × ℝ) ↦ ‖z‖ ^ 2) 0 :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hg : gradient (fun z : WithLp 2 (ℝ × ℝ) ↦ ‖z‖ ^ 2) 0 = 0 := by
    rw [((hasStrictFDerivAt_norm_sq (0 : WithLp 2 (ℝ × ℝ))).hasFDerivAt.hasGradientAt).gradient]
    simp
  rw [mem_limitingSubdifferential_prod_add_iff (negAbs_continuous.lowerSemicontinuous _)
    (absE_continuous.lowerSemicontinuous _) hΦ, hg]
  simp [limitingSubdifferential_negAbs_zero, limitingSubdifferential_absE_zero]

/-! ### `KurdykaLojasiewicz` -/

/-- `‖x‖² / 2` on `ℝ`, with Łojasiewicz exponent `1/2` at `0`. -/
abbrev halfSq : ℝ → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)

/-- `‖x‖² / 2 = x² / 2` on `ℝ`. -/
theorem halfSq_eq (y : ℝ) : ‖y‖ ^ 2 / 2 = y ^ 2 / 2 := by rw [Real.norm_eq_abs, sq_abs]

/-- `|x|` is a KL function (Łojasiewicz exponent `0` at `0`). -/
theorem isKLFunction_absE : IsKLFunction absE := by
  have h := isKLFunction_norm (H := ℝ)
  simp only [Real.norm_eq_abs] at h
  exact h

/-- `|x|` has the KL property at its critical point `0`. -/
example : HasKLPropertyAt absE 0 :=
  isKLFunction_absE 0 ⟨0, by rw [limitingSubdifferential_absE_zero]; norm_num⟩

/-- The uniformized KL property for `|x|` on the compact set `{0}`. -/
example : ∃ ε > 0, ∃ η > 0, ∃ φ : ℝ → ℝ, IsDesingularizing η φ ∧
    ∀ x ∈ Metric.thickening ε {(0 : ℝ)}, ((0 : ℝ) : EReal) < absE x →
      absE x < ((0 : ℝ) : EReal) + η →
        ∀ u ∈ limitingSubdifferential absE x, 1 ≤ deriv φ ((absE x).toReal - 0) * ‖u‖ :=
  IsCompact.exists_isDesingularizing_of_hasKLPropertyAt isCompact_singleton
    (fun x hx ↦ by rw [mem_singleton_iff.1 hx]; simp)
    (fun x hx ↦ by
      rw [mem_singleton_iff.1 hx]
      exact isKLFunction_absE 0 ⟨0, by rw [limitingSubdifferential_absE_zero]; norm_num⟩)

/-- `‖x‖² / 2 = x² / 2` as `EReal`-valued function. -/
theorem halfSq_apply (y : ℝ) : halfSq y = ((y ^ 2 / 2 : ℝ) : EReal) := by
  show ((‖y‖ ^ 2 / 2 : ℝ) : EReal) = _
  rw [halfSq_eq]

/-- `0` is a critical point of `‖x‖² / 2`, by Fermat's rule. -/
theorem isCriticalPoint_halfSq_zero : IsCriticalPoint halfSq 0 :=
  IsLocalMin.isCriticalPoint (Eventually.of_forall fun y ↦ by
      rw [halfSq_apply, halfSq_apply, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg y])
    (EReal.coe_lt_top _) (EReal.bot_lt_coe _)

/-- The gradient of `‖x‖² / 2` on `ℝ` is `x`, so `x ∈ ∂_L halfSq x`. -/
theorem mem_limitingSubdifferential_halfSq (y : ℝ) : y ∈ limitingSubdifferential halfSq y := by
  have h : HasDerivAt (fun y : ℝ ↦ ‖y‖ ^ 2 / 2) y y := by
    simp only [halfSq_eq]
    simpa using (hasDerivAt_pow 2 y).div_const 2
  exact (HasGradientAt.hasFrechetSubgradientAt h.hasGradientAt').mem_limitingSubdifferential

/-- `2⁻⁽ᵏ⁺¹⁾ = 2⁻ᵏ / 2`. -/
theorem half_pow_succ (k : ℕ) : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2 := by ring

/-- The proximal point of `‖x‖² / 2` (`γ = 1`) at `t` is `t / 2`, so the proximal point method
from `1` has the iterates `2⁻ᵏ`. -/
theorem isProxAt_halfSq (k : ℕ) :
    IsProxAt (fun y ↦ ((1 : ℝ) : EReal) * halfSq y) ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) := by
  intro y
  simp only [EReal.coe_one, one_mul, halfSq_apply, Real.norm_eq_abs, sq_abs, ← EReal.coe_add,
    EReal.coe_le_coe_iff, half_pow_succ]
  nlinarith [sq_nonneg (y - (1 / 2 : ℝ) ^ k / 2)]

/-- The iterates `2⁻ᵏ` converge to `0`. -/
theorem tendsto_half_pow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The abstract convergence theorem of Attouch–Bolte–Svaiter for `‖x‖² / 2` and the iterates
`2⁻ᵏ`, with `a = b = 1`: sufficient decrease, relative error with `w = x (k + 1)`, continuity. -/
example : Summable (fun k : ℕ ↦ ‖(1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k‖) ∧
    Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) ∧ IsCriticalPoint halfSq 0 := by
  have hKL : HasKLPropertyAt halfSq 0 := isKLFunction_norm_sq 0 ⟨0, isCriticalPoint_halfSq_zero⟩
  have h1 : ∀ k : ℕ, halfSq ((1 / 2 : ℝ) ^ (k + 1)) +
      ((1 * ‖(1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k‖ ^ 2 : ℝ) : EReal) ≤
        halfSq ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    rw [halfSq_apply, halfSq_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs,
      sq_abs, half_pow_succ]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k)]
  have h2 : ∀ k : ℕ, ∃ w ∈ limitingSubdifferential halfSq ((1 / 2 : ℝ) ^ (k + 1)),
      ‖w‖ ≤ 1 * ‖(1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k‖ := fun k ↦
    ⟨_, mem_limitingSubdifferential_halfSq _, by
      rw [half_pow_succ, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        show (1 / 2 : ℝ) ^ k / 2 - (1 / 2) ^ k = -((1 / 2) ^ k / 2) by ring, abs_neg]⟩
  have hcont : Continuous halfSq := continuous_coe_real_ereal.comp (by fun_prop)
  have h3 : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto ((fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) ∘ ψ) atTop (nhds 0) ∧
      Tendsto (fun j ↦ halfSq ((1 / 2 : ℝ) ^ ψ j)) atTop (nhds (halfSq 0)) :=
    ⟨id, strictMono_id, tendsto_half_pow, (hcont.tendsto 0).comp tendsto_half_pow⟩
  exact ⟨hKL.summable_norm_sub_of_descent one_pos h1 h2 h3,
    hKL.tendsto_of_descent one_pos h1 h2 h3, hKL.isCriticalPoint_of_descent one_pos h1 h2 h3⟩

/-- The proximal point method for the KL function `‖x‖² / 2` with `γ = 1` from `1`: bounded
iterates `2⁻ᵏ` converge to a critical point, through `IsKLFunction.exists_tendsto_of_descent`. -/
example : ∃ z, IsCriticalPoint halfSq z ∧
    Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds z) ∧
    Summable fun k : ℕ ↦ ‖(1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k‖ :=
  proximalPoint_exists_tendsto_of_isKLFunction (γ := fun _ ↦ 1) (γ₀ := 1) (γ₁ := 1)
    isKLFunction_norm_sq (Continuous.lowerSemicontinuous_coe (by fun_prop))
    (fun _ ↦ EReal.bot_lt_coe _) ⟨0, EReal.coe_lt_top _⟩ one_pos (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    isProxAt_halfSq
    ((Metric.isBounded_Icc (0 : ℝ) 1).subset (range_subset_iff.2 fun k ↦
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩))

/-- The same method through the KL property at the cluster point `0`. -/
example : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
  (proximalPoint_tendsto_of_hasKLPropertyAt (γ := fun _ ↦ 1) (γ₀ := 1) (γ₁ := 1)
    (isKLFunction_norm_sq 0 ⟨0, isCriticalPoint_halfSq_zero⟩)
    (Continuous.lowerSemicontinuous_coe (by fun_prop)) one_pos
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) isProxAt_halfSq strictMono_id tendsto_half_pow).2.1

/-- A staircase without the KL property at its minimizer `0` (Attouch–Bolte–Svaiter, Remark 2.5
(d)): `f x = 1 / ⌊1 / |x|⌋` is `1 / n` on `1 / (n + 1) < |x| ≤ 1 / n` and `f 0 = 0`. -/
abbrev stair : ℝ → EReal := fun y ↦ ((1 / (⌊1 / |y|⌋ : ℝ) : ℝ) : EReal)

/-- The staircase is constant `1 / n` near `2 / (2 n + 1)`. -/
theorem stair_eventually_eq (n : ℕ) :
    ∀ᶠ y in nhds (2 / (2 * n + 1) : ℝ), stair y = ((1 / n : ℝ) : EReal) := by
  have hp : (0 : ℝ) < 2 / (2 * n + 1) := by positivity
  have hc : ContinuousAt (fun y : ℝ ↦ 1 / |y|) (2 / (2 * n + 1)) :=
    continuousAt_const.div continuous_abs.continuousAt (abs_pos.2 hp.ne').ne'
  have hval : 1 / |(2 / (2 * n + 1) : ℝ)| = n + 1 / 2 := by
    rw [abs_of_pos hp]
    field_simp
  have hmem : Ioo (n : ℝ) (n + 1) ∈ nhds (1 / |(2 / (2 * n + 1) : ℝ)|) := by
    rw [hval]
    exact Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hc.preimage_mem_nhds hmem] with y hy
  have hfl : ⌊1 / |y|⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨hy.1.le, hy.2⟩
  simp only [stair, hfl, Int.cast_natCast]

/-- `0` is a critical point of the staircase, which has the critical values `1 / n → 0` nearby,
so it does not have the KL property at `0`. -/
example : ¬HasKLPropertyAt stair 0 := by
  rintro ⟨-, η, hη, φ, -, hev⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ hη)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set p : ℝ := 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
  have hp : 0 < p := by positivity
  have hp1 : p < 1 / (n + 1) := by
    rw [div_lt_div_iff₀ (by positivity) hn1]
    push_cast
    linarith
  have hev' := stair_eventually_eq (n + 1)
  have hsp : stair p = ((1 / (n + 1) : ℝ) : EReal) := by
    rw [hev'.self_of_nhds]
    push_cast
    rfl
  have hcrit : IsCriticalPoint stair p := by
    refine IsLocalMin.isCriticalPoint ?_
      (by rw [mem_effectiveDomain, hsp]; exact EReal.coe_lt_top _)
      (by rw [hsp]; exact EReal.bot_lt_coe _)
    filter_upwards [hev'] with y hy
    rw [hy, hev'.self_of_nhds]
  have hs0 : stair 0 = ((0 : ℝ) : EReal) := by simp [stair]
  have hdist : dist p 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp]
    exact hp1.trans (hn.trans_le (min_le_left _ _))
  have h := hball hdist (by rw [hs0, hsp]; exact EReal.coe_lt_coe_iff.2 (by positivity))
    (by
      rw [hs0, hsp, ← EReal.coe_add, EReal.coe_lt_coe_iff, zero_add]
      exact hn.trans_le (min_le_right _ _)) 0 hcrit
  simp only [norm_zero, mul_zero] at h
  exact absurd h (by norm_num)

/-! ### `LinearProgramming` -/

/-- Minimize `x₀ + 2 x₁` over `x ≥ 0`, `x₀ + x₁ = 1`. -/
example := exists_lp_strong_duality !![(1 : ℝ), 1] ![1] ![1, 2]
  ⟨![1, 0], fun i ↦ by fin_cases i <;> simp,
    by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]⟩
  ⟨0, by
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    simp only [dotProduct, Fin.sum_univ_two]
    have := hx 0; have := hx 1; simp_all; linarith⟩

/-! ### `LipschitzCertificate`, `NonsmoothBackprop`, `ProxActivation` -/

/-- A ReLU network on `ℝ²` with the weight matrix `[[1, -1], [2, 1/2]]` in every layer. -/
abbrev reluW : ∀ k : ℕ, Matrix ((fun _ ↦ Fin 2) (k + 1)) ((fun _ ↦ Fin 2) k) ℝ :=
  fun _ ↦ !![1, -1; 2, 1 / 2]

/-- ReLU on `ℝ²` is a proximity operator (`ConvexAnalysis.isProxActivation_relu`,
`ConvexAnalysis.IsProx.euclideanSpace`). -/
theorem relu_isProx : IsProx (separableActivation (ι := Fin 2) fun _ t ↦ max t 0) :=
  IsProx.euclideanSpace fun _ ↦ isProxActivation_relu.isProx

/-- The Lipschitz certificate of the ReLU network. -/
example (n : ℕ) :=
  norm_layeredNetwork_sub_le_of_isProx (H := fun _ ↦ EuclideanSpace ℝ (Fin 2))
    (W := matrixWeight reluW) (b := 0) (R := fun _ ↦ separableActivation fun _ t ↦ max t 0) n
    fun _ _ ↦ relu_isProx

/-- The ReLU network is differentiable almost everywhere, with the derivative computed by
backpropagation. -/
example (n : ℕ) :=
  ae_forall_hasFDerivAt_layeredNetwork_relu (ι := fun _ ↦ Fin 2) (W := matrixWeight reluW) (b := 0)
    MeasureTheory.volume n

/-! ### `MaxRule` -/

/-- The subdifferential of `max x (-x)` at `0`. -/
example := subdifferential_iSup_of_finiteDimensional (x := (0 : ℝ))
  (f := ![fun y ↦ ((y : ℝ) : EReal), fun y ↦ ((-y : ℝ) : EReal)])
  (fun i _ ↦ by
    fin_cases i
    · exact convexFun_coe_iff.2 (convexOn_id convex_univ)
    · exact convexFun_coe_iff.2 (concaveOn_id convex_univ).neg)
  (fun i ↦ by
    fin_cases i
    · exact continuous_coe_real_ereal.continuousAt.upperSemicontinuousAt
    · exact (continuous_coe_real_ereal.comp continuous_neg).continuousAt.upperSemicontinuousAt)

/-! ### `Minty`, `MonotoneOperator`, `MonotoneSum`, `MoreauEnvelope` -/

/-- The resolvent of `∂ι_[0,1]` is firmly nonexpansive. -/
example := ι01_maximalMonotone.isFirmlyNonexpansive_resolventMap

/-- The continuous monotone map `x ↦ 2 x` is maximally monotone. -/
example := IsMonotoneOp.isMaximalMonotone_of_continuous (B := fun x : ℝ ↦ 2 * x)
  (isMonotoneOp_singleton_iff.2 fun x y ↦ by simp; nlinarith [sq_nonneg (x - y)]) (by fun_prop)

/-- Rockafellar's sum theorem for `∂ι_[0,1] + ∂(x²)`. -/
example := IsMaximalMonotone.add ι01_maximalMonotone
  ((convexFun_coe_iff.2 sq_convex).isMaximalMonotone_subdifferential
    (Continuous.lowerSemicontinuous_coe (continuous_pow 2))
    (isProper_coe _))
  fun z ↦ ⟨1, one_pos, 0, ⟨0, ι01_hasSubgradientAt⟩, -z,
    ⟨_, hasSubgradientAt_coe_of_hasGradientAt sq_convex (sq_hasGradientAt _)⟩, by simp⟩

/-- Rockafellar's sum theorem for `∂ι_[0,1] + ∂(x²)` under `0 ∈ sri (dom A - dom B)`. -/
example := IsMaximalMonotone.add_of_zero_mem_strongRelativeInterior ι01_maximalMonotone
  ((convexFun_coe_iff.2 sq_convex).isMaximalMonotone_subdifferential
    (Continuous.lowerSemicontinuous_coe (continuous_pow 2))
    (isProper_coe _)) <| by
  have h : {x | (subdifferential ι01 x).Nonempty} -
      {x | (subdifferential (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) x).Nonempty} = univ :=
    eq_univ_of_forall fun z ↦ ⟨0, ⟨0, ι01_hasSubgradientAt⟩, -z,
      ⟨_, hasSubgradientAt_coe_of_hasGradientAt sq_convex (sq_hasGradientAt _)⟩, by simp⟩
  rw [h]
  exact zero_mem_strongRelativeInterior_of_mem_interior (by simp)

/-- The gradient of the Moreau envelope of `ι_[0,1]` is `1`-Lipschitz. -/
example := ι01_convex.lipschitzWith_gradient_moreauEnvelope ι01_lsc ι01_proper one_pos

/-! ### `Nash` -/

/-- Matching pennies: player `0` wins if the coins agree. -/
def pennies (i : Fin 2) (s : Fin 2 → Bool) : ℝ :=
  if (s 0 == s 1) = (i == 0) then 1 else -1

/-- A mixed strategy gives some pure strategy a positive weight. -/
theorem exists_pos_weight (w : Convexity.StdSimplex ℝ Bool) : ∃ a, 0 < w.weights a := by
  obtain ⟨a, ha⟩ : w.weights.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have := w.total
    simp [Finsupp.sum, h] at this
  exact ⟨a, lt_of_le_of_ne (w.nonneg a) (Ne.symm (Finsupp.mem_support_iff.1 ha))⟩

/-- A Nash equilibrium of matching pennies, from
`ConvexAnalysis.exists_isNashEquilibrium_stdSimplex`; a pure strategy in its support is a best
response. -/
example :=
  (exists_isNashEquilibrium_stdSimplex pennies).choose_spec.expectedPayoff_update_single_eq
    pennies (i := 0) (exists_pos_weight _).choose_spec

/-! ### `NonlinearProgramming` -/

section NonlinearProgramming

open scoped InnerProductSpace Topology

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The first coordinate on `ℝ²`. -/
abbrev p₀ : StrongDual ℝ ℝ² := EuclideanSpace.proj 0

/-- The second coordinate on `ℝ²`. -/
abbrev p₁ : StrongDual ℝ ℝ² := EuclideanSpace.proj 1

/-- `‖y‖² = y₀² + y₁²` on `ℝ²`. -/
theorem norm_sq_eq_p (y : ℝ²) : ‖y‖ ^ 2 = p₀ y ^ 2 + p₁ y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- A gradient on `ℝ²` from a derivative given in coordinates. -/
theorem gradient_eq_of_hasFDerivAt₂ {g : ℝ² → ℝ} {L : StrongDual ℝ ℝ²} {y : ℝ²}
    (hg : HasFDerivAt g L y) {a b : ℝ} (hL : ∀ z, L z = a * p₀ z + b * p₁ z) :
    gradient g y = !₂[a, b] := by
  have hdual : InnerProductSpace.toDual ℝ ℝ² !₂[a, b] = L := by
    ext z
    rw [InnerProductSpace.toDual_apply_apply, hL, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    ring
  exact (hasGradientAt_iff_hasFDerivAt.2 (hdual ▸ hg)).gradient

/-- The quadratic function `y ↦ A y y + ℓ y + κ` has the derivative `A y + Aᵀ y + ℓ`. -/
theorem hasFDerivAt_quad (A : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (ℓ : StrongDual ℝ ℝ²) (κ : ℝ) (y : ℝ²) :
    HasFDerivAt (fun y ↦ A y y + ℓ y + κ) (A y + A.flip y + ℓ) y := by
  have := ((A.hasFDerivAt_of_bilinear (hasFDerivAt_id y) (hasFDerivAt_id y)).add
    ℓ.hasFDerivAt).add_const κ
  refine this.congr_fderiv ?_
  ext z
  simp

/-- The second derivative of `y ↦ A y y + ℓ y + κ` is `A + Aᵀ`. -/
theorem fderiv_fderiv_quad (A : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (ℓ : StrongDual ℝ ℝ²) (κ : ℝ) (x : ℝ²) :
    fderiv ℝ (fderiv ℝ fun y ↦ A y y + ℓ y + κ) x = A + A.flip := by
  have : fderiv ℝ (fun y ↦ A y y + ℓ y + κ) = fun y ↦ (A + A.flip) y + ℓ :=
    funext fun y ↦ (hasFDerivAt_quad A ℓ κ y).fderiv
  rw [this]
  exact ((A + A.flip).hasFDerivAt.add_const ℓ).fderiv

/-- Quadratic functions are smooth. -/
theorem contDiff_quad (A : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) (ℓ : StrongDual ℝ ℝ²) (κ : ℝ) :
    ContDiff ℝ 2 fun y ↦ A y y + ℓ y + κ :=
  ((A.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)).add
    ℓ.contDiff).add contDiff_const

/-- A `C²` function is twice differentiable in the sense of the second-order theorems. -/
theorem nwTwice {g : ℝ² → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ²) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) ∧ DifferentiableAt ℝ (fderiv ℝ g) x :=
  ⟨.of_forall fun y ↦ hg.differentiable (by norm_num) y,
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x⟩

/-- The vector `(1, 1)`. -/
def nwOne : ℝ² := !₂[1, 1]

/-- `‖(1, 1)‖² = 2`. -/
theorem norm_nwOne_sq : ‖nwOne‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [nwOne, Fin.sum_univ_two]
  norm_num

/-- The circle constraint `‖y‖² - 2 = 0` of [NW, Example 12.1]. -/
def nwCircle : Fin 1 → ℝ² → ℝ := fun _ y ↦ ‖y‖ ^ 2 - 2

/-- The gradient of `y ↦ ⟪(1, 1), y⟫` is `(1, 1)`. -/
theorem gradient_inner_nwOne (y : ℝ²) : gradient (fun y ↦ ⟪nwOne, y⟫_ℝ) y = nwOne :=
  (hasGradientAt_of_forall_eq_inner_add (b := 0) (fun _ ↦ (add_zero _).symm) y).gradient

/-- The gradient of `‖y‖² - b` is `2 y`. -/
theorem gradient_norm_sq_sub (b : ℝ) (y : ℝ²) :
    gradient (fun y : ℝ² ↦ ‖y‖ ^ 2 - b) y = (2 : ℝ) • y := by
  have : HasGradientAt (fun y : ℝ² ↦ ‖y‖ ^ 2 - b) ((2 : ℝ) • y) y := by
    have hdual :
        InnerProductSpace.toDual ℝ ℝ² ((2 : ℝ) • y) = (2 : ℕ) • innerSL ℝ y := by
      ext z
      simp [InnerProductSpace.toDual_apply_apply]
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const b
  exact this.gradient

/-- The gradient of the circle constraint is `2 y`. -/
theorem gradient_nwCircle (i : Fin 1) (y : ℝ²) : gradient (nwCircle i) y = (2 : ℝ) • y :=
  gradient_norm_sq_sub 2 y

/-- `(-1, -1)` lies on the circle. -/
theorem nwCircle_mem : -nwOne ∈ feasibleSet univ nwCircle :=
  ⟨fun _ _ ↦ by simp [nwCircle, norm_neg, norm_nwOne_sq], fun i hi ↦ absurd (mem_univ i) hi⟩

/-- `(-1, -1)` minimizes `x₁ + x₂` on the circle: `x₁ + x₂ + 2 = ‖x + (1, 1)‖² / 2` there. -/
theorem nwCircle_isMinOn :
    IsMinOn (fun y ↦ ⟪nwOne, y⟫_ℝ) (feasibleSet univ nwCircle) (-nwOne) := by
  refine isMinOn_iff.2 fun y hy ↦ ?_
  have hy2 : ‖y‖ ^ 2 = 2 := by have := hy.1 0 (mem_univ 0); simp [nwCircle] at this; linarith
  have := norm_add_sq_real y nwOne
  rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_nwOne_sq, real_inner_comm]
  nlinarith [sq_nonneg ‖y + nwOne‖, norm_nwOne_sq]

/-- The constraint is smooth. -/
theorem nwCircle_contDiff (i : Fin 1) : ContDiff ℝ 2 (nwCircle i) :=
  contDiff_norm_sq ℝ |>.sub contDiff_const

/-- LICQ holds at `(-1, -1)`: the constraint gradient `(-2, -2)` is nonzero. -/
theorem nwCircle_licqAt : LICQAt univ nwCircle (-nwOne) := by
  refine (linearIndependent_subsingleton_index_iff _).2 fun i ↦ ?_
  rw [gradient_nwCircle]
  intro h
  have : ‖(2 : ℝ) • -nwOne‖ ^ 2 = 0 := by rw [h, norm_zero]; norm_num
  rw [norm_smul, mul_pow, norm_neg, norm_nwOne_sq] at this
  norm_num at this

/-- [NW, Example 12.1]: minimize `x₁ + x₂` on the circle `x₁² + x₂² = 2`, a nonconvex problem;
LICQ holds at the minimizer `(-1, -1)`, so it has a unique KKT multiplier. -/
example : ∃! lam, IsKKTPoint univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle (-nwOne) lam :=
  IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt nwCircle_isMinOn.isLocalMinOn nwCircle_mem
    (innerSL ℝ nwOne).differentiableAt nwCircle_licqAt
    (fun i _ ↦ (nwCircle_contDiff i).contDiffAt.hasStrictFDerivAt_fderiv (by norm_num))
    (fun i hi ↦ absurd (mem_univ i) hi) fun i hi ↦ absurd (Or.inl (mem_univ i)) hi

/-- The multiplier is `λ = -1/2`. -/
theorem nwCircle_isKKTPoint :
    IsKKTPoint univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle (-nwOne) fun _ ↦ -1 / 2 where
  mem_feasibleSet := nwCircle_mem
  gradient_eq := by
    rw [gradient_inner_nwOne]
    simp only [gradient_nwCircle, Finset.univ_unique, Finset.sum_singleton, smul_smul, smul_neg]
    norm_num
  nonneg i hi := absurd (mem_univ i) hi
  complementary i := by rw [nwCircle_mem.1 i (mem_univ i), mul_zero]

/-- The Hessian of the Lagrangian with `λ = -1/2` is the identity. -/
theorem nwCircle_hessian (w : ℝ²) :
    fderiv ℝ (fderiv ℝ (nlpLagrangian (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle fun _ ↦ -1 / 2)) (-nwOne)
      w w = ‖w‖ ^ 2 := by
  have hL : fderiv ℝ (nlpLagrangian (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle fun _ ↦ -1 / 2) =
      fun y ↦ innerSL ℝ nwOne + innerSL ℝ y := by
    funext y
    have h1 : HasFDerivAt (fun y ↦ ⟪nwOne, y⟫_ℝ) (innerSL ℝ nwOne) y :=
      (innerSL ℝ nwOne).hasFDerivAt
    have h2 : ∀ i, HasFDerivAt (nwCircle i) ((2 : ℕ) • innerSL ℝ y) y := fun i ↦
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 2
    rw [(hasFDerivAt_nlpLagrangian h1.differentiableAt fun i _ ↦ (h2 i).differentiableAt).fderiv,
      h1.fderiv]
    simp only [(h2 _).fderiv]
    ext z
    simp
    ring
  rw [hL, ((innerSL ℝ).hasFDerivAt.const_add (innerSL ℝ nwOne)).fderiv]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

/-- [NW, Example 12.1], second order: the Hessian of the Lagrangian is the identity, so
`(-1, -1)` is a strict local minimizer by the second-order sufficient conditions. -/
theorem nwCircle_eventually_lt : ∀ᶠ y in 𝓝[feasibleSet univ nwCircle \ {-nwOne}] (-nwOne),
    ⟪nwOne, -nwOne⟫_ℝ < ⟪nwOne, y⟫_ℝ :=
  nwCircle_isKKTPoint.eventually_lt
    (nwTwice (innerSL ℝ nwOne).contDiff _).1
    (nwTwice (innerSL ℝ nwOne).contDiff _).2
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).1)
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).2)
    fun w _ hw ↦ by rw [nwCircle_hessian]; positivity


/-- The second-order necessary conditions at `(-1, -1)`. -/
example (w : ℝ²) (hw : w ∈ criticalCone univ nwCircle (-nwOne) fun _ ↦ -1 / 2) :=
  IsLocalMinOn.fderiv_fderiv_nlpLagrangian_nonneg nwCircle_isMinOn.isLocalMinOn
    nwCircle_isKKTPoint nwCircle_licqAt (nwTwice (innerSL ℝ nwOne).contDiff _).1
    (nwTwice (innerSL ℝ nwOne).contDiff _).2
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).1)
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).2)
    (fun i hi ↦ absurd (Or.inl (mem_univ i)) hi) hw

/-! #### [NW, Example 12.9]: an indefinite Hessian, positive on the critical cone -/

/-- The objective `-0.1 (x₁ - 4)² + x₂²` of [NW, (12.72)]. -/
def nwF : ℝ² → ℝ := fun y ↦ -(1 / 10) * (p₀ y - 4) ^ 2 + p₁ y ^ 2

/-- The constraint `x₁² + x₂² - 1 ≥ 0` of [NW, (12.72)]. -/
def nwDisc : Fin 1 → ℝ² → ℝ := fun _ y ↦ ‖y‖ ^ 2 - 1

/-- The gradient of the disc constraint is `2 y`. -/
theorem gradient_nwDisc (i : Fin 1) (y : ℝ²) : gradient (nwDisc i) y = (2 : ℝ) • y :=
  gradient_norm_sq_sub 1 y

/-- The point `(1, 0)`. -/
def nwP : ℝ² := !₂[1, 0]

/-- The objective as a quadratic function, `-0.1 x₁² + 0.8 x₁ - 1.6 + x₂²`. -/
theorem nwF_eq : nwF = fun y ↦ ((-(1 / 10) : ℝ) • p₀.smulRight p₀ + p₁.smulRight p₁) y y +
    ((4 / 5 : ℝ) • p₀) y + (-(8 / 5)) := by
  funext y
  simp [nwF]
  ring

/-- The Lagrangian with `λ = 0.3` as a quadratic function, `-0.4 x₁² + 0.8 x₁ + 0.7 x₂² - 1.3`. -/
theorem nwL_eq : nlpLagrangian nwF nwDisc (fun _ ↦ 3 / 10) =
    fun y ↦ ((-(2 / 5) : ℝ) • p₀.smulRight p₀ + (7 / 10 : ℝ) • p₁.smulRight p₁) y y +
      ((4 / 5 : ℝ) • p₀) y + (-(13 / 10)) := by
  funext y
  simp [nlpLagrangian, nwF, nwDisc, norm_sq_eq_p]
  ring

/-- `(1, 0)` is a KKT point of [NW, (12.72)] with `λ = 0.3`. -/
theorem nwP_isKKTPoint : IsKKTPoint ∅ nwF nwDisc nwP fun _ ↦ 3 / 10 where
  mem_feasibleSet := ⟨fun i hi ↦ absurd hi (notMem_empty i),
    fun _ _ ↦ by simp [nwDisc, norm_sq_eq_p, nwP]⟩
  gradient_eq := by
    rw [nwF_eq, gradient_eq_of_hasFDerivAt₂ (hasFDerivAt_quad _ _ _ nwP) (a := 3 / 5) (b := 0)
      fun z ↦ by simp [nwP]; ring]
    simp only [gradient_nwDisc, Finset.univ_unique, Finset.sum_singleton, smul_smul, nwP]
    ext i
    fin_cases i <;> norm_num
  nonneg _ _ := by norm_num
  complementary _ := by simp [nwDisc, norm_sq_eq_p, nwP]

/-- [NW, Example 12.9]: `(1, 0)` is a strict local minimizer of [NW, (12.72)] by the second-order
sufficient conditions. The Hessian of the Lagrangian is `diag(-0.8, 1.4)`, indefinite, and positive
on the critical cone `{(0, w₂)}`. (NW print `-0.4` for its first entry; `-0.2 - 2 λ = -0.8` by
their (12.73b).) The problem has no global minimizer. -/
example : ∀ᶠ y in 𝓝[feasibleSet ∅ nwDisc \ {nwP}] nwP, nwF nwP < nwF y := by
  have hF : ContDiff ℝ 2 nwF := nwF_eq ▸ contDiff_quad _ _ _
  have hc : ∀ i, ContDiff ℝ 2 (nwDisc i) := fun _ ↦ contDiff_norm_sq ℝ |>.sub contDiff_const
  refine nwP_isKKTPoint.eventually_lt (nwTwice hF _).1 (nwTwice hF _).2
    (fun i _ ↦ (nwTwice (hc i) _).1) (fun i _ ↦ (nwTwice (hc i) _).2) fun w hw hw0 ↦ ?_
  have h0 : w 0 = 0 := by
    have := hw.2 0 (notMem_empty 0) (by simp [nwDisc, norm_sq_eq_p, nwP]) (by norm_num)
    rw [gradient_nwDisc, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two] at this
    simpa [nwP] using this
  have h1 : w 1 ≠ 0 := fun h1 ↦ hw0 (by ext i; fin_cases i <;> simp [h0, h1])
  rw [nwL_eq, fderiv_fderiv_quad]
  simp [h0]
  nlinarith [mul_self_pos.2 h1]

/-! #### Other constraint qualifications -/

/-- Affine constraints: minimize `x²` subject to `x - 1 ≥ 0` on `ℝ`. -/
theorem affine_exists_isKKTPoint :
    ∃ lam, IsKKTPoint ∅ (fun x : ℝ ↦ x ^ 2) (fun (_ : Fin 1) x ↦ x - 1) 1 lam := by
  have hx : (1 : ℝ) ∈ feasibleSet ∅ fun (_ : Fin 1) (x : ℝ) ↦ x - 1 :=
    ⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ ↦ by norm_num⟩
  refine IsLocalMinOn.exists_isKKTPoint_of_linearCQAt
    (isMinOn_iff.2 fun y hy ↦ ?_).isLocalMinOn hx (by fun_prop)
    (fun _ _ ↦ ⟨1, -1, fun y ↦ by simp [sub_eq_add_neg]⟩)
    fun i hi ↦ by fun_prop
  have := hy.2 0 (notMem_empty 0)
  nlinarith

/-- `x - 1` is concave (it is affine). -/
theorem concaveOn_sub_one : ConcaveOn ℝ univ fun x : ℝ ↦ x - 1 :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul]
    linarith⟩

/-- Slater's condition gives MFCQ at `1` for `x - 1 ≥ 0`, with the Slater point `2`. -/
example : MFCQAt ∅ (fun (_ : Fin 1) (x : ℝ) ↦ x - 1) 1 :=
  mfcqAt_of_slater ⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ ↦ by norm_num⟩
    (fun i hi ↦ absurd hi (notMem_empty i)) linearIndependent_empty_type
    (fun _ _ ↦ concaveOn_sub_one) (fun _ _ _ ↦ by fun_prop) (z := 2)
    (fun i hi ↦ absurd hi (notMem_empty i)) fun _ _ ↦ by norm_num

/-- The KKT point of the convex problem `min x²` s.t. `x - 1 ≥ 0` is a global minimizer. -/
example : IsMinOn (fun x : ℝ ↦ x ^ 2) (feasibleSet ∅ fun (_ : Fin 1) (x : ℝ) ↦ x - 1) 1 := by
  obtain ⟨lam, h⟩ := affine_exists_isKKTPoint
  exact h.isMinOn_of_convex sq_convex (by fun_prop) (fun i hi ↦ absurd hi (notMem_empty i))
    (fun _ _ ↦ concaveOn_sub_one) fun _ _ _ ↦ by fun_prop

/-- The feasible set of `x ≥ 0`, written twice. -/
abbrev twiceSet : Set ℝ := feasibleSet ∅ fun (_ : Fin 2) (x : ℝ) ↦ x

/-- `0` is feasible. -/
theorem twice_mem : (0 : ℝ) ∈ twiceSet :=
  ⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ ↦ le_rfl⟩

/-- The gradient of the identity on `ℝ` is `1`. -/
theorem twice_gradient (y : ℝ) : gradient (fun x : ℝ ↦ x) y = 1 := by
  rw [gradient_eq_deriv']
  simp

/-- MFCQ holds at `0` with `w = 1`. -/
theorem twice_mfcqAt : MFCQAt ∅ (fun (_ : Fin 2) (x : ℝ) ↦ x) 0 :=
  ⟨linearIndependent_empty_type, 1, fun i hi ↦ absurd hi (notMem_empty i),
    fun i _ _ ↦ by simp [twice_gradient]⟩

/-- `0` minimizes `x` subject to `x ≥ 0`. -/
theorem twice_isLocalMinOn : IsLocalMinOn (fun x : ℝ ↦ x) twiceSet 0 := by
  refine (isMinOn_iff.2 fun y hy ↦ ?_).isLocalMinOn
  exact hy.2 0 (notMem_empty 0)

/-- MFCQ without LICQ: minimize `x` subject to `x ≥ 0`, written twice. The constraint gradients
`1, 1` are linearly dependent, but `w = 1` satisfies MFCQ, so the set of KKT multipliers is
nonempty and compact (Gauvin); it is the segment `λ₁ + λ₂ = 1`, `λ ≥ 0`, with the ends `(1, 0)`
and `(0, 1)`. -/
example : ¬LICQAt ∅ (fun (_ : Fin 2) (x : ℝ) ↦ x) 0 ∧
    {lam | IsKKTPoint ∅ (fun x : ℝ ↦ x) (fun (_ : Fin 2) x ↦ x) 0 lam}.Nonempty ∧
    IsCompact {lam | IsKKTPoint ∅ (fun x : ℝ ↦ x) (fun (_ : Fin 2) x ↦ x) 0 lam} ∧
    IsKKTPoint ∅ (fun x : ℝ ↦ x) (fun (_ : Fin 2) x ↦ x) 0 ![1, 0] ∧
    IsKKTPoint ∅ (fun x : ℝ ↦ x) (fun (_ : Fin 2) x ↦ x) 0 ![0, 1] := by
  have hA : ∀ i : Fin 2, i ∈ activeSet ∅ (fun (_ : Fin 2) (x : ℝ) ↦ x) 0 := fun _ ↦ Or.inr rfl
  obtain ⟨hne, hcpt⟩ := IsLocalMinOn.nonempty_and_isCompact_setOf_isKKTPoint_of_mfcqAt
    twice_isLocalMinOn twice_mem (by fun_prop) twice_mfcqAt (fun i hi ↦ absurd hi (notMem_empty i))
    (fun _ _ _ ↦ by fun_prop) (fun i hi ↦ absurd (hA i) hi)
  refine ⟨fun hL ↦ ?_, hne, hcpt, ?_, ?_⟩
  · have := hL.injective.ne (show (⟨0, hA 0⟩ : activeSet ∅ (fun (_ : Fin 2) (x : ℝ) ↦ x) 0) ≠
      ⟨1, hA 1⟩ by simp)
    simp [twice_gradient] at this
  · exact ⟨twice_mem, by simp [twice_gradient], fun i _ ↦ by fin_cases i <;> simp,
      fun _ ↦ mul_zero _⟩
  · exact ⟨twice_mem, by simp [twice_gradient], fun i _ ↦ by fin_cases i <;> simp,
      fun _ ↦ mul_zero _⟩

/-- The constraints `x₂ + x₁² ≥ 0` and `x₁² - x₂ ≥ 0` of [NW, Section 12.6], at `0`. -/
def nwCusp : Fin 2 → ℝ² → ℝ := ![fun y ↦ p₁ y + p₀ y ^ 2, fun y ↦ p₀ y ^ 2 - p₁ y]

/-- The gradient of `x₂ + x₁²` at `0` is `(0, 1)`. -/
theorem nwCusp_gradient₀ : gradient (nwCusp 0) 0 = !₂[0, 1] := by
  have h : nwCusp 0 = fun y ↦ (p₀.smulRight p₀) y y + p₁ y + 0 := by
    funext y
    simp [nwCusp, sq]
    ring
  rw [h, gradient_eq_of_hasFDerivAt₂ (hasFDerivAt_quad _ _ _ 0) (a := 0) (b := 1) fun z ↦ by simp]

/-- The gradient of `x₁² - x₂` at `0` is `(0, -1)`. -/
theorem nwCusp_gradient₁ : gradient (nwCusp 1) 0 = !₂[0, -1] := by
  have h : nwCusp 1 = fun y ↦ (p₀.smulRight p₀) y y + (-p₁) y + 0 := by
    funext y
    simp [nwCusp, sq, sub_eq_add_neg]
  rw [h, gradient_eq_of_hasFDerivAt₂ (hasFDerivAt_quad _ _ _ 0) (a := 0) (b := -1)
    fun z ↦ by simp]

/-- `0` is feasible for the cusp. -/
theorem nwCusp_mem : (0 : ℝ²) ∈ feasibleSet ∅ nwCusp :=
  ⟨fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ by fin_cases i <;> simp [nwCusp]⟩

/-- Both constraints of the cusp are active at `0`. -/
theorem nwCusp_active (i : Fin 2) : i ∈ activeSet ∅ nwCusp 0 :=
  Or.inr (by fin_cases i <;> simp [nwCusp])

/-- [NW, Section 12.6]: for `x₂ ≥ -x₁²`, `x₂ ≤ x₁²` at `0`, the Abadie condition holds (both cones
are the horizontal axis), but LICQ, MFCQ and the affine condition fail. -/
theorem nwCusp_cq : AbadieCQAt ∅ nwCusp 0 ∧ ¬LICQAt ∅ nwCusp 0 ∧ ¬MFCQAt ∅ nwCusp 0 ∧
    ¬LinearCQAt ∅ nwCusp 0 := by
  have hF : ∀ d ∈ linearizedCone ∅ nwCusp 0, p₁ d = 0 := fun d hd ↦ by
    have h0 := hd.2 0 (notMem_empty 0) (by simp [nwCusp])
    have h1 := hd.2 1 (notMem_empty 1) (by simp [nwCusp])
    rw [nwCusp_gradient₀, PiLp.inner_apply, Fin.sum_univ_two] at h0
    rw [nwCusp_gradient₁, PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp at h0 h1
    simp only [EuclideanSpace.coe_proj]
    linarith
  refine ⟨(abadieCQAt_iff nwCusp_mem).2 fun d hd ↦ ?_, fun hL ↦ ?_, fun ⟨_, w, _, hw⟩ ↦ ?_,
    fun hlin ↦ ?_⟩
  · refine mem_posTangentConeAt_of_frequently_mem (.of_forall fun t ↦ ?_)
    refine ⟨fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ ?_⟩
    have := hF d hd
    fin_cases i <;> simp_all [nwCusp] <;> positivity
  · have h := hL.comp (fun i ↦ ⟨i, nwCusp_active i⟩) fun i j h ↦ congrArg Subtype.val h
    have := Fintype.linearIndependent_iff.1 h (fun _ ↦ 1) (by
      simp only [Function.comp_apply, Fin.sum_univ_two, nwCusp_gradient₀, nwCusp_gradient₁,
        one_smul]
      ext i
      fin_cases i <;> simp)
    simpa using this 0
  · have h0 := hw 0 (notMem_empty 0) (by simp [nwCusp])
    have h1 := hw 1 (notMem_empty 1) (by simp [nwCusp])
    rw [nwCusp_gradient₀, PiLp.inner_apply, Fin.sum_univ_two] at h0
    rw [nwCusp_gradient₁, PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp at h0 h1
    linarith
  · obtain ⟨a, b, hab⟩ := hlin 0 (nwCusp_active 0)
    have h1 := hab !₂[1, 0]
    have h2 := hab (-!₂[1, 0])
    have h3 := hab 0
    simp [nwCusp, inner_neg_right] at h1 h2 h3
    linarith

/-- KKT at `0` for `min x₂ + 2 x₁²` on the cusp of [NW, Section 12.6], under the Abadie condition
alone. -/
example : ∃ lam, IsKKTPoint ∅ (fun y ↦ p₁ y + 2 * p₀ y ^ 2) nwCusp 0 lam := by
  refine IsLocalMinOn.exists_isKKTPoint_of_abadieCQAt (isMinOn_iff.2 fun y hy ↦ ?_).isLocalMinOn
    nwCusp_mem (by fun_prop) nwCusp_cq.1
  have := hy.2 0 (notMem_empty 0)
  simp [nwCusp] at this ⊢
  nlinarith [sq_nonneg (y 0)]

/-- A degenerate problem without KKT multipliers: minimize `x` subject to `-x² ≥ 0` on `ℝ`, a
one-dimensional form of [NW, (12.32)]. The only feasible point `0` is a minimizer, the constraint
gradient vanishes there, so LICQ fails; the tangent cone is `{0}` and the linearized cone is `ℝ`,
so the Abadie condition fails; and `∇f 0 = 1` is no multiple of the constraint gradient. -/
example : IsLocalMinOn (fun x : ℝ ↦ x) (feasibleSet ∅ fun (_ : Fin 1) x ↦ -x ^ 2) 0 ∧
    ¬LICQAt ∅ (fun (_ : Fin 1) (x : ℝ) ↦ -x ^ 2) 0 ∧
    ¬AbadieCQAt ∅ (fun (_ : Fin 1) (x : ℝ) ↦ -x ^ 2) 0 ∧
    ¬∃ lam, IsKKTPoint ∅ (fun x : ℝ ↦ x) (fun (_ : Fin 1) x ↦ -x ^ 2) 0 lam := by
  have hc : gradient (fun x : ℝ ↦ -x ^ 2) 0 = 0 := by
    rw [gradient_eq_deriv']
    simp
  have hf : gradient (fun x : ℝ ↦ x) 0 = 1 := by
    rw [gradient_eq_deriv']
    simp
  have hΩ : ∀ y ∈ feasibleSet ∅ (fun (_ : Fin 1) (x : ℝ) ↦ -x ^ 2), y = 0 := fun y hy ↦ by
    have := hy.2 0 (notMem_empty 0)
    nlinarith [sq_nonneg y]
  have h0 : (0 : ℝ) ∈ feasibleSet ∅ fun (_ : Fin 1) (x : ℝ) ↦ -x ^ 2 :=
    ⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ ↦ by simp⟩
  refine ⟨(isMinOn_iff.2 fun y hy ↦ (hΩ y hy).symm.le).isLocalMinOn, fun hL ↦ ?_, fun hA ↦ ?_,
    fun ⟨lam, h⟩ ↦ ?_⟩
  · exact hL.ne_zero ⟨0, Or.inr (by simp)⟩ hc
  · have h1 : (1 : ℝ) ∈ linearizedCone ∅ (fun (_ : Fin 1) (x : ℝ) ↦ -x ^ 2) 0 :=
      ⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ _ ↦ by simp [hc]⟩
    rw [← hA, mem_posTangentConeAt_iff_exists_seq_div h0] at h1
    obtain ⟨z, t, hz, -, -, -, hd⟩ := h1
    have : Tendsto (fun k ↦ (t k)⁻¹ • (z k - 0)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hz.mono fun k hk ↦ by simp [hΩ _ hk])
    exact one_ne_zero (tendsto_nhds_unique hd this)
  · have := h.gradient_eq
    rw [hf, hc] at this
    simp at this

end NonlinearProgramming

/-! ### `PALM` -/

section PALM

open WithLp

/-- The indicator of the nonconvex set `{-1, 1}`, whose proximal points are projections. -/
abbrev ιpm : ℝ → EReal := convexIndicator {-1, 1}

/-- `{-1, 1}` is closed, so its indicator is lower semicontinuous. -/
theorem ιpm_lsc : LowerSemicontinuous ιpm :=
  lowerSemicontinuous_convexIndicator_iff.2 (Set.toFinite _).isClosed

/-- `-1` is a proximal point of `c ι_{-1,1}` at every `u ≤ 0`, `c > 0`. -/
theorem isProxAt_ιpm {c u : ℝ} (hc : 0 < c) (hu : u ≤ 0) :
    IsProxAt (fun y ↦ (c : EReal) * ιpm y) (-1) u := by
  intro y
  show (c : EReal) * convexIndicator {-1, 1} (-1) + _ ≤ (c : EReal) * convexIndicator {-1, 1} y + _
  rw [convexIndicator_of_mem (by simp), mul_zero, zero_add]
  by_cases hy : y ∈ ({-1, 1} : Set ℝ)
  · rw [convexIndicator_of_mem hy, mul_zero, zero_add, EReal.coe_le_coe_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    rcases hy with rfl | rfl <;> nlinarith
  · rw [convexIndicator_of_notMem hy, EReal.coe_mul_top_of_pos hc, EReal.top_add_coe]
    exact le_top

/-- Two points of `{-1, 1}` closer than `2` are equal. -/
theorem eq_of_mem_pm {a b : ℝ} (ha : a ∈ ({-1, 1} : Set ℝ)) (hb : b ∈ ({-1, 1} : Set ℝ))
    (h : |a - b| < 2) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | norm_num at h

/-- The coupling `Φ (x, y) = (x - y)² / 2` on `ℝ²`. -/
abbrev Φxy : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2 / 2

/-- The gradient of `Φ`: `(x - y, y - x)`. -/
abbrev Φxy' : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := fun z ↦
  toLp 2 (z.fst - z.snd, z.snd - z.fst)

/-- `Φ` has the gradient `Φ'`. -/
theorem hasGradientAt_Φxy (z : WithLp 2 (ℝ × ℝ)) : HasGradientAt Φxy (Φxy' z) z := by
  set ℓ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ - WithLp.sndL 2 ℝ ℝ ℝ
  have h := HasFDerivAt.mul_const (HasFDerivAt.pow (ℓ.hasFDerivAt (x := z)) 2) (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · funext v
    simp [ℓ]
    ring
  · ext v
    simp [ℓ, prod_inner_apply]
    ring

/-- `Φ'` is `2`-Lipschitz. -/
theorem lipschitzWith_Φxy' : LipschitzWith 2 Φxy' := LipschitzWith.of_dist_le_mul fun v w ↦ by
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have h1 := prod_norm_sq_eq_of_L2 (Φxy' v - Φxy' w)
  have h2 := prod_norm_sq_eq_of_L2 (v - w)
  simp only [Φxy', sub_fst, sub_snd, toLp_fst, toLp_snd, Real.norm_eq_abs, sq_abs] at h1 h2
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, h1, h2]
  nlinarith [sq_nonneg (v.fst - w.fst + (v.snd - w.snd))]

/-- `Ψ = ι ⊕ ι + Φ` with `ι` the indicator of `{-1, 1}`, a nonconvex function on `ℝ²`. -/
abbrev Ψpm : WithLp 2 (ℝ × ℝ) → EReal := fun v ↦ ιpm v.fst + ιpm v.snd + Φxy v

/-- `Ψ` is finite only on `{-1, 1}²`. -/
theorem mem_of_Ψpm_lt_top {v : WithLp 2 (ℝ × ℝ)} (hv : Ψpm v < ⊤) :
    v.fst ∈ ({-1, 1} : Set ℝ) ∧ v.snd ∈ ({-1, 1} : Set ℝ) := by
  by_contra h
  rw [not_and_or] at h
  simp only [Ψpm, ιpm] at hv
  rcases h with h | h
  · rw [convexIndicator_of_notMem h, EReal.top_add_of_ne_bot (convexIndicator_ne_bot _ _),
      EReal.top_add_coe] at hv
    exact lt_irrefl _ hv
  · rw [convexIndicator_of_notMem h, EReal.add_top_of_ne_bot (convexIndicator_ne_bot _ _),
      EReal.top_add_coe] at hv
    exact lt_irrefl _ hv

/-- `Ψ` is a KL function: its domain `{-1, 1}²` is discrete. -/
theorem isKLFunction_Ψpm : IsKLFunction Ψpm := by
  rintro x₀ ⟨u, hu⟩
  have hx₀ := mem_of_Ψpm_lt_top hu.1
  refine hasKLPropertyAt_of_eventually_eq_top hu.1 hu.2.1 ?_
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with v hv hne
  by_contra hfin
  have hv' := mem_of_Ψpm_lt_top (lt_top_iff_ne_top.2 hfin)
  rw [Metric.mem_ball, dist_eq_norm] at hv
  have h1 : v.fst = x₀.fst := eq_of_mem_pm hv'.1 hx₀.1 (by
    have := WithLp.norm_fst_le (x := v - x₀)
    rw [sub_fst, Real.norm_eq_abs] at this
    linarith)
  have h2 : v.snd = x₀.snd := eq_of_mem_pm hv'.2 hx₀.2 (by
    have := WithLp.norm_snd_le (x := v - x₀)
    rw [sub_snd, Real.norm_eq_abs] at this
    linarith)
  exact hne (by rw [show v = toLp 2 (v.fst, v.snd) from rfl,
    show x₀ = toLp 2 (x₀.fst, x₀.snd) from rfl, h1, h2])

/-- PALM iterates for `Ψ` from `(1, -1)` with steps `3/4`: `(1, -1), (-1, -1), (-1, -1), …`; the
first step moves `x` to the other point of `{-1, 1}`. -/
abbrev zpm : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦ if k = 0 then toLp 2 (1, -1) else toLp 2 (-1, -1)

/-- `zpm` is a sequence of PALM iterates. -/
theorem isPALMSeq_zpm : IsPALMSeq ιpm ιpm Φxy' (fun _ ↦ 3 / 4) (fun _ ↦ 3 / 4) zpm := by
  have h : ∀ u ≤ (0 : ℝ), IsProxAt (fun y ↦ ((3 / 4 : ℝ) : EReal) * ιpm y) (-1) u :=
    fun u hu ↦ isProxAt_ιpm (by norm_num) hu
  intro k
  rcases k with _ | k <;> constructor <;> simp only [zpm, Φxy'] <;> simp <;> apply h <;> norm_num

/-- The PALM iterates are bounded. -/
theorem isBounded_range_zpm : Bornology.IsBounded (range zpm) :=
  (Set.toFinite {toLp 2 ((1 : ℝ), (-1 : ℝ)), toLp 2 ((-1 : ℝ), (-1 : ℝ))}).isBounded.subset
    (range_subset_iff.2 fun k ↦ by by_cases hk : k = 0 <;> simp [zpm, hk])

/-- **Convergence of PALM** for the nonconvex `Ψ (x, y) = ι x + ι y + (x - y)² / 2`, `ι` the
indicator of `{-1, 1}`, with `L₁ = L₂ = 1`, `γ = 4/3` and steps `3/4` (`γ s L₁ = 1`). -/
example : ∃ w, IsCriticalPoint (fun v : WithLp 2 (ℝ × ℝ) ↦ ιpm v.fst + ιpm v.snd + Φxy v) w ∧
    Tendsto zpm atTop (nhds w) ∧ Summable fun k ↦ ‖zpm (k + 1) - zpm k‖ :=
  palm_exists_tendsto_of_isKLFunction (L₁ := fun _ ↦ 1) (L₂ := fun _ ↦ 1) (γ := 4 / 3)
    (τ₀ := 3 / 4) (τ₁ := 3 / 4) isKLFunction_Ψpm ιpm_lsc ιpm_lsc
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _))
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _)) ⟨-1, by simp⟩ ⟨-1, by simp⟩
    hasGradientAt_Φxy (fun _ _ ↦ ⟨2, lipschitzWith_Φxy'.lipschitzOnWith⟩)
    (fun y x x' ↦ by simp [Φxy'])
    (fun x y y' ↦ by simp [Φxy'])
    (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) isPALMSeq_zpm isBounded_range_zpm

/-- PALM iterates exist for `ι ⊕ ι + Φ` from every starting point. -/
example (z₀ : WithLp 2 (ℝ × ℝ)) : ∃ z, z 0 = z₀ ∧
    IsPALMSeq ιpm ιpm Φxy' (fun _ ↦ 3 / 4) (fun _ ↦ 3 / 4) z :=
  exists_isPALMSeq ιpm_lsc ιpm_lsc ⟨-1, by simp⟩ ⟨-1, by simp⟩ (a₁ := 0) (b₁ := 0) (a₂ := 0)
    (b₂ := 0) (fun _ ↦ by simpa using convexIndicator_nonneg _ _)
    (fun _ ↦ by simpa using convexIndicator_nonneg _ _) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) Φxy' z₀

/-- The cluster points of the PALM iterates form a connected set
([BST, Lemma 3.5 (iii)][BolteSabachTeboulle2014]); the steps tend to `0` since `Ψ ≥ 0`. -/
example : IsConnected {w | MapClusterPt w atTop zpm} := by
  refine isConnected_setOf_mapClusterPt isBounded_range_zpm ?_
  have := palm_tendsto_norm_sub (L₁ := fun _ ↦ 1) (L₂ := fun _ ↦ 1) (γ := 4 / 3) (τ₀ := 3 / 4)
    (τ₁ := 3 / 4) (m := 0) hasGradientAt_Φxy (fun y x x' ↦ by simp [Φxy'])
    (fun x y y' ↦ by simp [Φxy']) (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ⟨-1, by simp⟩
    ⟨-1, by simp⟩ isPALMSeq_zpm fun _ ↦ add_nonneg (add_nonneg (convexIndicator_nonneg _ _)
      (convexIndicator_nonneg _ _)) (EReal.coe_nonneg.2 (by positivity))
  simpa [dist_eq_norm] using this

/-- The PALM iterates are eventually `(-1, -1)`. -/
theorem tendsto_zpm : Tendsto zpm atTop (nhds (toLp 2 ((-1 : ℝ), (-1 : ℝ)))) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ by simp [zpm, Nat.one_le_iff_ne_zero.1 hk]

/-- The cluster point `(-1, -1)` of the PALM iterates is critical
([BST, Lemma 3.5 (i)][BolteSabachTeboulle2014]), and the iterates converge to it at a KL point. -/
example : IsCriticalPoint Ψpm (toLp 2 ((-1 : ℝ), (-1 : ℝ))) ∧
    Tendsto zpm atTop (nhds (toLp 2 ((-1 : ℝ), (-1 : ℝ)))) := by
  have hcrit := palm_isCriticalPoint_of_mapClusterPt (L₁ := fun _ ↦ 1) (L₂ := fun _ ↦ 1)
    (γ := 4 / 3) (τ₀ := 3 / 4) (τ₁ := 3 / 4) hasGradientAt_Φxy
    (fun _ _ ↦ ⟨2, lipschitzWith_Φxy'.lipschitzOnWith⟩) (fun y x x' ↦ by simp [Φxy'])
    (fun x y y' ↦ by simp [Φxy']) (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _))
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _)) ⟨-1, by simp⟩ ⟨-1, by simp⟩
    isPALMSeq_zpm isBounded_range_zpm (ιpm_lsc _) (ιpm_lsc _) tendsto_zpm.mapClusterPt
  refine ⟨hcrit, (palm_tendsto_of_hasKLPropertyAt (L₁ := fun _ ↦ 1) (L₂ := fun _ ↦ 1)
    (γ := 4 / 3) (τ₀ := 3 / 4) (τ₁ := 3 / 4) (isKLFunction_Ψpm _ ⟨0, hcrit⟩) (ιpm_lsc _)
    (ιpm_lsc _) (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _))
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _))
    hasGradientAt_Φxy (fun _ _ ↦ ⟨2, lipschitzWith_Φxy'.lipschitzOnWith⟩)
    (fun y x x' ↦ by simp [Φxy']) (fun x y y' ↦ by simp [Φxy']) (by norm_num) (by norm_num)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) isPALMSeq_zpm isBounded_range_zpm strictMono_id tendsto_zpm).2.1⟩

/-- PALM with the global Lipschitz constant `L = 2` of `Φ'` and constant steps `1/4`
(`τ L = 1/2 < 1`), at the critical point `(-1, -1)`. -/
example : ∃ w, IsCriticalPoint (fun v : WithLp 2 (ℝ × ℝ) ↦ ιpm v.fst + ιpm v.snd + Φxy v) w ∧
    Tendsto (fun _ : ℕ ↦ toLp 2 ((-1 : ℝ), (-1 : ℝ))) atTop (nhds w) ∧
    Summable fun _ : ℕ ↦ ‖toLp 2 ((-1 : ℝ), (-1 : ℝ)) - toLp 2 ((-1 : ℝ), (-1 : ℝ))‖ :=
  palm_const_exists_tendsto_of_isKLFunction (L := 2) (τ := 1 / 4) isKLFunction_Ψpm ιpm_lsc
    ιpm_lsc (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _))
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _)) ⟨-1, by simp⟩ ⟨-1, by simp⟩
    hasGradientAt_Φxy (fun v w ↦ by simpa [dist_eq_norm] using lipschitzWith_Φxy'.dist_le_mul v w)
    (by norm_num) (by norm_num)
    (fun _ ↦ ⟨isProxAt_ιpm (by norm_num) (by norm_num [Φxy']),
      isProxAt_ιpm (by norm_num) (by norm_num [Φxy'])⟩)
    ((Set.finite_singleton _).isBounded.subset (range_const_subset))

/-- `x² / 2` on `ℝ` has the gradient `x`. -/
theorem hasGradientAt_halfSq' (y : ℝ) : HasGradientAt (fun y : ℝ ↦ y ^ 2 / 2) y y := by
  have h : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) y y := by
    simpa using (hasDerivAt_pow 2 y).div_const 2
  exact h.hasGradientAt'

/-- `F = x² / 2 + ι_{-1,1}` on `ℝ` is a KL function: its domain is discrete. -/
theorem isKLFunction_Fpm : IsKLFunction fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal) + ιpm y := by
  have hmem : ∀ y : ℝ, ((y ^ 2 / 2 : ℝ) : EReal) + ιpm y < ⊤ → y ∈ ({-1, 1} : Set ℝ) := by
    intro y hy
    by_contra h
    simp only [ιpm] at hy
    rw [convexIndicator_of_notMem h, EReal.coe_add_top] at hy
    exact lt_irrefl _ hy
  rintro x₀ ⟨u, hu⟩
  refine hasKLPropertyAt_of_eventually_eq_top hu.1 hu.2.1 ?_
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with v hv hne
  by_contra hfin
  rw [Metric.mem_ball, Real.dist_eq] at hv
  exact hne (eq_of_mem_pm (hmem v (lt_top_iff_ne_top.2 hfin)) (hmem x₀ hu.1) (by linarith))

/-- Proximal gradient iterates `0, -1, -1, …` for `x² / 2 + ι_{-1,1}` with steps `1/2`. -/
abbrev xpm : ℕ → ℝ := fun k ↦ if k = 0 then 0 else -1

/-- **Convergence of the proximal gradient method** for `f = x² / 2` (`L = 1`) and the nonconvex
`g = ι_{-1,1}` with steps `1/2` (`γ L = 1/2 < 1`). -/
example : ∃ w, IsCriticalPoint (fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal) + ιpm y) w ∧
    Tendsto xpm atTop (nhds w) ∧ Summable fun k ↦ ‖xpm (k + 1) - xpm k‖ :=
  proxGrad_exists_tendsto_of_isKLFunction (L := 1) (γ := fun _ ↦ 1 / 2) (γ₀ := 1 / 2)
    (γ₁ := 1 / 2) isKLFunction_Fpm hasGradientAt_halfSq' (fun x y ↦ by simp) ιpm_lsc
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _)) ⟨-1, by simp⟩ (by norm_num)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num)
    (fun k ↦ by
      rcases k with _ | k <;> simp only [xpm] <;> simp <;>
        exact isProxAt_ιpm (by norm_num) (by norm_num))
    ((Set.toFinite {(0 : ℝ), -1}).isBounded.subset
      (range_subset_iff.2 fun k ↦ by by_cases hk : k = 0 <;> simp [xpm, hk]))

/-! #### A smooth coupling with a line of critical points -/

/-- `Φ` is `C¹`. -/
theorem contDiff_Φxy : ContDiff ℝ 1 Φxy := by
  have h1 : ContDiff ℝ 1 (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst) := (WithLp.fstL 2 ℝ ℝ ℝ).contDiff
  have h2 : ContDiff ℝ 1 (fun z : WithLp 2 (ℝ × ℝ) ↦ z.snd) := (WithLp.sndL 2 ℝ ℝ ℝ).contDiff
  exact ((h1.sub h2).pow 2).div_const 2

/-- `∂_L Φ v = {∇Φ v}`. -/
theorem limitingSubdifferential_Φxy (v : WithLp 2 (ℝ × ℝ)) :
    limitingSubdifferential (fun w ↦ (Φxy w : EReal)) v = {Φxy' v} := by
  rw [limitingSubdifferential_coe_of_contDiffAt contDiff_Φxy.contDiffAt,
    (hasGradientAt_Φxy v).gradient]

/-- `‖∇Φ v‖² = 2 (x - y)²`. -/
theorem norm_Φxy'_sq (v : WithLp 2 (ℝ × ℝ)) : ‖Φxy' v‖ ^ 2 = 2 * (v.fst - v.snd) ^ 2 := by
  rw [prod_norm_sq_eq_of_L2]
  simp only [toLp_fst, toLp_snd, Real.norm_eq_abs, sq_abs]
  ring

/-- `Φ (x, y) = (x - y)² / 2` is a KL function on `ℝ²`, with a line of critical points. -/
theorem isKLFunction_Φxy : IsKLFunction fun v : WithLp 2 (ℝ × ℝ) ↦ (Φxy v : EReal) := by
  refine isKLFunction_iff.2 fun x₀ hc ↦ ?_
  have hx₀ : Φxy x₀ = 0 := by
    have h := hc
    rw [IsCriticalPoint, limitingSubdifferential_Φxy, mem_singleton_iff] at h
    have := congrArg (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) h
    simp only [toLp_fst] at this
    simp [Φxy, ← this]
  refine hasKLPropertyAt_of_rpow_le (c := 1) (θ := 1 / 2) (η := 1) ⟨0, hc⟩ one_pos
    (by norm_num) (by norm_num) one_pos (Eventually.of_forall fun x _ _ u hu ↦ ?_)
  rw [limitingSubdifferential_Φxy, mem_singleton_iff] at hu
  subst hu
  rw [EReal.toReal_coe, EReal.toReal_coe, hx₀, sub_zero, one_mul, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_sq (norm_nonneg _), norm_Φxy'_sq]
  exact Real.sqrt_le_sqrt (by simp only [Φxy]; nlinarith [sq_nonneg (x.fst - x.snd)])

/-- The zero function has every point as its own proximal point. -/
theorem isProxAt_zero {c u : ℝ} :
    IsProxAt (fun _ : ℝ ↦ (c : EReal) * (0 : EReal)) u u := by
  intro y
  simp only [mul_zero, zero_add, sub_self, norm_zero]
  exact EReal.coe_le_coe_iff.2 (by simp; positivity)

/-- PALM iterates for `Ψ = 0 ⊕ 0 + Φ` with steps `1/2` from `(1, -1)`. -/
abbrev zq : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦
  toLp 2 (-1 / 3 + 4 / 3 * (1 / 4 : ℝ) ^ k, -1 / 3 - 2 / 3 * (1 / 4 : ℝ) ^ k)

/-- `zq` is a sequence of PALM iterates. -/
theorem isPALMSeq_zq :
    IsPALMSeq (fun _ : ℝ ↦ (0 : EReal)) (fun _ : ℝ ↦ (0 : EReal)) Φxy' (fun _ ↦ 1 / 2)
      (fun _ ↦ 1 / 2) zq := by
  intro k
  constructor
  · convert isProxAt_zero (c := 1 / 2) using 2
    simp only [zq, Φxy', toLp_fst, toLp_snd, smul_eq_mul, pow_succ]
    ring
  · convert isProxAt_zero (c := 1 / 2) using 2
    simp only [zq, Φxy', toLp_fst, toLp_snd, smul_eq_mul, pow_succ]
    ring

/-- The PALM iterates `zq` converge to `(-1/3, -1/3)`. -/
theorem tendsto_zq : Tendsto zq atTop (nhds (toLp 2 (-1 / 3, -1 / 3))) := by
  have hq : Tendsto (fun k ↦ (1 / 4 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun k ↦ -1 / 3 + 4 / 3 * (1 / 4 : ℝ) ^ k) atTop (nhds (-1 / 3)) := by
    simpa using (hq.const_mul (4 / 3)).const_add (-1 / 3)
  have h2 : Tendsto (fun k ↦ -1 / 3 - 2 / 3 * (1 / 4 : ℝ) ^ k) atTop (nhds (-1 / 3)) := by
    simpa using (hq.const_mul (2 / 3)).const_sub (-1 / 3)
  exact ((prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp (h1.prodMk_nhds h2)

/-- **Convergence of PALM** for the smooth KL function `Ψ = 0 ⊕ 0 + (x - y)² / 2` with steps `1/2`,
`γ = 2`, `L₁ = L₂ = 1`: the iterates `zq` converge to the critical point `(-1/3, -1/3)`. -/
example : ∃ w, IsCriticalPoint
      (fun v : WithLp 2 (ℝ × ℝ) ↦ (fun _ : ℝ ↦ (0 : EReal)) v.fst + (fun _ : ℝ ↦ (0 : EReal)) v.snd
        + Φxy v) w ∧
    Tendsto zq atTop (nhds w) ∧ Summable fun k ↦ ‖zq (k + 1) - zq k‖ := by
  have hKL : IsKLFunction fun v : WithLp 2 (ℝ × ℝ) ↦
      (fun _ : ℝ ↦ (0 : EReal)) v.fst + (fun _ : ℝ ↦ (0 : EReal)) v.snd + Φxy v := by
    simpa using isKLFunction_Φxy
  exact palm_exists_tendsto_of_isKLFunction (L₁ := fun _ ↦ 1) (L₂ := fun _ ↦ 1) (γ := 2)
    (τ₀ := 1 / 2) (τ₁ := 1 / 2) hKL lowerSemicontinuous_const lowerSemicontinuous_const
    (fun _ ↦ EReal.bot_lt_zero) (fun _ ↦ EReal.bot_lt_zero) ⟨0, by simp [effectiveDomain]⟩
    ⟨0, by simp [effectiveDomain]⟩ hasGradientAt_Φxy
    (fun _ _ ↦ ⟨2, lipschitzWith_Φxy'.lipschitzOnWith⟩)
    (fun y x x' ↦ by simp [Φxy']) (fun x y y' ↦ by simp [Φxy'])
    (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) isPALMSeq_zq
    (Metric.isBounded_range_of_tendsto _ tendsto_zq)


/-- Proximal gradient (here gradient) iterates for `Φ` with step `1/4` from `(1, 0)`. -/
abbrev xq : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦
  toLp 2 (1 / 2 + 1 / 2 * (1 / 2 : ℝ) ^ k, 1 / 2 - 1 / 2 * (1 / 2 : ℝ) ^ k)

/-- The zero function on `ℝ²` has every point as its own proximal point. -/
theorem isProxAt_zero' {c : ℝ} (u : WithLp 2 (ℝ × ℝ)) :
    IsProxAt (fun _ : WithLp 2 (ℝ × ℝ) ↦ (c : EReal) * (0 : EReal)) u u := by
  intro y
  simp only [mul_zero, zero_add, sub_self, norm_zero]
  exact EReal.coe_le_coe_iff.2 (by simp; positivity)

/-- The gradient iterates `xq` converge to `(1/2, 1/2)`. -/
theorem tendsto_xq : Tendsto xq atTop (nhds (toLp 2 (1 / 2, 1 / 2))) := by
  have hq : Tendsto (fun k ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun k ↦ 1 / 2 + 1 / 2 * (1 / 2 : ℝ) ^ k) atTop (nhds (1 / 2)) := by
    have := (hq.const_mul (1 / 2)).const_add (1 / 2)
    rwa [mul_zero, add_zero] at this
  have h2 : Tendsto (fun k ↦ 1 / 2 - 1 / 2 * (1 / 2 : ℝ) ^ k) atTop (nhds (1 / 2)) := by
    have := (hq.const_mul (1 / 2)).const_sub (1 / 2)
    rwa [mul_zero, sub_zero] at this
  exact ((prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp (h1.prodMk_nhds h2)

/-- **Convergence of the proximal gradient method** for `f = Φ` (`L = 2`), `g = 0` and the step
`1/4`: the gradient iterates `xq` converge to the critical point `(1/2, 1/2)`. -/
example : ∃ w, IsCriticalPoint (fun v ↦ (Φxy v : EReal) + (fun _ ↦ (0 : EReal)) v) w ∧
    Tendsto xq atTop (nhds w) ∧ Summable fun k ↦ ‖xq (k + 1) - xq k‖ := by
  have hKL : IsKLFunction fun v ↦ (Φxy v : EReal) + (fun _ ↦ (0 : EReal)) v := by
    simpa using isKLFunction_Φxy
  refine proxGrad_exists_tendsto_of_isKLFunction (L := 2) (γ := fun _ ↦ 1 / 4) (γ₀ := 1 / 4)
    (γ₁ := 1 / 4) hKL hasGradientAt_Φxy (fun v w ↦ by
      simpa [dist_eq_norm] using lipschitzWith_Φxy'.dist_le_mul v w)
    lowerSemicontinuous_const (fun _ ↦ EReal.bot_lt_zero) ⟨0, by simp [effectiveDomain]⟩
    (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num) (fun k ↦ ?_)
    (Metric.isBounded_range_of_tendsto _ tendsto_xq)
  convert isProxAt_zero' (c := 1 / 4) (xq (k + 1)) using 2
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp only [xq, Φxy', ofLp_fst, ofLp_snd, toLp_fst, toLp_snd, sub_fst, sub_snd, smul_fst,
      smul_snd, smul_eq_mul, pow_succ] <;> ring

/-- The gradient iterates `xq` form a sequence of proximal gradient iterates for `g = 0`. -/
theorem isProxAt_xq (k : ℕ) :
    IsProxAt (fun y ↦ ((1 / 4 : ℝ) : EReal) * (fun _ : WithLp 2 (ℝ × ℝ) ↦ (0 : EReal)) y)
      (xq (k + 1)) (xq k - (1 / 4 : ℝ) • Φxy' (xq k)) := by
  convert isProxAt_zero' (c := 1 / 4) (xq (k + 1)) using 2
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp only [xq, Φxy', ofLp_fst, ofLp_snd, toLp_fst, toLp_snd, sub_fst, sub_snd, smul_fst,
      smul_snd, smul_eq_mul, pow_succ] <;> ring

/-- The cluster point `(1/2, 1/2)` of the gradient iterates is critical, and the values are
constant on the connected set of cluster points. -/
example : IsCriticalPoint (fun v ↦ (Φxy v : EReal) + (fun _ ↦ (0 : EReal)) v)
      (toLp 2 (1 / 2, 1 / 2)) ∧
    (∃ ℓ : ℝ, Tendsto (fun k ↦ (Φxy (xq k) : EReal) + (fun _ ↦ (0 : EReal)) (xq k)) atTop
      (nhds (ℓ : EReal)) ∧ ∀ w, MapClusterPt w atTop xq →
        (Φxy w : EReal) + (fun _ ↦ (0 : EReal)) w = ℓ) ∧
    IsConnected {w | MapClusterPt w atTop xq} := by
  have hL : ∀ v w, ‖Φxy' v - Φxy' w‖ ≤ 2 * ‖v - w‖ := fun v w ↦ by
    simpa [dist_eq_norm] using lipschitzWith_Φxy'.dist_le_mul v w
  have hbdd := Metric.isBounded_range_of_tendsto _ tendsto_xq
  refine ⟨proxGrad_isCriticalPoint_of_mapClusterPt (L := 2) (γ := fun _ ↦ 1 / 4) (γ₀ := 1 / 4)
    (γ₁ := 1 / 4) hasGradientAt_Φxy hL (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num)
    (fun _ ↦ EReal.bot_lt_zero) ⟨0, by simp [effectiveDomain]⟩ isProxAt_xq
    lowerSemicontinuousAt_const tendsto_xq.mapClusterPt,
    proxGrad_exists_eq_of_mapClusterPt (L := 2) (γ := fun _ ↦ 1 / 4) (γ₀ := 1 / 4) (γ₁ := 1 / 4)
    hasGradientAt_Φxy hL (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num)
    lowerSemicontinuous_const (fun _ ↦ EReal.bot_lt_zero) ⟨0, by simp [effectiveDomain]⟩
    isProxAt_xq hbdd,
    proxGrad_isConnected_setOf_mapClusterPt (L := 2) (γ := fun _ ↦ 1 / 4) (γ₀ := 1 / 4)
    (γ₁ := 1 / 4) hasGradientAt_Φxy hL (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num)
    lowerSemicontinuous_const (fun _ ↦ EReal.bot_lt_zero) ⟨0, by simp [effectiveDomain]⟩
    isProxAt_xq hbdd⟩

/-- `Ψ = ι ⊕ ι + Φ` is constant on the connected set of cluster points of the PALM iterates
`zpm` ([BST, Lemma 3.5 (iii), (iv)][BolteSabachTeboulle2014]). -/
example : (∃ ℓ : ℝ, Tendsto (fun k ↦ Ψpm (zpm k)) atTop (nhds (ℓ : EReal)) ∧
      ∀ w, MapClusterPt w atTop zpm → Ψpm w = ℓ) ∧ IsConnected {w | MapClusterPt w atTop zpm} :=
  ⟨palm_exists_eq_of_mapClusterPt (L₁ := fun _ ↦ 1) (L₂ := fun _ ↦ 1) (γ := 4 / 3) (τ₀ := 3 / 4)
    (τ₁ := 3 / 4) hasGradientAt_Φxy lipschitzWith_Φxy'.continuous (fun y x x' ↦ by simp [Φxy'])
    (fun x y y' ↦ by simp [Φxy']) (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ιpm_lsc ιpm_lsc
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _))
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _)) ⟨-1, by simp⟩ ⟨-1, by simp⟩
    isPALMSeq_zpm isBounded_range_zpm,
    palm_isConnected_setOf_mapClusterPt (L₁ := fun _ ↦ 1) (L₂ := fun _ ↦ 1) (γ := 4 / 3)
    (τ₀ := 3 / 4) (τ₁ := 3 / 4) hasGradientAt_Φxy (fun y x x' ↦ by simp [Φxy'])
    (fun x y y' ↦ by simp [Φxy']) (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ιpm_lsc ιpm_lsc
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _))
    (fun _ ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _)) ⟨-1, by simp⟩ ⟨-1, by simp⟩
    isPALMSeq_zpm isBounded_range_zpm⟩

end PALM

/-! ### `PoincareMiranda` -/

/-- The intermediate value theorem for `x - 1/2` on `[0, 1]`. -/
example := exists_mem_Icc_eq_zero_real (a := 0) (b := 1) zero_le_one (f := fun x ↦ x - 1 / 2)
  (by fun_prop) (by norm_num) (by norm_num)

/-! ### `Polar` -/

/-- Moreau's decomposition for the cone `[0, ∞)`. -/
example (x : ℝ) :=
  prox_convexIndicator_add_prox_convexIndicator_polarCone (ProperCone.nonneg ℝ ℝ) x

/-! ### `PolyhedralDuality` -/

/-- Minimize `x²` subject to the affine constraint `x ≤ -1`. -/
example := exists_kkt_of_isMinOn_of_affine (H := ℝ) (κ := Fin 1) (ι := Fin 0) (f₀ := fun x ↦ x ^ 2)
  (g := Fin.elim0) sq_convex (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun _ ↦ 1) (fun _ ↦ -1)
  ⟨-1, fun _ ↦ by simp, fun i ↦ i.elim0⟩ (x := -1) (fun _ ↦ by simp) (fun i ↦ i.elim0)
  (fun y hy ↦ by
    have := hy.1 0
    simp at this
    show (-1 : ℝ) ^ 2 ≤ y ^ 2
    nlinarith)

/-! ### `ProjectedSubgradient` -/

/-- `-1 ∈ ∂(-x + ι_[0,1]) p` for `p ∈ [0, 1]`; `-x` is minimized on `[0, 1]` at `1`. -/
theorem neg_hasSubgradientAt_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasSubgradientAt ((fun y : ℝ ↦ ((-y : ℝ) : EReal)) + convexIndicator (Icc 0 1)) (-1) p :=
  hasSubgradientAt_coe_add_convexIndicator_iff_forall.2 ⟨hp, fun y _ ↦ by
    rw [Real.inner_apply]; linarith⟩

/-- `1` is the nearest point of `[0, 1]` to every `z ≥ 1`. -/
theorem isProxAt_Icc_one {z : ℝ} (hz : 1 ≤ z) : IsProxAt (convexIndicator (Icc (0 : ℝ) 1)) 1 z :=
  (isProxAt_convexIndicator_iff (C := Icc (0 : ℝ) 1) ⟨1, by norm_num, le_rfl⟩).2
    ⟨⟨by norm_num, le_rfl⟩, fun y hy ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith [hy.2])]
      linarith [hy.2]⟩

/-- **Polyak's step size** for `-x` on `[0, 1]` from `0`: the step `1` reaches the minimizer
`1`, and the iterates converge to it. In one dimension Polyak's step stays in `C` (it moves
towards the minimizer by at most the distance to it, by the subgradient inequality there), so the
projection is not active; the two-dimensional run below has active projections. -/
example := projectedSubgradient_polyak_exists_tendsto (f := fun y : ℝ ↦ -y) (C := Icc 0 1)
  (x := fun k ↦ if k = 0 then 0 else 1) (u := fun _ ↦ -1)
  (t := fun k ↦ (-(if k = 0 then (0 : ℝ) else 1) - -1) / ‖(-1 : ℝ)‖ ^ 2) (G := 1) (xs := 1)
  (convex_Icc 0 1) isClosed_Icc continuous_neg.continuousOn.lowerSemicontinuousOn
  (fun k ↦ neg_hasSubgradientAt_Icc (by split_ifs <;> norm_num))
  (fun k ↦ isProxAt_Icc_one (by split_ifs <;> norm_num))
  ⟨by norm_num, le_rfl⟩ (fun y hy ↦ by simp only [mem_ofPred_eq]; linarith [hy.2])
  (fun _ _ ↦ rfl) (fun _ ↦ by norm_num)

/-- The rate of Polyak's step size for the same run, at the best iterate `x 1 = 1`. -/
example {N : ℕ} (hN : 0 < N) :=
  projectedSubgradient_polyak_best_le (f := fun y : ℝ ↦ -y) (C := Icc 0 1)
  (x := fun k ↦ if k = 0 then 0 else 1) (u := fun _ ↦ -1)
  (t := fun k ↦ (-(if k = 0 then (0 : ℝ) else 1) - -1) / ‖(-1 : ℝ)‖ ^ 2) (G := 1) (xs := 1)
  (convex_Icc 0 1)
  (fun k ↦ neg_hasSubgradientAt_Icc (by split_ifs <;> norm_num))
  (fun k ↦ isProxAt_Icc_one (by split_ifs <;> norm_num))
  ⟨by norm_num, le_rfl⟩ (fun y hy ↦ by simp only [mem_ofPred_eq]; linarith [hy.2])
  (fun _ _ ↦ rfl) hN (fun _ _ ↦ by norm_num) (k := 1)
  (fun j _ ↦ by rcases j with _ | j <;> norm_num)

/-- The feasible set `{(a, b) | a + b ≤ 1, b ≥ 0}` in `ℝ²`. -/
def triC : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 + v 1 ≤ 1 ∧ 0 ≤ v 1}

/-- `triC` is convex. -/
theorem convex_triC : Convex ℝ triC := by
  intro v hv w hw a b ha hb hab
  simp only [triC, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv hw ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hv.1 ha, mul_le_mul_of_nonneg_left hw.1 hb,
    mul_nonneg ha hv.2, mul_nonneg hb hw.2]

/-- `triC` is closed. -/
theorem isClosed_triC : IsClosed triC := by
  have h : ∀ i : Fin 2, Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v i := fun i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  exact (isClosed_le ((h 0).add (h 1)) continuous_const).inter (isClosed_le continuous_const (h 1))

/-- The iterates `(1 - 2⁻ᵏ, 2⁻ᵏ)` of the two-dimensional Polyak run. -/
noncomputable def triX (k : ℕ) : EuclideanSpace ℝ (Fin 2) := !₂[1 - (1 / 2 : ℝ) ^ k, (1 / 2) ^ k]

/-- The iterates lie in `triC`. -/
theorem triX_mem (k : ℕ) : triX k ∈ triC := by
  simp only [triC, triX, mem_ofPred_eq]
  simp

/-- `‖(-1, 0)‖ = 1`. -/
theorem triU_norm : ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The projected Polyak steps: `(1, 2⁻ᵏ)` is projected to `(1 - 2⁻ᵏ⁻¹, 2⁻ᵏ⁻¹)`. -/
theorem triX_isProxAt (k : ℕ) :
    IsProxAt (convexIndicator triC) (triX (k + 1)) (triX k - (1 / 2 : ℝ) ^ k • !₂[-1, 0]) := by
  refine (isProxAt_convexIndicator_iff_mem_normalCone convex_triC ⟨_, triX_mem (k + 1)⟩).2
    ⟨triX_mem (k + 1), fun y hy ↦ ?_⟩
  simp only [triC, mem_ofPred_eq] at hy
  simp [triX, PiLp.inner_apply, Fin.sum_univ_two, pow_succ]
  have hs : 0 < ((2 : ℝ) ^ k)⁻¹ := by positivity
  nlinarith [mul_nonneg hs.le (by linarith [hy.1] : (0 : ℝ) ≤ 1 - y 0 - y 1)]

/-- `(-1, 0) ∈ ∂(f + ι_C) (x k)`. -/
theorem triX_hasSubgradientAt (k : ℕ) :
    HasSubgradientAt ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ((-v 0 : ℝ) : EReal)) +
      convexIndicator triC) !₂[-1, 0] (triX k) :=
  hasSubgradientAt_coe_add_convexIndicator_iff_forall.2 ⟨triX_mem k, fun y _ ↦ by
    simp [triX, PiLp.inner_apply, Fin.sum_univ_two]
    linarith⟩

/-- **Polyak's step size with active projections** in `ℝ²`: `f (a, b) = -a` on
`C = {a + b ≤ 1, b ≥ 0}`, minimized at `(1, 0)`, from `(0, 1)` with `u = (-1, 0)`: the Polyak
step `2⁻ᵏ` goes from `(1 - 2⁻ᵏ, 2⁻ᵏ)` to `(1, 2⁻ᵏ) ∉ C`, which is projected to
`(1 - 2⁻ᵏ⁻¹, 2⁻ᵏ⁻¹)`. -/
example := projectedSubgradient_polyak_exists_tendsto
  (f := fun v : EuclideanSpace ℝ (Fin 2) ↦ -v 0) (C := triC) (x := triX)
  (u := fun _ ↦ !₂[-1, 0]) (t := fun k ↦ (1 / 2 : ℝ) ^ k) (G := 1) (xs := !₂[1, 0])
  convex_triC isClosed_triC (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦
    -v 0).continuousOn.lowerSemicontinuousOn
  triX_hasSubgradientAt triX_isProxAt (by simp [triC])
  (fun y hy ↦ by simp only [triC, mem_ofPred_eq] at hy ⊢; simp; linarith [hy.1, hy.2])
  (fun k _ ↦ by rw [triU_norm]; simp [triX]) (fun _ ↦ triU_norm.le)

/-- A constant step `1` for `-x` on `[0, 1]` from `1/2`: the steps go to `3/2` and `2`, the
projection brings them back to `1`, the best iterate from `x 1` on. -/
example {N : ℕ} (hN : 0 < N) :=
  projectedSubgradient_best_le_of_const (f := fun y : ℝ ↦ -y) (C := Icc 0 1)
  (x := fun k ↦ if k = 0 then 1 / 2 else 1) (u := fun _ ↦ -1) (G := 1) (y := 1)
  (convex_Icc 0 1) (fun k ↦ neg_hasSubgradientAt_Icc (by split_ifs <;> norm_num)) one_pos
  (fun k ↦ isProxAt_Icc_one (by split_ifs <;> norm_num)) ⟨by norm_num, le_rfl⟩ hN
  (fun _ _ ↦ by norm_num) (m := 1) (fun j _ ↦ by rcases j with _ | j <;> norm_num)

/-- The same run written with the projection `prox ι01`: `x (k + 1) = P_[0,1] (x k + 1)`. -/
noncomputable def proxRun : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => prox ι01 (proxRun k - (1 : ℝ) • (-1 : ℝ))

/-- The iterates of `proxRun` lie in `[0, 1]`. -/
theorem proxRun_mem : ∀ k, proxRun k ∈ Icc (0 : ℝ) 1
  | 0 => by norm_num [proxRun]
  | k + 1 => Convex.prox_convexIndicator_mem (convex_Icc 0 1) isClosed_Icc ⟨0, by norm_num⟩ _

/-- The ergodic rate with the dynamic steps `1 / √(k + 1)` for `-x` on `[0, 1]` from `1/2`. -/
example {N : ℕ} (hN : 0 < N) :=
  projectedSubgradient_centerMass_le_of_mul_norm_eq_inv_sqrt (f := fun y : ℝ ↦ -y) (C := Icc 0 1)
  (x := fun k ↦ if k = 0 then 1 / 2 else 1) (u := fun _ ↦ -1) (G := 1) (y := 1)
  (t := fun k ↦ 1 / √((k : ℝ) + 1))
  (concaveOn_id (𝕜 := ℝ) (convex_Icc (0 : ℝ) 1)).neg
  (fun k ↦ neg_hasSubgradientAt_Icc (by split_ifs <;> norm_num))
  (fun k ↦ isProxAt_Icc_one (by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · simp only [hk.ne', ↓reduceIte, smul_eq_mul]
      have : 0 < 1 / √((k : ℝ) + 1) := by positivity
      linarith))
  (fun k ↦ by positivity) (fun k _ ↦ by simp) (fun k h ↦ by simp at h) ⟨by norm_num, le_rfl⟩ hN
  (fun _ _ ↦ by norm_num)

/-- `x ↦ x²` is `2`-strongly convex on `[1, 2]`. -/
theorem sq_strongConvexOn_Icc : StrongConvexOn (Icc 1 2) 2 (fun x : ℝ ↦ x ^ 2) := by
  refine strongConvexOn_iff_convex.2 ?_
  have e : (fun x : ℝ ↦ x ^ 2 - 2 / (2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    funext x; simp
  rw [e]; exact convexOn_const 0 (convex_Icc 1 2)

/-- `2 p ∈ ∂(x² + ι_[1,2]) p` for `p ∈ [1, 2]`. -/
theorem sq_hasSubgradientAt_Icc12 {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    HasSubgradientAt ((fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) + convexIndicator (Icc 1 2)) (2 * p) p :=
  hasSubgradientAt_coe_add_convexIndicator_iff_forall.2 ⟨hp, fun y _ ↦ by
    rw [Real.inner_apply]; nlinarith [sq_nonneg (y - p)]⟩

/-- `1` is the nearest point of `[1, 2]` to every `z ≤ 1`. -/
theorem isProxAt_Icc12_one {z : ℝ} (hz : z ≤ 1) : IsProxAt (convexIndicator (Icc (1 : ℝ) 2)) 1 z :=
  (isProxAt_convexIndicator_iff (C := Icc (1 : ℝ) 2) ⟨1, le_rfl, by norm_num⟩).2
    ⟨⟨le_rfl, by norm_num⟩, fun y hy ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.1]⟩

/-- The steps of the strongly convex run from `2`: `2 - 4 = -2` and then `1 - 2 / (k + 1)`, all
projected to `1`. -/
theorem sqRun_isProxAt (k : ℕ) : IsProxAt (convexIndicator (Icc (1 : ℝ) 2))
    (if k + 1 = 0 then 2 else 1) ((if k = 0 then 2 else 1) -
      (2 / (2 * ((k : ℝ) + 1))) • (2 * (if k = 0 then 2 else 1))) := by
  simp only [k.succ_ne_zero, ↓reduceIte]
  refine isProxAt_Icc12_one ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · simp only [hk.ne', ↓reduceIte, smul_eq_mul]
    have : 0 ≤ 2 / (2 * ((k : ℝ) + 1)) * (2 * 1) := by positivity
    linarith

/-- The strongly convex case for `x²` on `[1, 2]` (`σ = 2`) from `2`: every step leaves `[1, 2]`
and is projected back to the minimizer `1`, the best iterate from `x 1` on. -/
example (k : ℕ) := projectedSubgradient_best_le_and_norm_sub_le_of_strongConvexOn
  (f := fun y : ℝ ↦ y ^ 2) (C := Icc 1 2) (x := fun k ↦ if k = 0 then 2 else 1)
  (u := fun k ↦ 2 * (if k = 0 then 2 else 1)) (G := 4) (σ := 2) (xs := 1) sq_strongConvexOn_Icc
  two_pos (fun k ↦ sq_hasSubgradientAt_Icc12 (by split_ifs <;> norm_num)) sqRun_isProxAt
  ⟨le_rfl, by norm_num⟩ (fun y hy ↦ by simp only [mem_ofPred_eq]; nlinarith [hy.1]) k
  (fun n _ ↦ by rcases n with _ | n <;> norm_num) (m := 1)
  (fun n _ ↦ by rcases n with _ | n <;> norm_num)

/-- The ergodic strongly convex rate for the same run. -/
example {k : ℕ} (hk : 0 < k) := projectedSubgradient_centerMass_le_of_strongConvexOn
  (f := fun y : ℝ ↦ y ^ 2) (C := Icc 1 2) (x := fun k ↦ if k = 0 then 2 else 1)
  (u := fun k ↦ 2 * (if k = 0 then 2 else 1)) (G := 4) (σ := 2) (y := 2) sq_strongConvexOn_Icc
  two_pos (fun k ↦ sq_hasSubgradientAt_Icc12 (by split_ifs <;> norm_num)) sqRun_isProxAt
  ⟨by norm_num, le_rfl⟩ hk (fun n _ ↦ by rcases n with _ | n <;> norm_num)

/-! ### `ConditionalGradient` -/

section ConditionalGradient

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The linear minimization step for `x² - x` on `[0, 1]`: `0` if `2 x ≥ 1`, else `1`. -/
def cgStep (x : ℝ) : ℝ := if 1 ≤ 2 * x then 0 else 1

/-- The step lies in `[0, 1]`. -/
theorem cgStep_mem (x : ℝ) : cgStep x ∈ Icc (0 : ℝ) 1 := by
  unfold cgStep
  split_ifs <;> norm_num

/-- `cgStep x` minimizes `q ↦ 2 x q - q` on `[0, 1]`, the generalized linear minimization step
for `f = x²` and `g = -x`. -/
theorem cgStep_isMinOn (x : ℝ) :
    IsMinOn (fun q ↦ inner ℝ (2 * x) q + -q) (Icc 0 1) (cgStep x) :=
  isMinOn_iff.2 fun q hq ↦ by
    simp only [Real.inner_apply, cgStep]
    split_ifs with h <;> nlinarith [hq.1, hq.2]

/-- `-x` is convex on `[0, 1]`. -/
theorem neg_convexOn_Icc : ConvexOn ℝ (Icc (0 : ℝ) 1) fun x ↦ -x :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩

/-- `1` bounds the diameter of `[0, 1]`. -/
theorem Icc_norm_sub_le : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖x - y‖ ≤ 1 :=
  fun x hx y hy ↦ by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The generalized conditional gradient iterates for `x² - x` on `[0, 1]` with the steps
`2 / (k + 2)` from `0`: `0, 1, 1/3, 2/3, …`. -/
def cgSeq : ℕ → ℝ
  | 0 => 0
  | k + 1 => cgSeq k + (2 / ((k : ℝ) + 2)) • (cgStep (cgSeq k) - cgSeq k)

/-- `cgSeq` is a run of the method. -/
theorem cgSeq_isCondGradSeq : IsCondGradSeq (fun x ↦ 2 * x) (fun x ↦ -x) (Icc 0 1) cgSeq
    (fun k ↦ cgStep (cgSeq k)) (fun k ↦ 2 / ((k : ℝ) + 2)) :=
  ⟨by norm_num [cgSeq], fun _ ↦ cgStep_mem _, fun _ ↦ cgStep_isMinOn _, fun _ ↦ rfl⟩

/-- The `O(1 / k)` rate with the steps `2 / (k + 2)` for `x² - x` on `[0, 1]`:
`x k² - x k - (y² - y) ≤ 4 / k`. -/
example {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :=
  condGrad_rate (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (g := fun x ↦ -x) (L := 2)
    (Ω := 1) neg_convexOn_Icc (sq_convex.subset (subset_univ _) (convex_Icc 0 1))
    (fun x _ ↦ (sq_hasGradientAt x).hasGradientWithinAt) (fun x _ y _ ↦ two_mul_lipschitz x y)
    (by norm_num) Icc_norm_sub_le cgSeq_isCondGradSeq (fun _ ↦ Or.inl rfl) hy hk

/-- The rate of the conditional gradient norm for the same run. -/
example {k : ℕ} (hk : 3 ≤ k) :=
  condGrad_exists_condGradGap_le_of_convexOn (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
    (g := fun x ↦ -x) (L := 2) (Ω := 1) neg_convexOn_Icc
    (sq_convex.subset (subset_univ _) (convex_Icc 0 1))
    (fun x _ ↦ (sq_hasGradientAt x).hasGradientWithinAt) (fun x _ y _ ↦ two_mul_lipschitz x y)
    (by norm_num) Icc_norm_sub_le cgSeq_isCondGradSeq (fun _ ↦ Or.inl rfl) hk

/-- The same problem with exact line search from `0`: the step `1/2` reaches the minimizer `1/2`,
and then the step `0` is exact. -/
def cgSeqE (k : ℕ) : ℝ := if k = 0 then 0 else 1 / 2

/-- The exact line search steps of `cgSeqE`. -/
def cgStepE (k : ℕ) : ℝ := if k = 0 then 1 / 2 else 0

/-- `cgSeqE` is a run with the steps `cgStepE`. -/
theorem cgSeqE_isCondGradSeq : IsCondGradSeq (fun x ↦ 2 * x) (fun x ↦ -x) (Icc 0 1) cgSeqE
    (fun k ↦ cgStep (cgSeqE k)) cgStepE :=
  ⟨by norm_num [cgSeqE], fun _ ↦ cgStep_mem _, fun _ ↦ cgStep_isMinOn _, fun k ↦ by
    rcases k with _ | k <;> norm_num [cgSeqE, cgStepE, cgStep]⟩

/-- The steps `cgStepE` are exact line search steps. -/
theorem cgStepE_isExactLineSearchStep (k : ℕ) :
    IsExactLineSearchStep (fun y : ℝ ↦ y ^ 2 + -y) (cgSeqE k) (cgStep (cgSeqE k)) (cgStepE k) := by
  rcases k with _ | k
  · refine ⟨by norm_num [cgStepE], isMinOn_iff.2 fun s _ ↦ ?_⟩
    norm_num [cgSeqE, cgStepE, cgStep]
    nlinarith [sq_nonneg (s - 1 / 2)]
  · refine ⟨by norm_num [cgStepE], isMinOn_iff.2 fun s hs ↦ ?_⟩
    norm_num [cgSeqE, cgStepE, cgStep]
    nlinarith [sq_nonneg s, hs.1]

/-- The `O(1 / k)` rate with exact line search. -/
example {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :=
  condGrad_rate (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (g := fun x ↦ -x) (L := 2)
    (Ω := 1) neg_convexOn_Icc (sq_convex.subset (subset_univ _) (convex_Icc 0 1))
    (fun x _ ↦ (sq_hasGradientAt x).hasGradientWithinAt) (fun x _ y _ ↦ two_mul_lipschitz x y)
    (by norm_num) Icc_norm_sub_le cgSeqE_isCondGradSeq
    (fun k ↦ Or.inr (Or.inr (cgStepE_isExactLineSearchStep k))) hy hk

/-- The same problem with the adaptive steps for `L = 4` from `0`: `0, 1/4, 3/8, …`, that is
`1/2 - 2^(-(k + 1))`, never stationary. -/
def cgSeqA : ℕ → ℝ
  | 0 => 0
  | k + 1 => cgSeqA k + condGradAdaptiveStep (fun x ↦ 2 * x) (fun x ↦ -x) (Icc 0 1) 4 (cgSeqA k)
      (cgStep (cgSeqA k)) • (cgStep (cgSeqA k) - cgSeqA k)

/-- `cgSeqA` is a run of the method. -/
theorem cgSeqA_isCondGradSeq : IsCondGradSeq (fun x ↦ 2 * x) (fun x ↦ -x) (Icc 0 1) cgSeqA
    (fun k ↦ cgStep (cgSeqA k)) (fun k ↦ condGradAdaptiveStep (fun x ↦ 2 * x) (fun x ↦ -x)
      (Icc 0 1) 4 (cgSeqA k) (cgStep (cgSeqA k))) :=
  ⟨by norm_num [cgSeqA], fun _ ↦ cgStep_mem _, fun _ ↦ cgStep_isMinOn _, fun _ ↦ rfl⟩

/-- With adaptive steps the conditional gradient norm tends to `0`. -/
example :=
  condGrad_tendsto_condGradGap_zero (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
    (g := fun x ↦ -x) (L := 4) (Ω := 1) neg_convexOn_Icc
    (fun x _ ↦ (sq_hasGradientAt x).hasGradientWithinAt)
    (fun x _ y _ ↦ two_mul_lipschitz_four x y) (by norm_num) Icc_norm_sub_le
    cgSeqA_isCondGradSeq (fun _ ↦ Or.inl rfl)

/-- The iterates with adaptive steps have a cluster point in `[0, 1]`, and it is stationary. -/
example : ∃ z ∈ Icc (0 : ℝ) 1, MapClusterPt z atTop cgSeqA ∧ HasSubgradientAt
    ((fun y : ℝ ↦ ((-y : ℝ) : EReal)) + convexIndicator (Icc 0 1)) (-(2 * z)) z := by
  have hmem : ∀ k, cgSeqA k ∈ Icc (0 : ℝ) 1 :=
    cgSeqA_isCondGradSeq.mem (convex_Icc 0 1) fun _ hk ↦ condGradAdaptiveStep_mem_Icc hk
      (by norm_num) _
  obtain ⟨z, hz, hcl⟩ := isCompact_Icc.exists_mapClusterPt (f := atTop) (u := cgSeqA)
    (tendsto_principal.2 (Eventually.of_forall hmem))
  exact ⟨z, hz, hcl, condGrad_hasSubgradientAt_of_mapClusterPt (f := fun x : ℝ ↦ x ^ 2)
    (f' := fun x ↦ 2 * x) (g := fun x ↦ -x) (L := 4) (Ω := 1) isClosed_Icc neg_convexOn_Icc
    continuous_neg.continuousOn.lowerSemicontinuousOn
    (fun x _ ↦ (sq_hasGradientAt x).hasGradientWithinAt)
    (fun x _ y _ ↦ two_mul_lipschitz_four x y) (by norm_num) Icc_norm_sub_le
    cgSeqA_isCondGradSeq (fun _ ↦ Or.inl rfl) hcl⟩

/-! The linear rate over a strongly convex set, in `ℝ²`: in one dimension the linear
minimization step is an endpoint of the interval, and runs reach the minimizer after finitely
many steps. -/

/-- The point `a = (2, 0)`, at distance `2` from the unit disk's center. -/
def cgA : ℝ² := EuclideanSpace.single 0 2

/-- `‖a‖ = 2`. -/
theorem norm_cgA : ‖cgA‖ = 2 := by
  simp [cgA]

/-- `f y = ‖y - a‖² / 2`. -/
def cgF (y : ℝ²) : ℝ := ‖y - cgA‖ ^ 2 / 2

/-- The gradient of `f` is `y - a`. -/
theorem cgF_hasGradientAt (y : ℝ²) : HasGradientAt cgF (y - cgA) y := by
  have h := (hasGradientAt_of_forall_eq_inner_add
    (g := fun w : ℝ² ↦ inner ℝ (-cgA) w + ‖cgA‖ ^ 2 / 2) (fun _ ↦ rfl) y).sub_const_mul_norm_sq (-1)
  have e : (fun w : ℝ² ↦ inner ℝ (-cgA) w + ‖cgA‖ ^ 2 / 2 - -1 / 2 * ‖w‖ ^ 2) = cgF := by
    funext w
    simp only [cgF]
    rw [norm_sub_sq_real, inner_neg_left, real_inner_comm]
    ring
  rw [e] at h
  convert h using 1
  module

/-- `f` is convex on the unit disk. -/
theorem cgF_convexOn : ConvexOn ℝ (Metric.closedBall (0 : ℝ²) 1) cgF :=
  convexOn_of_forall_add_inner_le (f' := fun y ↦ y - cgA) (convex_closedBall 0 1)
    fun x _ y _ ↦ by
      simp only [cgF]
      rw [show y - cgA = (x - cgA) + (y - x) by abel, norm_add_sq_real]
      nlinarith [sq_nonneg ‖y - x‖]

/-- `‖∇f‖ ≥ 1` on the unit disk. -/
theorem one_le_norm_sub_cgA {x : ℝ²} (hx : x ∈ Metric.closedBall (0 : ℝ²) 1) :
    1 ≤ ‖x - cgA‖ := by
  rw [mem_closedBall_zero_iff] at hx
  have := norm_sub_norm_le cgA x
  rw [norm_cgA, norm_sub_rev] at this
  linarith

/-- The linear minimization step `-(x - a) / ‖x - a‖` over the unit disk. -/
def cgStepD (x : ℝ²) : ℝ² := 0 - (1 / ‖x - cgA‖) • (x - cgA)

/-- The step lies in the unit disk. -/
theorem cgStepD_mem (x : ℝ²) : cgStepD x ∈ Metric.closedBall (0 : ℝ²) 1 := by
  rw [mem_closedBall_zero_iff, cgStepD, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne ‖x - cgA‖ 0 with h | h
  · simp [h]
  · rw [one_div, inv_mul_cancel₀ h]

/-- The conditional gradient method with adaptive steps for `f` on the unit disk, from `(0, 1)`,
off the line through `0` and `a`. -/
def cgSeqD : ℕ → ℝ²
  | 0 => EuclideanSpace.single 1 1
  | k + 1 => cgSeqD k + condGradAdaptiveStep (fun y ↦ y - cgA) 0 (Metric.closedBall 0 1) 1
      (cgSeqD k) (cgStepD (cgSeqD k)) • (cgStepD (cgSeqD k) - cgSeqD k)

/-- `cgSeqD` is a run of the conditional gradient method. -/
theorem cgSeqD_isCondGradSeq : IsCondGradSeq (fun y ↦ y - cgA) 0 (Metric.closedBall 0 1) cgSeqD
    (fun k ↦ cgStepD (cgSeqD k)) (fun k ↦ condGradAdaptiveStep (fun y ↦ y - cgA) 0
      (Metric.closedBall 0 1) 1 (cgSeqD k) (cgStepD (cgSeqD k))) :=
  ⟨by simp [cgSeqD], fun _ ↦ cgStepD_mem _,
    fun _ ↦ by simpa [cgStepD] using isMinOn_inner_closedBall (0 : ℝ²) 1 _, fun _ ↦ rfl⟩

/-- The linear rate on the `1`-strongly convex unit disk with `σ = δ = L = 1`:
`f (x k) - f y ≤ (7/8)ᵏ (f (x 0) - f y)`. -/
example {y : ℝ²} (hy : y ∈ Metric.closedBall (0 : ℝ²) 1) (k : ℕ) :=
  condGrad_sub_le_pow_mul_of_isStronglyConvexSet (f := cgF) (f' := fun y ↦ y - cgA) (L := 1)
    (δ := 1) (σ := 1⁻¹) (isStronglyConvexSet_closedBall 0 one_pos) (by norm_num) cgF_convexOn
    (fun x _ ↦ (cgF_hasGradientAt x).hasGradientWithinAt)
    (fun x _ y _ ↦ by rw [sub_sub_sub_cancel_right, one_mul]) one_pos zero_le_one
    (fun _ hx ↦ one_le_norm_sub_cgA hx) cgSeqD_isCondGradSeq (fun _ ↦ Or.inl rfl) hy k

end ConditionalGradient

/-! ### `PrimalDual` -/

/-- The Chambolle–Pock iteration as one sequence of pairs. -/
def chambollePockSeq (f g : ℝ → EReal) (τ σ : ℝ) (x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | k + 1 =>
    let s := chambollePockSeq f g τ σ x₀ y₀ k
    let x := prox (fun u ↦ (τ : EReal) * f u) (s.1 - τ • s.2)
    (x, prox (fun v ↦ (σ : EReal) * fenchelConjugate g v) (s.2 + σ • (2 • x - s.1)))

/-- Chambolle–Pock for `ι_[0,1] + x²` with `L = id`, `τ = σ = 1/2`. -/
example (x₀ y₀ : ℝ) :=
  let g : ℝ → EReal := fun y ↦ ((y ^ 2 : ℝ) : EReal)
  chambollePock_exists_tendsto (f := ι01) (g := g)
    (x := fun k ↦ (chambollePockSeq ι01 g (1 / 2) (1 / 2) x₀ y₀ k).1)
    (y := fun k ↦ (chambollePockSeq ι01 g (1 / 2) (1 / 2) x₀ y₀ k).2)
    ι01_convex ι01_lsc (convexFun_coe_iff.2 sq_convex)
    (Continuous.lowerSemicontinuous_coe (continuous_pow 2))
    (ContinuousLinearMap.id ℝ ℝ) (τ := 1 / 2) (σ := 1 / 2) (by norm_num) (by norm_num)
    (by rw [ContinuousLinearMap.norm_id]; norm_num) (fun _ ↦ by simp [chambollePockSeq])
    (fun _ ↦ by simp [chambollePockSeq]) (xs := 0) (ys := 0) (by simpa using ι01_hasSubgradientAt)
    sq_hasSubgradientAt

/-! ### `Prox`, `ProxCalculus` -/

/-- The projection onto `[0, 1]` is firmly nonexpansive (`ι01_firmlyNonexpansive`). -/
example := ι01_convex.isFirmlyNonexpansive_prox ι01_lsc ι01_proper

/-- Moreau's decomposition with a parameter, for `ι_[0,1]` and `γ = 2`. -/
example (x : ℝ) := ι01_convex.prox_const_mul_add_smul_prox_fenchelConjugate ι01_lsc ι01_proper
  two_pos x

/-! ### `Recession` -/

/-- `ι_[0,1]` has a bounded nonempty sublevel set, so it has a minimizer. -/
example := ι01_convex.exists_isMinOn_of_isBounded_setOf_le ι01_lsc (α := 0) ⟨0, by simp⟩
  ((Metric.isBounded_Icc (0 : ℝ) 1).subset fun x hx ↦ by
    by_contra h
    simp [convexIndicator_of_notMem h] at hx)

/-! ### `Schauder`, `Simplex`, `Tychonoff` -/

/-- The projection onto `[0, 1]` maps `ℝ` into the compact set `[0, 1]`. -/
example := exists_isFixedPt_of_isClosed_of_convex_of_mapsTo_isCompact (C := univ)
  (L := Icc (0 : ℝ) 1)
  isClosed_univ convex_univ univ_nonempty (f := prox ι01)
  ι01_firmlyNonexpansive.lipschitzWith.continuous.continuousOn (mapsTo_univ _ _) isCompact_Icc
  fun x _ ↦ prox_mem_Icc x

/-- The same in a locally convex space. -/
example := exists_isFixedPt_of_convex_of_mapsTo_isCompact_of_locallyConvexSpace (C := univ)
  (L := Icc (0 : ℝ) 1) convex_univ univ_nonempty (f := prox ι01)
  ι01_firmlyNonexpansive.lipschitzWith.continuous.continuousOn isCompact_Icc (subset_univ _)
  fun x _ ↦ prox_mem_Icc x

/-- The identity on the standard simplex of `ℝ²`. -/
example := exists_isFixedPt_stdSimplex (ι := Fin 2) (f := id) continuous_id

/-! ### `SmoothConvex` -/

/-- The strong monotonicity of the gradient of `x²`. -/
example := (strongConvexOn_iff_mul_norm_sub_sq_le_inner (f := fun x : ℝ ↦ x ^ 2)
  (f' := fun x ↦ 2 * x) convex_univ fun x _ ↦ HasGradientAt.hasGradientWithinAt
    (sq_hasGradientAt x)).1 sq_strongConvex

/-! ### `SmoothLowerBound` -/

/-- The lower bound for FISTA in `ℝ⁵` after `N + 1 = 2` steps. -/
example (x0 : EuclideanSpace ℝ (Fin 5)) := LowerBound.exists_le_sub_le_of_fista (L := 1) one_pos
  (N := 1) (by norm_num) x0

/-! ### `Smoothing`, `SmoothingComplexity` -/

/-- Nesterov's smoothing of `|x| = max_{|u| ≤ 1} x u` with `d u = u²/2`. -/
example := norm_gradient_nesterovSmoothing_sub_le (E := ℝ) (Q := Icc (-1 : ℝ) 1)
  (A := ContinuousLinearMap.id ℝ ℝ) (φ := 0) (d := fun u ↦ ‖u‖ ^ 2 / 2) (σ := 1) (μ := 1)
  isClosed_Icc (nonempty_Icc.2 (by norm_num)) (convexOn_const 0 (convex_Icc _ _))
  continuousOn_const.lowerSemicontinuousOn (strongConvexOn_half_norm_sq (convex_Icc _ _))
  (by fun_prop : Continuous fun u : ℝ ↦ ‖u‖ ^ 2 / 2).continuousOn.lowerSemicontinuousOn one_pos
  one_pos

/-- S-FISTA with the Huber smoothing for `x² + |x| + ι_[0,1]`, from `x 0 = 0`, `R = 1`. -/
example (N : ℕ) :=
  let μ : ℝ := 2 * 1 / (N + 2)
  let L : ℝ := 1 / μ + 2
  let step := proxGradStep (fun w ↦ 2 * w + gradient (huber μ) w) ι01 L⁻¹
  sfista_complexity_huber (μ := μ) (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (Lf := 2)
    (L := L) (g := ι01) sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz ι01_convex
    ι01_lsc ι01_proper (N := N) (R := 1) one_pos rfl rfl
    (x := fun k ↦ (fistaSeq step btWeights 0 k).1)
    (y := fun k ↦ (fistaSeq step btWeights 0 k).2) (t := btWeights) rfl (fun _ ↦ rfl) rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (z := 0) (by simp [fistaSeq]) ι01_zero (M := N) le_rfl

/-! ### `Splitting` -/

/-- Douglas–Rachford for `ι_[0,1] + x²` with `γ = 1` and `ρ k = 1`. -/
example (x₀ : ℝ) :=
  let pf := prox (fun y ↦ ((1 : ℝ) : EReal) * ι01 y)
  let pg := prox (fun y ↦ ((1 : ℝ) : EReal) * ((y ^ 2 : ℝ) : EReal))
  douglasRachford_exists_tendsto_toWeakSpace (γ := 1) (f := ι01)
    (g := fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (x := fun k ↦ (fun x ↦ x + (1 : ℝ) •
      (pg (2 • pf x - x) - pf x))^[k] x₀) ι01_convex ι01_lsc (convexFun_coe_iff.2 sq_convex) sq_lsc
    one_pos (ρ := fun _ ↦ 1) (fun _ ↦ by norm_num)
    (by convert tendsto_natCast_atTop_atTop (R := ℝ) using 1; ext N; simp; ring)
    (fun _ ↦ Function.iterate_succ_apply' _ _ _)
    zero_mem_add

/-! ### `SubdifferentialCalculus`, `Subgradient`, `SubgradientExistence`, `SumRule` -/

/-- The subdifferential of `max x (-x)` at the kink `0`. -/
example := subdifferential_max_of_eq (f := fun y : ℝ ↦ ((y : ℝ) : EReal))
  (g := fun y ↦ ((-y : ℝ) : EReal)) (x := 0) (convexFun_coe_iff.2 (convexOn_id convex_univ))
  (convexFun_coe_iff.2 (concaveOn_id convex_univ).neg)
  continuous_coe_real_ereal.continuousAt.upperSemicontinuousAt
  (continuous_coe_real_ereal.comp continuous_neg).continuousAt.upperSemicontinuousAt (by simp)

/-- Fermat's rule for `ι_[0,1] + x²` at `0`. -/
example := isMinOn_add_of_zero_mem_subdifferential_add zero_mem_add

/-- `ι_[0,1]` has a subgradient at the interior point `1/2`. -/
example := ι01_convex.nonempty_subdifferential_of_mem_interior (x := 1 / 2)
  (by rw [effectiveDomain_convexIndicator, interior_Icc]; norm_num)
  (bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _))

/-- The sum rule for `x² + ι_[0,1]`. -/
example := subdifferential_add_of_mem_interior (convexFun_coe_iff.2 sq_convex) ι01_convex (x₀ := 0)
  (by
    rw [show effectiveDomain (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) = univ from
      eq_univ_of_forall fun y ↦ EReal.coe_lt_top _, interior_univ]
    trivial)
  (by simp [effectiveDomain])

/-! ### `TsengPeacemanRachford` -/

/-- The projected Tseng method for `x² + ι_[0,1]` on `C = [0, 1]` with steps `1/4`, from
`x 0 = 1`. -/
example :=
  let T := proxGradStep (fun x ↦ 2 * x) ι01 (1 / 4)
  projectedTseng_tendsto_sub (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (g := ι01)
    (C := Icc 0 1) (L := 2) (ε := 1 / 4) (γ := fun _ ↦ 1 / 4)
    (x := fun k ↦ (fun x ↦ prox (convexIndicator (Icc 0 1))
      (T x - (1 / 4 : ℝ) • (2 * T x - 2 * x)))^[k] 1)
    sq_convex sq_hasGradientAt ι01_convex ι01_lsc ι01_proper (convex_Icc 0 1) isClosed_Icc
    (by norm_num) (fun x _ y _ ↦ two_mul_lipschitz x y) (by norm_num) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) ⟨zero_le_one, le_rfl⟩ (fun _ ↦ Function.iterate_succ_apply' _ _ _)
    (xs := 0)     ⟨le_rfl, zero_le_one⟩ isMinOn_sq_ι01

/-- Peaceman–Rachford for `x² + ι_[0,1]`; `∂(x²)` is uniformly monotone on bounded sets. -/
example (x₀ : ℝ) :=
  let pf := prox (fun y ↦ ((1 : ℝ) : EReal) * ((y ^ 2 : ℝ) : EReal))
  let pg := prox (fun y ↦ ((1 : ℝ) : EReal) * ι01 y)
  peacemanRachford_tendsto_of_uniformlyMonotone (f := fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal))
    (g := ι01) (γ := 1) (x := fun k ↦ (fun x ↦ 2 • pg (2 • pf x - x) - (2 • pf x - x))^[k] x₀)
    (convexFun_coe_iff.2 sq_convex) sq_lsc ι01_convex ι01_lsc one_pos
    (fun _ ↦ Function.iterate_succ_apply' _ _ _) (xs := 0)
    ⟨0, sq_hasSubgradientAt, 0, ι01_hasSubgradientAt, by simp⟩
    (sq_strongConvexFun.isStronglyMonotone_subdifferential.isUniformlyMonotoneOnBounded two_pos)

/-! ### `UniformConvexFun`, `UniformConvexity` -/

/-- `x²` is uniformly convex with modulus `t ↦ t²` and bounded below by `0`. -/
example := UniformConvexFun.existsUnique_isMinOn_of_coe_le (φ := fun t ↦ 2 / 2 * t ^ 2)
  (uniformConvexFun_coe_iff.2 sq_strongConvex) (isModulus_const_mul_sq (by norm_num)) sq_lsc
  sq_proper (b := 0) fun y ↦ EReal.coe_le_coe_iff.2 (sq_nonneg y)

/-- A strongly convex function has a unique minimizer. -/
example := sq_strongConvexFun.existsUnique_isMinOn two_pos sq_lsc sq_proper

/-- `∂(x²)` is maximally and strongly monotone, so every `w` is attained once. -/
example (w : ℝ) := IsMaximalMonotone.existsUnique_mem_of_isStronglyMonotone
  ((convexFun_coe_iff.2 sq_convex).isMaximalMonotone_subdifferential sq_lsc sq_proper)
  sq_strongConvexFun.isStronglyMonotone_subdifferential two_pos w

/-! ### `VariationalInequality` -/

section VariationalInequality

open Metric Function Bornology

/-- The **Hartman–Stampacchia theorem** for `F x = x - 1/2` on `[0, 1]`. -/
example : ∃ x, IsVISolution (Icc (0 : ℝ) 1) (fun x ↦ x - 1 / 2) x :=
  exists_isVISolution_of_isCompact isCompact_Icc (convex_Icc 0 1) (nonempty_Icc.2 zero_le_one)
    (by fun_prop)

/-- `1/2` solves the variational inequality of `x - 1/2` on `[0, 1]`, also in Minty's form. -/
example : IsVISolution (Icc (0 : ℝ) 1) (fun x ↦ x - 1 / 2) (1 / 2) ∧
    IsMintySolution (Icc (0 : ℝ) 1) (fun x ↦ x - 1 / 2) (1 / 2) := by
  have h : IsVISolution (Icc (0 : ℝ) 1) (fun x ↦ x - 1 / 2) (1 / 2) :=
    ⟨⟨by norm_num, by norm_num⟩, fun y _ ↦ by simp⟩
  exact ⟨h, h.isMintySolution fun x _ y _ ↦ by
    rw [inner_real, show x - 1 / 2 - (y - 1 / 2) = x - y by ring]
    exact mul_self_nonneg _⟩

/-- The **Hartman–Stampacchia theorem** on the unbounded set `[0, ∞)` for `F x = x + 1`. -/
example : ∃ x, IsVISolution (Ici (0 : ℝ)) (fun x ↦ x + 1) x :=
  exists_isVISolution_of_continuousOn_of_coercive isClosed_Ici (convex_Ici 0) (by fun_prop)
    (x₀ := 0) (mem_Ici.2 le_rfl) (isBounded_Icc (0 : ℝ) 0 |>.subset fun x hx ↦ by
      obtain ⟨hx, hlt⟩ := hx
      simp only [mem_Ici, inner_real, sub_zero] at hx hlt
      exact ⟨hx, by nlinarith⟩)

/-- The **Hartman–Stampacchia theorem for monotone operators** on the unbounded set `[0, ∞)` for
`F x = x³ - 1`, which is monotone but not strongly monotone; the solution is `1`. -/
example : ∃ x, IsVISolution (Ici (0 : ℝ)) (fun x ↦ x ^ 3 - 1) x :=
  exists_isVISolution_of_monotoneOn_of_coercive (F := fun x : ℝ ↦ x ^ 3 - 1) isClosed_Ici
    (convex_Ici 0)
    (fun x _ y _ ↦ by
      rw [inner_real, show x ^ 3 - 1 - (y ^ 3 - 1) = (x - y) * (x ^ 2 + x * y + y ^ 2) by ring]
      have : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (x + y)]
      nlinarith [mul_nonneg (mul_self_nonneg (x - y)) this])
    (ContinuousOn.isHemicontinuousOn (by fun_prop) (convex_Ici 0)) (x₀ := 0) (mem_Ici.2 le_rfl)
    (isBounded_Icc (0 : ℝ) 1 |>.subset fun x hx ↦ by
      obtain ⟨hx, hlt⟩ := hx
      simp only [mem_Ici, inner_real, sub_zero] at hx hlt
      refine ⟨hx, ?_⟩
      by_contra! h
      have h3 : (0 : ℝ) < x ^ 3 - 1 := by
        nlinarith [mul_pos (by linarith : (0 : ℝ) < x - 1) (by nlinarith : (0 : ℝ) < x ^ 2 + x + 1)]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < x) h3])

/-- A variational inequality in `ℝ²`: `F x = x - (2, 0)` on the closed unit disk, by the
**Hartman–Stampacchia theorem for monotone operators** on bounded sets. -/
example : ∃ x, IsVISolution (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (fun x ↦ x - EuclideanSpace.single 0 2) x :=
  exists_isVISolution_of_monotoneOn_of_isBounded isClosed_closedBall (convex_closedBall _ _)
    isBounded_closedBall (nonempty_closedBall.2 zero_le_one)
    (fun x _ y _ ↦ by rw [sub_sub_sub_cancel_right]; exact real_inner_self_nonneg)
    (ContinuousOn.isHemicontinuousOn (by fun_prop) (convex_closedBall _ _))

/-- A **unique solution** for the strongly monotone `F x = x - 1` on `[0, ∞)`; it is `1`. -/
example : ∃! x, IsVISolution (Ici (0 : ℝ)) (fun x ↦ x - 1) x :=
  existsUnique_isVISolution_of_stronglyMonotoneOn (K := Ici (0 : ℝ)) (F := fun x ↦ x - 1)
    isClosed_Ici (convex_Ici 0) nonempty_Ici (β := 1) one_pos
    (fun x _ y _ ↦ by
      rw [inner_real, Real.norm_eq_abs, sq_abs, show x - 1 - (y - 1) = x - y by ring]
      linarith [sq (x - y)])
    (ContinuousOn.isHemicontinuousOn (F := fun x : ℝ ↦ x - 1) (by fun_prop) (convex_Ici 0))

/-- The nonexpansive fixed point theorem [Granas–Dugundji, Theorem (4.4.8)][GranasDugundji2003]
for `G x = 2 - x` on `[0, 1]`, which is not a self-map but points into `[0, 1]`
(`x + (2 - 2 x) / 2 = 1`); the fixed point is `1`. -/
example : ∃ x ∈ Icc (0 : ℝ) 1, IsFixedPt (fun x ↦ 2 - x) x :=
  exists_isFixedPt_of_lipschitzOnWith_of_exists_add_smul_mem isClosed_Icc (convex_Icc 0 1)
    (isBounded_Icc 0 1) (nonempty_Icc.2 zero_le_one)
    (LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [Real.dist_eq, Real.dist_eq, show 2 - x - (2 - y) = -(x - y) by ring, abs_neg]
      simp)
    fun x _ _ ↦ ⟨1 / 2, by norm_num, by rw [smul_eq_mul]; constructor <;> linarith⟩

/-- The **Minty–Browder theorem**: `x + x³` is surjective on `ℝ`. -/
example : Surjective fun x : ℝ ↦ x + x ^ 3 := by
  refine surjective_of_monotone_of_coercive (x₀ := 0)
    (isMonotoneOp_singleton_iff.2 fun x y ↦ ?_)
    (ContinuousOn.isHemicontinuousOn (F := fun x : ℝ ↦ x + x ^ 3) (by fun_prop) convex_univ)
    fun r ↦ ?_
  · rw [inner_real, show x + x ^ 3 - (y + y ^ 3) = (x - y) * (1 + x ^ 2 + x * y + y ^ 2) by ring]
    have : 0 ≤ 1 + x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (x + y)]
    nlinarith [mul_nonneg (mul_self_nonneg (x - y)) this]
  · refine (isBounded_closedBall (x := (0 : ℝ)) (r := |r|)).subset fun x hx ↦ ?_
    simp only [mem_ofPred_eq, inner_real, sub_zero, Real.norm_eq_abs] at hx
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have : |x| * |x| ≤ |r| * |x| := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg x)]
      nlinarith [le_abs_self r, abs_nonneg x, pow_two_nonneg (x ^ 2)]
    rcases (abs_nonneg x).lt_or_eq with h | h
    · exact le_of_mul_le_mul_right this h
    · rw [← h]
      exact abs_nonneg r

/-- **Stampacchia's theorem** for `a x y = 2 x y` and `l x = 3 x` on `[1, 2]` (the solution is
`3/2`). -/
example : ∃! y, y ∈ Icc (1 : ℝ) 2 ∧ ∀ x ∈ Icc (1 : ℝ) 2,
    ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) y (y - x) ≤
      ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (y - x) :=
  existsUnique_le_of_isCoercive
    ⟨2, two_pos, fun u ↦ by simp [Real.norm_eq_abs, ← sq]; nlinarith [sq_abs u]⟩ _
    isClosed_Icc (convex_Icc 1 2) (nonempty_Icc.2 one_le_two)

/-- **Stampacchia's theorem** with a solution on the boundary: `a x y = 2 x y` and `l x = 5 x` on
`[1, 2]`; the solution is `2`. -/
example : ∃! y, y ∈ Icc (1 : ℝ) 2 ∧ ∀ x ∈ Icc (1 : ℝ) 2,
    ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) y (y - x) ≤
      ((5 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (y - x) :=
  existsUnique_le_of_isCoercive
    ⟨2, two_pos, fun u ↦ by simp [Real.norm_eq_abs, ← sq]; nlinarith [sq_abs u]⟩ _
    isClosed_Icc (convex_Icc 1 2) (nonempty_Icc.2 one_le_two)

end VariationalInequality

/-! ### `WeakConvergence` -/

/-- The infimum of `x²` is `0`. -/
theorem iInf_sq : ⨅ y : ℝ, ((y ^ 2 : ℝ) : EReal) = 0 :=
  le_antisymm (iInf_le_of_le 0 (by simp)) (le_iInf fun y ↦ EReal.coe_nonneg.2 (sq_nonneg y))

/-- A minimizing sequence `1 / (k + 1)` of `x²` and its limit. -/
example := ConvexFun.isMinOn_of_tendsto_toWeakSpace (convexFun_coe_iff.2 sq_convex) sq_lsc
  (x := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
  (by
    rw [iInf_sq]
    have h : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    have := (continuous_coe_real_ereal.tendsto 0).comp h
    rwa [EReal.coe_zero] at this)
  (z := 0) (φ := id) strictMono_id
  (tendsto_toWeakSpace_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat)

/-! ### `Yosida` -/

/-- The Yosida approximation of `∂ι_[0,1]` with `γ = 1` is `1`-Lipschitz. -/
example := ι01_maximalMonotone.lipschitzWith_yosidaApprox one_pos

/-! ### Smaller items of M16

`SmoothConvex`, `UniformConvexity` (quasiconvexity), `Cocoercive`, `ProxCalculus`, `Subgradient`,
`Algorithms` (subgradient method) and `Lasso`. -/

/-- `x²` is strictly convex, from its strictly monotone gradient `2 x`. -/
example : StrictConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) :=
  strictConvexOn_of_inner_sub_sub_pos convex_univ
    (fun x _ ↦ HasGradientAt.hasGradientWithinAt (sq_hasGradientAt x))
    fun x _ y _ hxy ↦ by
      have := sq_pos_of_ne_zero (sub_ne_zero.2 hxy)
      rw [Real.inner_apply]
      nlinarith

/-- The first-order condition for the quasiconvex, nonconvex `x³` at `1`, with `y = 0`. -/
example := QuasiconvexOn.inner_sub_nonpos_of_hasGradientAt (f := fun x : ℝ ↦ x ^ 3) (s := univ)
  (x := 1) (y := 0) (g := 3) (Odd.strictMono_pow (by decide : Odd 3)).monotone.quasiconvexOn
  (mem_univ _) (mem_univ _) (by simpa using (hasDerivAt_pow 3 (1 : ℝ)).hasGradientAt)
  (by norm_num)

/-- `x²` has a `2`-Lipschitz gradient since `‖x‖² - x² = 0` is convex. -/
example := (convexOn_div_two_mul_norm_sq_sub_iff (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
  (L := 2) sq_convex sq_hasGradientAt (by norm_num)).1 (by
    have e : (fun x : ℝ ↦ 2 / 2 * ‖x‖ ^ 2 - x ^ 2) = fun _ ↦ 0 := by
      funext x
      simp
    rw [e]
    exact convexOn_const 0 convex_univ)

/-- The gradient `2 x` of `x²` and its suboptimality, `‖2 x‖² ≤ 2 · 2 (x² - 0)`. -/
example (x : ℝ) := norm_sq_le_two_mul_mul_sub_of_isMinOn (f := fun x : ℝ ↦ x ^ 2)
  (f' := fun x ↦ 2 * x) (L := 2) sq_hasGradientAt (by norm_num) two_mul_lipschitz isMinOn_sq x

/-- The projection onto `[0, 1]` perturbed by `(y - 1)² / 2`. -/
example (x : ℝ) := ι01_convex.prox_add_mul_norm_sub_sq ι01_lsc (l := 1) (by norm_num) 1 x

/-- The projection onto `[0, 1]` perturbed by `-(y - 1)² / 4`, which is not convex. -/
example (x : ℝ) := ι01_convex.prox_add_mul_norm_sub_sq ι01_lsc (l := -1 / 2) (by norm_num) 1 x

/-- `1/2 ∈ ∂|·| 0`. -/
example : (1 / 2 : ℝ) ∈ subdifferential (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) 0 := by
  rw [subdifferential_abs_zero]
  norm_num

/-- `∂‖·‖ (1, 0) = {(1, 0)}` on `ℝ²`. -/
example : subdifferential (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ : EReal))
    (EuclideanSpace.single 0 1) = {EuclideanSpace.single 0 1} := by
  rw [subdifferential_norm_of_ne_zero (by simp)]
  simp

/-- The subgradient method for `x²` from `1` with the steps `1 / (2 (k + 2))`: the iterates are
`1 / (k + 1)`, and the best value tends to `0`. -/
example := subgradientMethod_tendsto_inf'_of_tendsto_zero (f := fun x : ℝ ↦ x ^ 2)
  (x := fun k ↦ 1 / ((k : ℝ) + 1)) (u := fun k ↦ 2 * (1 / ((k : ℝ) + 1)))
  (t := fun k ↦ 1 / (2 * ((k : ℝ) + 2))) (G := 2)
  (fun k ↦ hasSubgradientAt_coe_of_hasGradientAt sq_convex (sq_hasGradientAt _))
  (fun k ↦ by
    simp only [smul_eq_mul]
    push_cast
    field_simp
    ring)
  (fun k ↦ by positivity)
  (fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (1 : ℝ) ≤ k + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact this
    linarith)
  isMinOn_sq
  (tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos))
  (by
    refine tendsto_atTop_mono (fun N ↦ ?_)
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
        (show (0 : ℝ) < 1 / 4 by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (0 : ℝ) ≤ i := i.cast_nonneg
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith)

/-- The subgradient method for `|x|` with steps of fixed length `2`: the iterates `(-1)ᵏ`. -/
example (y : ℝ) {N : ℕ} (hN : 0 < N) :=
  exists_subgradientMethod_le_of_mul_norm_eq_const (f := fun x : ℝ ↦ |x|)
    (x := fun k ↦ (-1) ^ k) (u := fun k ↦ (-1) ^ k) (t := fun _ ↦ 2) (G := 1) (s := 2)
    (fun k ↦ hasSubgradientAt_coe_iff.2 fun y ↦ by
      rw [Real.inner_apply]
      rcases neg_one_pow_eq_or ℝ k with h | h <;> simp only [h, abs_one, abs_neg] <;>
        linarith [le_abs_self y, neg_abs_le y])
    (fun k ↦ by simp only [pow_succ, smul_eq_mul]; ring)
    (fun _ ↦ by norm_num) (by norm_num) (fun k _ ↦ by simp) (fun k ↦ by simp) y hN

/-- The subgradient method for `|x|` from `10` with steps of length `1`: the iterates
`10, 9, …, 1, 0, 0, …` reach the minimizer, where the subgradient `0` is taken. -/
example (y : ℝ) {N : ℕ} (hN : 0 < N) :=
  exists_subgradientMethod_le_of_mul_norm_eq_const (f := fun x : ℝ ↦ |x|)
    (x := fun k ↦ if k < 10 then 10 - (k : ℝ) else 0) (u := fun k ↦ if k < 10 then 1 else 0)
    (t := fun _ ↦ 1) (G := 1) (s := 1)
    (fun k ↦ hasSubgradientAt_coe_iff.2 fun y ↦ by
      rw [Real.inner_apply]
      split_ifs with hk
      · have : (k : ℝ) < 10 := by exact_mod_cast hk
        rw [abs_of_pos (by linarith)]
        linarith [le_abs_self y]
      · simp)
    (fun k ↦ by
      simp only [smul_eq_mul, one_mul]
      split_ifs with h1 h2 h2
      · push_cast
        ring
      · omega
      · have : k = 9 := by omega
        subst this
        norm_num
      · simp)
    (fun _ ↦ zero_le_one) one_pos (fun k hk ↦ by split_ifs at hk ⊢ <;> simp_all)
    (fun k ↦ by split_ifs <;> simp) y hN
/-- `|·|` is `1`-Lipschitz, so its subgradients have norm at most `1`. -/
example := (lipschitzWith_iff_norm_le (f := fun x : ℝ ↦ |x|)
  (by convert convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ)) using 1)
  continuous_abs (K := 1)).1 (LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)

/-- The vector `(1, 1)`. -/
abbrev oneOne : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- The LASSO operator `x ↦ x₁ + x₂ = ⟪(1, 1), x⟫`, from `ℝ²` to `ℝ`, with `‖A‖² = 2`. -/
abbrev lassoA : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ oneOne

/-- `‖A‖² = ‖(1, 1)‖² = 2`. -/
theorem norm_lassoA_sq : ‖lassoA‖ ^ 2 = 2 := by
  rw [innerSL_apply_norm, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]
  norm_num

/-- ISTA iterates for LASSO. -/
def lassoIstaSeq {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) (μ γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | k + 1 => WithLp.toLp 2 fun i ↦ softThreshold (γ * μ)
      ((lassoIstaSeq A b μ γ x₀ k - γ • A.adjoint (A (lassoIstaSeq A b μ γ x₀ k) - b)) i)

/-- FISTA iterates for LASSO, as pairs `(x k, y k)`. -/
def lassoFistaSeq {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) (μ L : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := lassoFistaSeq A b μ L t x₀ k
    let x := WithLp.toLp 2 fun i ↦ softThreshold (L⁻¹ * μ)
      ((p.2 - L⁻¹ • A.adjoint (A p.2 - b)) i)
    (x, x + ((t k - 1) / t (k + 1)) • (x - p.1))

/-- ISTA for the LASSO problem `min (x₁ + x₂ - 1)² / 2 + ‖x‖₁ / 2` on `ℝ²` with step `1/2`; its
minimizers are not `0` (for example `(1/2, 0)`). -/
example (x₀ y : EuclideanSpace ℝ (Fin 2)) (N : ℕ) :=
  ista_rate_lasso lassoA 1 (μ := 1 / 2) (by norm_num) (γ := 1 / 2) (by norm_num)
    (by rw [norm_lassoA_sq]; norm_num) (x := lassoIstaSeq lassoA 1 (1 / 2) (1 / 2) x₀)
    (fun _ ↦ rfl) y N

/-- FISTA for the same LASSO problem, with the step `1 / L = 1 / ‖A‖² = 1/2`. -/
example (x₀ z : EuclideanSpace ℝ (Fin 2)) (N : ℕ) :=
  fista_rate_lasso lassoA 1 (μ := 1 / 2) (by norm_num) (L := 2) two_pos norm_lassoA_sq.le
    (x := fun k ↦ (lassoFistaSeq lassoA 1 (1 / 2) 2 btWeights x₀ k).1)
    (y := fun k ↦ (lassoFistaSeq lassoA 1 (1 / 2) 2 btWeights x₀ k).2) (t := btWeights) rfl
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) z N

/-! ### Line search -/

section LineSearch

open scoped InnerProductSpace

/-- The step `1/2` from `x = 1` along `p = -1` satisfies the strong Wolfe conditions for `x²`
with `c₁ = 1/4`, `c₂ = 1/2`, and also the Wolfe conditions; it is not the exact minimizer of
`(1 - α)²`. -/
theorem sq_strongWolfe :
    StrongWolfeConditions (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 4) (1 / 2) 1 (-1) (1 / 2) := by
  refine ⟨?_, ?_⟩ <;> simp only [ArmijoCondition, inner_real, smul_eq_mul] <;> norm_num

example : WolfeConditions (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 4) (1 / 2) 1 (-1) (1 / 2) :=
  sq_strongWolfe.wolfeConditions (by rw [inner_real]; norm_num)

/-- An interval of strong Wolfe steps for `x²` from `1` along `-1` [NW, Lemma 3.1]. -/
example : ∃ a b, 0 < a ∧ a < b ∧ ∀ α ∈ Ioo a b, StrongWolfeConditions (fun x : ℝ ↦ x ^ 2)
    (fun x ↦ 2 * x) (1 / 4) (1 / 2) 1 (-1) α :=
  exists_Ioo_strongWolfeConditions (fun t _ ↦ sq_hasGradientAt _)
    (by fun_prop : Continuous fun t : ℝ ↦ ⟪2 * (1 + t • (-1 : ℝ)), (-1 : ℝ)⟫_ℝ).continuousOn
    ⟨0, by rintro _ ⟨t, -, rfl⟩; positivity⟩ (by norm_num) (by norm_num) (by norm_num)
    (by rw [inner_real]; norm_num)

/-- **Armijo backtracking backtracks**: for `x²` at `1` along `-f' 1 = -2` with `c₁ = 1/2`, the
trial step `1` fails the Armijo condition (`(1 - 2)² = 1 > 1 - 2`) and the next trial step `1/3`
passes it. -/
theorem backtrack_armijo_sq_one :
    backtrack (ArmijoCondition (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 2) 1 (-(2 * 1))) 1
      (1 / 3) = 1 / 3 := by
  set P := ArmijoCondition (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 2) 1 (-(2 * 1))
  have h0 : ¬ P (1 * (1 / 3) ^ 0) := by
    simp only [P, ArmijoCondition, inner_real, smul_eq_mul]
    norm_num
  have h1 : P (1 * (1 / 3) ^ 1) := by
    simp only [P, ArmijoCondition, inner_real, smul_eq_mul]
    norm_num
  have hm : sInf {i : ℕ | P (1 * (1 / 3) ^ i)} = 1 := by
    refine le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.2 fun h ↦ h0 ?_)
    have := Nat.sInf_mem (s := {i : ℕ | P (1 * (1 / 3) ^ i)}) ⟨1, h1⟩
    rwa [h] at this
  rw [backtrack, hm]
  norm_num

/-- Steepest descent for `x²` with Armijo backtracking from the trial step `1`, `β = 1/3`,
`c₁ = 1/2`. -/
noncomputable def sdArmijo (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => sdArmijo x₀ k - backtrack (ArmijoCondition (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x)
      (1 / 2) (sdArmijo x₀ k) (-(2 * sdArmijo x₀ k))) 1 (1 / 3) • (2 * sdArmijo x₀ k)

/-- The first step from `1` backtracks to `1/3`, so `x 1 = 1/3`. -/
example : sdArmijo 1 1 = 1 / 3 := by
  simp only [sdArmijo]
  rw [backtrack_armijo_sq_one]
  norm_num

/-- Global convergence of steepest descent with Armijo backtracking for `x²`. -/
example (x₀ : ℝ) := steepestDescent_armijo_summable (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
    (L := 2) sq_hasGradientAt (by norm_num) two_mul_lipschitz (c₁ := 1 / 2) (by norm_num)
    (by norm_num) (τ := 1) (β := 1 / 3) one_pos (by norm_num) (by norm_num) (σ := fun _ ↦ 1)
    (x := sdArmijo x₀) (fun _ ↦ min_le_left _ _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩

/-- The rate of steepest descent with Armijo backtracking for `x²` (`c₁ = 1/2`). -/
example (x₀ y : ℝ) (N : ℕ) := steepestDescent_armijo_rate (f := fun x : ℝ ↦ x ^ 2)
    (f' := fun x ↦ 2 * x) (L := 2) sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz
    (c₁ := 1 / 2) (by norm_num) (by norm_num) (τ := 1) (β := 1 / 3) one_pos (by norm_num)
    (by norm_num) (σ := fun _ ↦ 1) (x := sdArmijo x₀) (fun _ ↦ min_le_left _ _) (fun _ ↦ rfl)
    (fun _ ↦ rfl) y N

/-- The rate of steepest descent with Armijo backtracking for `x²` with the trial step `τ = 1`,
in the form for every `c₁ ∈ (0, 1)`. -/
example (x₀ y : ℝ) (N : ℕ) := steepestDescent_armijo_rate_of_le (f := fun x : ℝ ↦ x ^ 2)
    (f' := fun x ↦ 2 * x) (L := 2) sq_convex sq_hasGradientAt (by norm_num) two_mul_lipschitz
    (c₁ := 1 / 2) (by norm_num) (by norm_num) (τ := 1) (β := 1 / 3) one_pos (by norm_num)
    (by norm_num) (σ := fun _ ↦ 1) (x := sdArmijo x₀) (fun _ ↦ min_le_left _ _) (fun _ ↦ le_rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) y N

/-- Wolfe steps `1/2` along `p k = -x k` for `x²` from `1`, with the iterates `2⁻ᵏ`: Zoutendijk's
theorem and the angle condition with `δ = 1` give `f' (x k) → 0`. -/
example := tendsto_gradient_of_wolfeConditions (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
    (x := fun k ↦ (1 / 2 : ℝ) ^ k) (p := fun k ↦ -(1 / 2 : ℝ) ^ k) (α := fun _ ↦ 1 / 2)
    (c₁ := 1 / 4) (c₂ := 1 / 2) (L := 2) (δ := 1)
    (fun k ↦ by simp only [smul_eq_mul]; ring) (fun _ ↦ by norm_num)
    (fun k ↦ by rw [inner_real]; have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k; nlinarith)
    (fun k ↦ by
      have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
      refine ⟨?_, ?_⟩ <;> simp only [ArmijoCondition, inner_real, smul_eq_mul] <;> nlinarith)
    (by norm_num) (by norm_num) (fun y z _ _ ↦ two_mul_lipschitz y z)
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ one_pos (fun k ↦ by
      rw [inner_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 / 2) ^ k)]
      nlinarith)

end LineSearch

/-! ### Quasi-Newton methods -/

section QuasiNewton

open Asymptotics Topology
open scoped InnerProductSpace
open InnerProductSpace (rankOne)

/-- The inner product on `ℝ²`. -/
theorem inner_euclidean_two (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The identity is symmetric. -/
theorem isSymmetric_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun _ _ ↦ rfl

/-- The identity is positive definite. -/
theorem inner_id_self_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E)
    (hz : z ≠ 0) : 0 < ⟪ContinuousLinearMap.id ℝ E z, z⟫_ℝ := by
  rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.2 hz) 2

/-- **One BFGS step** on `ℝ²` from `B = id` with `s = (1, 0)` and `y = (2, 1)`
(`⟪y, s⟫ = 2 > 0`) gives the positive definite `B⁺ = [[2, 1], [1, 3/2]]`, which is not a multiple
of the identity, satisfies the secant equation `B⁺ s = y` and has determinant `2`. -/
example : (∀ z, z ≠ 0 → 0 < ⟪bfgsUpdate (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      !₂[1, 0] !₂[2, 1] z, z⟫_ℝ) ∧
    bfgsUpdate (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) !₂[1, 0] !₂[2, 1]
      !₂[1, 0] = !₂[2, 1] ∧
    LinearMap.det (bfgsUpdate (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      !₂[1, 0] !₂[2, 1] : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 2 := by
  have hτ : ⟪(!₂[2, 1] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0]⟫_ℝ = 2 := by
    rw [inner_euclidean_two]
    simp
  have hσ : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)),
      ContinuousLinearMap.id ℝ _ !₂[1, 0]⟫_ℝ = 1 := by
    rw [ContinuousLinearMap.id_apply, inner_euclidean_two]
    simp
  refine ⟨fun z hz ↦ inner_bfgsUpdate_apply_self_pos isSymmetric_id inner_id_self_pos
    (by rw [hτ]; norm_num) hz, bfgsUpdate_apply_self (by rw [hσ]; norm_num) (by rw [hτ]; norm_num),
    ?_⟩
  rw [det_bfgsUpdate isSymmetric_id (by rw [hσ]; norm_num), hσ, hτ]
  simp

/-- In one dimension, the BFGS update with `y = 2 s` (the change of gradients of `x²`) is
`2 id`, the Hessian of `x²`, from any `B = c id`. -/
theorem bfgsUpdate_real_two {c s : ℝ} (hs : s ≠ 0) :
    bfgsUpdate (c • ContinuousLinearMap.id ℝ ℝ) s (2 * s) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext_ring ?_
  simp only [bfgsUpdate_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_real, smul_eq_mul]
  field_simp
  ring

/-- The Hessian approximations of a BFGS run for `x²` from `B 0 = id`. -/
noncomputable def bfgsB : ℕ → ℝ →L[ℝ] ℝ
  | 0 => (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  | _ + 1 => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

/-- The directions of the BFGS run: `p 0 = -2`, then the Newton directions `-x k`. -/
noncomputable def bfgsP : ℕ → ℝ
  | 0 => -2
  | k + 1 => -(1 / 2) ^ (k + 1)

/-- The steps of the BFGS run: `1/4`, then `1/2`; all are Wolfe steps, none is exact. -/
noncomputable def bfgsα : ℕ → ℝ
  | 0 => 1 / 4
  | _ + 1 => 1 / 2

theorem bfgsRun_x (k : ℕ) : ((1 / 2 : ℝ) ^ (k + 1)) = (1 / 2) ^ k + bfgsα k • bfgsP k := by
  rcases k with _ | k <;> simp only [bfgsα, bfgsP, smul_eq_mul] <;> ring

theorem bfgsRun_wolfe (k : ℕ) : WolfeConditions (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 4)
    (1 / 2) ((1 / 2) ^ k) (bfgsP k) (bfgsα k) := by
  have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
  rcases k with _ | k
  · refine ⟨?_, ?_⟩ <;> simp only [ArmijoCondition, bfgsα, bfgsP, inner_real, smul_eq_mul] <;>
      norm_num
  · refine ⟨?_, ?_⟩ <;> simp only [ArmijoCondition, bfgsα, bfgsP, inner_real, smul_eq_mul] <;>
      nlinarith

/-- **Global convergence of BFGS** for `x²` (`m = L = 2`) from `B 0 = id`, with the Wolfe steps
`1/4, 1/2, 1/2, …` and the iterates `2⁻ᵏ`: the first update makes `B 1 = 2 id`, and the
gradients never vanish. In one dimension BFGS is the secant method (`B⁺ = y / s`); the
two-dimensional run below exercises the rank-two update. -/
example := bfgs_tendsto_of_strongConvexOn (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
    (x := fun k ↦ (1 / 2 : ℝ) ^ k) (p := bfgsP) (α := bfgsα) (B := bfgsB) (c₁ := 1 / 4)
    (c₂ := 1 / 2) (m := 2) sq_hasGradientAt two_pos sq_strongConvex two_mul_lipschitz
    (by simp only [bfgsB, one_smul]; exact isSymmetric_id) (fun z hz ↦ by
      simp only [bfgsB, one_smul]; exact inner_id_self_pos z hz)
    (fun k ↦ by
      have hs : (1 / 2 : ℝ) ^ (k + 1) - (1 / 2) ^ k ≠ 0 := by
        rw [pow_succ]
        have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
        nlinarith
      rw [show 2 * (1 / 2 : ℝ) ^ (k + 1) - 2 * (1 / 2) ^ k =
        2 * ((1 / 2) ^ (k + 1) - (1 / 2) ^ k) by ring]
      rcases k with _ | k <;> simp only [bfgsB] <;> exact (bfgsUpdate_real_two hs).symm)
    (fun k ↦ by
      rcases k with _ | k <;> simp only [bfgsB, bfgsP, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul] <;> ring)
    bfgsRun_x (fun k ↦ by rcases k with _ | k <;> norm_num [bfgsα]) bfgsRun_wolfe (by norm_num)
    (by norm_num)

/-- The identity of `ℝ²`. -/
noncomputable abbrev idR2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ _

/-- The squared norm on `ℝ²`. -/
theorem norm_sq_euclidean_two (a : EuclideanSpace ℝ (Fin 2)) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean_two]
  ring

/-- `x₁² + 2 x₂²` on `ℝ²`. -/
noncomputable def qf (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + 2 * x 1 ^ 2

/-- The gradient `(2 x₁, 4 x₂)` of `qf`. -/
noncomputable def qf' (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * x 0, 4 * x 1]

/-- The gradient of `qf`. -/
theorem qf_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) : HasGradientAt qf (qf' x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := x)).pow 2
  have h1 := (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := x)).pow 2).const_mul 2
  have hfun : qf = fun x ↦ (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x
      ^ 2 + 2 * (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x ^ 2 := by
    funext y
    simp [qf]
  rw [hfun]
  refine (h0.add h1).congr_fderiv ?_
  ext v
  simp [qf', inner_euclidean_two]
  ring

/-- `qf` is `2`-strongly convex. -/
theorem qf_strongConvex : StrongConvexOn univ 2 qf :=
  strongConvexOn_of_mul_norm_sub_sq_le_inner convex_univ
    (fun x _ ↦ HasGradientAt.hasGradientWithinAt (qf_hasGradientAt x)) fun x _ y _ ↦ by
      rw [norm_sq_euclidean_two, inner_euclidean_two]
      simp [qf']
      nlinarith [sq_nonneg (x 1 - y 1)]

/-- The gradient of `qf` is `4`-Lipschitz. -/
theorem qf'_lipschitz (x y : EuclideanSpace ℝ (Fin 2)) : ‖qf' x - qf' y‖ ≤ 4 * ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_euclidean_two,
    norm_sq_euclidean_two]
  simp [qf']
  nlinarith [sq_nonneg (x 0 - y 0)]

/-- The iterates of a BFGS run with exact line searches for `qf` from `(1, 1)`. -/
noncomputable def bfgs2X : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 1]
  | 1 => !₂[4 / 9, -1 / 9]
  | _ + 2 => 0

/-- Its directions. -/
noncomputable def bfgs2P : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[-2, -4]
  | 1 => !₂[-80 / 81, 20 / 81]
  | _ + 2 => 0

/-- Its steps, exact line searches `5/18` and `9/20`. -/
noncomputable def bfgs2α : ℕ → ℝ
  | 0 => 5 / 18
  | 1 => 9 / 20
  | _ + 2 => 1

/-- Its Hessian approximations, `B 0 = id` and the BFGS updates. -/
noncomputable def bfgs2B : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => idR2
  | k + 1 => bfgsUpdate (bfgs2B k) (bfgs2X (k + 1) - bfgs2X k)
      (qf' (bfgs2X (k + 1)) - qf' (bfgs2X k))

/-- `B 1 = [[46, 22], [22, 169]] / 45`, applied to the unit vectors. -/
example : bfgs2B 1 !₂[1, 0] = !₂[46 / 45, 22 / 45] ∧ bfgs2B 1 !₂[0, 1] = !₂[22 / 45, 169 / 45] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [bfgs2B, bfgs2X, bfgsUpdate_apply, inner_euclidean_two, norm_sq_euclidean_two, qf'] <;>
    norm_num

/-- The directions of the run solve `B k (p k) = -∇f (x k)`. -/
theorem bfgs2_hp (k : ℕ) : bfgs2B k (bfgs2P k) = -qf' (bfgs2X k) := by
  rcases k with _ | _ | k
  · ext i; fin_cases i <;> simp [bfgs2B, bfgs2P, bfgs2X, qf']
  · ext i; fin_cases i <;>
      simp [bfgs2B, bfgs2P, bfgs2X, bfgsUpdate_apply, inner_euclidean_two, norm_sq_euclidean_two,
        qf'] <;> norm_num
  · simp [bfgs2P, bfgs2X, qf']

/-- The iteration of the run. -/
theorem bfgs2_hx (k : ℕ) : bfgs2X (k + 1) = bfgs2X k + bfgs2α k • bfgs2P k := by
  rcases k with _ | _ | k
  · ext i; fin_cases i <;> simp [bfgs2P, bfgs2X, bfgs2α] <;> norm_num
  · ext i; fin_cases i <;> simp [bfgs2P, bfgs2X, bfgs2α] <;> norm_num
  · simp [bfgs2P, bfgs2X]

/-- The steps of the run are Wolfe steps. -/
theorem bfgs2_wolfe (k : ℕ) :
    WolfeConditions qf qf' (1 / 4) (1 / 2) (bfgs2X k) (bfgs2P k) (bfgs2α k) := by
  rcases k with _ | _ | k
  · refine ⟨?_, ?_⟩ <;>
      simp [ArmijoCondition, bfgs2P, bfgs2X, bfgs2α, inner_euclidean_two, qf, qf'] <;> norm_num
  · refine ⟨?_, ?_⟩ <;>
      simp [ArmijoCondition, bfgs2P, bfgs2X, bfgs2α, inner_euclidean_two, qf, qf'] <;> norm_num
  · refine ⟨?_, ?_⟩ <;> simp [ArmijoCondition, bfgs2P, bfgs2X]

/-- **Global convergence of BFGS** on `ℝ²` for `x₁² + 2 x₂²` from `(1, 1)` with `B 0 = id` and
exact line searches (Wolfe steps for `c₁ = 1/4 ≤ 1/2`, `c₂ = 1/2`): the iterates `(1, 1)`,
`(4/9, -1/9)`, `0, 0, …` reach the minimizer after two steps (quadratic termination) and stay
there, with `B 1 = [[46, 22], [22, 169]] / 45`. -/
example := bfgs_tendsto_of_strongConvexOn (f := qf) (f' := qf') (x := bfgs2X) (p := bfgs2P)
    (α := bfgs2α) (B := bfgs2B) (c₁ := 1 / 4) (c₂ := 1 / 2) (m := 2) (L := 4) qf_hasGradientAt
    two_pos qf_strongConvex qf'_lipschitz (fun _ _ ↦ rfl)
    (fun z hz ↦ by
      rw [bfgs2B, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 hz) 2)
    (fun _ ↦ rfl) bfgs2_hp bfgs2_hx (fun k ↦ by rcases k with _ | _ | k <;> norm_num [bfgs2α])
    bfgs2_wolfe (by norm_num) (by norm_num)

/-! Dennis–Moré on `ℝ²` -/

/-- The unit vector `e₀`. -/
noncomputable abbrev e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- The unit vector `e₁`. -/
noncomputable abbrev e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- `‖e₁‖ = 1`. -/
theorem norm_e1 : ‖e1‖ = 1 := by
  have h := norm_sq_euclidean_two e1
  simp only [e1] at h
  norm_num at h
  exact h.resolve_right (by linarith [norm_nonneg (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))])

/-- `B k = diag (1 + 2⁻ᵏ, 2)`. -/
noncomputable def dmB (k : ℕ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (1 + (1 / 2 : ℝ) ^ k) • rankOne ℝ e0 e0 + (2 : ℝ) • rankOne ℝ e1 e1

/-- `B k e₀ = (1 + 2⁻ᵏ) e₀`. -/
theorem dmB_e0 (k : ℕ) (c : ℝ) : dmB k (c • e0) = (c * (1 + (1 / 2) ^ k)) • e0 := by
  ext i; fin_cases i <;> simp [dmB, inner_euclidean_two, norm_sq_euclidean_two]

/-- The coefficients `a (k + 1) = a k 2⁻ᵏ / (1 + 2⁻ᵏ)` of the iterates `a k e₀`. -/
noncomputable def dmA : ℕ → ℝ
  | 0 => 1
  | k + 1 => dmA k * ((1 / 2) ^ k / (1 + (1 / 2) ^ k))

/-- `0 ≤ a k ≤ 2⁻ᵏ`. -/
theorem dmA_bounds (k : ℕ) : 0 ≤ dmA k ∧ dmA k ≤ (1 / 2) ^ k := by
  induction k with
  | zero => norm_num [dmA]
  | succ k ih =>
    have ht := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
    have ht1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hr0 : 0 ≤ (1 / 2 : ℝ) ^ k / (1 + (1 / 2) ^ k) := by positivity
    have hr1 : (1 / 2 : ℝ) ^ k / (1 + (1 / 2) ^ k) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [dmA, pow_succ]
    exact ⟨mul_nonneg ih.1 hr0, mul_le_mul ih.2 hr1 hr0 (by positivity)⟩

/-- **Dennis–Moré** on `ℝ²` for `G = id` (`A = id`) with `B k = diag (1 + 2⁻ᵏ, 2)`, which does
not converge to `A`, and the iterates `a k e₀` from `e₀`: `(B k - A) (p k) = 2⁻ᵏ p k = o(p k)`, so
the convergence is superlinear (`isLittleO_sub_iff_dennisMore_of_injective`), and the converse
direction (`dennisMore_of_isLittleO_sub`) gives the condition back. -/
example : ((fun k ↦ dmA (k + 1) • e0 - 0) =o[atTop] fun k ↦ dmA k • e0 - 0) ∧
    (fun k ↦ (dmB k - idR2) (-(dmA k / (1 + (1 / 2) ^ k)) • e0)) =o[atTop]
      (fun k ↦ -(dmA k / (1 + (1 / 2) ^ k)) • e0) ∧ ∀ k, dmB k e1 = (2 : ℝ) • e1 := by
  set p : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ -(dmA k / (1 + (1 / 2) ^ k)) • e0
  have hx : ∀ k, dmA (k + 1) • e0 = dmA k • e0 + p k := fun k ↦ by
    have : (0 : ℝ) < 1 + (1 / 2) ^ k := by positivity
    simp only [p, dmA, ← add_smul]
    congr 1
    field_simp
    ring
  have hB : ∀ k, dmB k (p k) = -id (dmA k • e0) := fun k ↦ by
    have : (0 : ℝ) < 1 + (1 / 2) ^ k := by positivity
    simp only [p, dmB_e0, id, ← neg_smul]
    congr 1
    field_simp
  have hlim : Tendsto (fun k ↦ dmA k • e0) atTop (𝓝 0) := by
    have := (squeeze_zero (fun k ↦ (dmA_bounds k).1) (fun k ↦ (dmA_bounds k).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).smul_const e0
    simpa using this
  have hDM : (fun k ↦ (dmB k - idR2) (p k)) =o[atTop] p := by
    have h1 : (fun k ↦ (dmB k - idR2) (p k)) =
        fun k ↦ (1 / 2 : ℝ) ^ k • p k := by
      funext k
      simp only [p, sub_apply, dmB_e0, ContinuousLinearMap.id_apply, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [h1]
    simpa using ((isLittleO_one_iff ℝ).2 (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).smul_isBigO (isBigO_refl p atTop)
  have hsup := (isLittleO_sub_iff_dennisMore_of_injective (G := id) (hasFDerivAt_id 0) rfl
    hx hB
    hlim (fun _ _ h ↦ h)).2 hDM
  refine ⟨hsup, dennisMore_of_isLittleO_sub (G := id) (hasFDerivAt_id 0) rfl hx hB hsup,
    fun k ↦ ?_⟩
  ext i; fin_cases i <;> simp [dmB, inner_euclidean_two, norm_e1]

end QuasiNewton

/-! ### Rates of line search methods -/

section LineSearchRates

open Asymptotics Topology
open scoped InnerProductSpace
open InnerProductSpace (rankOne)

/-- The unit vector `e₁ = (0, 1)` of `ℝ²`. -/
abbrev ke : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- The matrix `Q = diag (1, 3)` on `ℝ²`, as `id + 2 e₁ e₁ᵀ`. -/
def kQ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ _ + (2 : ℝ) • rankOne ℝ ke ke

/-- The coordinates of `Q z`: `(z₀, 3 z₁)`. -/
theorem kQ_apply (z : EuclideanSpace ℝ (Fin 2)) : kQ z 0 = z 0 ∧ kQ z 1 = 3 * z 1 :=
  ⟨by simp [kQ, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left],
    by simp [kQ, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]; ring⟩

/-- `⟪Q u, v⟫ = u₀ v₀ + 3 u₁ v₁`. -/
theorem inner_kQ (u v : EuclideanSpace ℝ (Fin 2)) : ⟪kQ u, v⟫_ℝ = u 0 * v 0 + 3 * u 1 * v 1 := by
  rw [inner_euclidean_two, (kQ_apply u).1, (kQ_apply u).2]

/-- `Q` is symmetric. -/
theorem kQ_isSymmetric :
    (kQ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
  fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_kQ, real_inner_comm, inner_kQ]
    ring

/-- `‖z‖² ≤ ⟪Q z, z⟫`. -/
theorem kQ_lower (z : EuclideanSpace ℝ (Fin 2)) : 1 * ‖z‖ ^ 2 ≤ ⟪kQ z, z⟫_ℝ := by
  rw [inner_kQ, norm_sq_euclidean_two]
  nlinarith [sq_nonneg (z 1)]

/-- `⟪Q z, z⟫ ≤ 3 ‖z‖²`. -/
theorem kQ_upper (z : EuclideanSpace ℝ (Fin 2)) : ⟪kQ z, z⟫_ℝ ≤ 3 * ‖z‖ ^ 2 := by
  rw [inner_kQ, norm_sq_euclidean_two]
  nlinarith [sq_nonneg (z 0)]

/-- The quadratic `f z = ⟪Q z, z⟫ / 2 = (z₀² + 3 z₁²) / 2`. -/
def kf (z : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪kQ z, z⟫_ℝ / 2 - ⟪(0 : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ

/-- The zigzag iterates `2⁻ᵏ (1, (-1)ᵏ / 3)` of steepest descent with exact line searches. -/
def kx (k : ℕ) : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2) ^ k, (1 / 2) ^ k * (-1) ^ k / 3]

/-- The coordinates of the iterates. -/
theorem kx_apply (k : ℕ) : kx k 0 = (1 / 2) ^ k ∧ kx k 1 = (1 / 2) ^ k * (-1) ^ k / 3 := by
  simp [kx]

/-- `((-1)ᵏ)² = 1`. -/
theorem neg_one_pow_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- The exact step from `kx k` is `1/2`. -/
theorem kx_step (k : ℕ) : ‖kQ (kx k) - 0‖ ^ 2 / ⟪kQ (kQ (kx k) - 0), kQ (kx k) - 0⟫_ℝ = 1 / 2 := by
  have hσ := neg_one_pow_sq k
  have hs : 0 < ((1 : ℝ) / 2) ^ k := by positivity
  rw [sub_zero, norm_sq_euclidean_two, inner_kQ, (kQ_apply _).1, (kQ_apply _).2, (kx_apply k).1,
    (kx_apply k).2]
  have hd : (1 / 2 : ℝ) ^ k * (1 / 2) ^ k + 3 * (3 * ((1 / 2) ^ k * (-1) ^ k / 3)) *
      (3 * ((1 / 2) ^ k * (-1) ^ k / 3)) ≠ 0 :=
    ne_of_gt (by nlinarith [mul_pos hs hs, sq_nonneg ((1 / 2 : ℝ) ^ k * (-1) ^ k)])
  rw [div_eq_iff hd]
  linear_combination (-(1 / 2) * ((1 / 2) ^ k) ^ 2) * hσ

/-- The iterates are the exact line search steps (3.26) of NW. -/
theorem kx_succ (k : ℕ) : kx (k + 1) = kx k - (‖kQ (kx k) - 0‖ ^ 2 /
    ⟪kQ (kQ (kx k) - 0), kQ (kx k) - 0⟫_ℝ) • (kQ (kx k) - 0) := by
  rw [kx_step, sub_zero]
  ext i
  fin_cases i
  · simp [(kQ_apply _).1, kx, pow_succ]
    ring
  · simp [(kQ_apply _).2, kx, pow_succ]
    ring

/-- `f (x k) = 2/3 · 4⁻ᵏ`. -/
theorem kf_kx (k : ℕ) : kf (kx k) = 2 / 3 * (1 / 4) ^ k := by
  have hσ := neg_one_pow_sq k
  rw [kf, inner_kQ, (kx_apply k).1, (kx_apply k).2, inner_zero_left, sub_zero,
    show (1 / 4 : ℝ) ^ k = ((1 / 2) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  linear_combination (((1 / 2) ^ k) ^ 2 / 6) * hσ

/-- **Steepest descent with exact line searches on `Q = diag (1, 3)` attains the rate of
[NW, Theorem 3.3]**: the zigzag iterates `2⁻ᵏ (1, (-1)ᵏ / 3)` are exact line search steps, the
theorem gives `f (x N) ≤ ((3 - 1) / (3 + 1))^(2 N) f (x 0) = 4⁻ᴺ f (x 0)`, and this holds with
equality. -/
example (N : ℕ) : kf (kx N) - kf 0 ≤ ((3 - 1) / (3 + 1)) ^ (2 * N) * (kf (kx 0) - kf 0) ∧
    kf (kx N) = ((3 - 1) / (3 + 1)) ^ (2 * N) * kf (kx 0) := by
  have hx : ∀ k, ∀ t : ℝ, 0 ≤ t → kf (kx (k + 1)) ≤ kf (kx k - t • (kQ (kx k) - 0)) :=
    fun k t _ ↦ by
      rw [kx_succ]
      exact quadratic_le_sub_smul kQ_isSymmetric (fun z ↦ rfl) one_pos kQ_lower (kx k) t
  refine ⟨(quadratic_steepestDescent_rate (f := kf) kQ_isSymmetric (fun z ↦ rfl) one_pos
    kQ_lower kQ_upper (map_zero kQ) hx N).1, ?_⟩
  rw [kf_kx, kf_kx, pow_mul]
  norm_num
  ring

/-- **Linear rate of steepest descent with Armijo backtracking** for the `2`-strongly convex `x²`
with `L = 2`, `c₁ = 1/2`, trial step `1`, `β = 1/3`: the factor is
`1 - 2 · 1/2 · 2 · min 1 (1/6) = 2/3`. -/
example (x₀ : ℝ) (N : ℕ) : sdArmijo x₀ N ^ 2 - 0 ^ 2 ≤
    (1 - 2 * (1 / 2) * 2 * min 1 (2 * (1 / 3) * (1 - 1 / 2) / 2)) ^ N *
      (sdArmijo x₀ 0 ^ 2 - 0 ^ 2) :=
  steepestDescent_armijo_linear_rate_of_strongConvexOn (f := fun x : ℝ ↦ x ^ 2)
    (f' := fun x ↦ 2 * x) (L := 2) sq_strongConvex (by norm_num) sq_hasGradientAt (by norm_num)
    two_mul_lipschitz (c₁ := 1 / 2) (by norm_num) (by norm_num) (τ := 1) (β := 1 / 3) one_pos
    (by norm_num) (by norm_num) (σ := fun _ ↦ 1) (fun _ ↦ min_le_left _ _) (fun _ ↦ rfl)
    (fun _ ↦ rfl) isMinOn_sq N

/-- The sequence `x₀, 0, 0, …`: one exact line search step for `x²` or `x² / 2 + x⁴ / 4`. -/
def oneStep (x₀ : ℝ) (k : ℕ) : ℝ := if k = 0 then x₀ else 0

/-- **Linear rate of steepest descent with exact line searches** for `x²`: the exact step reaches
the minimizer, and the factor `1 - μ / L` is `0`. -/
example (x₀ : ℝ) (N : ℕ) := steepestDescent_exact_linear_rate_of_strongConvexOn
    (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (x := oneStep x₀) sq_strongConvex
    (by norm_num) sq_hasGradientAt (by norm_num) two_mul_lipschitz
    (fun k t _ ↦ by simp [oneStep]; positivity)
    isMinOn_sq N

/-- The exact minimizer `0` of `x²` along `-1` from `1` (step `1`) satisfies the Goldstein
conditions with `c = 1/4` ([NW, Exercise 3.4]). -/
theorem sq_goldstein :
    GoldsteinConditions (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 4) 1 (-1) 1 := by
  refine ⟨?_, ?_⟩ <;> simp only [ArmijoCondition, inner_real, smul_eq_mul] <;> norm_num

/-- **Existence of Goldstein steps** for `x²` from `1` along `-1`, on the Armijo line. -/
example : ∃ α > 0, GoldsteinConditions (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 4) 1 (-1) α ∧
    (1 + α • (-1 : ℝ)) ^ 2 = 1 ^ 2 + 1 / 4 * α * ⟪2 * (1 : ℝ), -1⟫_ℝ :=
  exists_goldsteinConditions (sq_hasGradientAt 1) (by fun_prop)
    ⟨0, by rintro _ ⟨t, -, rfl⟩; positivity⟩ (by norm_num) (by norm_num)
    (by rw [inner_real]; norm_num)

/-- Goldstein steps `1/2` along `p k = -x k` for `x²` from `1` (iterates `2⁻ᵏ`, `c = 1/4`, on the
boundary of the first condition): Zoutendijk's theorem with the angle condition, `δ = 1`. -/
example := tendsto_gradient_of_goldsteinConditions (f := fun x : ℝ ↦ x ^ 2)
    (f' := fun x ↦ 2 * x) (s := univ) (L := 2) convex_univ
    (fun y _ ↦ (sq_hasGradientAt y).hasGradientWithinAt) (fun y _ z _ ↦ two_mul_lipschitz y z)
    (x := fun k ↦ (1 / 2 : ℝ) ^ k) (p := fun k ↦ -(1 / 2 : ℝ) ^ k) (α := fun _ ↦ 1 / 2)
    (c := 1 / 4) (δ := 1) (subset_univ _)
    (fun k ↦ by simp only [smul_eq_mul]; ring) (fun _ ↦ by norm_num)
    (fun k ↦ by rw [inner_real]; have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k; nlinarith)
    (fun k ↦ by
      have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
      refine ⟨?_, ?_⟩ <;> simp only [ArmijoCondition, inner_real, smul_eq_mul] <;> nlinarith)
    (by norm_num) ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ one_pos (fun k ↦ by
      rw [inner_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 / 2) ^ k)]
      nlinarith)

/-- The gradient `x + x³` of `x² / 2 + x⁴ / 4`. -/
theorem quartic_hasGradientAt (y : ℝ) :
    HasGradientAt (fun x : ℝ ↦ x ^ 2 / 2 + x ^ 4 / 4) (y + y ^ 3) y := by
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + x ^ 4 / 4) (y + y ^ 3) y := by
    convert ((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 4) using 1
    push_cast
    ring
  exact h.hasGradientAt'

/-- `x + x³` has the strict derivative `1` at `0`. -/
theorem quartic_hasStrictFDerivAt :
    HasStrictFDerivAt (fun x : ℝ ↦ x + x ^ 3) (ContinuousLinearMap.id ℝ ℝ) 0 := by
  have h : HasStrictDerivAt (fun x : ℝ ↦ x + x ^ 3) 1 0 := by
    have h0 := (hasStrictDerivAt_id (0 : ℝ)).add (hasStrictDerivAt_pow 3 (0 : ℝ))
    norm_num at h0
    exact h0
  convert h.hasStrictFDerivAt
  ext
  simp

/-- **Steepest descent with exact line searches near a nondegenerate minimizer** [NW, Theorem 3.4]
for `x² / 2 + x⁴ / 4` (Hessian `1` at `0`, `m = M = 1`, here `r = 1/2`): in one dimension the
exact step from `1` reaches the minimizer `0`. -/
example := steepestDescent_exact_eventually_sub_le (f := fun x : ℝ ↦ x ^ 2 / 2 + x ^ 4 / 4)
    (f' := fun x ↦ x + x ^ 3) (x := oneStep 1) (Eventually.of_forall quartic_hasGradientAt)
    quartic_hasStrictFDerivAt.hasFDerivAt (fun _ _ ↦ rfl) (m := 1) (M := 1) one_pos
    (fun z ↦ by simp) (fun z ↦ by simp)
    (by norm_num)
    (tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ by
      simp [oneStep, Nat.one_le_iff_ne_zero.1 hk])
    (Eventually.of_forall fun k t _ ↦ by simp [oneStep]; positivity)
    (r := 1 / 2) (by norm_num)

/-- The gradient of `kf` is `Q z` (`ConvexAnalysis.hasGradientAt_quadratic`). -/
theorem kf_hasGradientAt (y : EuclideanSpace ℝ (Fin 2)) : HasGradientAt kf (kQ y) y := by
  simpa using hasGradientAt_quadratic (f := kf) kQ_isSymmetric (fun z ↦ rfl) y

/-- `f z = (z₀² + 3 z₁²) / 2`. -/
theorem kf_apply (z : EuclideanSpace ℝ (Fin 2)) : kf z = (z 0 ^ 2 + 3 * z 1 ^ 2) / 2 := by
  rw [kf, inner_kQ, inner_zero_left, sub_zero]
  ring

/-- `‖Q z‖² = z₀² + 9 z₁²`. -/
theorem norm_kQ_sq (z : EuclideanSpace ℝ (Fin 2)) : ‖kQ z‖ ^ 2 = z 0 ^ 2 + 9 * z 1 ^ 2 := by
  rw [norm_sq_euclidean_two, (kQ_apply z).1, (kQ_apply z).2]
  ring

/-- `Q` is `3`-Lipschitz. -/
theorem kQ_lipschitz (y z : EuclideanSpace ℝ (Fin 2)) : ‖kQ y - kQ z‖ ≤ 3 * ‖y - z‖ := by
  rw [← map_sub]
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 ?_
  rw [mul_pow, norm_kQ_sq, norm_sq_euclidean_two]
  nlinarith [sq_nonneg ((y - z) 0)]

/-- The zigzag iterates tend to `0`. -/
theorem tendsto_kx : Tendsto kx atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun k ↦ 2 * (1 / 2) ^ k) (fun k ↦ ?_) ?_
  · refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 ?_
    rw [norm_sq_euclidean_two, (kx_apply k).1, (kx_apply k).2]
    have hσ := neg_one_pow_sq k
    have hs : 0 ≤ ((1 : ℝ) / 2) ^ k := by positivity
    nlinarith [sq_nonneg (((1 : ℝ) / 2) ^ k)]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2

/-- The zigzag iterates are at least as good as every point of the line search. -/
theorem kx_exact (k : ℕ) (t : ℝ) : kf (kx (k + 1)) ≤ kf (kx k - t • kQ (kx k)) := by
  have h := quadratic_le_sub_smul (f := kf) kQ_isSymmetric (fun z ↦ rfl) one_pos kQ_lower (kx k) t
  rw [← kx_succ] at h
  simpa only [sub_zero] using h

/-- **Steepest descent with exact line searches near a nondegenerate minimizer**
[NW, Theorem 3.4] on `diag (1, 3)`, with the zigzag iterates (no step reaches the minimizer):
`m = 1`, `M = 3`, `r = 3/4 > 1/2`. -/
example := steepestDescent_exact_eventually_sub_le (f := kf) (f' := kQ) (A := kQ) (x := kx)
    (Eventually.of_forall kf_hasGradientAt) kQ.hasFDerivAt kQ_isSymmetric (m := 1) (M := 3)
    one_pos kQ_lower kQ_upper (map_zero kQ) tendsto_kx
    (Eventually.of_forall fun k t _ ↦ kx_exact k t) (r := 3 / 4) (by norm_num)

/-- **Linear rate of steepest descent with exact line searches** under the Polyak–Łojasiewicz
inequality on `diag (1, 3)` (`μ = 1`, `L = 3`, factor `2/3`), along the zigzag iterates. -/
example (N : ℕ) := steepestDescent_exact_linear_rate (f := kf) (f' := kQ) (x := kx) (L := 3)
    (μ := 1) (fs := 0) kf_hasGradientAt (by norm_num) kQ_lipschitz
    (fun k t _ ↦ kx_exact k t)
    (fun k ↦ by
      rw [kf_apply, norm_kQ_sq]
      nlinarith [sq_nonneg (kx k 1)])
    (fun k ↦ by rw [kf_apply]; positivity) N

end LineSearchRates

/-! ### Newton's method in line search methods -/

section NewtonLineSearch

open Asymptotics Topology
open scoped InnerProductSpace

/-- The Hessian `1 + 3 x²` of `x² / 2 + x⁴ / 4`, as a continuous linear map. -/
def quarticHess (x : ℝ) : ℝ →L[ℝ] ℝ := (1 + 3 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ

/-- The derivative of the gradient `x + x³` is the Hessian `1 + 3 x²`. -/
theorem quartic_hasFDerivAt (x : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ x + x ^ 3) (quarticHess x) x := by
  have h : HasDerivAt (fun x : ℝ ↦ x + x ^ 3) (1 + 3 * x ^ 2) x := by
    convert (hasDerivAt_id' x).add (hasDerivAt_pow 3 x) using 1
  convert h.hasFDerivAt
  ext
  simp [quarticHess]

/-- The Hessian at `0` is the identity. -/
theorem quarticHess_zero : quarticHess 0 = ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [quarticHess]

/-- The Hessian is `3/2`-Lipschitz on `[-1/4, 1/4]`. -/
theorem quarticHess_lipschitz {x y : ℝ} (hx : x ∈ Metric.closedBall 0 (1 / 4))
    (hy : y ∈ Metric.closedBall 0 (1 / 4)) : ‖quarticHess x - quarticHess y‖ ≤ 3 / 2 * ‖x - y‖ := by
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hx hy
  have e : quarticHess x - quarticHess y =
      (3 * (x + y) * (x - y)) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [quarticHess]
    ring
  rw [e, norm_smul]
  refine (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans ?_
  rw [mul_one, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have : |x + y| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg (x - y), abs_nonneg (x + y)]

/-- The Hessian at `0` is invertible. -/
theorem quarticHess_zero_isInvertible : (quarticHess 0).IsInvertible := by
  rw [quarticHess_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩

/-- `‖(A 0)⁻¹‖ ≤ 1`. -/
theorem norm_inverse_quarticHess_zero : ‖(quarticHess 0).inverse‖ ≤ 1 := by
  rw [quarticHess_zero, ContinuousLinearMap.inverse_id]
  exact ContinuousLinearMap.norm_id_le

/-- The Hessian is a derivative within `[-1/4, 1/4]`. -/
theorem quartic_hasFDerivWithinAt (x : ℝ) (_ : x ∈ Metric.closedBall (0 : ℝ) (1 / 4)) :
    HasFDerivWithinAt (fun x : ℝ ↦ x + x ^ 3) (quarticHess x) (Metric.closedBall 0 (1 / 4)) x :=
  (quartic_hasFDerivAt x).hasFDerivWithinAt

/-- **Local quadratic convergence of Newton's method** [NW, Theorem 3.5] for `x² / 2 + x⁴ / 4`
(gradient `x + x³`, Hessian `1 + 3 x²`, `β = 1`, `L = 3/2` on `[-1/4, 1/4]`, `β L ρ = 3/8`) from
`x₀ = 1/4`: the iterates converge to `0` with `|x (k + 1)| ≤ 3/2 |x k|²`, and the gradients with
`|f' (x (k + 1))| ≤ 3 |f' (x k)|²`. -/
example (k : ℕ) := And.intro
  (tendsto_newtonSeq_of_mul_le_half (f' := fun x : ℝ ↦ x + x ^ 3) (A := quarticHess) (xs := 0)
    (x₀ := 1 / 4) (ρ := 1 / 4) (β := 1) (L := 3 / 2) (by norm_num) quarticHess_zero_isInvertible
    norm_inverse_quarticHess_zero (by norm_num) quartic_hasFDerivWithinAt
    (fun x hx y hy ↦ quarticHess_lipschitz hx hy) (by norm_num) (by norm_num))
  (And.intro
    (norm_newtonSeq_succ_sub_le_mul_sq (f' := fun x : ℝ ↦ x + x ^ 3) (A := quarticHess) (xs := 0)
      (x₀ := 1 / 4) (ρ := 1 / 4) (β := 1) (L := 3 / 2) (by norm_num)
      quarticHess_zero_isInvertible norm_inverse_quarticHess_zero (by norm_num)
      quartic_hasFDerivWithinAt (fun x hx y hy ↦ quarticHess_lipschitz hx hy) (by norm_num)
      (by norm_num) k)
    (norm_apply_newtonSeq_succ_le (f' := fun x : ℝ ↦ x + x ^ 3) (A := quarticHess) (xs := 0)
      (x₀ := 1 / 4) (ρ := 1 / 4) (β := 1) (L := 3 / 2) (by norm_num)
      quarticHess_zero_isInvertible norm_inverse_quarticHess_zero (by norm_num)
      quartic_hasFDerivWithinAt (fun x hx y hy ↦ quarticHess_lipschitz hx hy) (by norm_num)
      (by norm_num) k))

/-- Newton's iterates for `x² / 2 + x⁴ / 4` from `1/4`. -/
def quarticNewton (k : ℕ) : ℝ := newtonSeq (fun x : ℝ ↦ x + x ^ 3) quarticHess (1 / 4) k

/-- Newton's iterates for `x² / 2 + x⁴ / 4` converge to `0`. -/
theorem tendsto_quarticNewton : Tendsto quarticNewton atTop (𝓝 0) :=
  tendsto_newtonSeq_of_mul_le_half (f' := fun x : ℝ ↦ x + x ^ 3) (A := quarticHess) (xs := 0)
    (x₀ := 1 / 4) (ρ := 1 / 4) (β := 1) (L := 3 / 2) (by norm_num) quarticHess_zero_isInvertible
    norm_inverse_quarticHess_zero (by norm_num) quartic_hasFDerivWithinAt
    (fun x hx y hy ↦ quarticHess_lipschitz hx hy) (by norm_num) (by norm_num)

/-- Newton's equations along the iterates. -/
theorem quarticNewton_eq (k : ℕ) : quarticHess (quarticNewton k)
    (quarticNewton (k + 1) - quarticNewton k) = -(quarticNewton k + quarticNewton k ^ 3) := by
  have h := (newtonSeq_mem_closedBall_and_isInvertible (f' := fun x : ℝ ↦ x + x ^ 3)
    (A := quarticHess) (xs := 0) (x₀ := 1 / 4) (ρ := 1 / 4) (β := 1) (L := 3 / 2) (by norm_num)
    quarticHess_zero_isInvertible norm_inverse_quarticHess_zero (by norm_num)
    quartic_hasFDerivWithinAt (fun x hx y hy ↦ quarticHess_lipschitz hx hy) (by norm_num)
    (by norm_num) k).2
  simp only [quarticNewton, newtonSeq_succ]
  exact apply_newtonMap_sub h

/-- **Newton's method converges superlinearly with unit steps, and the unit step is eventually a
strong Wolfe step** (NW's remark after Theorem 3.5, with Theorem 3.6), for `x² / 2 + x⁴ / 4` from
`1/4` (`c₁ = 1/4`, `c₂ = 1/2`). -/
example : ((fun k ↦ quarticNewton (k + 1) - 0) =o[atTop] fun k ↦ quarticNewton k - 0) ∧
    ∀ᶠ k in atTop, StrongWolfeConditions (fun x : ℝ ↦ x ^ 2 / 2 + x ^ 4 / 4)
      (fun x ↦ x + x ^ 3) (1 / 4) (1 / 2) (quarticNewton k)
      (quarticNewton (k + 1) - quarticNewton k) 1 := by
  have hA : HasFDerivAt (fun x : ℝ ↦ x + x ^ 3) (quarticHess 0) 0 := quartic_hasFDerivAt 0
  have hc : ContinuousAt quarticHess 0 := by unfold quarticHess; fun_prop
  have hAμ : ∀ z : ℝ, 1 * ‖z‖ ^ 2 ≤ ⟪quarticHess 0 z, z⟫_ℝ := fun z ↦ by
    rw [quarticHess_zero]
    simp
  exact ⟨isLittleO_sub_of_newton hA hc one_pos hAμ (by norm_num) tendsto_quarticNewton
      quarticNewton_eq (Eventually.of_forall fun k ↦ by abel),
    eventually_strongWolfeConditions_one_of_newton (Eventually.of_forall quartic_hasGradientAt)
      hA hc one_pos hAμ (by norm_num) tendsto_quarticNewton quarticNewton_eq (by norm_num)
      (by norm_num) (by norm_num)⟩

/-- The halving iterates `2^(-(k + 1))`. -/
def halvX (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

/-- Newton's directions for `x² / 2 - x⁴ / 4` at the halving iterates. -/
def halvP (k : ℕ) : ℝ := -(halvX k - halvX k ^ 3) / (1 - 3 * halvX k ^ 2)

/-- The steps that halve the iterates. -/
def halvα (k : ℕ) : ℝ := halvX k / (2 * |halvP k|)

/-- **The unit step is eventually admissible for `c₁ < 1/2`** [NW, Theorem 3.6 (i)] along the
Newton run of `ConvexAnalysis.strongWolfeConditions_halving_and_not_armijoCondition_one` for
`x² / 2 - x⁴ / 4` (Armijo with `c₁ = 1/4`, strong Wolfe with `c₂ = 1/2`, Goldstein with
`c = 1/4`), while the run takes strong Wolfe steps with `c₁ = 1/2`, `c₂ = 5/8` and the unit step
is never admissible for `c₁ = 1/2`. -/
example : (∀ᶠ k in atTop, ArmijoCondition (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 4 / 4)
      (fun y ↦ y - y ^ 3) (1 / 4) (halvX k) (halvP k) 1) ∧
    (∀ᶠ k in atTop, StrongWolfeConditions (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 4 / 4)
      (fun y ↦ y - y ^ 3) (1 / 4) (1 / 2) (halvX k) (halvP k) 1) ∧
    (∀ᶠ k in atTop, GoldsteinConditions (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 4 / 4)
      (fun y ↦ y - y ^ 3) (1 / 4) (halvX k) (halvP k) 1) ∧
    (∀ k, StrongWolfeConditions (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 4 / 4) (fun y ↦ y - y ^ 3) (1 / 2)
      (5 / 8) (halvX k) (halvP k) (halvα k)) ∧
    ∀ k, ¬ ArmijoCondition (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 4 / 4) (fun y ↦ y - y ^ 3) (1 / 2)
      (halvX k) (halvP k) 1 := by
  obtain ⟨hf, hA, hxs, hlim, -, hres, -, hW, hnot⟩ :=
    strongWolfeConditions_halving_and_not_armijoCondition_one
      (f := fun y : ℝ ↦ y ^ 2 / 2 - y ^ 4 / 4) (f' := fun y ↦ y - y ^ 3) (x := halvX)
      (p := halvP) (α := halvα) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl)
  have hAμ : ∀ z : ℝ, 1 * ‖z‖ ^ 2 ≤ ⟪ContinuousLinearMap.id ℝ ℝ z, z⟫_ℝ := fun z ↦ by
    simp
  exact ⟨eventually_armijoCondition_one (Eventually.of_forall hf) hA one_pos hAμ hxs hlim hres
      (by norm_num) (by norm_num),
    eventually_strongWolfeConditions_one (Eventually.of_forall hf) hA one_pos hAμ hxs hlim hres
      (by norm_num) (by norm_num) (by norm_num),
    eventually_goldsteinConditions_one (Eventually.of_forall hf) hA one_pos hAμ hxs hlim hres
      (by norm_num) (by norm_num), hW, hnot⟩

/-- **Global convergence of Newton's method with a modified Hessian** for `x²`: the matrices
`B k = 2` (condition number `1`), Wolfe steps `1/2`, iterates `2⁻ᵏ`. -/
example := modifiedNewton_tendsto_gradient_of_wolfeConditions (f := fun x : ℝ ↦ x ^ 2)
    (f' := fun x ↦ 2 * x) (x := fun k ↦ (1 / 2 : ℝ) ^ k) (p := fun k ↦ -(1 / 2 : ℝ) ^ k)
    (α := fun _ ↦ 1 / 2) (B := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (m := fun _ ↦ 2)
    (C := 1) (c₁ := 1 / 4) (c₂ := 1 / 2) (L := 2)
    (fun k ↦ by simp) (fun _ ↦ two_pos)
    (fun _ z ↦ by simp; nlinarith [sq_nonneg z])
    (fun _ z ↦ by simp) (fun k ↦ by positivity)
    (fun k ↦ by simp only [smul_eq_mul]; ring) (fun _ ↦ by norm_num)
    (fun k ↦ by
      have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
      refine ⟨?_, ?_⟩ <;> simp only [ArmijoCondition, inner_real, smul_eq_mul] <;> nlinarith)
    (by norm_num) (by norm_num) (fun y z _ _ ↦ two_mul_lipschitz y z)
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩

end NewtonLineSearch

section StochasticGradient

open MeasureTheory ProbabilityTheory Topology Finset
open scoped InnerProductSpace

/-! The coin model: fair coins `ω k`, the Rademacher noise `ξ k ω = ±1`, their natural filtration,
and SGD on `x²` with the noisy gradient `2 x k + ξ (k + 1)` from `x 0 = 1`. The noise is
nondegenerate: every step is random. -/
/-- Infinitely many fair coins. -/
abbrev Coins := ℕ → Bool

/-- A fair coin. -/
noncomputable def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The product of fair coins. -/
noncomputable def coinMeasure : Measure Coins := Measure.infinitePi fun _ ↦ coin

instance : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

/-- The Rademacher sign of a coin. -/
def rad (b : Bool) : ℝ := if b then 1 else -1

/-- The `k`-th Rademacher noise. -/
def ξ (k : ℕ) (ω : Coins) : ℝ := rad (ω k)

/-- The sign of a coin is measurable. -/
theorem measurable_rad : Measurable rad := measurable_of_countable _

/-- The noise is measurable. -/
theorem stronglyMeasurable_ξ (k : ℕ) : StronglyMeasurable (ξ k) :=
  (measurable_rad.comp (measurable_pi_apply k)).stronglyMeasurable

/-- The noise is a sign. -/
theorem abs_ξ (k : ℕ) (ω : Coins) : |ξ k ω| = 1 := by
  unfold ξ rad; split <;> simp

/-- The filtration of the coins. -/
noncomputable def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Coins) :=
  Filtration.natural ξ stronglyMeasurable_ξ

/-- The noise has mean `0`. -/
theorem integral_ξ (k : ℕ) : ∫ ω, ξ k ω ∂coinMeasure = 0 := by
  have h := integral_map (μ := coinMeasure) (measurable_pi_apply k).aemeasurable
    (measurable_rad.aestronglyMeasurable (μ := coinMeasure.map (fun ω : Coins ↦ ω k)))
  unfold coinMeasure at h ⊢
  rw [Measure.infinitePi_map_eval] at h
  simp only [ξ]
  rw [← h, coin, integral_smul_measure, integral_add_measure (Integrable.of_finite)
    (Integrable.of_finite)]
  simp [rad]

/-- The noise of step `k + 1` is independent of the past: `E[ξ (k + 1) | ℱ k] = 0`. -/
theorem condExp_ξ (k : ℕ) :
    coinMeasure[ξ (k + 1) | coinFiltration k] =ᵐ[coinMeasure] 0 := by
  have hind' : iIndepFun (fun i (ω : Coins) ↦ rad (ω i)) (Measure.infinitePi fun _ ↦ coin) :=
    iIndepFun_infinitePi (P := fun _ ↦ coin) (X := fun _ ↦ rad) fun _ ↦ measurable_rad
  have hind : iIndepFun ξ coinMeasure := hind'
  filter_upwards [hind.condExp_natural_ae_eq_of_lt stronglyMeasurable_ξ (Nat.lt_succ_self k)]
    with ω h
  exact h.trans (by rw [integral_ξ]; rfl)

/-- SGD on `x²` with the noisy gradient `2 x + ξ (k + 1)` from `x 0 = 1`. -/
noncomputable def coinIter (α : ℕ → ℝ) : ℕ → Coins → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => fun ω ↦ coinIter α k ω - α k * (2 * coinIter α k ω + ξ (k + 1) ω)

/-- The noisy gradient `2 x k + ξ (k + 1)` of `x²`. -/
noncomputable def coinDir (α : ℕ → ℝ) (k : ℕ) (ω : Coins) : ℝ :=
  2 * coinIter α k ω + ξ (k + 1) ω

variable {α : ℕ → ℝ}

/-- The iterates stay in `[-1, 1]` for steps in `[0, 1/2]`. -/
theorem abs_coinIter_le (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1 / 2) (k : ℕ) (ω : Coins) :
    |coinIter α k ω| ≤ 1 := by
  induction k with
  | zero => simp [coinIter]
  | succ k ih =>
    simp only [coinIter]
    have e : coinIter α k ω - α k * (2 * coinIter α k ω + ξ (k + 1) ω) =
        (1 - 2 * α k) * coinIter α k ω - α k * ξ (k + 1) ω := by ring
    rw [e]
    obtain ⟨h0, h1⟩ := hα k
    calc |(1 - 2 * α k) * coinIter α k ω - α k * ξ (k + 1) ω|
        ≤ |(1 - 2 * α k) * coinIter α k ω| + |α k * ξ (k + 1) ω| := abs_sub _ _
      _ = (1 - 2 * α k) * |coinIter α k ω| + α k := by
          rw [abs_mul, abs_mul, abs_ξ, abs_of_nonneg (by linarith), abs_of_nonneg h0, mul_one]
      _ ≤ 1 := by nlinarith

/-- The noisy gradients stay in `[-3, 3]`. -/
theorem abs_coinDir_le (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1 / 2) (k : ℕ) (ω : Coins) :
    |coinDir α k ω| ≤ 3 := by
  have h1 := abs_coinIter_le hα k ω
  have h2 := abs_ξ (k + 1) ω
  calc |coinDir α k ω| ≤ |2 * coinIter α k ω| + |ξ (k + 1) ω| := abs_add_le _ _
    _ ≤ 3 := by rw [abs_mul, h2]; norm_num; linarith

/-- The iterates are adapted. -/
theorem stronglyMeasurable_coinIter (k : ℕ) :
    StronglyMeasurable[coinFiltration k] (coinIter α k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hξ : StronglyMeasurable[coinFiltration (k + 1)] (ξ (k + 1)) :=
      Filtration.stronglyAdapted_natural stronglyMeasurable_ξ (k + 1)
    have ih' := ih.mono (coinFiltration.mono k.le_succ)
    exact ih'.sub (((ih'.const_mul 2).add hξ).const_mul (α k))

/-- The noisy gradient of step `k` is `ℱ (k + 1)`-measurable. -/
theorem stronglyMeasurable_coinDir (k : ℕ) :
    StronglyMeasurable[coinFiltration (k + 1)] (coinDir α k) :=
  (((stronglyMeasurable_coinIter k).mono (coinFiltration.mono k.le_succ)).const_mul 2).add
    (Filtration.stronglyAdapted_natural stronglyMeasurable_ξ (k + 1))

/-- The coin model is a run of the stochastic gradient method. -/
theorem isSGDSeq_coin (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1 / 2) :
    IsSGDSeq coinFiltration coinMeasure α (coinIter α) (coinDir α) where
  step k := by funext ω; simp [coinIter, coinDir]
  stronglyMeasurable_zero := stronglyMeasurable_coinIter 0
  stronglyMeasurable_dir_succ k := stronglyMeasurable_coinDir k
  memLp_zero := memLp_const 1
  memLp_dir k := MemLp.of_bound ((stronglyMeasurable_coinDir k).mono
    (coinFiltration.le _)).aestronglyMeasurable 3
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_coinDir_le hα k ω)

/-- The noisy gradient is unbiased: `E[g k | ℱ k] = 2 x k`. -/
theorem condExp_coinDir (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1 / 2) (k : ℕ) :
    coinMeasure[coinDir α k | coinFiltration k] =ᵐ[coinMeasure]
      fun ω ↦ 2 * coinIter α k ω := by
  have e : coinDir α k = (fun ω ↦ 2 * coinIter α k ω) + ξ (k + 1) := rfl
  have hm : StronglyMeasurable[coinFiltration k] fun ω ↦ 2 * coinIter α k ω :=
    (stronglyMeasurable_coinIter k).const_mul 2
  have hi1 : Integrable (fun ω ↦ 2 * coinIter α k ω) coinMeasure :=
    Integrable.of_bound (hm.mono (coinFiltration.le k)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]; norm_num; exact abs_coinIter_le hα k ω)
  have hi2 : Integrable (ξ (k + 1)) coinMeasure :=
    Integrable.of_bound (stronglyMeasurable_ξ _).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_ξ])
  rw [e]
  filter_upwards [condExp_add hi1 hi2 (coinFiltration k), condExp_ξ k] with ω h1 h2
  rw [h1, Pi.add_apply, h2, condExp_of_stronglyMeasurable (coinFiltration.le k) hm hi1]
  simp

/-- The second moment of the noisy gradient: `E[g k² | ℱ k] ≤ 2 + 2 (2 x k)²`. -/
theorem condExp_coinDir_sq_le (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1 / 2) (k : ℕ) :
    coinMeasure[fun ω ↦ ‖coinDir α k ω‖ ^ 2 | coinFiltration k] ≤ᵐ[coinMeasure]
      fun ω ↦ 2 + 2 * ‖2 * coinIter α k ω‖ ^ 2 := by
  have hm : StronglyMeasurable[coinFiltration k] fun ω ↦ 2 + 2 * ‖2 * coinIter α k ω‖ ^ 2 :=
    stronglyMeasurable_const.add
      ((((stronglyMeasurable_coinIter k).const_mul 2).norm.pow 2).const_mul 2)
  have hi : Integrable (fun ω ↦ 2 + 2 * ‖2 * coinIter α k ω‖ ^ 2) coinMeasure :=
    Integrable.of_bound (hm.mono (coinFiltration.le k)).aestronglyMeasurable 10
      (ae_of_all _ fun ω ↦ by
        have := abs_coinIter_le hα k ω
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), sq_abs]
        nlinarith [abs_nonneg (coinIter α k ω), sq_abs (coinIter α k ω)])
  have hg := ((isSGDSeq_coin hα).integrable_norm_dir_sq k)
  have hle : (fun ω ↦ ‖coinDir α k ω‖ ^ 2) ≤ᵐ[coinMeasure]
      fun ω ↦ 2 + 2 * ‖2 * coinIter α k ω‖ ^ 2 := ae_of_all _ fun ω ↦ by
    have h := abs_ξ (k + 1) ω
    simp only [coinDir, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (ξ (k + 1) ω), sq_nonneg (2 * coinIter α k ω - ξ (k + 1) ω)]
  filter_upwards [condExp_mono (m := coinFiltration k) hg hi hle] with ω h
  rwa [condExp_of_stronglyMeasurable (coinFiltration.le k) hm hi] at h

/-- `2 x` is a subgradient of `x²` at `x`. -/
theorem sq_hasSubgradientAt_two_mul (x : ℝ) :
    HasSubgradientAt (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (2 * x) x :=
  hasSubgradientAt_coe_iff.2 fun y ↦ by
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp only [RCLike.re_to_real]
    nlinarith [sq_nonneg (y - x)]

/-- The steps `1 / (4 + k)`. -/
noncomputable def dimStep (k : ℕ) : ℝ := 1 / (4 + k)

/-- The steps `1 / (4 + k)` lie in `[0, 1/2]`. -/
theorem dimStep_mem (k : ℕ) : 0 ≤ dimStep k ∧ dimStep k ≤ 1 / 2 := by
  unfold dimStep
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- `∑ 1 / (4 + k)² < ∞`. -/
theorem summable_dimStep_sq : Summable fun k ↦ dimStep k ^ 2 := by
  have h := (summable_nat_add_iff 4).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.congr fun k ↦ ?_
  simp only [dimStep, Nat.cast_add, div_pow, one_pow]
  ring_nf

/-- `∑ 1 / (4 + k) = ∞`. -/
theorem not_summable_dimStep : ¬Summable dimStep := by
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 4).1 (h.congr fun k ↦ ?_))
  simp only [dimStep, Nat.cast_add]
  ring_nf

/-- The step `1/4` lies in `[0, 1/2]`. -/
theorem constStep_mem (k : ℕ) : 0 ≤ (fun _ : ℕ ↦ (1 / 4 : ℝ)) k ∧
    (fun _ : ℕ ↦ (1 / 4 : ℝ)) k ≤ 1 / 2 := by norm_num

/-- Unbiasedness in the scalar form of the convex and almost sure results, from the vector form. -/
theorem coin_hunb (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1 / 2) (k : ℕ) :
    ∀ᵐ ω ∂coinMeasure, ⟪2 * coinIter α k ω, coinIter α k ω - 0⟫_ℝ ≤
      coinMeasure[fun ω ↦ ⟪coinDir α k ω, coinIter α k ω - 0⟫_ℝ | coinFiltration k] ω :=
  ((isSGDSeq_coin hα).condExp_inner_sub_ae_eq 0 (condExp_coinDir hα k)).mono fun _ h ↦ h.ge

/-- The conditional second moment in the form `A ‖x k - x⋆‖² + B`. -/
theorem coin_hmom (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1 / 2) (k : ℕ) :
    ∀ᵐ ω ∂coinMeasure, coinMeasure[fun ω ↦ ‖coinDir α k ω‖ ^ 2 | coinFiltration k] ω ≤
      8 * ‖coinIter α k ω - 0‖ ^ 2 + 2 := by
  filter_upwards [condExp_coinDir_sq_le hα k] with ω h
  simp only [sub_zero, Real.norm_eq_abs, abs_mul, mul_pow] at h ⊢
  norm_num at h ⊢
  linarith

/-- The total second moment `E (g k)² ≤ 3²`. -/
theorem coin_hG (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1 / 2) (k : ℕ) :
    ∫ ω, ‖coinDir α k ω‖ ^ 2 ∂coinMeasure ≤ 3 ^ 2 := by
  have h := integral_mono ((isSGDSeq_coin hα).integrable_norm_dir_sq k)
    (integrable_const (3 ^ 2 : ℝ)) fun ω ↦ by
      have := abs_coinDir_le hα k ω
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [abs_nonneg (coinDir α k ω), sq_abs (coinDir α k ω)]
  simpa using h

/-- The stochastic subgradient method on `x²` with Rademacher noise
[NJLS, (2.14)][NemirovskiJuditskyLanShapiro2009]. -/
example (N : ℕ) :
    2 * ∑ k ∈ range N, dimStep k * (∫ ω, coinIter dimStep k ω ^ 2 ∂coinMeasure - 0 ^ 2) ≤
      ∫ ω, ‖coinIter dimStep 0 ω - 0‖ ^ 2 ∂coinMeasure + 3 ^ 2 * ∑ k ∈ range N, dimStep k ^ 2 :=
  (isSGDSeq_coin dimStep_mem).two_mul_sum_mul_integral_sub_le (fun k ↦ (dimStep_mem k).1)
    (f := fun y ↦ y ^ 2) (by fun_prop) (u := fun k ω ↦ 2 * coinIter dimStep k ω)
    (fun k ↦ ae_of_all _ fun ω ↦ sq_hasSubgradientAt_two_mul _) isMinOn_sq (coin_hunb dimStep_mem)
    (coin_hG dimStep_mem) N

/-- **The averaged stochastic subgradient method**
[NJLS, (2.15), (2.16)][NemirovskiJuditskyLanShapiro2009] on `x²` with Rademacher noise. -/
example (N : ℕ) (hN : 0 < N) :
    ∫ ω, ((∑ k ∈ range N, dimStep k)⁻¹ • ∑ k ∈ range N, dimStep k • coinIter dimStep k ω) ^ 2
        ∂coinMeasure - 0 ^ 2 ≤
      (∫ ω, ‖coinIter dimStep 0 ω - 0‖ ^ 2 ∂coinMeasure + 3 ^ 2 * ∑ k ∈ range N, dimStep k ^ 2) /
        (2 * ∑ k ∈ range N, dimStep k) :=
  (isSGDSeq_coin dimStep_mem).integral_average_sub_le (fun k ↦ (dimStep_mem k).1) sq_convex
    (by fun_prop) (u := fun k ω ↦ 2 * coinIter dimStep k ω)
    (fun k ↦ ae_of_all _ fun ω ↦ sq_hasSubgradientAt_two_mul _) isMinOn_sq (coin_hunb dimStep_mem)
    (coin_hG dimStep_mem)
    (Finset.sum_pos (fun k _ ↦ by unfold dimStep; positivity) (nonempty_range_iff.2 hN.ne'))

/-- **The stochastic subgradient method for a strongly convex objective**
[NJLS, (2.8)–(2.10)][NemirovskiJuditskyLanShapiro2009]: `x²` (`m = 2`) with Rademacher noise and
steps `1 / (4 + k)`, so `E (x k)² ≤ max (1 / 3) 4 / (4 + k)`. -/
example (k : ℕ) : ∫ ω, ‖coinIter dimStep k ω - 0‖ ^ 2 ∂coinMeasure ≤
    max (1 ^ 2 * 3 ^ 2 / (2 * 2 * 1 - 1)) (4 * ∫ ω, ‖coinIter dimStep 0 ω - 0‖ ^ 2 ∂coinMeasure) /
      (4 + k) :=
  (isSGDSeq_coin dimStep_mem).integral_norm_sub_sq_le_div_of_strongConvexOn sq_strongConvex two_pos
    (u := fun k ω ↦ 2 * coinIter dimStep k ω)
    (fun k ↦ ae_of_all _ fun ω ↦ sq_hasSubgradientAt_two_mul _) isMinOn_sq (coin_hunb dimStep_mem)
    (coin_hG dimStep_mem) (β := 1) (γ := 4) (fun k ↦ rfl) (by norm_num) (by norm_num)
    (by norm_num) k

/-- **SGD converges almost surely** on `x²` with Rademacher noise and steps `1 / (4 + k)`
(Robbins–Siegmund). -/
example : ∀ᵐ ω ∂coinMeasure, Tendsto (fun k ↦ coinIter dimStep k ω) atTop (𝓝 0) :=
  (isSGDSeq_coin dimStep_mem).ae_tendsto_of_strongConvexOn (fun k ↦ (dimStep_mem k).1)
    summable_dimStep_sq not_summable_dimStep sq_strongConvex two_pos
    (u := fun k ω ↦ 2 * coinIter dimStep k ω)
    (fun k ↦ ae_of_all _ fun ω ↦ sq_hasSubgradientAt_two_mul _) isMinOn_sq (A := 8) (B := 2)
    (by norm_num) (by norm_num) (coin_hunb dimStep_mem) (coin_hmom dimStep_mem)

/-- The values of SGD on `x²` with Rademacher noise come arbitrarily close to `0` almost surely. -/
example : ∀ᵐ ω ∂coinMeasure, ∀ ε > 0, ∃ᶠ k in atTop, coinIter dimStep k ω ^ 2 < 0 ^ 2 + ε :=
  (isSGDSeq_coin dimStep_mem).ae_frequently_lt_of_hasSubgradientAt (fun k ↦ (dimStep_mem k).1)
    summable_dimStep_sq not_summable_dimStep (f := fun y ↦ y ^ 2)
    (u := fun k ω ↦ 2 * coinIter dimStep k ω)
    (fun k ↦ ae_of_all _ fun ω ↦ sq_hasSubgradientAt_two_mul _) isMinOn_sq (A := 8) (B := 2)
    (by norm_num) (by norm_num) (coin_hunb dimStep_mem) (coin_hmom dimStep_mem)

/-- [BCN, (4.7a)][BottouCurtisNocedal2018] with `μ = 1` for the coin model. -/
theorem coin_hdesc (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1 / 2) (k : ℕ) :
    ∀ᵐ ω ∂coinMeasure, 1 * ‖2 * coinIter α k ω‖ ^ 2 ≤
      coinMeasure[fun ω ↦ ⟪2 * coinIter α k ω, coinDir α k ω⟫_ℝ | coinFiltration k] ω := by
  filter_upwards [(isSGDSeq_coin hα).condExp_inner_gradient_ae_eq (f' := fun y ↦ 2 * y)
    (by norm_num : (0 : ℝ) ≤ 2) two_mul_lipschitz (condExp_coinDir hα k)] with ω h
  rw [h, one_mul]

/-- The Polyak–Łojasiewicz inequality of `x²` with `c = 2`, along the iterates. -/
theorem coin_hpl (k : ℕ) : ∀ᵐ ω ∂coinMeasure,
    2 * 2 * (coinIter α k ω ^ 2 - 0) ≤ ‖2 * coinIter α k ω‖ ^ 2 :=
  ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, sq_abs]; nlinarith

/-- **SGD with a fixed step converges linearly to a noise floor**
[BCN, Theorem 4.6][BottouCurtisNocedal2018]: `x²` with Rademacher noise, step `1/4`. -/
example (k : ℕ) : ∫ ω, coinIter (fun _ ↦ 1 / 4) k ω ^ 2 ∂coinMeasure - 0 ≤
    1 / 4 * 2 * 2 / (2 * 2 * 1) + (1 - 1 / 4 * 2 * 1) ^ k *
      (∫ ω, coinIter (fun _ ↦ 1 / 4) 0 ω ^ 2 ∂coinMeasure - 0 - 1 / 4 * 2 * 2 / (2 * 2 * 1)) :=
  (isSGDSeq_coin constStep_mem).integral_sub_le_of_polyakLojasiewicz_of_const
    (f := fun y ↦ y ^ 2) (f' := fun y ↦ 2 * y) sq_hasGradientAt (by norm_num) two_mul_lipschitz
    (c := 2) (fs := 0) two_pos coin_hpl (μ := 1) (M := 2) (MG := 2) one_pos
    (coin_hdesc constStep_mem) (condExp_coinDir_sq_le constStep_mem) (by norm_num) (by norm_num)
    (by norm_num) k

/-- [BCN, Theorem 4.6][BottouCurtisNocedal2018] in BCN's form (strong convexity, `μ² ≤ M_G`),
for `x²` with Rademacher noise and step `1/4`. -/
example (k : ℕ) : ∫ ω, coinIter (fun _ ↦ 1 / 4) k ω ^ 2 ∂coinMeasure - 0 ^ 2 ≤
    1 / 4 * 2 * 2 / (2 * 2 * 1) + (1 - 1 / 4 * 2 * 1) ^ k *
      (∫ ω, coinIter (fun _ ↦ 1 / 4) 0 ω ^ 2 ∂coinMeasure - 0 ^ 2 -
        1 / 4 * 2 * 2 / (2 * 2 * 1)) :=
  (isSGDSeq_coin constStep_mem).integral_sub_le_of_strongConvexOn_of_const
    (f := fun y ↦ y ^ 2) (f' := fun y ↦ 2 * y) sq_hasGradientAt two_mul_lipschitz sq_strongConvex
    two_pos 0 (μ := 1) (M := 2) (MG := 2) one_pos (by norm_num) (coin_hdesc constStep_mem)
    (condExp_coinDir_sq_le constStep_mem) (by norm_num) (by norm_num) k

/-- **SGD with diminishing steps has the rate `O(1 / k)`**
[BCN, Theorem 4.7][BottouCurtisNocedal2018]: `x²` with Rademacher noise, steps `1 / (4 + k)`. -/
example (k : ℕ) : ∫ ω, coinIter dimStep k ω ^ 2 ∂coinMeasure - 0 ≤
    max (1 ^ 2 * 2 * 2 / (2 * (1 * 2 * 1 - 1)))
      (4 * (∫ ω, coinIter dimStep 0 ω ^ 2 ∂coinMeasure - 0)) / (4 + k) :=
  (isSGDSeq_coin dimStep_mem).integral_sub_le_div_of_polyakLojasiewicz (f := fun y ↦ y ^ 2)
    (f' := fun y ↦ 2 * y) sq_hasGradientAt (by norm_num) two_mul_lipschitz (c := 2) (fs := 0)
    two_pos coin_hpl (μ := 1) (M := 2) (MG := 2) one_pos (by norm_num) (coin_hdesc dimStep_mem)
    (condExp_coinDir_sq_le dimStep_mem) (β := 1) (γ := 4) (fun k ↦ rfl) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) k

/-- **SGD for nonconvex objectives** [BCN, Theorem 4.9][BottouCurtisNocedal2018], applied to `x²`
with Rademacher noise and steps `1 / (4 + k)`: `E (2 x k)² < ε` infinitely often. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ∫ ω, ‖2 * coinIter dimStep k ω‖ ^ 2 ∂coinMeasure < ε :=
  (isSGDSeq_coin dimStep_mem).frequently_integral_norm_sq_lt (f := fun y ↦ y ^ 2)
    (f' := fun y ↦ 2 * y) sq_hasGradientAt (by norm_num) two_mul_lipschitz (finf := 0)
    (fun k ↦ ae_of_all _ fun ω ↦ sq_nonneg _) (μ := 1) (M := 2) (MG := 2) one_pos
    (coin_hdesc dimStep_mem) (condExp_coinDir_sq_le dimStep_mem) (fun k ↦ (dimStep_mem k).1)
    summable_dimStep_sq not_summable_dimStep hε

/-- [BCN, (4.30b)][BottouCurtisNocedal2018] for `x²` with Rademacher noise and steps
`1 / (4 + k)`: the weighted average of `E (2 x k)²` tends to `0`. -/
example : Tendsto (fun N ↦ (∑ k ∈ range N, dimStep k *
      ∫ ω, ‖2 * coinIter dimStep k ω‖ ^ 2 ∂coinMeasure) / ∑ k ∈ range N, dimStep k) atTop (𝓝 0) :=
  (isSGDSeq_coin dimStep_mem).tendsto_sum_mul_integral_norm_sq_div (f := fun y ↦ y ^ 2)
    (f' := fun y ↦ 2 * y) sq_hasGradientAt (by norm_num) two_mul_lipschitz (finf := 0)
    (fun k ↦ ae_of_all _ fun ω ↦ sq_nonneg _) (μ := 1) (M := 2) (MG := 2) one_pos
    (coin_hdesc dimStep_mem) (condExp_coinDir_sq_le dimStep_mem) (fun k ↦ (dimStep_mem k).1)
    summable_dimStep_sq not_summable_dimStep

/-- [BCN, Theorem 4.8][BottouCurtisNocedal2018] for `x²` with Rademacher noise and step `1/4`. -/
example (N : ℕ) : ∑ k ∈ range N, ∫ ω, ‖2 * coinIter (fun _ ↦ 1 / 4) k ω‖ ^ 2 ∂coinMeasure ≤
    N * (1 / 4) * 2 * 2 / 1 + 2 * (∫ ω, coinIter (fun _ ↦ 1 / 4) 0 ω ^ 2 ∂coinMeasure - 0) /
      (1 * (1 / 4)) :=
  (isSGDSeq_coin constStep_mem).sum_integral_norm_sq_le_of_const (f := fun y ↦ y ^ 2)
    (f' := fun y ↦ 2 * y) sq_hasGradientAt (by norm_num) two_mul_lipschitz (finf := 0)
    (fun k ↦ ae_of_all _ fun ω ↦ sq_nonneg _) (μ := 1) (M := 2) (MG := 2) one_pos
    (coin_hdesc constStep_mem) (condExp_coinDir_sq_le constStep_mem) (by norm_num) (by norm_num) N

end StochasticGradient

/-! ### `DCFunctions`, `DCProgramming`, `OuterApproximation`, `ConcavityCuts`,
`ConcaveCuttingPlanes`, `ConcaveSuccessiveApproximation` -/

section DCProgramming

open Topology
open scoped InnerProductSpace

/-- [HT, Corollary I.1][HT], local form: `x³` is d.c. on `[-1, 1]`. -/
example : IsDC (Icc (-1 : ℝ) 1) fun x ↦ x ^ 3 :=
  ContDiffOn.isDC (U := univ) (contDiff_id.pow 3).contDiffOn isOpen_univ (convex_Icc _ _)
    isCompact_Icc (subset_univ _)

/-- [HT, Theorem I.7][HT]: `max (x³, -x²) - |x|` is d.c. on `[-1, 1]`. -/
example : IsDC (Icc (-1 : ℝ) 1) fun x ↦ max (x ^ 3) (-x ^ 2) - |x| := by
  have h3 : IsDC (Icc (-1 : ℝ) 1) fun x ↦ x ^ 3 :=
    ContDiffOn.isDC (U := univ) (contDiff_id.pow 3).contDiffOn isOpen_univ (convex_Icc _ _)
      isCompact_Icc (subset_univ _)
  have h2 : IsDC (Icc (-1 : ℝ) 1) fun x ↦ -x ^ 2 :=
    ConcaveOn.isDC ((Even.convexOn_pow even_two).subset (subset_univ _) (convex_Icc _ _)).neg
  have h1 : IsDC (Icc (-1 : ℝ) 1) fun x ↦ |x| :=
    ConvexOn.isDC (convexOn_norm (E := ℝ) (convex_Icc _ _))
  exact (h3.sup h2).sub h1

/-- `|x|` is convex as an `EReal`-valued function. -/
theorem absE_convex : ConvexFun absE :=
  convexFun_coe_iff.2 (convexOn_norm (E := ℝ) convex_univ)

/-- `|x|` is proper. -/
theorem absE_proper : IsProper absE := isProper_coe _

/-- **Toland–Singer duality** [BC, Corollary 14.20][BC] for `x² - |x|` on `ℝ`. -/
example : ⨅ x ∈ effectiveDomain (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)),
      (((x ^ 2 : ℝ) : EReal) - absE x) =
    ⨅ v ∈ effectiveDomain (fenchelConjugate absE),
      (fenchelConjugate absE v - fenchelConjugate (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) v) :=
  iInf_sub_eq_iInf_fenchelConjugate_sub absE_convex absE_continuous.lowerSemicontinuous
    absE_proper

/-- **Toland–Singer duality** with a restricted domain: `ι_[0,1] - |x|`. -/
example : ⨅ x ∈ effectiveDomain ι01, (ι01 x - absE x) =
    ⨅ v ∈ effectiveDomain (fenchelConjugate absE),
      (fenchelConjugate absE v - fenchelConjugate ι01 v) :=
  iInf_sub_eq_iInf_fenchelConjugate_sub absE_convex absE_continuous.lowerSemicontinuous
    absE_proper

/-- `1/2` minimizes `x² - |x|` on `ℝ`. -/
theorem isMinOn_sq_sub_abs : IsMinOn (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal) - absE z)
    (effectiveDomain fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (1 / 2) := by
  intro z _
  simp only [mem_ofPred_eq, absE, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [sq_nonneg (|z| - 1 / 2), sq_abs z]

/-- **Hiriart-Urruty's condition** at the global minimizer `1/2` of `x² - |x|`:
`∂_ε |·| (1/2) ⊆ ∂_ε (x²) (1/2)` for every `ε > 0`. -/
example : ∀ ε > 0, epsSubdifferential ε absE (1 / 2) ⊆
    epsSubdifferential ε (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (1 / 2) :=
  (isMinOn_sub_iff_epsSubdifferential_subset (g := fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal))
    (x := 1 / 2) absE_convex absE_continuous.lowerSemicontinuous
    (EReal.coe_lt_top _) (EReal.bot_lt_coe _) (EReal.coe_lt_top _) (EReal.bot_lt_coe _)).1
    isMinOn_sq_sub_abs

/-- The DCA for `x² - |x|` from `x 0 = 2`: `y k = 1 = sign (x k)`, `x (k + 1) = y k / 2`. -/
noncomputable def dcaX (k : ℕ) : ℝ := if k = 0 then 2 else 1 / 2

/-- The DCA iterates for `x² - |x|`. -/
theorem isDCASeq_sq_abs : IsDCASeq (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) absE dcaX fun _ ↦ 1 := by
  intro k
  have hpos : 0 < dcaX k := by unfold dcaX; split_ifs <;> norm_num
  refine ⟨hasSubgradientAt_coe_iff.2 fun z ↦ ?_, hasSubgradientAt_coe_iff.2 fun z ↦ ?_⟩
  · rw [abs_of_pos hpos, real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [conj_trivial, RCLike.re_to_real]
    linarith [le_abs_self z]
  · simp only [dcaX, Nat.add_one_ne_zero, ite_false, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (z - 1 / 2)]

/-- **Descent of the DCA** with the moduli `2` and `0`. -/
example (k : ℕ) : ((dcaX (k + 1) ^ 2 : ℝ) : EReal) - absE (dcaX (k + 1)) +
    (((2 + 0) / 2 * ‖dcaX (k + 1) - dcaX k‖ ^ 2 : ℝ) : EReal) ≤
      ((dcaX k ^ 2 : ℝ) : EReal) - absE (dcaX k) :=
  isDCASeq_sq_abs.sub_add_le sq_strongConvexFun
    (strongConvexFun_coe_iff.2 (strongConvexOn_zero.2 (convexOn_norm (E := ℝ) convex_univ))) k

/-- A DCA run that does not stop, for `x² - (x² / 2 + |x|)` (not convex, minimizers `±1`):
`x k = 1 + 2⁻ᵏ`, `y k = x k + 1 ∈ ∂(x² / 2 + |x|) (x k)`, `x (k + 1) = y k / 2`. -/
noncomputable def dcaX' (k : ℕ) : ℝ := 1 + (1 / 2) ^ k

/-- The DCA iterates `1 + 2⁻ᵏ` for `x² - (x² / 2 + |x|)`. -/
theorem isDCASeq_sq_halfSq_abs : IsDCASeq (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal))
    (fun y : ℝ ↦ ((y ^ 2 / 2 + |y| : ℝ) : EReal)) dcaX' fun k ↦ dcaX' k + 1 := by
  intro k
  have hpos : 0 < dcaX' k := by unfold dcaX'; positivity
  have hsucc : dcaX' (k + 1) = (dcaX' k + 1) / 2 := by unfold dcaX'; rw [pow_succ]; ring
  refine ⟨hasSubgradientAt_coe_iff.2 fun z ↦ ?_, hasSubgradientAt_coe_iff.2 fun z ↦ ?_⟩
  · rw [abs_of_pos hpos, real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [conj_trivial, RCLike.re_to_real]
    nlinarith [le_abs_self z, sq_nonneg (z - dcaX' k)]
  · rw [real_inner_eq_re_inner, RCLike.inner_apply, hsucc]
    simp only [conj_trivial, RCLike.re_to_real]
    nlinarith [sq_nonneg (z - (dcaX' k + 1) / 2)]

/-- **Cluster points of the DCA are critical**: the cluster point `1` of the DCA run `1 + 2⁻ᵏ`
for `x² - (x² / 2 + |x|)`, which never stops. -/
example : ∃ yl : ℝ, HasSubgradientAt (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) yl 1 ∧
    HasSubgradientAt (fun y : ℝ ↦ ((y ^ 2 / 2 + |y| : ℝ) : EReal)) yl 1 := by
  have hx : Tendsto dcaX' atTop (𝓝 1) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_add (1 : ℝ)
    rw [add_zero] at this
    exact this
  have hy : Bornology.IsBounded (range fun k ↦ dcaX' k + 1) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, dcaX']
    rw [abs_le]; constructor <;> linarith
  exact isDCASeq_sq_halfSq_abs.exists_hasSubgradientAt_of_mapClusterPt
    (sq_lsc 1) ((Continuous.lowerSemicontinuous_coe (by fun_prop)) 1) hy
    hx.mapClusterPt

/-- Kelley's cutting plane iterates for `D = {x² - 1 ≤ 0}` and `f x = -x` from `[-2, 2]`: Newton's
iterates `x ↦ (x² + 1) / (2 x)` for `x² = 1`. -/
noncomputable def kelleyX : ℕ → ℝ
  | 0 => 2
  | k + 1 => (kelleyX k ^ 2 + 1) / (2 * kelleyX k)

/-- The Kelley iterates stay above `1`. -/
theorem one_lt_kelleyX (k : ℕ) : 1 < kelleyX k := by
  induction k with
  | zero => norm_num [kelleyX]
  | succ k ih =>
    rw [kelleyX, lt_div_iff₀ (by linarith)]
    nlinarith [sq_pos_of_pos (sub_pos.2 ih)]

/-- The Kelley iterates decrease. -/
theorem kelleyX_succ_le (k : ℕ) : kelleyX (k + 1) ≤ kelleyX k := by
  have := one_lt_kelleyX k
  rw [kelleyX, div_le_iff₀ (by linarith)]
  nlinarith

/-- The constraint `x² - 1` has the subgradient `2 x`. -/
theorem sqSubOne_hasSubgradientAt (x : ℝ) :
    HasSubgradientAt (fun z : ℝ ↦ ((z ^ 2 - 1 : ℝ) : EReal)) (2 * x) x :=
  hasSubgradientAt_coe_iff.2 fun z ↦ by
    rw [real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [conj_trivial, RCLike.re_to_real]
    nlinarith [sq_nonneg (z - x)]

/-- The relaxations of the Kelley run. -/
theorem kelley_succ (k : ℕ) : Icc (-2) (kelleyX (k + 1)) = Icc (-2) (kelleyX k) ∩
    {z | linearizationCut (fun z : ℝ ↦ z ^ 2 - 1) (2 * kelleyX k) (kelleyX k) z ≤ 0} := by
  have h1 := one_lt_kelleyX k
  have h2 := kelleyX_succ_le k
  have h3 := one_lt_kelleyX (k + 1)
  ext z
  simp only [mem_Icc, mem_inter_iff, mem_ofPred_eq, linearizationCut, RCLike.inner_apply,
    conj_trivial]
  have e : kelleyX (k + 1) = (kelleyX k ^ 2 + 1) / (2 * kelleyX k) := rfl
  rw [e] at h2 h3 ⊢
  rw [le_div_iff₀ (by linarith)]
  constructor
  · rintro ⟨hz1, hz2⟩
    exact ⟨⟨hz1, by nlinarith⟩, by nlinarith⟩
  · rintro ⟨⟨hz1, -⟩, hz2⟩
    exact ⟨hz1, by nlinarith⟩

/-- **Kelley's cutting plane method** ([HT, Theorem II.2][HT], `yᵏ = xᵏ`) on `{x² ≤ 1}` for
`f x = -x`: the limit of the iterates is feasible and optimal. -/
example : (⨅ k, kelleyX k) ^ 2 - 1 ≤ 0 ∧
    IsMinOn (fun z : ℝ ↦ -z) {z | z ^ 2 - 1 ≤ 0} (⨅ k, kelleyX k) := by
  have hanti : Antitone kelleyX := antitone_nat_of_succ_le kelleyX_succ_le
  have hlim : Tendsto kelleyX atTop (𝓝 (⨅ k, kelleyX k)) :=
    tendsto_atTop_ciInf hanti ⟨1, fun _ ⟨k, hk⟩ ↦ hk ▸ (one_lt_kelleyX k).le⟩
  refine isMinOn_of_mapClusterPt_kelley (g := fun z : ℝ ↦ z ^ 2 - 1)
    (Dk := fun k ↦ Icc (-2) (kelleyX k))
    ((Even.convexOn_pow even_two).sub (concaveOn_const 1 convex_univ))
    (fun k ↦ by nlinarith [one_lt_kelleyX k]) (fun k ↦ sqSubOne_hasSubgradientAt _)
    (fun z hz ↦ ?_) kelley_succ (fun k ↦ ⟨by linarith [one_lt_kelleyX k], le_rfl⟩)
    (fun k z hz ↦ by simp only [mem_ofPred_eq]; linarith [hz.2])
    (continuous_neg.lowerSemicontinuous _) hlim.mapClusterPt
  simp only [mem_ofPred_eq] at hz
  simp only [kelleyX, mem_Icc]
  constructor <;> nlinarith

/-- The Kelley run is a run of the outer approximation method (`K = ∅`). -/
example : IsOuterApproxSeq (fun z : ℝ ↦ -z) {z | z ^ 2 - 1 ≤ 0} (fun k ↦ Icc (-2) (kelleyX k))
    (fun k ↦ linearizationCut (fun z : ℝ ↦ z ^ 2 - 1) (2 * kelleyX k) (kelleyX k)) kelleyX := by
  refine isOuterApproxSeq_linearizationCut (K := ∅) (y := kelleyX) convex_empty (by simp)
    (fun k ↦ subset_convexHull ℝ _ (mem_insert_self _ _))
    (fun k ↦ by nlinarith [one_lt_kelleyX k]) (fun k ↦ by nlinarith [one_lt_kelleyX k])
    (fun k ↦ sqSubOne_hasSubgradientAt _) (fun z hz ↦ ?_) kelley_succ
    (fun k ↦ ⟨by linarith [one_lt_kelleyX k], le_rfl⟩)
    (fun k z hz ↦ by simp only [mem_ofPred_eq]; linarith [hz.2])
  simp only [mem_ofPred_eq] at hz
  simp only [kelleyX, mem_Icc]
  constructor <;> nlinarith

/-- `1/2` minimizes `x` on `[0, 1] ∩ {x² - 1/4 ≥ 0}`. -/
theorem isMinOn_canonical : IsMinOn (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    (Icc 0 1 ∩ {z | 0 ≤ z ^ 2 - 1 / 4}) (1 / 2) := by
  rintro z ⟨⟨hz0, -⟩, hz⟩
  simp only [mem_ofPred_eq, LinearMap.id_apply] at hz ⊢
  nlinarith

/-- **The reverse convex constraint is binding** (proof of [HT, Theorem I.10][HT]) in the
canonical d.c.
program `min x` on `[0, 1] ∩ {x² - 1/4 ≥ 0}`, essential since `0 < 1/2`. -/
example : (1 / 2 : ℝ) ^ 2 - 1 / 4 = 0 :=
  IsMinOn.reverseConvex_binding (g := fun z : ℝ ↦ z ^ 2 - 1 / 4) (convex_Icc 0 1)
    isMinOn_canonical ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ (w := 0) ⟨le_rfl, zero_le_one⟩
    (by norm_num) ((by fun_prop : Continuous fun z : ℝ ↦ z ^ 2 - 1 / 4).lowerSemicontinuous _)

/-- **Optimality criterion** [HT, Theorem X.1][HT] for the same program: `x² - 1/4 ≤ 0` on
`[0, 1/2]`. -/
example {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hz' : z ≤ 1 / 2) : z ^ 2 - 1 / 4 ≤ 0 :=
  IsMinOn.reverseConvex_nonpos (g := fun z : ℝ ↦ z ^ 2 - 1 / 4) (convex_Icc 0 1)
    isMinOn_canonical (w := 0) ⟨le_rfl, zero_le_one⟩ (by norm_num) hz hz'
    ((by fun_prop : Continuous fun z : ℝ ↦ z ^ 2 - 1 / 4).lowerSemicontinuous _)

/-- The positive quadrant of the Euclidean plane, the cone at the vertex `0`. -/
def quadrant : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, 0 ≤ x i}

/-- **Tuy's concavity cut** [HT, Theorem III.1, Corollary III.1][HT] for `-‖x‖²` at the vertex `0`
of the quadrant with `γ = -1`: `θᵢ = 1`, and the cut `x₀ + x₁ ≥ 1` is `(-1)`-valid. -/
example : IsValidCut (-1) (fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2) quadrant
    fun x ↦ ∑ i, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr (x - 0) i / 1 - 1 := by
  refine isValidCut_concavityCut (C := univ) (θ := fun _ ↦ 1) _
    (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).neg (fun x hx i ↦ ?_) (mem_univ _)
    (by simp) (fun _ ↦ one_pos) (fun _ ↦ mem_univ _) (fun i ↦ ?_)
  · simpa using hx i
  · simp

/-- The concavity cut with `θ₁ = +∞` ([HT, Section III.1][HT], (8)) for `-x₀²`, which is constant
along `e₁`: the cut `x₀ ≥ 1` is `(-1)`-valid on the quadrant. -/
example : IsValidCut (-1) (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0 ^ 2) quadrant
    fun x ↦ ∑ i ∈ {0}, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr (x - 0) i / 1 - 1 := by
  have hconc : ConcaveOn ℝ univ fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0 ^ 2 :=
    ((Even.convexOn_pow even_two).comp_linearMap
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).neg
  refine isValidCut_concavityCut_of_recession (C := univ) (θ := fun _ ↦ 1) (I := {0}) _ hconc
    (fun x hx i ↦ ?_) (mem_univ _) (by simp) (fun _ _ ↦ one_pos) (fun _ _ ↦ mem_univ _)
    (fun i hi ↦ ?_) (fun i hi s _ ↦ ⟨mem_univ _, ?_⟩)
  · simpa using hx i
  · simp_all
  · have : i = 1 := by fin_cases i <;> simp_all
    subst this
    simp

/-- **Valid cuts in the degenerate case** [HT, Proposition III.1][HT]: the quadrant as the cone
spanned by the three directions `e₀`, `e₁`, `e₀ + e₁` at `0`, with `θ = 1, 1, 1/2` for
`-‖x‖² ≥ -1` and `π x = x₀ + x₁`. -/
example : IsValidCut (-1) (fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2) quadrant
    fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj 1 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x - 0) - 1 := by
  set u : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1], !₂[1, 1]]
  set θ : Fin 3 → ℝ := ![1, 1, 1 / 2]
  refine isValidCut_of_le_apply (C := univ) (u := u) (θ := θ) (I := Finset.univ)
    (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).neg (fun x hx ↦ ⟨![x 0, x 1, 0],
      fun i ↦ ?_, ?_⟩) (mem_univ _) (by simp) (fun i _ ↦ ?_) (fun _ _ ↦ mem_univ _)
    (fun i _ ↦ ?_) (by simp) _ (fun i _ ↦ ?_) (by simp)
  · fin_cases i <;> simp [hx 0, hx 1]
  · ext i; fin_cases i <;> simp [u, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [θ]
  · fin_cases i <;> norm_num [u, θ, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · fin_cases i <;> norm_num [u, θ]

/-- The projection onto the closed unit ball of a point `x` with `‖x‖ ≥ 1` is `x / ‖x‖`. -/
theorem prox_closedBall_of_one_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : H} (hx : 1 ≤ ‖x‖) :
    prox (convexIndicator (Metric.closedBall (0 : H) 1)) x = ‖x‖⁻¹ • x := by
  have hn : 0 < ‖x‖ := one_pos.trans_le hx
  have hp : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  refine prox_convexIndicator_eq_of_inner_le (by simp [hp]) fun y hy ↦ ?_
  have hy1 : ‖y‖ ≤ 1 := by simpa using hy
  have e : x - ‖x‖⁻¹ • x = (‖x‖ - 1) • (‖x‖⁻¹ • x) := by
    rw [smul_smul, sub_mul, mul_inv_cancel₀ hn.ne', one_mul, sub_smul, one_smul]
  rw [e, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, hp]
  have := real_inner_le_norm y (‖x‖⁻¹ • x)
  rw [hp] at this
  nlinarith

/-- The projection cut onto the closed unit ball at `‖x‖ > 1` is the half-space
`⟪x, z⟫ ≤ ‖x‖`. -/
theorem projectionCut_closedBall_le_zero_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x : H} (hx : 1 < ‖x‖) (z : H) :
    projectionCut (Metric.closedBall (0 : H) 1) x z ≤ 0 ↔ ⟪x, z⟫_ℝ ≤ ‖x‖ := by
  have hn : 0 < ‖x‖ := one_pos.trans hx
  rw [projectionCut, prox_closedBall_of_one_le hx.le]
  have e : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
  have hc : 0 < 1 - ‖x‖⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hx)
  rw [e, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e2 : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
  rw [e2]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- A run of outer approximation for the unit disk with `f z = -z₀` from `{z₀ ≤ 1}`:
`x k = (1, 3⁻ᵏ)`, cut off by the half-planes `⟪x j, z⟫ ≤ ‖x j‖`. -/
noncomputable def diskX (k : ℕ) : EuclideanSpace ℝ (Fin 2) := !₂[1, (1 / 3) ^ k]

/-- The relaxations of the disk run. -/
def diskD (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ≤ 1 ∧ ∀ j < k, ⟪diskX j, z⟫_ℝ ≤ ‖diskX j‖}

theorem norm_diskX (k : ℕ) : ‖diskX k‖ = √(1 + ((1 / 3) ^ k) ^ 2) := by
  simp [diskX, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem one_lt_norm_diskX (k : ℕ) : 1 < ‖diskX k‖ := by
  rw [norm_diskX, Real.lt_sqrt zero_le_one]
  have : 0 < ((1 / 3 : ℝ) ^ k) ^ 2 := by positivity
  linarith

theorem inner_diskX (j : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪diskX j, z⟫_ℝ = z 0 + (1 / 3) ^ j * z 1 := by
  simp [diskX, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem diskD_succ (k : ℕ) : diskD (k + 1) = diskD k ∩ {z | ⟪diskX k, z⟫_ℝ ≤ ‖diskX k‖} := by
  ext z
  simp only [diskD, mem_inter_iff, mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨h0, h⟩; exact ⟨⟨h0, fun j hj ↦ h j (Or.inl hj)⟩, h k (Or.inr rfl)⟩
  · rintro ⟨⟨h0, h⟩, hk⟩; exact ⟨h0, fun j hj ↦ hj.elim (h j) fun e ↦ e ▸ hk⟩

theorem diskX_mem (k : ℕ) : diskX k ∈ diskD k := by
  refine ⟨by simp [diskX], fun j hj ↦ ?_⟩
  rw [inner_diskX, norm_diskX]
  set a : ℝ := (1 / 3) ^ j
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb : (1 / 3 : ℝ) ^ k ≤ a / 3 := by
    calc (1 / 3 : ℝ) ^ k ≤ (1 / 3) ^ (j + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = a / 3 := by rw [pow_succ]; ring
  have h1 : (diskX k) 1 = (1 / 3) ^ k := by simp [diskX]
  have h0 : (diskX k) 0 = 1 := by simp [diskX]
  rw [h0, h1]
  refine (show 1 + a * (1 / 3) ^ k ≤ 1 + a ^ 2 / 3 by nlinarith).trans ?_
  have ha3 : 0 ≤ a ^ 2 * (3 - a ^ 2) := mul_nonneg (sq_nonneg a) (by nlinarith)
  exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem tendsto_diskX : Tendsto diskX atTop (𝓝 !₂[1, 0]) := by
  have hc : Continuous fun t : ℝ ↦ (!₂[1, t] : EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> simp <;> fun_prop)
  have := (hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num))
  exact this

theorem diskX_isMinOn (k : ℕ) : IsMinOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0) (diskD k)
    (diskX k) := fun z hz ↦ by simp [diskX]; exact hz.1

theorem closedBall_subset_diskD : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ diskD 0 :=
  fun z hz ↦ ⟨(le_abs_self _).trans ((PiLp.norm_apply_le z 0).trans (by simpa using hz)),
    fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩

/-- **Outer approximation by projection cuts** [HT, Theorem II.3][HT] on the unit disk: the run
`x k = (1, 3⁻ᵏ)` never stops, and its limit `(1, 0)` is feasible and optimal. -/
example : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 ∧
    IsMinOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0) (Metric.closedBall 0 1) !₂[1, 0] := by
  refine isMinOn_of_mapClusterPt_projectionCut (convex_closedBall 0 1) Metric.isClosed_closedBall
    ⟨0, by simp⟩ (Dk := diskD) (fun k hk ↦ ?_) closedBall_subset_diskD (fun k ↦ ?_) diskX_mem
    diskX_isMinOn
    ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0).lowerSemicontinuous _)
    tendsto_diskX.mapClusterPt
  · have := one_lt_norm_diskX k
    simp only [Metric.mem_closedBall, dist_zero_right] at hk
    linarith
  · rw [diskD_succ]
    congr 1
    ext z
    exact (projectionCut_closedBall_le_zero_iff (one_lt_norm_diskX k) z).symm

/-- **Veinott's supporting hyperplane method** ([HT, Theorem II.2][HT] with `K = {0}`) on the unit
disk `{‖z‖² - 1 ≤ 0}`: the same run, with `y k = x k / ‖x k‖` on the segment `[0, x k]` and the
subgradient `2 y k`. -/
example : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - 1 ≤ 0 ∧
    IsMinOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0) {z | ‖z‖ ^ 2 - 1 ≤ 0} !₂[1, 0] := by
  have hn : ∀ k, 0 < ‖diskX k‖ := fun k ↦ one_pos.trans (one_lt_norm_diskX k)
  have hy1 : ∀ k, ‖‖diskX k‖⁻¹ • diskX k‖ = 1 := fun k ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn k).ne']
  refine isMinOn_of_mapClusterPt_supportingHyperplane (g := fun z ↦ ‖z‖ ^ 2 - 1) (w := 0)
    (y := fun k ↦ ‖diskX k‖⁻¹ • diskX k) (p := fun k ↦ (2 : ℝ) • (‖diskX k‖⁻¹ • diskX k))
    (Dk := diskD) ((convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).sub
      (concaveOn_const 1 convex_univ)) (by simp) (fun k ↦ ?_) (fun k ↦ by simp [hy1 k])
    (fun k ↦ ?_) (fun k ↦ hasSubgradientAt_coe_iff.2 fun z ↦ ?_) ?_ (fun k ↦ ?_) diskX_mem
    diskX_isMinOn
    ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0).lowerSemicontinuous _)
    tendsto_diskX.mapClusterPt
  · refine ⟨1 - ‖diskX k‖⁻¹, ‖diskX k‖⁻¹, ?_, by positivity, by ring, by simp⟩
    exact sub_nonneg.2 (inv_le_one_of_one_le₀ (one_lt_norm_diskX k).le)
  · have := one_lt_norm_diskX k
    nlinarith
  · set yk := ‖diskX k‖⁻¹ • diskX k with hyk
    have h1 := hy1 k
    rw [real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, h1]
    nlinarith [norm_sub_sq_real z yk, sq_nonneg ‖z - yk‖]
  · intro z hz
    simp only [mem_ofPred_eq] at hz
    have : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
    exact closedBall_subset_diskD (by simpa using this)
  · rw [diskD_succ]
    congr 1
    ext z
    simp only [mem_ofPred_eq, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hk := hn k
    have e : ‖diskX k‖⁻¹ * (2 * (‖diskX k‖⁻¹ * ‖diskX k‖ ^ 2)) = 2 := by field_simp
    have e2 : ∀ t : ℝ, 2 * t - 2 ≤ 0 ↔ t ≤ 1 := fun t ↦ by constructor <;> intro h <;> linarith
    rw [e, e2, inv_mul_le_iff₀ hk, mul_one]

/-- The disk run in the ball of radius `2`, a compact start for the method of [HT, Section VI.1]. -/
def diskB (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) := diskD k ∩ Metric.closedBall 0 2

/-- **Outer approximation of an unbounded set, the iterates** ([HT, Lemma VI.2, Theorem VI.2][HT])
for `f z = min (-z₀) (3 - 2 ‖z‖)`, whose superlevel set `{f ≥ -1}` is bounded: the disk run
`x k = (1, 3⁻ᵏ)` never stops, is bounded, and its cluster points are solutions. -/
example : Bornology.IsBounded (range diskX) ∧ (∃ xc, MapClusterPt xc atTop diskX) ∧
    ∀ xc, MapClusterPt xc atTop diskX → ‖xc‖ ^ 2 - 1 ≤ 0 ∧
      IsMinOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ min (-z 0) (3 - 2 * ‖z‖))
        {z | ‖z‖ ^ 2 - 1 ≤ 0} xc := by
  have hn : ∀ k, 0 < ‖diskX k‖ := fun k ↦ one_pos.trans (one_lt_norm_diskX k)
  have hy1 : ∀ k, ‖‖diskX k‖⁻¹ • diskX k‖ = 1 := fun k ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn k).ne']
  have hf : ConcaveOn ℝ univ fun z : EuclideanSpace ℝ (Fin 2) ↦ min (-z 0) (3 - 2 * ‖z‖) := by
    refine ConcaveOn.inf (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0)
      (g := fun z ↦ 3 - 2 * ‖z‖) ?_ ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.convexOn convex_univ).neg
    · exact (concaveOn_const 3 convex_univ).sub
        (convexOn_univ_norm.smul (by norm_num : (0 : ℝ) ≤ 2))
  refine isBounded_range_and_isMinOn_supportingHyperplane (x₀ := 0) (g := fun z ↦ ‖z‖ ^ 2 - 1)
    (α := -1) (y := fun k ↦ ‖diskX k‖⁻¹ • diskX k)
    (p := fun k ↦ (2 : ℝ) • (‖diskX k‖⁻¹ • diskX k)) (Dk := diskB) hf (by norm_num) ?_
    ((convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).sub
      (concaveOn_const 1 convex_univ)) (by simp) (fun k ↦ ?_) (fun k ↦ by simp [hy1 k])
    (fun k ↦ ?_) (fun k ↦ hasSubgradientAt_coe_iff.2 fun z ↦ ?_) ?_ (fun k ↦ ?_)
    (fun k ↦ ⟨diskX_mem k, ?_⟩) (fun k ↦ isMinOn_iff.2 fun z hz ↦ ?_)
  · refine (Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun z hz ↦ ?_
    have := (le_min_iff.1 (show -1 ≤ min (-z 0) (3 - 2 * ‖z‖) from hz)).2
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  · refine ⟨1 - ‖diskX k‖⁻¹, ‖diskX k‖⁻¹, ?_, by positivity, by ring, by simp⟩
    exact sub_nonneg.2 (inv_le_one_of_one_le₀ (one_lt_norm_diskX k).le)
  · have := one_lt_norm_diskX k
    nlinarith
  · set yk := ‖diskX k‖⁻¹ • diskX k with hyk
    have h1 := hy1 k
    rw [real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, h1]
    nlinarith [norm_sub_sq_real z yk, sq_nonneg ‖z - yk‖]
  · intro z hz
    simp only [mem_ofPred_eq] at hz
    have : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
    exact ⟨closedBall_subset_diskD (by simpa using this),
      by simpa using this.trans one_le_two⟩
  · rw [diskB, diskB, diskD_succ, inter_right_comm]
    congr 1
    ext z
    simp only [mem_ofPred_eq, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hk := hn k
    have e : ‖diskX k‖⁻¹ * (2 * (‖diskX k‖⁻¹ * ‖diskX k‖ ^ 2)) = 2 := by field_simp
    have e2 : ∀ t : ℝ, 2 * t - 2 ≤ 0 ↔ t ≤ 1 := fun t ↦ by constructor <;> intro h <;> linarith
    rw [e, e2, inv_mul_le_iff₀ hk, mul_one]
  · have h1 : ((1 / 3 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
    simp only [Metric.mem_closedBall, dist_zero_right, norm_diskX]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  · have h2 : ‖z‖ ≤ 2 := by simpa using hz.2
    have h1 : z 0 ≤ 1 := hz.1.1
    refine (min_le_left _ _).trans (le_min ?_ ?_)
    · simp [diskX]; exact h1
    · simp [diskX]; linarith

/-- The parameters `a k = 3ᵏ⁺¹` of the points `(a k, (a k)²)` on the parabola. -/
def parA (k : ℕ) : ℝ := 3 ^ (k + 1)

theorem three_le_parA (k : ℕ) : 3 ≤ parA k := by
  have : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  rw [parA, pow_succ]; linarith

theorem three_mul_parA_le {k j : ℕ} (h : k < j) : 3 * parA k ≤ parA j := by
  have : (3 : ℝ) ^ (k + 1 + 1) ≤ 3 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [parA, parA]; rw [pow_succ] at this; linarith

/-- The directions `u k = (a k / ((a k)² - 1), 1)` of the relaxations of `{x² ≤ y}`. -/
noncomputable def parU (k : ℕ) : EuclideanSpace ℝ (Fin 2) := !₂[parA k / (parA k ^ 2 - 1), 1]

theorem tendsto_parU : Tendsto parU atTop (𝓝 !₂[0, 1]) := by
  have hc : Continuous fun t : ℝ ↦ (!₂[t, 1] : EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> simp <;> fun_prop)
  have h0 : Tendsto (fun k ↦ parA k / (parA k ^ 2 - 1)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ (1 / 3 : ℝ) ^ k) (fun k ↦ ?_) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    · have := three_le_parA k
      exact div_nonneg (by linarith) (by nlinarith)
    · have h3 := three_le_parA k
      have e : (1 / 3 : ℝ) ^ k * parA k = 3 := by
        rw [parA, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      have hp : (0 : ℝ) < (1 / 3) ^ k := by positivity
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
  exact (hc.tendsto 0).comp h0

/-- **Outer approximation of an unbounded set, the directions** ([HT, Lemma VI.3][HT]) for `-‖x‖²`
on `{x² ≤ y}` from `x₀ = (0, 1)`: the halflines in the directions `u k` leave the set at
`(a k, (a k)²)`, the tangent there removes all later ones, and their limit is the direction `(0, 1)`
of the parabola, along which `f` is unbounded below. -/
example : (∀ s : ℝ, 0 ≤ s → (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 - z 1)
      (!₂[0, 1] + s • !₂[0, 1]) ≤ 0) ∧
    ∀ c : ℝ, ∃ s : ℝ, 0 ≤ s ∧ -‖(!₂[0, 1] + s • !₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < c := by
  have hn : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := fun z ↦ by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hpos : ∀ k, 0 < parA k ^ 2 - 1 := fun k ↦ by nlinarith [three_le_parA k]
  have hg : ConvexOn ℝ univ fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 - z 1 :=
    ((Even.convexOn_pow even_two).comp_linearMap
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap.concaveOn convex_univ)
  refine forall_mem_and_exists_lt_of_mapClusterPt (f := fun z ↦ -‖z‖ ^ 2) (α := -2)
    (y := fun k ↦ !₂[parA k, parA k ^ 2]) (p := fun k ↦ !₂[2 * parA k, -1])
    (t := fun k ↦ parA k ^ 2 - 1) concaveOn_neg_norm_sq (by simp [hn]) ?_ hg (by simp)
    (fun k ↦ (hpos k).le) (fun k ↦ ?_) (fun k ↦ by simp)
    (fun k ↦ hasSubgradientAt_coe_iff.2 fun z ↦ ?_) (fun k j hkj s hs ↦ ?_) (fun k c ↦ ?_)
    (fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h)
    tendsto_parU.mapClusterPt
  · refine (Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun z hz ↦ ?_
    have : -‖z‖ ^ 2 = -2 := hz
    simp only [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg z]
  · have := (hpos k).ne'
    ext i
    fin_cases i
    · simp [parU]; field_simp
    · simp [parU]
  · simp only [PiLp.inner_apply, Fin.sum_univ_two]
    simp
    nlinarith [sq_nonneg (z 0 - parA k)]
  · have h3 := three_le_parA k
    have h3j := three_mul_parA_le hkj
    have hu : 2 * parA k * (parA j / (parA j ^ 2 - 1)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (hpos j)]
      nlinarith
    simp only [PiLp.inner_apply, Fin.sum_univ_two]
    simp [parU]
    nlinarith [mul_le_mul_of_nonneg_left hu hs]
  · refine ⟨|c|, abs_nonneg c, ?_⟩
    simp only [hn]
    simp [parU]
    nlinarith [neg_abs_le c, abs_nonneg c, sq_nonneg (|c| * (parA k / (parA k ^ 2 - 1)))]

/-- The polygon `{0 ≤ x₀, x₁ ≤ 17/10, x₀ + x₁ ≤ 3}`. -/
def cutPolygon : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 17 / 10) ∧ x 0 + x 1 ≤ 3}

/-- **The deeper cut of Tuy and Konno** ([HT, Theorem V.4, Corollary V.1][HT]) for `-‖x‖²`, that is
`F u v = -⟪u, v⟫`, on `cutPolygon` with `α = -4`: the concavity cut has `θ = 2`, and `t = 23/10` is
still valid for the better point `(3/2, 3/2)`. -/
example : 1 < ∑ i, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr !₂[3 / 2, 3 / 2] i /
    (23 / 10 : ℝ) := by
  have hF : ∀ u v : EuclideanSpace ℝ (Fin 2), konnoForm 0 LinearMap.id u v = -⟪u, v⟫_ℝ :=
    fun u v ↦ by simp [konnoForm]
  have hn : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := fun z ↦ by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hs : ∀ (i : Fin 2) (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ⟪c • EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = c * v i := fun i c v ↦ by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
  refine one_lt_sum_repr_div_of_generating_concavityCut (f := fun x ↦ -‖x‖ ^ 2) (α := -4)
    (F := konnoForm 0 LinearMap.id) (D := cutPolygon) (θ := fun _ ↦ 2) (t := fun _ ↦ 23 / 10)
    (y := ![!₂[17 / 10, 2 / 5], !₂[2 / 5, 17 / 10]])
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis concaveOn_neg_norm_sq
    (fun x hx i ↦ by simpa using (hx.1 i).1) (by simp) (fun _ ↦ two_pos) (fun i ↦ ?_)
    (fun _ ↦ by norm_num) (fun x _ ↦ by simp [hF]) (fun v _ ↦ ?_) (fun u v ↦ ?_)
    (fun i ↦ isMinOn_iff.2 fun v hv ↦ ?_) (fun i ↦ ?_) (fun i v hv _ ↦ ?_) ?_ ?_
  · simp [norm_smul]; norm_num
  · simp only [hF]
    exact ((innerₛₗ ℝ v).convexOn convex_univ).neg.congr fun u _ ↦ by
      simp [real_inner_comm]
  · rw [hF]
    have := real_inner_le_norm u v
    rcases le_total ‖u‖ ‖v‖ with h | h
    · refine (min_le_right _ _).trans ?_
      nlinarith [norm_nonneg u, norm_nonneg v]
    · refine (min_le_left _ _).trans ?_
      nlinarith [norm_nonneg u, norm_nonneg v]
  · have := (hv.1.1 i).2
    fin_cases i <;> simp [hF, hs] at this ⊢ <;> linarith
  · fin_cases i <;> simp only [hn] <;> norm_num
  · have := (hv.1 i).2
    simp [hF, hs]
    linarith
  · refine ⟨fun i ↦ ?_, by norm_num⟩
    fin_cases i <;> norm_num
  · simp only [hn]; norm_num

/-- **Cut and split** ([HT, Proposition V.5][HT]) for `-∑ xᵢ²` with `γ = -1`, `θ = 1`, `z j i = eᵢ`
and the better point `(1, 1)`: the point `(1, 1)` repeated for ever violates the condition that
later hyperplanes `x₀ + x₁ = 1` do not cut off earlier points. -/
example : ¬ ∀ i j : ℕ, i < j → (fun _ ↦ 1 : Fin 2 → ℝ) ⬝ᵥ ((1 : ℝ) • fun _ ↦ 1) ≤ 1 := by
  have hf : ConcaveOn ℝ univ fun x : Fin 2 → ℝ ↦ -∑ i, x i ^ 2 := by
    refine ConvexOn.neg ?_
    have h : ∀ i : Fin 2, ConvexOn ℝ univ fun x : Fin 2 → ℝ ↦ x i ^ 2 := fun i ↦
      (Even.convexOn_pow even_two).comp_linearMap
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
    exact ((h 0).add (h 1)).congr fun x _ ↦ by simp
  refine not_forall_dotProduct_smul_le_one (γ := -1) (θ := fun _ ↦ 1) (xs := fun _ ↦ 1)
    (z := fun _ i ↦ Pi.single i 1) (p := fun _ _ ↦ 1) (w := fun _ _ ↦ 1) (s := fun _ ↦ 1) hf
    (by simp) (fun _ ↦ one_pos) (fun _ ↦ one_pos) (by norm_num) (fun _ i ↦ by simp)
    (fun _ i ↦ ?_) (fun _ ↦ ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_⟩)
    (by simp) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ ↦ by simp)
  · fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

/-- The constraints `x ≥ 0`, `1 - x ≥ 0` of `[0, 1]`. -/
noncomputable def unitConstraints : Fin 2 → ℝ →ᵃ[ℝ] ℝ :=
  ![AffineMap.id ℝ ℝ, AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ]

theorem mem_Icc_iff_unitConstraints (y : ℝ) :
    y ∈ Icc (0 : ℝ) 1 ↔ ∀ i, 0 ≤ unitConstraints i y := by
  simp [unitConstraints, Fin.forall_fin_two]

/-- **An extreme face** ([HT, Definition V.2, Proposition V.2][HT]): the vertex `1` of `[0, 1]`
relative to `[1/2, 2]`. -/
example : IsExtremeFaceRel (zeroFace (Icc 0 1) (fun i ↦ ⇑(unitConstraints i))
    (tightSet (fun i ↦ ⇑(unitConstraints i)) 1)) (Icc (1 / 2) 2) := by
  refine (isExtremeFaceRel_zeroFace_iff (A := ⊤)
    (by ext y; simpa using mem_Icc_iff_unitConstraints y) (by norm_num)).2 fun y hy i hi ↦ ?_
  fin_cases i
  · have := hy.2.1
    simp [unitConstraints]
    linarith
  · exact absurd (by simp [tightSet, unitConstraints]) hi

/-- **Finiteness of the facial cut algorithm** ([HT, Theorem V.3][HT]) on `[0, 1]`: a facial cut
`y ≥ 1/2` that removes the face `{0}`, followed by the cuts `y - 1 ≥ 1` at the point `1`; the
second of them removes the point. -/
example : ¬ ∀ k : ℕ, (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩
    ⋂ i ∈ Iio k, if i = 0 then Ici (1 / 2 : ℝ) else {y | 1 ≤ y - 1} :=
  not_forall_mem_facialCut (ℓ := fun i ↦ ⇑(unitConstraints i)) (Metric.isBounded_Icc 0 1)
    (x := fun _ ↦ 1) (π := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (δ := fun _ ↦ 1) (S := {0})
    (Z := fun _ ↦ {0}) (fun _ ↦ one_pos)
    (fun k hk ↦ by simp [show k ≠ 0 from hk]) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ rfl)
    (fun k hk ↦ ⟨0, by simp [show k = 0 from hk, zeroFace, unitConstraints]⟩)
    (fun k hk ↦ by
      rw [Set.disjoint_left]
      rintro y ⟨-, hy⟩ h
      have h0 : y = 0 := by simpa [unitConstraints] using hy
      norm_num [show k = 0 from hk, h0] at h)

/-- **The stop of the Falk–Hoffman algorithm** ([HT, Algorithm VI.4][HT]) for `-t²` on
`[0, 1] = conv {0, 1}`: the weights `(0, 1)` solve the linear program, so `1` is a solution. -/
example : IsMinOn (fun t : ℝ ↦ -t ^ 2) (Icc 0 1) ((![0, 1] : Fin 2 → ℝ) 1) := by
  have hh : convexHull ℝ (range (![0, 1] : Fin 2 → ℝ)) = Icc 0 1 := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
      convexHull_pair, segment_eq_Icc zero_le_one]
  refine isMinOn_of_isMinOn_weightSet (v := ![0, 1]) (w := ![0, 1])
    (concaveOn_neg_sq.subset (subset_univ _) (convex_convexHull ℝ _)) hh.ge
    ⟨by simp [Fin.forall_fin_two], by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]⟩
    (isMinOn_iff.2 fun w hw ↦ ?_) (by simp [Fin.forall_fin_two]) (by simp)
  have h := hw.2.1
  rw [Fin.sum_univ_two] at h
  have := hw.1 0
  simp [Fin.sum_univ_two]
  linarith

/-- **Polyhedral underestimation** ([HT, Theorem VI.5][HT]) for `-(t - 1)²` on `D = {0, 1, 2}` in
`[-1, 3]`, one step: the interpolant of the end points is `-4 < f 0 = -1`. -/
example : 1 ≤ ({0, 1, 2} : Finset ℝ).card := by
  have hf : ConcaveOn ℝ univ fun t : ℝ ↦ -(t - 1) ^ 2 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  refine polyhedralUnderestimation_length_le (M := univ) (γ := fun _ ↦ -1) (x := fun _ ↦ 0)
    (X := fun k ↦ if k = 0 then {-1, 3} else {0, -1, 3}) hf (fun _ _ ↦ subset_univ _)
    (fun k ↦ ?_) (by simp) (by simp) fun k hk ↦ ?_
  · rcases k with - | k <;> simp
  · obtain rfl : k = 0 := by omega
    have h0 : (0 : ℝ) ∈ convexHull ℝ {-1, 3} := by
      rw [convexHull_pair, segment_eq_Icc (by norm_num)]; norm_num
    have := concaveInterpolant_le (f := fun t : ℝ ↦ -(t - 1) ^ 2) (g := fun _ ↦ -4)
      (concaveOn_const _ (convex_convexHull ℝ {(-1 : ℝ), 3}))
      (by rintro v (rfl | rfl) <;> norm_num) h0
    simp only [ite_eq_left]
    linarith

/-- **Global optimality** ([HT, Theorem V.1][HT]) for `-t²` on `[0, 1]` seen from the vertex `1`
with the edge direction `-1`, `θ = 2` and `π t = -t`. -/
example : IsMinOn (fun t : ℝ ↦ -t ^ 2) (Icc 0 1) 1 :=
  isMinOn_of_apply_sub_le_one (ι := Unit) (C := univ) (u := fun _ ↦ -1) (θ := fun _ ↦ 2)
    concaveOn_neg_sq (fun x hx ↦ ⟨fun _ ↦ 1 - x, fun _ ↦ by linarith [hx.2], by simp⟩) (mem_univ _)
    (fun _ ↦ two_pos) (fun _ ↦ mem_univ _) (fun _ ↦ by norm_num) (-LinearMap.id)
    (fun _ ↦ by norm_num) fun x hx ↦ by simp; linarith [hx.1]

/-- **Outer approximation** ([HT, Theorem VI.1][HT]) on `{x ≤ 1, x ≥ 0}` in `ℝ`: the first step cuts
off the direction `1`, the second the point `-1`. -/
example : 2 ≤ Fintype.card (Fin 2) := by
  refine outerApprox_length_le (D₁ := (univ : Set ℝ)) (N := 2) (i := id)
    (A := ![LinearMap.id, -LinearMap.id]) (b := ![1, 0]) fun k ↦ ?_
  fin_cases k
  · exact Or.inr ⟨1, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp⟩
  · refine Or.inl ⟨-1, ⟨mem_univ _, ?_⟩, by simp⟩
    rintro _ ⟨j, hj, rfl⟩
    obtain rfl : j = 0 := by have : j < 1 := hj; omega
    simp

/-- **Polyhedral annexation** (Phase II of [HT, Theorem VI.3][HT]) in `ℝ`, one step from `P₁ = {0}`
with the vertex `1` and its extension `2`. -/
example : 1 ≤ ({0, 1} : Finset ℝ).card :=
  annexation_length_le (P₁ := {0}) (mem_singleton_self _) (y := fun _ ↦ 1) (s := fun _ ↦ 2)
    (fun _ _ ↦ by norm_num) (by simp) fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      simp [annexSeq]

end DCProgramming

/-! ### `TrustRegion` -/

section TrustRegion

open scoped InnerProductSpace
open InnerProductSpace (rankOne)

/-- The diagonal matrix `diag (a, b)` on `ℝ²`, as `a id + (b - a) e₁ e₁ᵀ`. -/
def trDiag (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  a • ContinuousLinearMap.id ℝ _ + (b - a) • rankOne ℝ ke ke

/-- `⟪diag (a, b) u, v⟫ = a u₀ v₀ + b u₁ v₁`. -/
theorem inner_trDiag (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪trDiag a b u, v⟫_ℝ = a * u 0 * v 0 + b * u 1 * v 1 := by
  simp [trDiag, InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left,
    inner_euclidean_two, EuclideanSpace.inner_single_left]
  ring

/-- The coordinates of `diag (a, b) z`. -/
theorem trDiag_apply (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    trDiag a b z = !₂[a * z 0, b * z 1] := by
  ext i
  fin_cases i
  · simp [trDiag, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
  · simp [trDiag, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    ring

/-- `diag (a, b)` is symmetric. -/
theorem trDiag_isSymmetric (a b : ℝ) :
    (trDiag a b : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
  fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_trDiag, real_inner_comm, inner_trDiag]
    ring

/-- The gradient `g = (3, 4)`, with `‖g‖ = 5`. -/
def trg : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]

/-- `‖g‖ = 5`. -/
theorem norm_trg : ‖trg‖ = 5 := by
  have h : ‖trg‖ ^ 2 = 5 ^ 2 := by rw [norm_sq_euclidean_two]; simp [trg]; norm_num
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h

/-- The model Hessian `B = diag (1, 2)` is positive semidefinite. -/
theorem trDiag_one_two_nonneg (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ⟪trDiag 1 2 z, z⟫_ℝ := by
  rw [inner_trDiag]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

/-- `⟪B z, z⟫ ≤ 2 ‖z‖²` for `B = diag (1, 2)`. -/
theorem trDiag_one_two_le (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪trDiag 1 2 z, z⟫_ℝ ≤ 2 * ‖z‖ ^ 2 := by
  rw [inner_trDiag, norm_sq_euclidean_two]; nlinarith [sq_nonneg (z 0)]

/-- The full step `p^B = -B⁻¹ g = (-3, -2)`. -/
theorem trDiag_apply_pB : trDiag 1 2 !₂[-3, -2] = -trg := by
  rw [trDiag_apply]; ext i; fin_cases i <;> norm_num [trg]

/-- **The Cauchy point of `g = (3, 4)`, `B = diag (1, 2)`, `Δ = 1`** is `(-3/5, -4/5)` (`τ = 1`,
since `‖g‖³ / (Δ ⟪B g, g⟫) = 125/41 > 1`), and [NW, Lemma 4.3] bounds its decrease below by
`‖g‖ min (Δ, ‖g‖ / 2) / 2 = 5/2` (the decrease is `209/50`). -/
example : cauchyPoint trg (trDiag 1 2) 1 = !₂[-3/5, -4/5] ∧
    ‖trg‖ * min 1 (‖trg‖ / 2) / 2 ≤
      quadraticModel 0 trg (trDiag 1 2) 0 -
        quadraticModel 0 trg (trDiag 1 2) (cauchyPoint trg (trDiag 1 2) 1) := by
  refine ⟨?_, cauchyPoint_decrease zero_le_one (trDiag_one_two_le trg)⟩
  have h41 : ⟪trDiag 1 2 trg, trg⟫_ℝ = 41 := by rw [inner_trDiag]; simp [trg]; norm_num
  rw [cauchyPoint_eq_of_pos one_pos (by rw [h41]; norm_num), h41, norm_trg]
  ext i; fin_cases i <;> simp [trg] <;> norm_num

/-- **Dogleg steps** for `g = (3, 4)`, `B = diag (1, 2)`, `p^B = (-3, -2)` (`‖p^U‖ = 125/41`,
`‖p^B‖ = √13`): for `Δ = 4` the full step is a dogleg step (`isDoglegStep_of_norm_le`); for
`Δ = 1` and for `Δ = 7/2` there are dogleg steps on the boundary (`exists_isDoglegStep_norm_eq`),
for `Δ = 7/2 > ‖p^U‖` on the second segment; all satisfy NW's (4.20) with `c₁ = 1/2`
(`IsDoglegStep.decrease`, [NW, Lemma 4.2, Theorem 4.4]). -/
example : IsDoglegStep trg (trDiag 1 2) !₂[-3, -2] 4 !₂[-3, -2] ∧
    ‖doglegPU trg (trDiag 1 2)‖ < 7 / 2 ∧
    ∀ Δ ∈ ({1, 7 / 2} : Set ℝ), ∃ p, IsDoglegStep trg (trDiag 1 2) !₂[-3, -2] Δ p ∧ ‖p‖ = Δ ∧
      1 / 2 * ‖trg‖ * min Δ (‖trg‖ / 2) ≤
        quadraticModel 0 trg (trDiag 1 2) 0 - quadraticModel 0 trg (trDiag 1 2) p := by
  have hpB : ‖(!₂[-3, -2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 13 := by
    rw [norm_sq_euclidean_two]; simp; norm_num
  have h41 : ⟪trDiag 1 2 trg, trg⟫_ℝ = 41 := by rw [inner_trDiag]; simp [trg]; norm_num
  refine ⟨isDoglegStep_of_norm_le (trDiag_isSymmetric 1 2) trDiag_one_two_nonneg trDiag_apply_pB
    ((pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4) two_ne_zero).1
      (by rw [hpB]; norm_num)), ?_, fun Δ hΔ ↦ ?_⟩
  · rw [doglegPU, norm_neg, norm_smul, h41, norm_trg]; norm_num
  have hΔ' : 0 ≤ Δ ∧ Δ < ‖(!₂[-3, -2] : EuclideanSpace ℝ (Fin 2))‖ := by
    refine ⟨by rcases hΔ with rfl | rfl <;> norm_num,
      (pow_lt_pow_iff_left₀ (by rcases hΔ with rfl | rfl <;> norm_num) (norm_nonneg _)
        two_ne_zero).1 (by rw [hpB]; rcases hΔ with rfl | rfl <;> norm_num)⟩
  obtain ⟨p, hp, hp1⟩ := exists_isDoglegStep_norm_eq (trDiag_isSymmetric 1 2)
    trDiag_one_two_nonneg trDiag_apply_pB hΔ'.1 hΔ'.2
  exact ⟨p, hp, hp1, hp.decrease (trDiag_isSymmetric 1 2) trDiag_one_two_nonneg trDiag_apply_pB
    (trDiag_one_two_le trg)⟩

/-- `g = (1, 0)` for the singular model `B = diag (1, 0)`. -/
def trg₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- **Dogleg steps for a singular positive semidefinite model** `B = diag (1, 0)`, `g = (1, 0)`,
with the solution `p^B = (-1, 5)` of `B p = -g`: [NW, Lemma 4.2] applies to `B ⪰ 0`, a boundary
dogleg step for `Δ = 3` satisfies (4.20), and the model is constant (`-1/2`) on the second segment
of the path, so dogleg steps are not unique. -/
example : (∃ p, IsDoglegStep trg₁ (trDiag 1 0) !₂[-1, 5] 3 p ∧ ‖p‖ = 3 ∧
      1 / 2 * ‖trg₁‖ * min 3 (‖trg₁‖ / 1) ≤
        quadraticModel 0 trg₁ (trDiag 1 0) 0 - quadraticModel 0 trg₁ (trDiag 1 0) p) ∧
    ∀ τ ∈ Icc (1 : ℝ) 2,
      quadraticModel 0 trg₁ (trDiag 1 0) (doglegPath (doglegPU trg₁ (trDiag 1 0)) !₂[-1, 5] τ) =
        -1 / 2 := by
  have hB0 : ∀ z, 0 ≤ ⟪trDiag 1 0 z, z⟫_ℝ := fun z ↦ by
    rw [inner_trDiag]; nlinarith [sq_nonneg (z 0)]
  have hpB : trDiag 1 0 !₂[-1, 5] = -trg₁ := by
    rw [trDiag_apply]; ext i; fin_cases i <;> norm_num [trg₁]
  have hn : ‖(!₂[-1, 5] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 26 := by
    rw [norm_sq_euclidean_two]; simp; norm_num
  have hU : doglegPU trg₁ (trDiag 1 0) = !₂[-1, 0] := by
    have h1 : ⟪trDiag 1 0 trg₁, trg₁⟫_ℝ = 1 := by rw [inner_trDiag]; simp [trg₁]
    have h2 : ‖trg₁‖ ^ 2 = 1 := by rw [norm_sq_euclidean_two]; simp [trg₁]
    rw [doglegPU, h1, h2]; ext i; fin_cases i <;> simp [trg₁]
  refine ⟨?_, fun τ hτ ↦ ?_⟩
  · obtain ⟨p, hp, hp1⟩ := exists_isDoglegStep_norm_eq (Δ := 3) (trDiag_isSymmetric 1 0) hB0
      hpB (by norm_num) ((pow_lt_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1
        (by rw [hn]; norm_num))
    exact ⟨p, hp, hp1, hp.decrease (trDiag_isSymmetric 1 0) hB0 hpB
      (by rw [inner_trDiag, norm_sq_euclidean_two]; simp [trg₁])⟩
  · rw [doglegPath_of_one_le hτ.1, hU, quadraticModel, trDiag_apply, inner_euclidean_two,
      inner_euclidean_two]
    simp [trg₁]
    ring

/-- **The Moré–Sorensen conditions with `λ > 0` for an indefinite model** [NW, Theorem 4.1]: for
`B = diag (-1, 2)`, `g = (3/5, 16/5)` and `Δ = 1`, the boundary point `p = (-3/5, -4/5)` satisfies
`(B + 2 I) p = -g`, `‖p‖ = Δ` and `B + 2 I = diag (1, 4) ⪰ 0`, so it solves the subproblem
(`isMinOn_quadraticModel_iff`); `B` itself is indefinite, so the model has no unconstrained
minimizer. -/
example : IsMinOn (quadraticModel 0 !₂[3/5, 16/5] (trDiag (-1) 2)) (Metric.closedBall 0 1)
      !₂[-3/5, -4/5] ∧ ⟪trDiag (-1) 2 !₂[1, 0], !₂[1, 0]⟫_ℝ < 0 := by
  have hp : ‖(!₂[-3/5, -4/5] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have : ‖(!₂[-3/5, -4/5] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_euclidean_two]; simp; norm_num
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 this
  refine ⟨(isMinOn_quadraticModel_iff (trDiag_isSymmetric (-1) 2) one_pos hp.le).2
    ⟨2, zero_le_two, ?_, by rw [hp]; ring, fun z ↦ ?_⟩, by rw [inner_trDiag]; simp⟩
  · rw [trDiag_apply]; ext i; fin_cases i <;> simp <;> norm_num
  · rw [inner_trDiag, norm_sq_euclidean_two]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

/-- The model Hessian `4` on `ℝ` (twice the Hessian of `x²`). -/
def trB : ℝ →L[ℝ] ℝ := (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ

/-- `trB z = 4 z`. -/
theorem trB_apply (z : ℝ) : trB z = 4 * z := by simp [trB]

/-- `‖trB‖ ≤ 4`. -/
theorem norm_trB_le : ‖trB‖ ≤ 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦ by
    rw [trB_apply, norm_mul]; norm_num

/-- `trB` is symmetric. -/
theorem trB_isSymmetric : (trB : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe, trB_apply, inner_real]; ring

/-- The model Hessians of the run: `B 0 = 0` (a poor model), `B k = 4` for `k ≥ 1`. -/
def trBk (k : ℕ) : ℝ →L[ℝ] ℝ := if k = 0 then 0 else trB

/-- The iterates `1, 1, 1/2, 1/4, …` (`x k = 2⁻⁽ᵏ⁻¹⁾`, the first step is rejected). -/
def trx (k : ℕ) : ℝ := (1 / 2) ^ (k - 1)

/-- The steps: the Cauchy point `-2` for `B 0 = 0`, `Δ 0 = 2`, then the full steps `-x k / 2`. -/
def trp (k : ℕ) : ℝ := if k = 0 then -2 else -(trx k / 2)

/-- The radii `2, 1/2, 1, 1, …`. -/
def trΔ (k : ℕ) : ℝ := if k = 0 then 2 else if k = 1 then 1 / 2 else 1

/-- `ρ = 3/2` for the full step `-x / 2` with `B = 4`: actual reduction `3/4 x²`, predicted
reduction `1/2 x²`. -/
theorem reductionRatio_trB {x : ℝ} (hx : x ≠ 0) :
    reductionRatio (fun x : ℝ ↦ x ^ 2) (2 * x) trB x (-(x / 2)) = 3 / 2 := by
  rw [reductionRatio, quadraticModel_zero_sub_quadraticModel, trB_apply, inner_real, inner_real]
  field_simp
  ring

/-- The ratios of the run: `ρ 0 = 0` (no actual reduction), `ρ k = 3/2` for `k ≥ 1`. -/
theorem reductionRatio_trx (k : ℕ) :
    reductionRatio (fun x : ℝ ↦ x ^ 2) (2 * trx k) (trBk k) (trx k) (trp k) =
      if k = 0 then 0 else 3 / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num [reductionRatio, trx, trp]
  · simp only [trp, trBk, hk.ne', ite_false]
    exact reductionRatio_trB (by unfold trx; positivity)

/-- **A run of the trust-region method** [NW, Algorithm 4.1] for `x²` with `Δmax = 4` and any
`0 ≤ η < 3/2` that takes every branch: step `0` (model `B = 0`, Cauchy step `-2`) has `ρ = 0`, is
rejected and quarters the radius; step `1` reaches the boundary with `ρ = 3/2`, is accepted and
doubles the radius; the later steps stay inside and keep it. -/
theorem trRun (η : ℝ) (hη : 0 ≤ η) (hη' : η < 3 / 2) :
    IsTrustRegionRun (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) trBk 4 η trx trp trΔ where
  radius_zero_pos := by norm_num [trΔ]
  radius_zero_lt := by norm_num [trΔ]
  radius_succ k := by
    rw [reductionRatio_trx]
    rcases Nat.lt_trichotomy k 1 with hk | rfl | hk
    · obtain rfl : k = 0 := by omega
      norm_num [trΔ]
    · norm_num [trΔ, trp, trx]
    · have hp : ‖trp k‖ ≠ trΔ k := by
        simp only [trp, trΔ, trx, show k ≠ 0 by omega, show k ≠ 1 by omega, ite_false,
          norm_neg, norm_div, norm_pow, norm_one, Real.norm_two]
        have : ((1 : ℝ) / 2) ^ (k - 1) / 2 < 1 := by
          have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k - 1)
          linarith
        exact this.ne
      have hΔk : trΔ k = 1 := by simp [trΔ, show k ≠ 0 by omega, show k ≠ 1 by omega]
      have hp' : |trp k| ≠ 1 := by rwa [← Real.norm_eq_abs, ← hΔk]
      norm_num [hp, hp', hΔk, trΔ, show k ≠ 0 by omega, show k + 1 ≠ 1 by omega,
        show k ≠ 1 by omega]
  step_succ k := by
    rw [reductionRatio_trx]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [not_lt.2 hη, trx]
    · simp only [hk.ne', ite_false, hη', ite_true, trp]
      rcases Nat.exists_eq_add_of_lt hk with ⟨j, rfl⟩
      simp [trx, pow_succ]
      ring

/-- The steps satisfy (4.20) with `c₁ = 1/2`, `β = 4` (Cauchy decrease at `k = 0`, dogleg
steps later) and `‖p k‖ ≤ Δ k`. -/
theorem trp_decrease (k : ℕ) :
    1 / 2 * ‖2 * trx k‖ * min (trΔ k) (‖2 * trx k‖ / 4) ≤
      quadraticModel (trx k ^ 2) (2 * trx k) (trBk k) 0 -
        quadraticModel (trx k ^ 2) (2 * trx k) (trBk k) (trp k) ∧ ‖trp k‖ ≤ 1 * trΔ k := by
  rw [one_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hC : trp 0 = cauchyPoint (2 * trx 0) (trBk 0) (trΔ 0) := by
      rw [cauchyPoint_eq_of_nonpos (by simp [trBk])]
      norm_num [trp, trx, trΔ]
    have h := cauchyPoint_decrease (c := trx 0 ^ 2) (g := 2 * trx 0) (B := trBk 0)
      (Δ := trΔ 0) (by norm_num [trΔ]) (β := 4) (by simp [trBk])
    rw [← hC] at h
    exact ⟨by linarith, hC ▸ norm_cauchyPoint_le (by norm_num [trΔ])⟩
  · have hB0 : ∀ z, 0 ≤ ⟪trB z, z⟫_ℝ := fun z ↦ by
      rw [trB_apply, inner_real]; nlinarith [sq_nonneg z]
    have hpB : trB (trp k) = -(2 * trx k) := by
      simp only [trp, hk.ne', ite_false, trB_apply]; ring
    have hD : IsDoglegStep (2 * trx k) trB (trp k) (trΔ k) (trp k) := by
      refine isDoglegStep_of_norm_le trB_isSymmetric hB0 hpB ?_
      rcases Nat.exists_eq_add_of_lt hk with ⟨j, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · norm_num [trp, trx, trΔ]
      · simp only [trp, trx, trΔ, show 0 + j + 1 ≠ 0 by omega, show 0 + j + 1 ≠ 1 by omega,
          ite_false, norm_neg, norm_div, norm_pow, norm_one, Real.norm_two]
        have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := 0 + j + 1 - 1)
        linarith
    simp only [trBk, hk.ne', ite_false]
    exact ⟨hD.decrease trB_isSymmetric hB0 hpB (inner_apply_self_le_of_norm_le norm_trB_le _),
      hD.norm_le⟩

/-- **Global convergence of the trust-region method** [NW, Theorems 4.5, 4.6] along the run
`trRun` for `x²`: with `β = 4`, `L = 2`, `R₀ = 1`, `c₁ = 1/2` and `γ = 1`, the gradients `2 x k`
tend to `0` (`η = 1/8`) and come below every `ε > 0` infinitely often (`η = 0`). -/
example : Tendsto (fun k ↦ 2 * trx k) atTop (nhds 0) ∧
    ∀ ε > 0, ∃ᶠ k in atTop, ‖2 * trx k‖ < ε := by
  have hbdd : BddBelow ((fun x : ℝ ↦ x ^ 2) '' {y | y ^ 2 ≤ trx 0 ^ 2}) :=
    ⟨0, by rintro _ ⟨y, -, rfl⟩; positivity⟩
  have hB : ∀ k, ‖trBk k‖ ≤ 4 := fun k ↦ by
    unfold trBk; split_ifs
    · simp
    · exact norm_trB_le
  refine ⟨(trRun (1 / 8) (by norm_num) (by norm_num)).tendsto_gradient (by norm_num)
    (by norm_num) (by norm_num) hB hbdd one_pos (fun y _ ↦ sq_hasGradientAt y)
    (fun y _ z _ ↦ two_mul_lipschitz y z) (by norm_num) (fun k ↦ (trp_decrease k).1)
    (fun k ↦ (trp_decrease k).2), fun ε hε ↦ ?_⟩
  exact (trRun 0 le_rfl (by norm_num)).frequently_norm_lt le_rfl (by norm_num) (by norm_num)
    hB hbdd one_pos (fun y _ ↦ sq_hasGradientAt y) (fun y _ z _ ↦ two_mul_lipschitz y z)
    (by norm_num) (fun k ↦ (trp_decrease k).1) (fun k ↦ (trp_decrease k).2) hε

end TrustRegion

/-! ### `ConjugateGradient`, `NonlinearCG` -/

section ConjugateGradient

open scoped InnerProductSpace
open InnerProductSpace (rankOne)

/-- The vector `w = (1, 1)` of `ℝ²`. -/
noncomputable def lcgW : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- The matrix `A = [[2, 1], [1, 2]] = I + w wᵀ` on `ℝ²`, with eigenvalues `1` and `3`. -/
noncomputable def lcgA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ _ + rankOne ℝ lcgW lcgW

/-- `A z = (2 z₀ + z₁, z₀ + 2 z₁)`. -/
theorem lcgA_apply (z : EuclideanSpace ℝ (Fin 2)) : lcgA z = !₂[2 * z 0 + z 1, z 0 + 2 * z 1] := by
  ext i
  fin_cases i <;>
  · simp [lcgA, lcgW, InnerProductSpace.rankOne_apply, inner_euclidean_two]
    ring

/-- `⟪A u, v⟫ = (2 u₀ + u₁) v₀ + (u₀ + 2 u₁) v₁`. -/
theorem inner_lcgA (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪lcgA u, v⟫_ℝ = (2 * u 0 + u 1) * v 0 + (u 0 + 2 * u 1) * v 1 := by
  rw [lcgA_apply, inner_euclidean_two]; simp

/-- `A` is symmetric. -/
theorem lcgA_isSymmetric :
    (lcgA : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_lcgA, real_inner_comm, inner_lcgA]
  ring

/-- `A` is positive definite. -/
theorem lcgA_pos (z : EuclideanSpace ℝ (Fin 2)) (hz : z ≠ 0) : 0 < ⟪lcgA z, z⟫_ℝ := by
  have h : 0 < ‖z‖ ^ 2 := by positivity
  rw [norm_sq_euclidean_two] at h
  rw [inner_lcgA]
  nlinarith [sq_nonneg (z 0 + z 1)]

/-- The iterates `0, (1/2, 0), (2/3, -1/3), …` of the conjugate gradient method for `A x = (1, 0)`
from `x 0 = 0`. -/
noncomputable def lcgX : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => !₂[1 / 2, 0]
  | _ + 2 => !₂[2 / 3, -1 / 3]

/-- The residuals `(-1, 0), (0, 1/2), 0, …`. -/
noncomputable def lcgR : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[-1, 0]
  | 1 => !₂[0, 1 / 2]
  | _ + 2 => 0

/-- The directions `(1, 0), (1/4, -1/2), 0, …`. -/
noncomputable def lcgP : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[1 / 4, -1 / 2]
  | _ + 2 => 0

/-- The sequences above are a run of the conjugate gradient method [NW, Algorithm 5.2], with
steps `α = 1/2, 2/3` and `β₁ = 1/4`, computed in exact arithmetic. -/
theorem isCGRun_lcg : IsCGRun lcgA !₂[1, 0] lcgX lcgR lcgP where
  r_zero := by
    rw [lcgX, map_zero, zero_sub]; ext i; fin_cases i <;> simp [lcgR]
  p_zero := by ext i; fin_cases i <;> simp [lcgP, lcgR]
  x_succ k := by
    match k with
    | 0 =>
      rw [norm_sq_euclidean_two, inner_lcgA]
      ext i; fin_cases i <;> norm_num [lcgX, lcgR, lcgP]
    | 1 =>
      rw [norm_sq_euclidean_two, inner_lcgA]
      ext i; fin_cases i <;> norm_num [lcgX, lcgR, lcgP]
    | k + 2 => simp [lcgX, lcgR, lcgP]
  r_succ k := by
    match k with
    | 0 =>
      rw [norm_sq_euclidean_two, inner_lcgA, lcgA_apply]
      ext i; fin_cases i <;> norm_num [lcgR, lcgP]
    | 1 =>
      rw [norm_sq_euclidean_two, inner_lcgA, lcgA_apply]
      ext i; fin_cases i <;> norm_num [lcgR, lcgP]
    | k + 2 => simp [lcgR, lcgP]
  p_succ k := by
    match k with
    | 0 =>
      rw [norm_sq_euclidean_two, norm_sq_euclidean_two]
      ext i; fin_cases i <;> norm_num [lcgR, lcgP]
    | 1 =>
      simp [lcgR, lcgP]
    | k + 2 => simp [lcgR, lcgP]

/-- **The conjugate gradient method on a `2 × 2` system** (exact arithmetic): the run for
`A = [[2, 1], [1, 2]]`, `b = (1, 0)`, `x 0 = 0` solves `A x = b` after `n = 2` steps
[NW, Theorem 5.3], `x 1` is not yet the solution, the directions are conjugate [NW, (5.19)] and
the residuals orthogonal [NW, (5.16)]; the same run is a conjugate direction method with nonzero
conjugate directions, so [NW, Theorem 5.1] applies as well. -/
example : lcgA (lcgX 2) = !₂[1, 0] ∧ lcgA (lcgX 1) ≠ !₂[1, 0] ∧
    ⟪lcgA (lcgP 1), lcgP 0⟫_ℝ = 0 ∧ ⟪lcgR 1, lcgR 0⟫_ℝ = 0 := by
  have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  refine ⟨isCGRun_lcg.apply_eq_of_finrank_le lcgA_isSymmetric lcgA_pos h2.le, ?_,
    isCGRun_lcg.inner_map_p_p lcgA_pos lcgA_isSymmetric (by norm_num),
    isCGRun_lcg.inner_r_r_of_lt lcgA_pos lcgA_isSymmetric (by norm_num)⟩
  rw [lcgA_apply]
  intro h
  have := congrFun (congrArg (⇑) h) 1
  norm_num [lcgX] at this

example : lcgA (lcgX 2) = !₂[1, 0] := by
  have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have h := conjugateDirection_apply_finrank_eq lcgA_pos
    (fun j _ ↦ isCGRun_lcg.x_succ_eq lcgA_pos j)
    (fun i hi ↦ ?_) (fun i _ j _ hij ↦ isCGRun_lcg.inner_map_p_p lcgA_pos lcgA_isSymmetric hij)
  · rwa [h2] at h
  rw [h2] at hi
  interval_cases i
  · intro h0; have := congrFun (congrArg (⇑) h0) 0; norm_num [lcgP] at this
  · intro h0; have := congrFun (congrArg (⇑) h0) 0; norm_num [lcgP] at this

/-- **Expanding subspace minimization** [NW, Theorem 5.2] along the conjugate gradient run: `x 1`
minimizes `⟪A z, z⟫ / 2 - ⟪b, z⟫` on `x 0 + span {p 0}`. -/
example : IsMinOn (fun z ↦ ⟪lcgA z, z⟫_ℝ / 2 - ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ)
    {y | y - lcgX 0 ∈ Submodule.span ℝ (lcgP '' Iio 1)} (lcgX 1) :=
  (conjugateDirection_isMinOn lcgA_isSymmetric lcgA_pos (fun _ ↦ rfl)
    (fun j _ ↦ isCGRun_lcg.x_succ_eq lcgA_pos j) fun i hi j hj hij ↦ by omega).2

/-- `‖z‖² ≤ ⟪A z, z⟫ ≤ 3 ‖z‖²`, so the eigenvalues of `A` lie in `[1, 3]`. -/
theorem lcgA_hasEigenvalue {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (lcgA : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) μ) : μ ∈ Icc 1 3 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hAv : lcgA v = μ • v := hv.apply_eq_smul
  have hv0 : 0 < ‖v‖ ^ 2 := by have := hv.2; positivity
  have hq : ⟪lcgA v, v⟫_ℝ = μ * ‖v‖ ^ 2 := by
    rw [hAv, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [inner_lcgA, norm_sq_euclidean_two] at hq
  rw [norm_sq_euclidean_two] at hv0
  constructor
  · by_contra h
    push Not at h
    nlinarith [sq_nonneg (v 0 + v 1), mul_lt_mul_of_pos_right h hv0]
  · by_contra h
    push Not at h
    nlinarith [sq_nonneg (v 0 - v 1), mul_lt_mul_of_pos_right h hv0]

/-- **The eigenvalue bounds of the conjugate gradient method on the `2 × 2` system**: with the
eigenvalues `1, 3` of `A`, the first step attains Luenberger's bound [NW, Theorem 5.5] for `k = 0`,
`‖x 1 - x⋆‖²_A = 1/6 = ((3 - 1) / (3 + 1))² ‖x 0 - x⋆‖²_A`, and the Chebyshev bound [NW, (5.36)]
holds with `κ = 3`. -/
example : ⟪lcgA (lcgX 1 - !₂[2 / 3, -1 / 3]), lcgX 1 - !₂[2 / 3, -1 / 3]⟫_ℝ ≤
      ((3 - 1) / (3 + 1)) ^ 2 * ⟪lcgA (lcgX 0 - !₂[2 / 3, -1 / 3]), lcgX 0 - !₂[2 / 3, -1 / 3]⟫_ℝ ∧
    ⟪lcgA (lcgX 1 - !₂[2 / 3, -1 / 3]), lcgX 1 - !₂[2 / 3, -1 / 3]⟫_ℝ = 1 / 6 ∧
    ((3 - 1) / (3 + 1)) ^ 2 * ⟪lcgA (lcgX 0 - !₂[2 / 3, -1 / 3]), lcgX 0 - !₂[2 / 3, -1 / 3]⟫_ℝ =
      1 / 6 ∧
    ∀ k, ⟪lcgA (lcgX k - !₂[2 / 3, -1 / 3]), lcgX k - !₂[2 / 3, -1 / 3]⟫_ℝ ≤
      (2 * ((√(3 / 1) - 1) / (√(3 / 1) + 1)) ^ k) ^ 2 *
        ⟪lcgA (lcgX 0 - !₂[2 / 3, -1 / 3]), lcgX 0 - !₂[2 / 3, -1 / 3]⟫_ℝ := by
  have hxs : lcgA !₂[2 / 3, -1 / 3] = !₂[1, 0] := by
    rw [lcgA_apply]; ext i; fin_cases i <;> norm_num
  refine ⟨isCGRun_lcg.inner_sub_le_of_mem_or_mem_Icc lcgA_isSymmetric lcgA_pos hxs (s := ∅)
      (by norm_num) (by norm_num) (by simp) (fun μ hμ ↦ Or.inr (lcgA_hasEigenvalue hμ)) le_rfl,
    ?_, ?_, isCGRun_lcg.inner_sub_le_chebyshev lcgA_isSymmetric lcgA_pos hxs (by norm_num)
      (by norm_num) fun μ hμ ↦ lcgA_hasEigenvalue hμ⟩
  · rw [inner_lcgA]; norm_num [lcgX]
  · rw [inner_lcgA]; norm_num [lcgX]

/-- The inner product on `ℝ³`. -/
theorem inner_euclidean_three (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The diagonal matrix `diag (d₀, d₁, d₂)` on `ℝ³`, as
`d₀ I + (d₁ - d₀) e₁ e₁ᵀ + (d₂ - d₀) e₂ e₂ᵀ`. -/
noncomputable def lcgDiag (d : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  d 0 • ContinuousLinearMap.id ℝ _ +
    (d 1 - d 0) • rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
    (d 2 - d 0) • rankOne ℝ (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)

/-- The coordinates of `diag d z`: `dᵢ zᵢ`. -/
theorem lcgDiag_apply (d : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lcgDiag d z i = d i * z i := by
  fin_cases i <;> simp [lcgDiag, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    <;> ring

/-- `⟪diag d u, v⟫ = d₀ u₀ v₀ + d₁ u₁ v₁ + d₂ u₂ v₂`. -/
theorem inner_lcgDiag (d : Fin 3 → ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪lcgDiag d u, v⟫_ℝ = d 0 * u 0 * v 0 + d 1 * u 1 * v 1 + d 2 * u 2 * v 2 := by
  rw [inner_euclidean_three, lcgDiag_apply, lcgDiag_apply, lcgDiag_apply]

/-- `diag d` is symmetric. -/
theorem lcgDiag_isSymmetric (d : Fin 3 → ℝ) :
    (lcgDiag d : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).IsSymmetric :=
  fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_lcgDiag, real_inner_comm, inner_lcgDiag]
    ring

/-- `diag d` is positive definite if `d₀, d₁, d₂ > 0`. -/
theorem lcgDiag_pos {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) (z : EuclideanSpace ℝ (Fin 3))
    (hz : z ≠ 0) : 0 < ⟪lcgDiag d z, z⟫_ℝ := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz (by ext i; simp [hc i])
  have hterm : ∀ j, 0 ≤ d j * z j * z j := fun j ↦ by
    rw [mul_assoc]; exact mul_nonneg (hd j).le (mul_self_nonneg _)
  have hpos : 0 < d i * z i * z i := by rw [mul_assoc]; exact mul_pos (hd i) (mul_self_pos.2 hi)
  rw [inner_lcgDiag]
  fin_cases i <;> simp at hpos <;> linarith [hterm 0, hterm 1, hterm 2]

/-- The eigenvalues of `diag d` are among `d₀, d₁, d₂`. -/
theorem lcgDiag_hasEigenvalue {d : Fin 3 → ℝ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (lcgDiag d : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) μ) :
    ∃ i, μ = d i := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hDv : lcgDiag d v = μ • v := hv.apply_eq_smul
  by_contra hne
  push Not at hne
  apply hv.2
  ext i
  have e := congrFun (congrArg (⇑) hDv) i
  simp only [PiLp.smul_apply, smul_eq_mul] at e
  rw [lcgDiag_apply] at e
  have : (d i - μ) * v i = 0 := by linarith
  simpa using (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm (hne i)))

/-- **Termination with two distinct eigenvalues** [NW, Theorem 5.4]: the conjugate gradient method
(defined by its recursion, `ConvexAnalysis.cgState`) for `diag (1, 1, 2)` on `ℝ³` and every
right-hand side and starting point solves the system after `2 < 3 = n` steps. -/
example (b x₀ : EuclideanSpace ℝ (Fin 3)) :
    lcgDiag ![1, 1, 2] (cgState (lcgDiag ![1, 1, 2]) b x₀ 2).1 = b :=
  (isCGRun_cgState _ b x₀).apply_eq_of_card_le (lcgDiag_isSymmetric _)
    (lcgDiag_pos fun i ↦ by fin_cases i <;> norm_num) (s := {1, 2})
    (fun _ hμ ↦ by
      obtain ⟨i, rfl⟩ := lcgDiag_hasEigenvalue hμ
      fin_cases i <;> simp) Finset.card_le_two

/-- **Luenberger's bound with a large eigenvalue** [NW, Theorem 5.5] for `diag (1, 2, 4)` on `ℝ³`,
`b = (1, 1, 1)`, `x 0 = 0`, solution `x⋆ = (1, 1/2, 1/4)`: with `s = {4}`, `[a, c] = [1, 2]` and
`k = 1`, `‖x 2 - x⋆‖²_A ≤ (1/3)² ‖x 0 - x⋆‖²_A`; NW's sorted form `inner_sub_le_eigenvalues`
applies to the same run. -/
example :
    let A := lcgDiag ![1, 2, 4]
    let x := fun k ↦ (cgState A !₂[1, 1, 1] 0 k).1
    ⟪A (x 2 - !₂[1, 1 / 2, 1 / 4]), x 2 - !₂[1, 1 / 2, 1 / 4]⟫_ℝ ≤
      ((2 - 1) / (2 + 1)) ^ 2 * ⟪A (x 0 - !₂[1, 1 / 2, 1 / 4]), x 0 - !₂[1, 1 / 2, 1 / 4]⟫_ℝ := by
  intro A x
  have hpos : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ := lcgDiag_pos fun i ↦ by fin_cases i <;> norm_num
  have hxs : A !₂[1, 1 / 2, 1 / 4] = !₂[1, 1, 1] := by
    ext i; rw [lcgDiag_apply]; fin_cases i <;> norm_num
  have hrun := isCGRun_cgState A !₂[1, 1, 1] 0
  have _ := hrun.inner_sub_le_eigenvalues (lcgDiag_isSymmetric _) hpos hxs
    finrank_euclideanSpace_fin (k := 1) (by norm_num)
  exact hrun.inner_sub_le_of_mem_or_mem_Icc (lcgDiag_isSymmetric _) hpos hxs (s := {4})
    (by norm_num) (by norm_num) (by simp) (fun μ hμ ↦ by
      obtain ⟨i, rfl⟩ := lcgDiag_hasEigenvalue hμ
      fin_cases i <;> norm_num) (by simp)

/-- **NW's sketch of Theorem 5.5 overstates the maximum**: for the eigenvalues `1, 2, 4` and
`k = 1`, the polynomial `Q λ = (1 - 2 λ / 3) (1 - λ / 4)` with roots at the largest eigenvalue and
at the midpoint of `[λ₁, λ₂]` has `|Q 1| = 1/4` and `|Q 2| = 1/6` on the remaining eigenvalues, so
its maximum there is `1/4 < 1/3 = (λ₂ - λ₁) / (λ₂ + λ₁)`. -/
example :
    let Q : Polynomial ℝ := (1 - Polynomial.C (2 / 3) * Polynomial.X) *
      (1 - Polynomial.C (1 / 4) * Polynomial.X)
    |Q.eval 1| = 1 / 4 ∧ |Q.eval 2| = 1 / 6 ∧ max |Q.eval 1| |Q.eval 2| < (2 - 1) / (2 + 1) := by
  intro Q
  have h1 : Q.eval 1 = 1 / 4 := by simp [Q]; norm_num
  have h2 : Q.eval 2 = -1 / 6 := by simp [Q]; norm_num
  rw [h1, h2]
  norm_num [abs_of_pos, abs_of_neg]

/-! The Fletcher–Reeves method on `x² / 2` with steps that divide the iterates by `4`. -/

/-- The factors `γ k = (4/3) (1 - 4^(-(k + 1)))` of the Fletcher–Reeves directions
`p k = -γ k x k` for `x² / 2` and `x k = 4⁻ᵏ`. -/
noncomputable def frγ (k : ℕ) : ℝ := 4 / 3 * (1 - (1 / 4) ^ (k + 1))

/-- `γ k ≥ 1`. -/
theorem one_le_frγ (k : ℕ) : 1 ≤ frγ k := by
  have : ((1 : ℝ) / 4) ^ (k + 1) ≤ 1 / 4 := by
    calc ((1 : ℝ) / 4) ^ (k + 1) ≤ (1 / 4) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := pow_one _
  unfold frγ
  linarith

/-- The iterates `x k = 4⁻ᵏ` of the Fletcher–Reeves run. -/
noncomputable def frX (k : ℕ) : ℝ := (1 / 4) ^ k

/-- The Fletcher–Reeves directions `p k = -γ k 4⁻ᵏ`. -/
noncomputable def frP (k : ℕ) : ℝ := -(frγ k * (1 / 4) ^ k)

/-- The steps `α k = 3 / (4 γ k)`. -/
noncomputable def frα (k : ℕ) : ℝ := 3 / (4 * frγ k)

/-- The iteration `x (k + 1) = x k + α k p k`. -/
theorem frX_succ (k : ℕ) : frX (k + 1) = frX k + frα k • frP k := by
  simp only [frX, frP, frα, smul_eq_mul, pow_succ]
  have := one_le_frγ k
  field_simp
  ring

/-- The Fletcher–Reeves directions (5.41) for the gradient `x ↦ x`. -/
theorem frP_succ (k : ℕ) : frP (k + 1) = -(fun y : ℝ ↦ y) (frX (k + 1)) +
    (‖(fun y : ℝ ↦ y) (frX (k + 1))‖ ^ 2 / ‖(fun y : ℝ ↦ y) (frX k)‖ ^ 2) • frP k := by
  have hq : (0 : ℝ) < (1 / 4) ^ k := by positivity
  simp only [frX, frP, frγ, smul_eq_mul,
    Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) _)]
  have : (1 / 4 : ℝ) ^ k ≠ 0 := hq.ne'
  rw [pow_succ, pow_succ, pow_succ]
  field_simp
  ring

/-- The steps satisfy the strong Wolfe conditions for every `c₁ ≤ 1/2` and `c₂ = 1/4` (the
curvature condition with equality). -/
theorem frStrongWolfe {c₁ : ℝ} (hc₁ : c₁ ≤ 1 / 2) (k : ℕ) :
    StrongWolfeConditions (fun y : ℝ ↦ y ^ 2 / 2) (fun y ↦ y) c₁ (1 / 4) (frX k) (frP k)
      (frα k) := by
  have hxk := frX_succ k
  simp only [smul_eq_mul] at hxk
  have hk : (0 : ℝ) < (1 / 4) ^ k := by positivity
  have hγk := one_le_frγ k
  refine ⟨?_, ?_⟩
  · simp only [ArmijoCondition, inner_real, smul_eq_mul]
    rw [← hxk]
    simp only [frX, frP, frα, pow_succ]
    have e : c₁ * (3 / (4 * frγ k)) * ((1 / 4) ^ k * -(frγ k * (1 / 4) ^ k)) =
        -(3 / 4 * c₁) * ((1 / 4 : ℝ) ^ k) ^ 2 := by
      field_simp
    rw [e]
    nlinarith [sq_nonneg ((1 / 4 : ℝ) ^ k)]
  · simp only [inner_real, smul_eq_mul]
    rw [← hxk]
    simp only [frX, frP, pow_succ]
    have hpos : 0 < frγ k * (1 / 4 : ℝ) ^ k := mul_pos (by linarith) hk
    have hpos' := mul_pos hk hpos
    rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)]
    nlinarith

/-- **A run of the Fletcher–Reeves method** [NW, Algorithm 5.4] for `f x = x² / 2` on `ℝ`: the
iterates `x k = 4⁻ᵏ`, directions `p k = -γ k x k` and steps `α k = 3 / (4 γ k)` satisfy the
strong Wolfe conditions with `c₁ = 1/8`, `c₂ = 1/4`, and no gradient vanishes. Lemma 5.6 [NW]
gives descent directions and Al-Baali's theorem [NW, Theorem 5.7] `liminf |x k| = 0`. -/
example {ε : ℝ} (hε : 0 < ε) : ∃ᶠ k in atTop, ‖(fun y : ℝ ↦ y) (frX k)‖ < ε :=
  fletcherReeves_frequently_norm_lt (f := fun y : ℝ ↦ y ^ 2 / 2) (f' := fun y : ℝ ↦ y)
    (x := frX) (p := frP) (α := frα) (L := 1) frX_succ
    (fun k ↦ by have := one_le_frγ k; unfold frα; positivity)
    (by simp [frX, frP, frγ]; norm_num) frP_succ (frStrongWolfe (c₁ := 1 / 8) (by norm_num))
    (by norm_num)
    (by norm_num) (by norm_num) (fun y z _ _ ↦ by simp) ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ hε

/-- **Al-Baali's theorem needs no `c₁ < c₂`**: the same run satisfies the strong Wolfe conditions
with `c₁ = 1/2 > c₂ = 1/4` (`1/32 ≤ 1/8` in the Armijo condition), and the theorem applies. -/
example {ε : ℝ} (hε : 0 < ε) : ∃ᶠ k in atTop, ‖(fun y : ℝ ↦ y) (frX k)‖ < ε :=
  fletcherReeves_frequently_norm_lt (f := fun y : ℝ ↦ y ^ 2 / 2) (f' := fun y : ℝ ↦ y)
    (x := frX) (p := frP) (α := frα) (L := 1) frX_succ
    (fun k ↦ by have := one_le_frγ k; unfold frα; positivity)
    (by simp [frX, frP, frγ]; norm_num) frP_succ (frStrongWolfe le_rfl) (by norm_num)
    (by norm_num) (by norm_num) (fun y z _ _ ↦ by simp) ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ hε

/-- **Global convergence with restarts** [NW, (5.61), (5.62)]: steepest descent on `x² / 2` from
`1` with the steps `1/2` (iterates `2⁻ᵏ`, a restart at every step) satisfies the Wolfe conditions
with `c₁ = 1/4`, `c₂ = 1/2`. -/
example {ε : ℝ} (hε : 0 < ε) : ∃ᶠ k in atTop, ‖(fun y : ℝ ↦ y) ((1 / 2 : ℝ) ^ k)‖ < ε := by
  have hq : ∀ k, (0 : ℝ) < (1 / 2) ^ k := fun k ↦ by positivity
  refine frequently_norm_lt_of_frequently_eq_neg (f := fun y : ℝ ↦ y ^ 2 / 2)
    (f' := fun y : ℝ ↦ y) (x := fun k ↦ (1 / 2 : ℝ) ^ k) (p := fun k ↦ -(1 / 2 : ℝ) ^ k)
    (α := fun _ ↦ 1 / 2) (c₁ := 1 / 4) (c₂ := 1 / 2) (L := 1) (fun k ↦ ?_) (fun _ ↦ by norm_num)
    (fun k ↦ ?_) (fun k ↦ ⟨?_, ?_⟩) (by norm_num) (by norm_num) (fun y z _ _ ↦ by simp)
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ (Frequently.of_forall fun k ↦ rfl) hε
  · simp only [smul_eq_mul, pow_succ]; ring
  · simp only [inner_real]; nlinarith [hq k]
  · simp only [ArmijoCondition, inner_real, smul_eq_mul]; nlinarith [hq k]
  · simp only [inner_real, smul_eq_mul]; nlinarith [hq k]

end ConjugateGradient

/-! ### `NonlinearLeastSquares` -/

section NonlinearLeastSquares

open Metric
open scoped InnerProductSpace

/-! The residual `r (y) = (y, y²)` from `ℝ` to `ℝ²`, with the Jacobian `J (y) = (1, 2 y)ᵀ`; the
gradient of `‖r‖² / 2` is `y + 2 y³`, and `y = 0` is a zero-residual solution. -/

/-- The residual `r (y) = (y, y²)`. -/
noncomputable def nlsR (y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[y, y ^ 2]

/-- The column `(1, 2 y)` of the Jacobian. -/
noncomputable def nlsV (y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[1, 2 * y]

/-- The Jacobian `J (y) = (1, 2 y)ᵀ`, `t ↦ t (1, 2 y)`. -/
noncomputable def nlsJ (y : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.toSpanSingleton ℝ (nlsV y)

theorem nlsJ_apply (y t : ℝ) : nlsJ y t = t • nlsV y := by
  simp [nlsJ, ContinuousLinearMap.toSpanSingleton_apply]

theorem norm_sq_nlsR (y : ℝ) : ‖nlsR y‖ ^ 2 = y ^ 2 + y ^ 4 := by
  rw [norm_sq_euclidean_two]; simp [nlsR]; ring

theorem norm_sq_nlsV (y : ℝ) : ‖nlsV y‖ ^ 2 = 1 + 4 * y ^ 2 := by
  rw [norm_sq_euclidean_two]; simp [nlsV]; ring

theorem one_le_norm_nlsV (y : ℝ) : 1 ≤ ‖nlsV y‖ := by
  have h := norm_sq_nlsV y
  nlinarith [norm_nonneg (nlsV y), sq_nonneg y]

/-- `J (y)† w = ⟪(1, 2 y), w⟫`. -/
theorem nlsJ_adjoint_apply (y : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (nlsJ y).adjoint w = ⟪nlsV y, w⟫_ℝ := by
  simp [nlsJ, ContinuousLinearMap.adjoint_toSpanSingleton]

/-- The gradient `J† r = y + 2 y³`. -/
theorem nlsJ_adjoint_nlsR (y : ℝ) : (nlsJ y).adjoint (nlsR y) = y + 2 * y ^ 3 := by
  rw [nlsJ_adjoint_apply, inner_euclidean_two]; simp [nlsV, nlsR]; ring

/-- `J† J t = (1 + 4 y²) t`. -/
theorem nlsJ_adjoint_nlsJ (y t : ℝ) : (nlsJ y).adjoint (nlsJ y t) = (1 + 4 * y ^ 2) * t := by
  rw [nlsJ_adjoint_apply, nlsJ_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_sq_nlsV]; ring

/-- The full-rank condition with `γ = 1`. -/
theorem nlsJ_fullRank (y t : ℝ) : 1 * ‖t‖ ≤ ‖nlsJ y t‖ := by
  rw [nlsJ_apply, norm_smul, one_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_nlsV y)

theorem norm_nlsJ (y : ℝ) : ‖nlsJ y‖ = ‖nlsV y‖ := by simp [nlsJ]

/-- `‖J (y) - J (z)‖ ≤ 2 |y - z|`. -/
theorem norm_nlsJ_sub_le (y z : ℝ) : ‖nlsJ y - nlsJ z‖ ≤ 2 * ‖y - z‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t ↦ by
    rw [sub_apply, nlsJ_apply, nlsJ_apply, ← smul_sub, norm_smul]
    have : ‖nlsV y - nlsV z‖ = 2 * ‖y - z‖ := by
      have h : ‖nlsV y - nlsV z‖ ^ 2 = (2 * ‖y - z‖) ^ 2 := by
        rw [norm_sq_euclidean_two, mul_pow, Real.norm_eq_abs, sq_abs]; simp [nlsV]; ring
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
    rw [this]; ring_nf; rfl

/-- `r` has the derivative `J`. -/
theorem hasFDerivAt_nlsR (y : ℝ) : HasFDerivAt nlsR (nlsJ y) y := by
  have e : nlsR = fun y : ℝ ↦ y • !₂[1, 0] + y ^ 2 • !₂[(0 : ℝ), 1] := by
    funext y; ext i; fin_cases i <;> simp [nlsR]
  have h : HasDerivAt nlsR (nlsV y) y := by
    rw [e]
    have := ((hasDerivAt_id y).smul_const (!₂[(1 : ℝ), 0])).add
      ((hasDerivAt_pow 2 y).smul_const (!₂[(0 : ℝ), 1]))
    convert this using 1
    · funext t; simp
    · ext i; fin_cases i <;> simp [nlsV]
  exact h.hasFDerivAt

/-- `‖r (y) - r (z)‖² = (y - z)² (1 + (y + z)²)`. -/
theorem norm_sq_nlsR_sub (y z : ℝ) : ‖nlsR y - nlsR z‖ ^ 2 = (y - z) ^ 2 * (1 + (y + z) ^ 2) := by
  rw [norm_sq_euclidean_two]; simp [nlsR]; ring

/-- `‖r (y) - r (z)‖ ≤ c |y - z|` if `1 + (y + z)² ≤ c²`, `c ≥ 0`. -/
theorem norm_nlsR_sub_le {y z c : ℝ} (hc : 0 ≤ c) (h : 1 + (y + z) ^ 2 ≤ c ^ 2) :
    ‖nlsR y - nlsR z‖ ≤ c * ‖y - z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_nlsR_sub, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm (c ^ 2)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- `‖J (y)‖ ≤ c` if `1 + 4 y² ≤ c²`, `c ≥ 0`. -/
theorem norm_nlsJ_le {y c : ℝ} (hc : 0 ≤ c) (h : 1 + 4 * y ^ 2 ≤ c ^ 2) : ‖nlsJ y‖ ≤ c := by
  rw [norm_nlsJ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).1 (by rw [norm_sq_nlsV]; exact h)

/-- The level set of `1` is `[-1, 1]`: `‖r (y)‖ ≤ ‖r (1)‖` gives `y² ≤ 1`. -/
theorem sq_le_one_of_norm_nlsR_le {y : ℝ} (h : ‖nlsR y‖ ≤ ‖nlsR 1‖) : y ^ 2 ≤ 1 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sq_nlsR, norm_sq_nlsR] at h2
  nlinarith [sq_nonneg y, sq_nonneg (y ^ 2 - 1)]

/-- The Gauss–Newton direction `-(y + 2 y³) / (1 + 4 y²)`. -/
noncomputable def gnDir (y : ℝ) : ℝ := -(y + 2 * y ^ 3) / (1 + 4 * y ^ 2)

/-- `gnDir y` solves the Gauss–Newton equations (10.23). -/
theorem gnDir_spec (y : ℝ) :
    (nlsJ y).adjoint (nlsJ y (gnDir y)) = -(nlsJ y).adjoint (nlsR y) := by
  rw [nlsJ_adjoint_nlsJ, nlsJ_adjoint_nlsR, gnDir]
  field_simp

/-- The step length `(1 + 4 y²) / (2 (1 + 2 y²))`, which halves the iterate. -/
noncomputable def gnStep (y : ℝ) : ℝ := (1 + 4 * y ^ 2) / (2 * (1 + 2 * y ^ 2))

theorem add_gnStep_smul (y : ℝ) : y + gnStep y • gnDir y = y / 2 := by
  rw [smul_eq_mul, gnStep, gnDir]
  field_simp
  ring

/-- The step `gnStep y` satisfies the Wolfe conditions with `c₁ = 1/4`, `c₂ = 1/2` for `y ≥ 0`. -/
theorem gn_wolfe {y : ℝ} (hy : 0 ≤ y) :
    WolfeConditions (fun y ↦ ‖nlsR y‖ ^ 2 / 2) (fun y ↦ (nlsJ y).adjoint (nlsR y)) (1 / 4) (1 / 2)
      y (gnDir y) (gnStep y) := by
  have h1 : gnStep y * gnDir y = -(y / 2) := by
    have := add_gnStep_smul y
    rw [smul_eq_mul] at this
    linarith
  have hd : gnDir y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_nonneg hy 3])
    (by positivity)
  refine ⟨?_, ?_⟩
  · unfold ArmijoCondition
    simp only [add_gnStep_smul, norm_sq_nlsR, nlsJ_adjoint_nlsR, inner_real]
    have : 1 / 4 * gnStep y * ((y + 2 * y ^ 3) * gnDir y) = -(y / 8) * (y + 2 * y ^ 3) := by
      rw [show 1 / 4 * gnStep y * ((y + 2 * y ^ 3) * gnDir y) =
        1 / 4 * (y + 2 * y ^ 3) * (gnStep y * gnDir y) by ring, h1]
      ring
    rw [this]
    nlinarith [sq_nonneg y, pow_nonneg (sq_nonneg y) 2]
  · simp only [add_gnStep_smul, nlsJ_adjoint_nlsR, inner_real]
    nlinarith [mul_nonneg (pow_nonneg hy 3) (neg_nonneg.2 hd)]

/-- The iterates `2⁻ᵏ` of the Gauss–Newton run from `1` with the steps `gnStep`. -/
noncomputable def gnX (k : ℕ) : ℝ := (1 / 2) ^ k

/-- **Global convergence of the Gauss–Newton method** [NW, Theorem 10.1] for `r (y) = (y, y²)`:
the run from `1` with Wolfe steps (`c₁ = 1/4`, `c₂ = 1/2`) has iterates `2⁻ᵏ`, and on the level
set `[-1, 1]` the full-rank condition holds with `γ = 1`, `‖J‖ ≤ 3`, `r` is `3`-Lipschitz and `J`
`2`-Lipschitz; the gradients `x k + 2 x k³` tend to `0`. -/
example : Tendsto (fun k ↦ (nlsJ (gnX k)).adjoint (nlsR (gnX k))) atTop (nhds 0) := by
  have hS : ∀ y, ‖nlsR y‖ ≤ ‖nlsR (gnX 0)‖ → y ^ 2 ≤ 1 := fun y hy ↦
    sq_le_one_of_norm_nlsR_le (by simpa [gnX] using hy)
  refine gaussNewton_tendsto_gradient (c₁ := 1 / 4) (c₂ := 1 / 2) (γ := 1) (β := 3) (Lr := 3)
    (LJ := 2) (p := fun k ↦ gnDir (gnX k)) (α := fun k ↦ gnStep (gnX k))
    (fun k ↦ by rw [add_gnStep_smul]; simp [gnX, pow_succ]; ring)
    (fun k ↦ by unfold gnStep; positivity) (fun k ↦ gnDir_spec _)
    (fun k ↦ gn_wolfe (pow_nonneg (by norm_num) k)) (by norm_num) (by norm_num) one_pos
    (fun k z ↦ nlsJ_fullRank _ _)
    (fun y hy ↦ norm_nlsJ_le (by norm_num) (by nlinarith [hS y hy]))
    (fun y z hy hz ↦ by
      have := hS y hy
      have := hS z hz
      exact norm_nlsR_sub_le (by norm_num) (by nlinarith [sq_nonneg (y - z)]))
    (fun y z _ _ ↦ norm_nlsJ_sub_le y z)

/-- The unit Gauss–Newton steps from `1/2`: `x (k + 1) = 2 x k³ / (1 + 4 x k²)`. -/
noncomputable def gnLoc : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => gnLoc k + gnDir (gnLoc k)

/-- **Quadratic convergence of the Gauss–Newton method for zero residuals** [NW, Section 10.3]
for `r (y) = (y, y²)` at `xs = 0`, with `L = 2`, `γ = 1`, `δ = 1/2`: the unit steps from `1/2`
converge to `0` with `|x (k + 1)| ≤ |x k|²`. -/
example : Tendsto gnLoc atTop (nhds 0) ∧ ∀ k, ‖gnLoc (k + 1) - 0‖ ≤ 1 * ‖gnLoc k - 0‖ ^ 2 := by
  have h := gaussNewton_tendsto_of_eq_zero (r := nlsR) (J := nlsJ) (xs := 0) (δ := 1 / 2)
    (L := 2) (γ := 1) (p := fun k ↦ gnDir (gnLoc k)) (fun k ↦ rfl) (fun k ↦ gnDir_spec _)
    (fun y _ ↦ (hasFDerivAt_nlsR y).hasFDerivWithinAt) (fun y _ z _ ↦ norm_nlsJ_sub_le y z)
    one_pos (fun y _ z ↦ nlsJ_fullRank y z) (by ext i; fin_cases i <;> simp [nlsR])
    (by norm_num) (by simp [gnLoc])
  exact ⟨h.1, fun k ↦ by simpa using h.2 k⟩

/-- The iterates `1, 0, 0, …` of a Levenberg–Marquardt run. -/
noncomputable def lmX (k : ℕ) : ℝ := if k = 0 then 1 else 0

/-- The steps `-1, 0, 0, …`. -/
noncomputable def lmP (k : ℕ) : ℝ := if k = 0 then -1 else 0

/-- The radii `1, 2, 1/2, 1/8, …`. -/
noncomputable def lmΔ (k : ℕ) : ℝ := if k = 0 then 1 else 2 / 4 ^ (k - 1)

/-- The ratios of the run: `ρ 0 = 2` (actual reduction `1`, predicted reduction `1/2`), and
`ρ k = 0` at the solution (`0 / 0`). -/
theorem reductionRatio_lm (k : ℕ) :
    reductionRatio (fun y ↦ ‖nlsR y‖ ^ 2 / 2) ((nlsJ (lmX k)).adjoint (nlsR (lmX k)))
      ((nlsJ (lmX k)).adjoint ∘L nlsJ (lmX k)) (lmX k) (lmP k) = if k = 0 then 2 else 0 := by
  rw [reductionRatio, quadraticModel_adjoint_comp_self, quadraticModel_adjoint_comp_self]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : ‖nlsJ 1 (-1) + nlsR 1‖ ^ 2 = 1 := by
      rw [nlsJ_apply, norm_sq_euclidean_two]; simp [nlsV, nlsR]; norm_num
    simp only [lmX, lmP, ite_true, map_zero, zero_add, h1, norm_sq_nlsR]
    norm_num
  · simp [lmX, lmP, hk.ne']

/-- **A run of the Levenberg–Marquardt method** (Algorithm 4.1 with `B k = J (x k)† J (x k)`) for
`r (y) = (y, y²)` from `1` with `Δmax = 4` and any `0 ≤ η < 2`: the step `-1` to the solution `0`
has `ρ = 2`, is accepted and doubles the radius; at the solution the steps are `0`, `ρ = 0`, and
the radius is divided by `4`. The step `-1` is an approximate solution of the subproblem (it
satisfies (10.42)), not an exact Levenberg–Marquardt step: those are `p (λ) = -3 / (5 + λ)`. -/
theorem lmRun (η : ℝ) (hη : 0 ≤ η) (hη' : η < 2) :
    IsTrustRegionRun (fun y ↦ ‖nlsR y‖ ^ 2 / 2) (fun y ↦ (nlsJ y).adjoint (nlsR y))
      (fun k ↦ (nlsJ (lmX k)).adjoint ∘L nlsJ (lmX k)) 4 η lmX lmP lmΔ where
  radius_zero_pos := by norm_num [lmΔ]
  radius_zero_lt := by norm_num [lmΔ]
  radius_succ k := by
    rw [reductionRatio_lm]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num [lmΔ, lmP]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
      simp only [lmΔ, show 0 + j + 1 ≠ 0 by omega, show 0 + j + 1 + 1 ≠ 0 by omega, ite_false]
      norm_num [pow_succ]
      ring
  step_succ k := by
    rw [reductionRatio_lm]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hη', lmX, lmP]
    · simp [hk.ne', not_lt.2 hη, lmX]

/-- `J† r = 3` at `1`, `0` at `0`. -/
theorem nlsJ_adjoint_nlsR_lmX (k : ℕ) :
    (nlsJ (lmX k)).adjoint (nlsR (lmX k)) = if k = 0 then 3 else 0 := by
  rw [nlsJ_adjoint_nlsR]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num [lmX]
  · simp [lmX, hk.ne']

/-- The steps of the run satisfy (10.42) with `c₁ = 1/4`, `β = 5`, and `‖p k‖ ≤ Δ k`. -/
theorem lm_decrease (k : ℕ) :
    1 / 4 * ‖(nlsJ (lmX k)).adjoint (nlsR (lmX k))‖ *
      min (lmΔ k) (‖(nlsJ (lmX k)).adjoint (nlsR (lmX k))‖ / 5 ^ 2) ≤
        (‖nlsR (lmX k)‖ ^ 2 - ‖nlsJ (lmX k) (lmP k) + nlsR (lmX k)‖ ^ 2) / 2 ∧
      ‖lmP k‖ ≤ 1 * lmΔ k := by
  rw [nlsJ_adjoint_nlsR_lmX]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : ‖nlsJ 1 (-1) + nlsR 1‖ ^ 2 = 1 := by
      rw [nlsJ_apply, norm_sq_euclidean_two]; simp [nlsV, nlsR]; norm_num
    simp only [lmX, lmP, lmΔ, ite_true, h1, norm_sq_nlsR]
    norm_num
  · simp only [lmX, lmP, lmΔ, hk.ne', ite_false, norm_zero, mul_zero, zero_mul, map_zero,
      zero_add, sub_self, zero_div, le_refl, one_mul, true_and]
    positivity

/-- **Global convergence of the Levenberg–Marquardt method** [NW, Theorem 10.3] along `lmRun` for
`r (y) = (y, y²)`: on `N = (-2, 2) ⊇ S (1)` (the level set is `[-1, 1]`), `‖J‖ ≤ 5` and `J` is
`2`-Lipschitz; with `c₁ = 1/4`, `γ = 1` the gradients tend to `0` for
`η = 1/8` and come below every `ε > 0` infinitely often for `η = 0`. -/
example : Tendsto (fun k ↦ (nlsJ (lmX k)).adjoint (nlsR (lmX k))) atTop (nhds 0) ∧
    ∀ ε > 0, ∃ᶠ k in atTop, ‖(nlsJ (lmX k)).adjoint (nlsR (lmX k))‖ < ε := by
  have hN : thickening 1 {y | ‖nlsR y‖ ≤ ‖nlsR (lmX 0)‖} ⊆ Ioo (-2) 2 := fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hy
    have hz2 := sq_le_one_of_norm_nlsR_le (by simpa [lmX] using hz)
    rw [Real.dist_eq] at hyz
    have := abs_lt.1 hyz
    constructor <;> nlinarith
  have hJβ : ∀ y ∈ Ioo (-2 : ℝ) 2, ‖nlsJ y‖ ≤ 5 := fun y hy ↦
    norm_nlsJ_le (by norm_num) (by nlinarith [hy.1, hy.2])
  refine ⟨levenbergMarquardt_tendsto_gradient (lmRun (1 / 8) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) one_pos hN (fun y _ ↦ hasFDerivAt_nlsR y) (by norm_num) hJβ
    (fun y _ z _ ↦ norm_nlsJ_sub_le y z) (by norm_num) (fun k ↦ (lm_decrease k).1)
    (fun k ↦ (lm_decrease k).2), fun ε hε ↦ ?_⟩
  exact levenbergMarquardt_frequently_norm_lt (lmRun 0 le_rfl (by norm_num)) le_rfl (by norm_num)
    one_pos hN (fun y _ ↦ hasFDerivAt_nlsR y) (by norm_num) hJβ
    (fun y _ z _ ↦ norm_nlsJ_sub_le y z) (by norm_num) (fun k ↦ (lm_decrease k).1)
    (fun k ↦ (lm_decrease k).2) hε

/-- **[NW, Theorem 10.3] with NW's hypotheses** along `lmRun` (`η = 1/8`): the level set `[-1, 1]`
is bounded, `N = (-2, 2)` is open, and the steps satisfy NW's (10.42) with `‖J† J‖` (`= 5` at the
first step) and `c₁ = 1/4`. -/
example : Tendsto (fun k ↦ (nlsJ (lmX k)).adjoint (nlsR (lmX k))) atTop (nhds 0) := by
  have hcont : Continuous nlsR := continuous_iff_continuousAt.2 fun y ↦
    (hasFDerivAt_nlsR y).continuousAt
  have hS : Bornology.IsBounded {y | ‖nlsR y‖ ≤ ‖nlsR (lmX 0)‖} :=
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset fun y hy ↦ by
      have := sq_le_one_of_norm_nlsR_le (by simpa [lmX] using hy)
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hSN : {y | ‖nlsR y‖ ≤ ‖nlsR (lmX 0)‖} ⊆ Ioo (-2) 2 := fun y hy ↦ by
    have := sq_le_one_of_norm_nlsR_le (by simpa [lmX] using hy)
    constructor <;> nlinarith
  refine levenbergMarquardt_tendsto_gradient_of_isBounded (LJ := 2) (c₁ := 1 / 4)
    (γ := 1) (lmRun (1 / 8) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) hcont hS
    isOpen_Ioo hSN (fun y _ ↦ hasFDerivAt_nlsR y) (fun y _ z _ ↦ norm_nlsJ_sub_le y z)
    (by norm_num) (fun k ↦ ?_) (fun k ↦ (lm_decrease k).2)
  have hB : ‖(nlsJ (lmX k)).adjoint ∘L nlsJ (lmX k)‖ = 1 + 4 * lmX k ^ 2 := by
    rw [ContinuousLinearMap.norm_adjoint_comp_self, norm_nlsJ, ← sq, norm_sq_nlsV]
  rw [hB, nlsJ_adjoint_nlsR_lmX]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : ‖nlsJ 1 (-1) + nlsR 1‖ ^ 2 = 1 := by
      rw [nlsJ_apply, norm_sq_euclidean_two]; simp [nlsV, nlsR]; norm_num
    simp only [lmX, lmP, lmΔ, ite_true, h1, norm_sq_nlsR]
    norm_num
  · simp only [lmX, lmP, lmΔ, hk.ne', ite_false, norm_zero, mul_zero, zero_mul, map_zero,
      zero_add, sub_self, zero_div, le_refl]

/-- **The multiplier of the Levenberg–Marquardt subproblem can be `0` on the boundary** (against
NW's remark before Lemma 10.2): for `A = id` on `ℝ`, `r = -1` and `Δ = 1`, the Gauss–Newton step
`1` lies on the boundary of the trust region and solves (10.31), and every multiplier of (10.34)
is `0`. -/
example : IsMinOn (fun q : ℝ ↦ ‖ContinuousLinearMap.id ℝ ℝ q + -1‖ ^ 2) (closedBall 0 1) 1 ∧
    ∀ lam, 0 ≤ lam → (ContinuousLinearMap.id ℝ ℝ).adjoint (ContinuousLinearMap.id ℝ ℝ 1) +
      lam • (1 : ℝ) = -(ContinuousLinearMap.id ℝ ℝ).adjoint (-1) → lam * (1 - ‖(1 : ℝ)‖) = 0 →
      lam = 0 := by
  have hGN : (ContinuousLinearMap.id ℝ ℝ).adjoint (ContinuousLinearMap.id ℝ ℝ 1) =
      -(ContinuousLinearMap.id ℝ ℝ).adjoint (-1) := by simp
  refine ⟨(isMinOn_closedBall_norm_apply_add_sq_iff one_pos (by simp)).2 ⟨0, le_rfl, by simp,
    by simp⟩, fun lam hlam h hc ↦ ?_⟩
  by_contra hne
  have := (levenbergMarquardt_pos_iff one_pos (by simp) hlam h hc).1
    (lt_of_le_of_ne hlam (Ne.symm hne)) 1 hGN
  simp at this

/-! The Rosenbrock residual `r (x) = (1 - x₀, 10 (x₁ - x₀²))` on `ℝ²` (`‖r‖²` is Rosenbrock's
function with the factor `100` of [NW, (2.22)]) at `x = (0, 1)`, where `r = (1, 10)` and the
Jacobian `[[-1, 0], [-20 x₀, 10]]` is `diag (-1, 10)`. -/

/-- The Rosenbrock residual. -/
noncomputable def rosR (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - x 0, 10 * (x 1 - x 0 ^ 2)]

/-- `r (0, 1) = (1, 10)`. -/
theorem rosR_zero_one : rosR !₂[0, 1] = !₂[1, 10] := by
  ext i; fin_cases i <;> simp [rosR]

/-- The Jacobian `diag (-1, 10)` of `r` at `(0, 1)`. -/
noncomputable abbrev rosJ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  trDiag (-1) 10

/-- **`diag (-1, 10)` is the Jacobian of the Rosenbrock residual at `(0, 1)`**:
`r (x) = (1, 0) + J x - 10 x₀² (0, 1)`, and the last term has derivative `0` at `x₀ = 0`. -/
theorem hasFDerivAt_rosR : HasFDerivAt rosR rosJ !₂[0, 1] := by
  have hp := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := !₂[(0 : ℝ), 1])
  have hq := ((hp.pow 2).const_mul (10 : ℝ)).smul_const (!₂[(0 : ℝ), 1])
  have h := (rosJ.hasFDerivAt (x := !₂[(0 : ℝ), 1])).const_add (!₂[(1 : ℝ), 0]) |>.sub hq
  convert h using 1
  · funext x
    ext i
    fin_cases i <;> simp [rosR, trDiag_apply] <;> ring
  · ext z i
    fin_cases i <;> simp

/-- `diag (a, b)` is self-adjoint. -/
theorem adjoint_trDiag (a b : ℝ) : (trDiag a b).adjoint = trDiag a b :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦ trDiag_isSymmetric a b u v).symm

/-- `‖J z‖² = z₀² + 100 z₁²`. -/
theorem norm_sq_rosJ (z : EuclideanSpace ℝ (Fin 2)) : ‖rosJ z‖ ^ 2 = z 0 ^ 2 + 100 * z 1 ^ 2 := by
  rw [trDiag_apply, norm_sq_euclidean_two]; simp; ring

/-- The full-rank condition with `γ = 1`. -/
theorem rosJ_fullRank (z : EuclideanSpace ℝ (Fin 2)) : 1 * ‖z‖ ≤ ‖rosJ z‖ := by
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_rosJ, norm_sq_euclidean_two]; nlinarith [sq_nonneg (z 1)]

/-- `‖J‖ ≤ 10`. -/
theorem norm_rosJ_le : ‖rosJ‖ ≤ 10 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_sq_rosJ, mul_pow, norm_sq_euclidean_two]; nlinarith [sq_nonneg (z 0)]

/-- The gradient `J† r = (-1, 100)`. -/
theorem rosJ_adjoint_r : rosJ.adjoint !₂[1, 10] = !₂[-1, 100] := by
  rw [adjoint_trDiag, trDiag_apply]; ext i; fin_cases i <;> norm_num

/-- The Gauss–Newton step `p = (1, -1)` at `(0, 1)`: `J† J p = -J† r`. -/
theorem rosGN : rosJ.adjoint (rosJ !₂[1, -1]) = -rosJ.adjoint !₂[1, 10] := by
  rw [rosJ_adjoint_r, adjoint_trDiag, trDiag_apply, trDiag_apply]
  ext i; fin_cases i <;> norm_num

/-- The Levenberg–Marquardt step `p = (1/101, -1/2)` for `λ = 100`:
`(J† J + 100 I) p = -J† r`. -/
theorem rosLM : rosJ.adjoint (rosJ !₂[1 / 101, -1 / 2]) + (100 : ℝ) • !₂[1 / 101, -1 / 2] =
    -rosJ.adjoint !₂[1, 10] := by
  rw [rosJ_adjoint_r, adjoint_trDiag, trDiag_apply, trDiag_apply]
  ext i; fin_cases i <;> norm_num

/-- **The Gauss–Newton step for the Rosenbrock residual** at `(0, 1)` [NW, (10.23)–(10.26)]: the
gradient of `‖r‖² / 2` there is `J† r` (10.4), and `p = (1, -1)` minimizes `‖J p + r‖² / 2`, is a
descent direction, and satisfies the angle condition `cos θ ≥ γ / β` with `γ = 1`, `β = 10`. -/
example : HasGradientAt (fun x ↦ ‖rosR x‖ ^ 2 / 2) (rosJ.adjoint (rosR !₂[0, 1])) !₂[0, 1] ∧
    IsMinOn (fun q ↦ ‖rosJ q + rosR !₂[0, 1]‖ ^ 2 / 2) univ !₂[1, -1] ∧
    ⟪rosJ.adjoint (rosR !₂[0, 1]), !₂[1, -1]⟫_ℝ < 0 ∧
    1 / 10 * (‖rosJ.adjoint (rosR !₂[0, 1])‖ * ‖(!₂[1, -1] : EuclideanSpace ℝ (Fin 2))‖) ≤
      -⟪rosJ.adjoint (rosR !₂[0, 1]), !₂[1, -1]⟫_ℝ := by
  refine ⟨hasGradientAt_norm_sq_div_two (r := rosR) (J := fun _ ↦ rosJ) hasFDerivAt_rosR, ?_⟩
  rw [rosR_zero_one]
  exact ⟨isMinOn_univ_norm_apply_add_sq_iff.2 rosGN,
    gaussNewton_inner_neg rosGN (by
      rw [rosJ_adjoint_r]; intro h; have := congrArg (· 0) h; simp at this),
    gaussNewton_angle zero_le_one rosJ_fullRank norm_rosJ_le rosGN⟩

/-- **A Levenberg–Marquardt step for the Rosenbrock residual** at `(0, 1)` [NW, Lemma 10.2]: for
`λ = 100`, `p = (1/101, -1/2)` is `p (100)`, it solves the subproblem (10.31) with
`Δ = ‖p‖`, every Gauss–Newton step is longer (`λ > 0`), and `‖p (100)‖ < ‖p (0)‖`, where `p (0)`
is the Gauss–Newton step. -/
example : (!₂[1 / 101, -1 / 2] : EuclideanSpace ℝ (Fin 2)) =
      levenbergMarquardtStep rosJ (rosR !₂[0, 1]) 100 ∧
    IsMinOn (fun q ↦ ‖rosJ q + rosR !₂[0, 1]‖ ^ 2)
      (closedBall 0 ‖(!₂[1 / 101, -1 / 2] : EuclideanSpace ℝ (Fin 2))‖) !₂[1 / 101, -1 / 2] ∧
    (∀ q, rosJ.adjoint (rosJ q) = -rosJ.adjoint (rosR !₂[0, 1]) →
      ‖(!₂[1 / 101, -1 / 2] : EuclideanSpace ℝ (Fin 2))‖ < ‖q‖) ∧
    ‖levenbergMarquardtStep rosJ (rosR !₂[0, 1]) 100‖ <
      ‖levenbergMarquardtStep rosJ (rosR !₂[0, 1]) 0‖ := by
  rw [rosR_zero_one]
  have hp0 : 0 < ‖(!₂[1 / 101, -1 / 2] : EuclideanSpace ℝ (Fin 2))‖ := by
    rw [norm_pos_iff]; intro h; have := congrArg (· 1) h; norm_num at this
  have hg : rosJ.adjoint !₂[1, 10] ≠ 0 := by
    rw [rosJ_adjoint_r]; intro h; have := congrArg (· 0) h; simp at this
  refine ⟨eq_levenbergMarquardtStep_of_pos (by norm_num) rosLM,
    isMinOn_closedBall_norm_apply_add_sq_of_add_smul_eq (by norm_num) rosLM (by ring),
    (levenbergMarquardt_pos_iff hp0 le_rfl (by norm_num) rosLM (by ring)).1 (by norm_num),
    strictAntiOn_Ici_norm_levenbergMarquardtStep one_pos rosJ_fullRank hg (by simp) (by simp)
      (by norm_num)⟩

/-- **The multiplier of the Levenberg–Marquardt subproblem can be `0` with the Gauss–Newton step
outside the trust region** (against NW's remark before Lemma 10.2, rank-deficient case): for
`A = [1 0]` (`A z = z₀`) from `ℝ²` to `ℝ`, `r = -1` and `Δ = 2`, the Gauss–Newton step `(1, 5)`
lies outside the trust region, but the Gauss–Newton step `(1, 0)` lies inside, so every solution
of the subproblem has only the multiplier `0`. -/
example : (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).adjoint
      (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 5]) =
      -(innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).adjoint (-1) ∧
    2 < ‖(!₂[1, 5] : EuclideanSpace ℝ (Fin 2))‖ ∧
    ∀ (p : EuclideanSpace ℝ (Fin 2)) (lam : ℝ), ‖p‖ ≤ 2 → 0 ≤ lam →
      (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).adjoint
        (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) p) + lam • p =
        -(innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).adjoint (-1) →
      lam * (2 - ‖p‖) = 0 → lam = 0 := by
  have hGN : ∀ q : EuclideanSpace ℝ (Fin 2), q 0 = 1 →
      (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).adjoint
        (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) q) =
        -(innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).adjoint (-1) := fun q hq ↦ by
    rw [ContinuousLinearMap.adjoint_innerSL_apply, innerSL_apply_apply, inner_euclidean_two, hq]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  refine ⟨hGN _ (by simp), ?_, fun p lam hp hlam h hc ↦ ?_⟩
  · refine (pow_lt_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_euclidean_two]; norm_num
  · by_contra hne
    have := (levenbergMarquardt_pos_iff two_pos hp hlam h hc).1
      (lt_of_le_of_ne hlam (Ne.symm hne)) !₂[1, 0] (hGN _ (by simp))
    have h1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_sq_euclidean_two]; norm_num
    nlinarith [norm_nonneg (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))]

/-! A small nonzero residual: `r (y) = (y, 1/8 + y²)` with the same Jacobian, `r (0) ≠ 0`, and
`0` is a stationary point with `σ = 1/4`. -/

/-- The residual `r (y) = (y, 1/8 + y²)`. -/
noncomputable def nlsR₂ (y : ℝ) : EuclideanSpace ℝ (Fin 2) := nlsR y + !₂[0, 1 / 8]

/-- `J† r = 5 y / 4 + 2 y³` for `r (y) = (y, 1/8 + y²)`. -/
theorem nlsJ_adjoint_nlsR₂ (y : ℝ) : (nlsJ y).adjoint (nlsR₂ y) = 5 / 4 * y + 2 * y ^ 3 := by
  rw [nlsR₂, map_add, nlsJ_adjoint_nlsR, nlsJ_adjoint_apply, inner_euclidean_two]
  simp [nlsV]; ring

/-- The Gauss–Newton direction for `r (y) = (y, 1/8 + y²)`. -/
noncomputable def gnDir₂ (y : ℝ) : ℝ := -(5 / 4 * y + 2 * y ^ 3) / (1 + 4 * y ^ 2)

/-- `gnDir₂ y` solves the Gauss–Newton equations. -/
theorem gnDir₂_spec (y : ℝ) :
    (nlsJ y).adjoint (nlsJ y (gnDir₂ y)) = -(nlsJ y).adjoint (nlsR₂ y) := by
  rw [nlsJ_adjoint_nlsJ, nlsJ_adjoint_nlsR₂, gnDir₂]
  field_simp

/-- The unit Gauss–Newton steps from `1/4`. -/
noncomputable def gnLoc₂ : ℕ → ℝ
  | 0 => 1 / 4
  | k + 1 => gnLoc₂ k + gnDir₂ (gnLoc₂ k)

/-- **Local linear convergence of the Gauss–Newton method with a nonzero residual**
[NW, Section 10.3] for `r (y) = (y, 1/8 + y²)` at `xs = 0` (`r (0) = (0, 1/8)`): with `γ = 1`,
`L = 2`, `σ = 1/4`, `M = 0` and `δ = 1/4`, `q = 1/2`, so the unit steps from `1/4` satisfy
`|x k| ≤ 2⁻ᵏ / 4` and converge to `0`. -/
example : (∀ k, ‖gnLoc₂ k - 0‖ ≤ (1 / 2) ^ k * (1 / 4)) ∧ Tendsto gnLoc₂ atTop (nhds 0) := by
  have hr0 : nlsR₂ 0 = !₂[0, 1 / 8] := by ext i; fin_cases i <;> simp [nlsR₂, nlsR]
  have hσ : ∀ y ∈ closedBall (0 : ℝ) (1 / 4),
      ‖(nlsJ y - nlsJ 0).adjoint (nlsR₂ 0)‖ ≤ 1 / 4 * ‖y - 0‖ + 0 * ‖y - 0‖ ^ 2 := fun y _ ↦ by
    rw [map_sub, sub_apply, nlsJ_adjoint_apply, nlsJ_adjoint_apply, hr0, inner_euclidean_two,
      inner_euclidean_two]
    simp [nlsV, Real.norm_eq_abs]
    linarith [abs_nonneg y]
  have hs0 : (nlsJ 0).adjoint (nlsR₂ 0) = 0 := by rw [nlsJ_adjoint_nlsR₂]; norm_num
  have hr : ∀ y ∈ closedBall (0 : ℝ) (1 / 4),
      HasFDerivWithinAt nlsR₂ (nlsJ y) (closedBall 0 (1 / 4)) y := fun y _ ↦
    ((hasFDerivAt_nlsR y).add_const _).hasFDerivWithinAt
  have hx0 : gnLoc₂ 0 ∈ closedBall (0 : ℝ) (1 / 4) := by
    simp [gnLoc₂]
  have hq : (1 : ℝ) / 4 / 1 ^ 2 + (2 / (2 * 1) + 0 / 1 ^ 2) * (1 / 4) = 1 / 2 := by norm_num
  refine ⟨fun k ↦ ?_, (gaussNewton_tendsto (r := nlsR₂) (J := nlsJ) (xs := 0) (L := 2) (γ := 1)
    (σ := 1 / 4) (M := 0) (p := fun k ↦ gnDir₂ (gnLoc₂ k)) (fun k ↦ rfl)
    (fun k ↦ gnDir₂_spec _) hr (fun y _ z _ ↦ norm_nlsJ_sub_le y z) one_pos
    (fun y _ z ↦ nlsJ_fullRank y z) hs0 le_rfl hσ (by rw [hq]; norm_num) hx0).1⟩
  have h := (gaussNewton_mem_closedBall_and_norm_sub_le (r := nlsR₂) (J := nlsJ) (xs := 0)
    (L := 2) (γ := 1) (σ := 1 / 4) (M := 0) (p := fun k ↦ gnDir₂ (gnLoc₂ k)) (fun k ↦ rfl)
    (fun k ↦ gnDir₂_spec _) hr (fun y _ z _ ↦ norm_nlsJ_sub_le y z) one_pos
    (fun y _ z ↦ nlsJ_fullRank y z) hs0 le_rfl hσ (by rw [hq]; norm_num) hx0 k).2
  rw [hq] at h
  simpa [gnLoc₂] using h

/-! A Levenberg–Marquardt run that never terminates: `r (y) = y` on `ℝ`, `J = 1`, steps
`p (1) = -x / 2`, `Δ k = 1`, `Δmax = 2`, every ratio `ρ = 1`, iterates `2⁻ᵏ`. -/

/-- The iterates `2⁻ᵏ`. -/
noncomputable def lm₂X (k : ℕ) : ℝ := (1 / 2) ^ k

/-- The ratio of the run is `1` (the model is exact for the linear residual). -/
theorem reductionRatio_lm₂ (k : ℕ) :
    reductionRatio (fun y : ℝ ↦ ‖y‖ ^ 2 / 2) ((ContinuousLinearMap.id ℝ ℝ).adjoint (lm₂X k))
      ((ContinuousLinearMap.id ℝ ℝ).adjoint ∘L ContinuousLinearMap.id ℝ ℝ) (lm₂X k)
      (-(lm₂X k / 2)) = 1 := by
  rw [reductionRatio, quadraticModel_adjoint_comp_self, quadraticModel_adjoint_comp_self]
  have hx : 0 < lm₂X k := by unfold lm₂X; positivity
  simp only [ContinuousLinearMap.id_apply, map_zero, zero_add, Real.norm_eq_abs, sq_abs]
  rw [div_eq_one_iff_eq (by nlinarith)]
  ring

/-- **A run of the Levenberg–Marquardt method** for `r (y) = y` from `1` with `Δmax = 2`, `Δ k = 1`
and any `0 ≤ η < 1`: every step `-x k / 2` (the exact step `p (1)`) has `ρ = 1`, is accepted, and
keeps the radius (the step lies inside the trust region). -/
theorem lm₂Run (η : ℝ) (hη' : η < 1) :
    IsTrustRegionRun (fun y : ℝ ↦ ‖y‖ ^ 2 / 2)
      (fun y ↦ (ContinuousLinearMap.id ℝ ℝ).adjoint y)
      (fun _ ↦ (ContinuousLinearMap.id ℝ ℝ).adjoint ∘L ContinuousLinearMap.id ℝ ℝ) 2 η lm₂X
      (fun k ↦ -(lm₂X k / 2)) (fun _ ↦ 1) where
  radius_zero_pos := one_pos
  radius_zero_lt := by norm_num
  radius_succ k := by
    have hx : lm₂X k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hx0 : 0 < lm₂X k := by unfold lm₂X; positivity
    have hp : ‖-(lm₂X k / 2)‖ ≠ 1 := by
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    simp only [reductionRatio_lm₂ k, hp, and_false, ite_false]
    norm_num
  step_succ k := by
    rw [reductionRatio_lm₂ k]
    simp only [hη', ite_true]
    simp only [lm₂X, pow_succ]
    ring

/-- **Global convergence of the Levenberg–Marquardt method** [NW, Theorem 10.3] along `lm₂Run`
(`η = 1/8`, `N = ℝ`, `‖J‖ ≤ 1`, `J` constant, `c₁ = 1/4`, `γ = 1`): the gradients `2⁻ᵏ` tend to
`0`, and no iterate is stationary. -/
example : Tendsto (fun k ↦ (ContinuousLinearMap.id ℝ ℝ).adjoint (lm₂X k)) atTop (nhds 0) ∧
    ∀ k, (ContinuousLinearMap.id ℝ ℝ).adjoint (lm₂X k) ≠ 0 := by
  refine ⟨levenbergMarquardt_tendsto_gradient (r := fun y : ℝ ↦ y)
    (J := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (N := univ) (R₀ := 1) (β := 1) (LJ := 0)
    (c₁ := 1 / 4) (γ := 1) (lm₂Run (1 / 8) (by norm_num)) (by norm_num) (by norm_num) one_pos
    (subset_univ _) (fun y _ ↦ hasFDerivAt_id y) one_pos
    (fun _ _ ↦ ContinuousLinearMap.norm_id_le) (fun _ _ _ _ ↦ by simp) (by norm_num)
    (fun k ↦ ?_) (fun k ↦ ?_), fun k ↦ ?_⟩
  · have hx : lm₂X k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hx0 : 0 < lm₂X k := by unfold lm₂X; positivity
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, Real.norm_eq_abs,
      abs_of_pos hx0, one_pow, div_one, min_eq_right hx, sq_abs]
    nlinarith
  · simp only [norm_neg, Real.norm_eq_abs, one_mul]
    have hx : lm₂X k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hx0 : 0 < lm₂X k := by unfold lm₂X; positivity
    rw [abs_of_pos (by positivity)]; linarith
  · simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, lm₂X]
    positivity

end NonlinearLeastSquares

/-! ### `QuasiNewtonUpdates`, `QuasiNewtonSuperlinear` -/

section QuasiNewtonContinued

open Asymptotics Topology Metric
open scoped InnerProductSpace
open InnerProductSpace (rankOne)

/-- **DFP, SR1 and the Broyden class** on `ℝ²` from `B = id` with `s = (1, 0)`, `y = (2, 1)`: the
DFP update and the Broyden update with `φ = 1/2` are positive definite and satisfy the secant
equation; the SR1 condition holds with `r = 1/2`, so the SR1 update with skipping satisfies the
secant equation as well. -/
example : (∀ z, z ≠ 0 → 0 < ⟪dfpUpdate idR2 e0 !₂[2, 1] z, z⟫_ℝ) ∧
    dfpUpdate idR2 e0 !₂[2, 1] e0 = !₂[2, 1] ∧ SR1Condition (1 / 2) idR2 e0 !₂[2, 1] ∧
    sr1SkipUpdate (1 / 2) idR2 e0 !₂[2, 1] e0 = !₂[2, 1] ∧
    (∀ z, z ≠ 0 → 0 < ⟪broydenUpdate idR2 e0 !₂[2, 1] (1 / 2) z, z⟫_ℝ) ∧
    broydenUpdate idR2 e0 !₂[2, 1] (1 / 2) e0 = !₂[2, 1] := by
  have hτ : ⟪(!₂[2, 1] : EuclideanSpace ℝ (Fin 2)), e0⟫_ℝ = 2 := by
    rw [inner_euclidean_two]
    simp
  have hσ : ⟪e0, idR2 e0⟫_ℝ = 1 := by
    rw [ContinuousLinearMap.id_apply, inner_euclidean_two]
    simp
  have hsr1 : SR1Condition (1 / 2) idR2 e0 !₂[2, 1] := by
    have hv : (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) - idR2 e0 = !₂[1, 1] := by
      ext i; fin_cases i <;> simp
      norm_num
    have h1 : ‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
      have h := norm_sq_euclidean_two !₂[1, 1]
      simp at h
      nlinarith [norm_nonneg (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))]
    have h2 : ‖e0‖ = 1 := by
      have h := norm_sq_euclidean_two e0
      simp only [e0] at h
      norm_num at h
      exact h.resolve_right (by linarith [norm_nonneg (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))])
    have h3 : ⟪e0, (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 1 := by
      rw [inner_euclidean_two]
      simp
    rw [SR1Condition, hv, h2, h3]
    norm_num
    linarith
  have he0 : e0 ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at this
  refine ⟨fun z hz ↦ inner_dfpUpdate_apply_self_pos inner_id_self_pos (by rw [hτ]; norm_num) hz,
    dfpUpdate_apply_self (by rw [hτ]; norm_num), hsr1,
    sr1SkipUpdate_apply_self hsr1 (by norm_num) he0,
    fun z hz ↦ inner_broydenUpdate_apply_self_pos isSymmetric_id inner_id_self_pos
      (by rw [hτ]; norm_num) (by norm_num) hz,
    broydenUpdate_apply_self (by rw [hσ]; norm_num) (by rw [hτ]; norm_num) _⟩

/-- **The degenerate value of the Broyden class** on `ℝ²` from `B = H = id` with `s = (1, 0)`,
`y = (2, 1)`: `μ = ⟪y, y⟫ ⟪s, s⟫ / ⟪y, s⟫² = 5/4`, so `φᶜ = -4`; the update with `φ = -4` is
singular, and the one with `φ = -2 > φᶜ` is still positive definite. -/
example : broydenMu idR2 idR2 e0 !₂[2, 1] = 5 / 4 ∧
    broydenUpdate idR2 e0 !₂[2, 1] (-4)
      (bfgsInvUpdate idR2 e0 !₂[2, 1] (broydenVec idR2 e0 !₂[2, 1])) = 0 ∧
    bfgsInvUpdate idR2 e0 !₂[2, 1] (broydenVec idR2 e0 !₂[2, 1]) ≠ 0 ∧
    ∀ z, z ≠ 0 → 0 < ⟪broydenUpdate idR2 e0 !₂[2, 1] (-2) z, z⟫_ℝ := by
  have hτ : ⟪(!₂[2, 1] : EuclideanSpace ℝ (Fin 2)), e0⟫_ℝ = 2 := by
    rw [inner_euclidean_two]
    simp
  have hσ : ⟪e0, idR2 e0⟫_ℝ = 1 := by
    rw [ContinuousLinearMap.id_apply, inner_euclidean_two]
    simp
  have hμ : broydenMu idR2 idR2 e0 !₂[2, 1] = 5 / 4 := by
    simp [broydenMu, inner_euclidean_two, norm_sq_euclidean_two]
    norm_num
  have hz := broydenUpdate_apply_eq_zero (φ := -4) isSymmetric_id isSymmetric_id (fun _ ↦ rfl)
    (by rw [hσ]; norm_num) (by rw [hτ]; norm_num) (by rw [hμ]; norm_num)
  exact ⟨hμ, hz.1, hz.2, fun z hz ↦ inner_broydenUpdate_apply_self_pos_of_one_add_mul_pos
    isSymmetric_id inner_id_self_pos isSymmetric_id (fun _ ↦ rfl) (by rw [hτ]; norm_num)
    (by rw [hμ]; norm_num) hz⟩

/-- The iterates of SR1 for `x² / 2` on `ℝ` from `x 0 = 1`, `H 0 = 1/2`: `1, 1/2, 0, 0, …`. -/
noncomputable def sr1X : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | _ + 2 => 0

/-- The inverse Hessian approximations of the SR1 run: `H 0 = 1/2`, then `H k = 1`. -/
noncomputable def sr1H : ℕ → ℝ →L[ℝ] ℝ
  | 0 => (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  | _ + 1 => ContinuousLinearMap.id ℝ ℝ

/-- The iteration of the SR1 run. -/
theorem sr1Run_hx (k : ℕ) : sr1X (k + 1) = sr1X k - sr1H k (sr1X k) := by
  rcases k with _ | _ | k <;> simp [sr1X, sr1H]
  norm_num

/-- The updates of the SR1 run. -/
theorem sr1Run_hH (k : ℕ) :
    sr1H (k + 1) = sr1Update (sr1H k) (sr1X (k + 1) - sr1X k) (sr1X (k + 1) - sr1X k) := by
  rcases k with _ | k
  · refine ContinuousLinearMap.ext_ring ?_
    simp [sr1H, sr1X, sr1Update_apply]
    norm_num
  · exact (sr1Update_of_apply_eq rfl).symm

/-- The SR1 denominator of the first update of the run is `1/8`. -/
theorem sr1Run_hden0 :
    ⟪sr1X 1 - sr1X 0 - sr1H 0 (sr1X 1 - sr1X 0), sr1X 1 - sr1X 0⟫_ℝ ≠ 0 := by
  simp [sr1H, sr1X]
  norm_num

/-- `H 0 = 1/2` is symmetric. -/
theorem sr1Run_hH0 : ((sr1H 0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun u v ↦ by
  simp [sr1H]
  ring

/-- **Quadratic termination of SR1 with skipping** for `x² / 2` on `ℝ` (`n = 1`) with unit steps
from `x 0 = 1` and `H 0 = 1/2`: the first update gives `H 1 = 1 = A⁻¹`, the second is skipped,
and the gradient vanishes at `x 2`, after `n + 1 = 2` steps (NW claim `n`;
`ConvexAnalysis.sr1_iterate_one_eq_half_and_iterate_two_eq_zero`). -/
example : sr1X 2 = 0 := by
  have hden : ∀ k < Module.finrank ℝ ℝ,
      sr1X (k + 1) - sr1X k - sr1H k (sr1X (k + 1) - sr1X k) ≠ 0 →
      ⟪sr1X (k + 1) - sr1X k - sr1H k (sr1X (k + 1) - sr1X k), sr1X (k + 1) - sr1X k⟫_ℝ ≠ 0 :=
    fun k hk _ ↦ by
      rw [Module.finrank_self] at hk
      interval_cases k
      exact sr1Run_hden0
  have hinj : ∀ k ≤ Module.finrank ℝ ℝ, Function.Injective (sr1H k) := fun k _ a b h ↦ by
    rcases k with _ | k
    · simpa [sr1H] using h
    · simpa [sr1H] using h
  simpa using sr1_quadratic_termination (f' := fun z : ℝ ↦ z) isSymmetric_id (b := 0)
    (fun z ↦ by simp) (fun k _ ↦ sr1Run_hx k) sr1Run_hH0 (fun k _ ↦ sr1Run_hH k) hden hinj

/-- **Quadratic termination of SR1 under NW's condition for the updates that are used**, for the
same run: the first update has the denominator `1/8 ≠ 0`, and `x 2 = 0`. -/
example : sr1X 2 = 0 := by
  have hden : ∀ k ≤ Module.finrank ℝ ℝ, sr1X (k + 1) ≠ 0 →
      ⟪sr1X (k + 1) - sr1X k - sr1H k (sr1X (k + 1) - sr1X k), sr1X (k + 1) - sr1X k⟫_ℝ ≠ 0 :=
    fun k hk h ↦ by
      rw [Module.finrank_self] at hk
      interval_cases k
      · exact sr1Run_hden0
      · exact absurd rfl h
  simpa using sr1_quadratic_termination_of_inner_ne_zero (f' := fun z : ℝ ↦ z) isSymmetric_id
    (b := 0) (fun z ↦ by simp) (fun k _ ↦ sr1Run_hx k) sr1Run_hH0 (fun k _ ↦ sr1Run_hH k) hden

/-- The Hessian `diag (2, 4) = 2 id + 2 e₁ e₁ᵀ` of `qf`. -/
noncomputable def qfA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • idR2 + (2 : ℝ) • rankOne ℝ e1 e1

theorem qfA_apply (z : EuclideanSpace ℝ (Fin 2)) : qfA z = !₂[2 * z 0, 4 * z 1] := by
  ext i; fin_cases i <;> simp [qfA, inner_euclidean_two]
  ring

/-- `diag (2, 4)` is symmetric. -/
theorem qfA_isSymmetric :
    (qfA : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe, qfA_apply, inner_euclidean_two]
  simp
  ring

/-- `diag (2, 4)` is positive definite. -/
theorem qfA_pos (z : EuclideanSpace ℝ (Fin 2)) (hz : z ≠ 0) : 0 < ⟪qfA z, z⟫_ℝ := by
  have h := norm_sq_euclidean_two z
  have : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz) 2
  rw [qfA_apply, inner_euclidean_two]
  simp
  nlinarith [sq_nonneg (z 1)]

/-- `qf' z = qfA z - 0`. -/
theorem qf'_eq (z : EuclideanSpace ℝ (Fin 2)) : qf' z = qfA z - 0 := by
  rw [sub_zero, qfA_apply, qf']

/-- **The Broyden class on a quadratic** (`φ = 0`, BFGS) with exact line searches: the run of
`x₁² + 2 x₂²` from `(1, 1)` and `B 0 = id` above reaches the minimizer after `n = 2` steps, and
`B 2` is the Hessian `diag (2, 4)`. -/
example : bfgs2B 2 = qfA ∧ qf' (bfgs2X 2) = 0 := by
  have hA := qfA_isSymmetric
  have hApd := qfA_pos
  have hf' := qf'_eq
  have hB : ∀ k, bfgs2B (k + 1) = broydenUpdate (bfgs2B k) (bfgs2X (k + 1) - bfgs2X k)
      (qf' (bfgs2X (k + 1)) - qf' (bfgs2X k)) ((fun _ ↦ (0 : ℝ)) k) := fun k ↦ by
    rw [broydenUpdate_zero]
    rfl
  have hexact : ∀ k, ⟪qf' (bfgs2X (k + 1)), bfgs2P k⟫_ℝ = 0 := fun k ↦ by
    rcases k with _ | _ | k <;> simp [bfgs2X, bfgs2P, qf', inner_euclidean_two]
    norm_num
  have hB0 : (bfgs2B 0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    isSymmetric_id
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hpd : ∀ j < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)), ∀ z, z ≠ 0 →
      0 < ⟪bfgs2B j z, z⟫_ℝ := fun j _ ↦
    (broyden_quadratic_pos hApd hf' hB0 (fun z hz ↦ inner_id_self_pos z hz) j
      (fun i _ ↦ hB i) (fun _ _ ↦ le_rfl)).2
  refine ⟨?_, by
    simpa [hfin] using broyden_quadratic_eq_zero hA hApd hf' (fun j _ ↦ bfgs2_hx j)
      (fun j _ ↦ bfgs2_hp j) (fun j _ ↦ hexact j) hB0 (fun j _ ↦ hB j) hpd⟩
  have h := broyden_quadratic_eq hA hApd hf' (fun j _ ↦ bfgs2_hx j) (fun j _ ↦ bfgs2_hp j)
    (fun j _ ↦ hexact j) hB0 (fun j _ ↦ hB j) (fun j hj ↦ by
    rw [hfin] at hj
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    interval_cases j <;> simp [bfgs2X] at this
    norm_num at this)
  rwa [hfin] at h

/-- The directions of a DFP run with exact line searches for `qf` from `(1, 1)` and `B 0 = id`;
its iterates are those of `bfgs2X` (with exact line searches the Broyden class gives the same
iterates, [NW, Theorem 6.4][NW]). -/
noncomputable def dfp2P : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[-2, -4]
  | 1 => !₂[-16 / 17, 4 / 17]
  | _ + 2 => 0

/-- Its steps, exact line searches `5/18` and `17/36`. -/
noncomputable def dfp2α : ℕ → ℝ
  | 0 => 5 / 18
  | 1 => 17 / 36
  | _ + 2 => 1

/-- Its Hessian approximations, `B 0 = id` and the DFP updates (the Broyden class with
`φ = 1`). -/
noncomputable def dfp2B : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => idR2
  | k + 1 => broydenUpdate (dfp2B k) (bfgs2X (k + 1) - bfgs2X k)
      (qf' (bfgs2X (k + 1)) - qf' (bfgs2X k)) 1

/-- The directions of the DFP run solve `B k (p k) = -∇f (x k)`. -/
theorem dfp2_hp (k : ℕ) : dfp2B k (dfp2P k) = -qf' (bfgs2X k) := by
  rcases k with _ | _ | k
  · ext i; fin_cases i <;> simp [dfp2B, dfp2P, bfgs2X, qf']
  · ext i; fin_cases i <;>
      simp [dfp2B, dfp2P, bfgs2X, broydenUpdate_apply, broydenVec, bfgsUpdate_apply,
        inner_euclidean_two, norm_sq_euclidean_two, qf'] <;> norm_num
  · simp [dfp2P, bfgs2X, qf']

/-- The iteration of the DFP run. -/
theorem dfp2_hx (k : ℕ) : bfgs2X (k + 1) = bfgs2X k + dfp2α k • dfp2P k := by
  rcases k with _ | _ | k
  · ext i; fin_cases i <;> simp [dfp2P, bfgs2X, dfp2α] <;> norm_num
  · ext i; fin_cases i <;> simp [dfp2P, bfgs2X, dfp2α] <;> norm_num
  · simp [dfp2P, bfgs2X]

/-- **The Broyden class on a quadratic with `φ = 1` (DFP)** with exact line searches: from `(1, 1)`
and `B 0 = id`, the run reaches the minimizer of `x₁² + 2 x₂²` after `n = 2` steps, with the
iterates of the BFGS run, and `B 2` is the Hessian `diag (2, 4)`. -/
example : dfp2B 2 = qfA ∧ qf' (bfgs2X 2) = 0 := by
  have hB : ∀ k, dfp2B (k + 1) = broydenUpdate (dfp2B k) (bfgs2X (k + 1) - bfgs2X k)
      (qf' (bfgs2X (k + 1)) - qf' (bfgs2X k)) ((fun _ ↦ (1 : ℝ)) k) := fun _ ↦ rfl
  have hexact : ∀ k, ⟪qf' (bfgs2X (k + 1)), dfp2P k⟫_ℝ = 0 := fun k ↦ by
    rcases k with _ | _ | k <;> simp [bfgs2X, dfp2P, qf', inner_euclidean_two]
    norm_num
  have hB0 : (dfp2B 0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    isSymmetric_id
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hpd : ∀ j < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)), ∀ z, z ≠ 0 →
      0 < ⟪dfp2B j z, z⟫_ℝ := fun j _ ↦
    (broyden_quadratic_pos qfA_pos qf'_eq hB0 (fun z hz ↦ inner_id_self_pos z hz) j
      (fun i _ ↦ hB i) (fun _ _ ↦ zero_le_one)).2
  refine ⟨?_, by
    simpa [hfin] using broyden_quadratic_eq_zero qfA_isSymmetric qfA_pos qf'_eq
      (fun j _ ↦ dfp2_hx j) (fun j _ ↦ dfp2_hp j) (fun j _ ↦ hexact j) hB0 (fun j _ ↦ hB j) hpd⟩
  have h := broyden_quadratic_eq qfA_isSymmetric qfA_pos qf'_eq (fun j _ ↦ dfp2_hx j)
    (fun j _ ↦ dfp2_hp j) (fun j _ ↦ hexact j) hB0 (fun j _ ↦ hB j) (fun j hj ↦ by
    rw [hfin] at hj
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    interval_cases j <;> simp [bfgs2X] at this
    norm_num at this)
  rwa [hfin] at h

/-- **The Broyden class stays positive definite above the degenerate value, for negative `φ`**:
for the first step of the run above (`s = -(5/9) (1, 2)`, `y = A s`), `μ = 85/81`, so
`φᶜ = -81/4`; the update of `B 0 = id` with `φ = -1` has `1 + φ (μ - 1) = 77/81 > 0` and is
positive definite. -/
example : ∀ z, z ≠ 0 → 0 < ⟪broydenUpdate idR2 (bfgs2X 1 - bfgs2X 0)
    (qf' (bfgs2X 1) - qf' (bfgs2X 0)) (-1) z, z⟫_ℝ := by
  set B : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun k ↦
    Nat.casesOn k idR2 fun _ ↦ broydenUpdate idR2 (bfgs2X 1 - bfgs2X 0)
      (qf' (bfgs2X 1) - qf' (bfgs2X 0)) (-1)
  have hμ : broydenMu (B 0) (B 0).inverse (bfgs2X 1 - bfgs2X 0)
      (qf' (bfgs2X 1) - qf' (bfgs2X 0)) = 85 / 81 := by
    simp [B, broydenMu, bfgs2X, qf', inner_euclidean_two, norm_sq_euclidean_two]
    norm_num
  exact (broyden_quadratic_pos_of_one_add_mul_pos (B := B) (x := bfgs2X) (φ := fun _ ↦ -1)
    qfA_pos qf'_eq isSymmetric_id (fun z hz ↦ inner_id_self_pos z hz) 1
    (fun j hj ↦ by obtain rfl : j = 0 := by omega
                   rfl)
    (fun j hj _ ↦ by
      obtain rfl : j = 0 := by omega
      rw [hμ]
      norm_num)).2

/-- The BFGS matrices `1, 1 + 1, 1 + 1/2, 1 + 1/3, …` on `ℝ` for `s k = 1`,
`y k = 1 + 1 / (k + 1)`. -/
noncomputable def dmCoreB : ℕ → ℝ →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | k + 1 => (1 + 1 / ((k : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ

/-- **The Dennis–Moré condition from square-summable secant errors** on `ℝ` for `G = 1`, `s k = 1`
and `y k = 1 + 1 / (k + 1)`: the relative secant errors `η k = 1 / (k + 1)` are square-summable
but not summable, so NW's summability argument does not apply; in one dimension the BFGS update
is `B⁺ = y / s`. -/
example : (fun k ↦ (dmCoreB k - ContinuousLinearMap.id ℝ ℝ) 1) =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ¬ Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
  refine ⟨bfgs_isLittleO_of_summable_sq (s := fun _ ↦ (1 : ℝ))
    (y := fun k ↦ 1 + 1 / ((k : ℝ) + 1)) (η := fun k ↦ 1 / ((k : ℝ) + 1)) (μ := 1)
    isSymmetric_id (fun z hz ↦ inner_id_self_pos z hz) (fun k ↦ ?_) (fun k ↦ ?_) isSymmetric_id
    one_pos (fun z ↦ by simp) ?_ (Eventually.of_forall fun k ↦ ?_), ?_⟩
  · have hc : ∀ c : ℝ, c ≠ 0 → bfgsUpdate (c • ContinuousLinearMap.id ℝ ℝ) 1
        (1 + 1 / ((k : ℝ) + 1)) = (1 + 1 / ((k : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ :=
      fun c hc ↦ by
        have : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1) := by positivity
        refine ContinuousLinearMap.ext_ring ?_
        simp only [bfgsUpdate_apply, smul_apply, ContinuousLinearMap.id_apply, inner_real,
          smul_eq_mul]
        field_simp
        ring
    rcases k with _ | k
    · have := (hc 1 one_ne_zero).symm
      simp only [dmCoreB, one_smul, Nat.cast_zero, zero_add, div_one] at this ⊢
      rw [this]
    · rw [show dmCoreB (k + 1) = (1 + 1 / ((k : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ from rfl,
        hc _ (by positivity)]
      rfl
  · simp only [inner_real]
    positivity
  · simpa [one_div, inv_pow] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  · simp only [ContinuousLinearMap.id_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_one,
      mul_one]
    exact le_of_eq (abs_of_pos (by positivity))
  · intro h
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    simpa using h

/-- The iterates of a BFGS run for `x²` from `x 0 = 1` and `B 0 = 1`: a Wolfe step `1/4`, then the
unit step to the minimizer. -/
noncomputable def bfgsUX : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | _ + 2 => 0

/-- Its directions `-f' (x k) / B k`. -/
noncomputable def bfgsUP : ℕ → ℝ
  | 0 => -2
  | 1 => -1 / 2
  | _ + 2 => 0

/-- Its steps: `1/4`, then `1`. -/
noncomputable def bfgsUα : ℕ → ℝ
  | 0 => 1 / 4
  | _ + 1 => 1

/-- Its Hessian approximations: `1`, then `2`. -/
noncomputable def bfgsUB : ℕ → ℝ →L[ℝ] ℝ
  | 0 => (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  | _ + 1 => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

/-- **Superlinear convergence of BFGS** [NW, Theorem 6.6] for `x²` on `ℝ` (Hessian `2`, `L = 0`)
with Wolfe steps (`c₁ = 1/4`, `c₂ = 1/2`) chosen by a line search that takes the unit step when
it is a Wolfe step: the unit step fails the Armijo condition at `x 0 = 1` (with `B 0 = 1`), the
step `1/4` is taken, and from then on the unit step. -/
example : (∀ᶠ k in atTop, bfgsUα k = 1) ∧
    (fun k ↦ bfgsUX (k + 1) - 0) =o[atTop] fun k ↦ bfgsUX k - 0 := by
  have hHs : ∀ y : ℝ, HasFDerivAt (fun x : ℝ ↦ 2 * x) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) y :=
    fun y ↦ by
      convert ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := y) using 1
      funext x
      simp
  have hx : ∀ k, bfgsUX (k + 1) = bfgsUX k + bfgsUα k • bfgsUP k := fun k ↦ by
    rcases k with _ | _ | k <;> simp [bfgsUX, bfgsUα, bfgsUP] <;> norm_num
  have hW : ∀ k, WolfeConditions (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 4) (1 / 2) (bfgsUX k)
      (bfgsUP k) (bfgsUα k) := fun k ↦ by
    rcases k with _ | _ | k <;> refine ⟨?_, ?_⟩ <;>
      simp [ArmijoCondition, bfgsUX, bfgsUα, bfgsUP] <;> norm_num
  have hB : ∀ k, bfgsUB (k + 1) = bfgsUpdate (bfgsUB k) (bfgsUX (k + 1) - bfgsUX k)
      (2 * bfgsUX (k + 1) - 2 * bfgsUX k) := fun k ↦ by
    rcases k with _ | _ | k
    · simp only [bfgsUB, bfgsUX]
      rw [show 2 * (1 / 2 : ℝ) - 2 * 1 = 2 * (1 / 2 - 1) by ring]
      exact (bfgsUpdate_real_two (by norm_num)).symm
    · simp only [bfgsUB, bfgsUX]
      rw [show 2 * (0 : ℝ) - 2 * (1 / 2) = 2 * (0 - 1 / 2) by ring]
      exact (bfgsUpdate_real_two (by norm_num)).symm
    · simp [bfgsUB, bfgsUX, bfgsUpdate_zero_zero]
  have hev : ∀ k, 2 ≤ k → bfgsUX k = 0 := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm]
    rfl
  have hsum : Summable fun k ↦ ‖bfgsUX k - 0‖ ^ 2 := by
    refine (summable_nat_add_iff 2).1 ?_
    simp only [hev _ (Nat.le_add_left 2 _), sub_zero, norm_zero]
    norm_num
  exact bfgs_isLittleO_sub (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
    (Hs := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (ρ := 1) (L := 0) (μ := 2) (p := bfgsUP)
    (B := bfgsUB) (c₁ := 1 / 4) (c₂ := 1 / 2) one_pos (fun y _ ↦ sq_hasGradientAt y)
    (fun y _ ↦ hHs y) (fun y _ ↦ by simp) two_pos
    (fun z ↦ by simp; ring_nf; rfl)
    (by simp) (by simp only [bfgsUB, one_smul]; exact isSymmetric_id)
    (fun z hz ↦ by simp only [bfgsUB, one_smul]; exact inner_id_self_pos z hz) hB
    (fun k ↦ by
      rcases k with _ | _ | k <;> simp [bfgsUB, bfgsUP, bfgsUX]
      norm_num)
    hx (fun k ↦ by rcases k with _ | k <;> norm_num [bfgsUα]) hW (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (Eventually.of_forall fun k hk ↦ by
      rcases k with _ | k
      · exfalso
        have := hk.1
        simp [ArmijoCondition, bfgsUX, bfgsUP] at this
        norm_num at this
      · rfl)
    hsum

end QuasiNewtonContinued

/-! ### `PenaltyMethods`, `AugmentedLagrangian`, `Sensitivity` -/

section PenaltyMethods

open scoped InnerProductSpace Topology

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The constraint `x - 1` on `ℝ` (`= 0` or `≥ 0`). -/
def pmC : Unit → ℝ → ℝ := fun _ x ↦ x - 1

/-- `1` satisfies `x - 1 = 0`. -/
theorem pm_mem : (1 : ℝ) ∈ feasibleSet univ pmC :=
  ⟨fun _ _ ↦ by simp [pmC], fun i hi ↦ absurd (mem_univ i) hi⟩

/-- The gradient of `x ↦ x` on `ℝ` is `1`. -/
theorem pm_gradient_id : gradient (fun x : ℝ ↦ x) = fun _ ↦ 1 :=
  funext fun y ↦ (hasDerivAt_id' y).hasGradientAt.gradient.trans (by simp)

/-- The gradient of the constraint is `1`. -/
theorem pm_gradient_c (i : Unit) : gradient (pmC i) = fun _ ↦ 1 :=
  funext fun y ↦ ((hasDerivAt_id' y).sub_const 1).hasGradientAt.gradient.trans (by simp)

/-- The quadratic penalty function of `min x` subject to `x = 1` is `x + (μ / 2) (x - 1)²`. -/
theorem pm_quadraticPenalty (μ : ℝ) :
    quadraticPenalty univ (fun x : ℝ ↦ x) pmC μ = fun x ↦ x + μ / 2 * (x - 1) ^ 2 := by
  funext x
  simp [quadraticPenalty, constraintViolation_of_mem (mem_univ _), pmC]

/-- Its gradient is `1 + μ (x - 1)`. -/
theorem pm_gradient_quadraticPenalty (μ x : ℝ) :
    gradient (quadraticPenalty univ (fun x : ℝ ↦ x) pmC μ) x = 1 + μ * (x - 1) := by
  rw [pm_quadraticPenalty]
  have h : HasDerivAt (fun x : ℝ ↦ x + μ / 2 * (x - 1) ^ 2) (1 + μ * (x - 1)) x := by
    convert (hasDerivAt_id' x).add ((((hasDerivAt_id' x).sub_const 1).pow 2).const_mul (μ / 2))
      using 1
    norm_num
    ring
  simpa using h.hasGradientAt.gradient

/-- The penalty parameters `μ k = k + 1`. -/
def pmμ (k : ℕ) : ℝ := k + 1

/-- The exact minimizers `x k = 1 - 1 / μ k` of `Q(·; μ k)`. -/
def pmX (k : ℕ) : ℝ := 1 - 1 / pmμ k

theorem pmμ_pos (k : ℕ) : 0 < pmμ k := by unfold pmμ; positivity

theorem pmμ_tendsto : Tendsto pmμ atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem pmX_tendsto : Tendsto pmX atTop (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub pmμ_tendsto.inv_tendsto_atTop
  rw [sub_zero] at this
  exact this.congr fun k ↦ by simp [pmX, one_div]

/-- `∇Q(x k; μ k) = 0`. -/
theorem pm_gradient_eq_zero (k : ℕ) :
    gradient (quadraticPenalty univ (fun x : ℝ ↦ x) pmC (pmμ k)) (pmX k) = 0 := by
  rw [pm_gradient_quadraticPenalty, pmX]
  field_simp [(pmμ_pos k).ne']
  ring

/-- [NW, Theorem 17.1] for `min x` subject to `x = 1`, with the minimizers `x k = 1 - 1 / μ k`
of `Q(·; μ k)`: `Q(x k; μ k) = 1 - 1 / (2 μ k) ≤ 1`. -/
example : (1 : ℝ) ∈ feasibleSet univ pmC ∧ IsMinOn (fun x : ℝ ↦ x) (feasibleSet univ pmC) 1 :=
  isMinOn_of_tendsto_quadraticPenalty (μ := pmμ) (x := pmX) (ε := fun _ ↦ 0) ⟨1, pm_mem⟩
    tendsto_const_nhds (.of_forall fun k y hy ↦ by
      have hy1 : y = 1 := by have := hy.1 () (mem_univ _); simp [pmC] at this; linarith
      have hk := pmμ_pos k
      rw [pm_quadraticPenalty, hy1]
      have : pmX k + pmμ k / 2 * (pmX k - 1) ^ 2 = 1 - 1 / (2 * pmμ k) := by
        simp only [pmX]
        field_simp
        ring
      show pmX k + pmμ k / 2 * (pmX k - 1) ^ 2 ≤ 1 + 0
      rw [this, add_zero]
      have : 0 < 1 / (2 * pmμ k) := by positivity
      linarith)
    pmμ_tendsto pmX_tendsto continuousAt_id fun _ ↦ (continuous_sub_right 1).continuousAt

/-- The gradient `1` of the constraint is linearly independent. -/
theorem pm_linearIndependent : LinearIndependent ℝ fun i : Unit ↦ gradient (pmC i) 1 :=
  (linearIndependent_subsingleton_index_iff _).2 fun i ↦ by
    rw [pm_gradient_c]
    exact one_ne_zero

/-- [NW, Theorem 17.2] for `min x` subject to `x = 1`: the multiplier estimates
`-μ k (x k - 1) = 1` converge to the multiplier `1`. -/
example : (1 : ℝ) ∈ feasibleSet univ pmC ∧ ∃ lam, IsKKTPoint univ (fun x : ℝ ↦ x) pmC 1 lam ∧
    Tendsto (fun k i ↦ -(pmμ k * pmC i (pmX k))) atTop (𝓝 lam) :=
  exists_isKKTPoint_of_tendsto_quadraticPenalty_univ pmμ_tendsto pmX_tendsto
    (.of_forall fun _ ↦ differentiableAt_id)
    (fun _ ↦ .of_forall fun _ ↦ differentiableAt_id.sub_const 1)
    (by rw [pm_gradient_id]; exact continuousAt_const)
    (fun i ↦ by rw [pm_gradient_c]; exact continuousAt_const)
    (tendsto_const_nhds.congr fun k ↦ (pm_gradient_eq_zero k).symm) pm_linearIndependent

/-- The method of multipliers with the multiplier estimates `λ k = 0` and `μ k → ∞`
([NW, Framework 17.3]) for `min x` subject to `x = 1`; with `λ = 0` the augmented Lagrangian is
the quadratic penalty function. -/
example : ∃ lam, IsKKTPoint univ (fun x : ℝ ↦ x) pmC 1 lam ∧
    Tendsto (fun k ↦ multiplierUpdate pmC (0 : Unit → ℝ) (pmμ k) (pmX k)) atTop (𝓝 lam) :=
  exists_isKKTPoint_of_tendsto_augmentedLagrangian (lamk := fun _ ↦ 0) pmμ_tendsto
    ⟨0, .of_forall fun _ _ ↦ by simp⟩ pmX_tendsto
    (.of_forall fun _ ↦ differentiableAt_id)
    (fun _ ↦ .of_forall fun _ ↦ differentiableAt_id.sub_const 1)
    (by rw [pm_gradient_id]; exact continuousAt_const)
    (fun i ↦ by rw [pm_gradient_c]; exact continuousAt_const)
    (tendsto_const_nhds.congr fun k ↦ by rw [augmentedLagrangian_zero, pm_gradient_eq_zero])
    pm_linearIndependent

/-! [NW, Example 12.1] (`min x₁ + x₂` on the circle `‖x‖² = 2`, the problem of [NW, (17.40)]):
the exact `ℓ₁` penalty, the augmented Lagrangian and sensitivity at `(-1, -1)` with `λ = -1/2`. -/

/-- [NW, Theorem 17.3], second part: `φ₁(·; 1)` grows quadratically at `(-1, -1)`. -/
example : ∃ σ > 0, ∀ᶠ y in 𝓝 (-nwOne), ⟪nwOne, -nwOne⟫_ℝ + σ * ‖y - -nwOne‖ ^ 2 ≤
    l1Penalty univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle 1 y :=
  nwCircle_isKKTPoint.exists_forall_add_sq_le_l1Penalty (fun _ ↦ by norm_num)
    (nwTwice (innerSL ℝ nwOne).contDiff _).1 (nwTwice (innerSL ℝ nwOne).contDiff _).2
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).1)
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).2)
    (fun i _ ↦ (nwCircle_contDiff i).differentiable (by norm_num) _)
    fun w _ hw ↦ by rw [nwCircle_hessian]; positivity

/-- [NW, Theorem 17.3], first part, under LICQ: `(-1, -1)` is a local minimizer of `φ₁(·; 1)`. -/
theorem nwCircle_isLocalMin_l1Penalty :
    IsLocalMin (l1Penalty univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle 1) (-nwOne) :=
  IsLocalMinOn.isLocalMin_l1Penalty nwCircle_isMinOn.isLocalMinOn nwCircle_isKKTPoint
    nwCircle_licqAt (fun _ ↦ by norm_num)
    (((innerSL ℝ nwOne).contDiff (n := 2)).contDiffAt.hasStrictFDerivAt_fderiv (by norm_num))
    (fun i _ ↦ (nwCircle_contDiff i).contDiffAt.hasStrictFDerivAt_fderiv (by norm_num))
    fun i hi ↦ absurd (Or.inl (mem_univ i)) hi

/-- [NW, Theorem 17.4]: the local minimizer `(-1, -1)` of `φ₁(·; 1)` is stationary, hence a KKT
point. -/
example : ∃ lam, IsKKTPoint univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle (-nwOne) lam :=
  IsDirStationaryAt.exists_isKKTPoint_l1Penalty
    (IsLocalMin.isDirStationaryAt nwCircle_isLocalMin_l1Penalty) nwCircle_mem
    (innerSL ℝ nwOne).differentiableAt
    (fun i _ ↦ (nwCircle_contDiff i).differentiable (by norm_num) _)
    fun i hi ↦ absurd (Or.inl (mem_univ i)) hi

/-- [NW, Theorem 17.5] for [NW, (17.40)]: `(-1, -1)` minimizes `L_A(·, -1/2; μ)` strictly, with
quadratic growth, for all large `μ`. -/
example : ∃ μbar, ∃ σ > 0, ∀ μ ≥ μbar, ∀ᶠ y in 𝓝 (-nwOne),
    augmentedLagrangian (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle (fun _ ↦ -1 / 2) μ (-nwOne) +
      σ * ‖y - -nwOne‖ ^ 2 ≤
    augmentedLagrangian (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle (fun _ ↦ -1 / 2) μ y :=
  nwCircle_isKKTPoint.exists_forall_add_sq_le_augmentedLagrangian
    (nwTwice (innerSL ℝ nwOne).contDiff _).1 (nwTwice (innerSL ℝ nwOne).contDiff _).2
    (fun i ↦ (nwCircle_contDiff i).differentiable (by norm_num) _)
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).1)
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).2)
    fun w _ hw ↦ by rw [nwCircle_hessian]; positivity

/-- Lagrange multipliers as sensitivities ([NW, Section 12.8]): the local optimal value of
`min x₁ + x₂` subject to `‖x‖² - 2 = u` near `(-1, -1)` has derivative `-1/2` at `u = 0`. -/
example : ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
    nlpLocalValue univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle (-nwOne) r 0 = ⟪nwOne, -nwOne⟫_ℝ ∧
    HasFDerivAt (nlpLocalValue univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle (-nwOne) r)
      (∑ i, (fun _ ↦ -1 / 2 : Fin 1 → ℝ) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i) 0 :=
  nwCircle_isKKTPoint.exists_hasFDerivAt_nlpLocalValue nwCircle_licqAt
    (fun i hi ↦ absurd (mem_univ i) hi)
    (nwTwice (innerSL ℝ nwOne).contDiff _).1 (nwTwice (innerSL ℝ nwOne).contDiff _).2
    (fun i _ ↦ (nwCircle_contDiff i).contDiffAt.hasStrictFDerivAt_fderiv (by norm_num))
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).1)
    (fun i _ ↦ (nwTwice (nwCircle_contDiff i) _).2)
    (fun i hi ↦ absurd (Or.inl (mem_univ i)) hi)
    fun w _ hw ↦ by rw [nwCircle_hessian]; positivity

/-! Duality for `min x²` subject to `x - 1 ≥ 0` on `ℝ`: the solution `x̄ = 1` with `λ̄ = 2`,
and `L(x, 2) = x² - 2 (x - 1) = (x - 1)² + 1`. -/

/-- The constraint `x - 1` is concave (affine). -/
theorem pmC_concaveOn (i : Unit) : ConcaveOn ℝ univ (pmC i) :=
  ⟨convex_univ, fun a _ b _ s t _ _ hst ↦ le_of_eq (by
    simp only [pmC, smul_eq_mul]
    linear_combination (-1 : ℝ) * hst)⟩

/-- `L(·, λ)` is convex for `λ ≥ 0`. -/
theorem pm_convexOn (lam : Unit → ℝ) (hlam : ∀ i ∉ (∅ : Set Unit), 0 ≤ lam i) :
    ConvexOn ℝ univ (nlpLagrangian (fun x : ℝ ↦ x ^ 2) pmC lam) :=
  convexOn_nlpLagrangian (even_two.convexOn_pow) pmC_concaveOn fun i ↦ hlam i (notMem_empty i)

/-- `(1, 2)` is a KKT point. -/
theorem pm_isKKTPoint : IsKKTPoint ∅ (fun x : ℝ ↦ x ^ 2) pmC 1 fun _ ↦ 2 where
  mem_feasibleSet := ⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ ↦ by simp [pmC]⟩
  gradient_eq := by
    have h : gradient (fun x : ℝ ↦ x ^ 2) 1 = 2 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).hasGradientAt.gradient
    simp [h, pm_gradient_c]
  nonneg _ _ := by norm_num
  complementary _ := by simp [pmC]

/-- [NW, Theorem 12.12]: `λ̄ = 2` solves the dual problem, and `q(2) = f(1) = 1`. -/
example : nlpDual (fun x : ℝ ↦ x ^ 2) pmC (fun _ ↦ 2) = ((1 : ℝ) ^ 2 : ℝ) ∧
    ∀ lam' : Unit → ℝ, (∀ i ∉ (∅ : Set Unit), 0 ≤ lam' i) →
      nlpDual (fun x : ℝ ↦ x ^ 2) pmC lam' ≤ nlpDual (fun x : ℝ ↦ x ^ 2) pmC fun _ ↦ 2 :=
  pm_isKKTPoint.nlpDual_eq (pm_convexOn _ fun _ _ ↦ by norm_num)
    (differentiableAt_pow 2) fun _ _ ↦ differentiableAt_id.sub_const 1

/-- `(x - 1)² + 1` is strictly convex. -/
theorem strictConvexOn_sq_sub_one_add_one : StrictConvexOn ℝ univ fun x : ℝ ↦ (x - 1) ^ 2 + 1 := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have h := lt_of_le_of_ne (sq_nonneg (x - y)) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hxy)))
  nlinarith [mul_pos (mul_pos ha hb) h]

/-- `1` minimizes `(x - 1)² + 1`. -/
theorem isMinOn_sq_sub_one_add_one : IsMinOn (fun x : ℝ ↦ (x - 1) ^ 2 + 1) univ 1 :=
  isMinOn_iff.2 fun y _ ↦ by nlinarith [sq_nonneg (y - 1)]

/-- [NW, Theorem 12.13]: `L(·, 2) = (x - 1)² + 1` is strictly convex with minimizer `1`. -/
example : (1 : ℝ) = 1 ∧ (1 : ℝ) ^ 2 = nlpLagrangian (fun x : ℝ ↦ x ^ 2) pmC (fun _ ↦ 2) 1 := by
  have hL : nlpLagrangian (fun x : ℝ ↦ x ^ 2) pmC (fun _ ↦ 2) = fun x ↦ (x - 1) ^ 2 + 1 := by
    funext x
    simp [nlpLagrangian, pmC]
    ring
  refine pm_isKKTPoint.eq_of_isMinOn_nlpLagrangian (pm_convexOn _ fun _ _ ↦ by norm_num)
    (differentiableAt_pow 2) (fun _ _ ↦ differentiableAt_id.sub_const 1)
    (fun _ _ ↦ by norm_num) le_rfl ?_ ?_
  · rw [hL]; exact strictConvexOn_sq_sub_one_add_one
  · rw [hL]; exact isMinOn_sq_sub_one_add_one

/-- [NW, Theorem 12.14]: `(1, 2)` solves the Wolfe dual. -/
example : ((1 : ℝ), fun _ ↦ (2 : ℝ)) ∈ wolfeDualFeasibleSet ∅ (fun x : ℝ ↦ x ^ 2) pmC ∧
    IsMaxOn (fun p : ℝ × (Unit → ℝ) ↦ nlpLagrangian (fun x : ℝ ↦ x ^ 2) pmC p.2 p.1)
      (wolfeDualFeasibleSet ∅ (fun x : ℝ ↦ x ^ 2) pmC) (1, fun _ ↦ 2) :=
  pm_isKKTPoint.isMaxOn_wolfeDualFeasibleSet pm_convexOn (differentiableAt_pow 2)
    fun _ _ ↦ differentiableAt_id.sub_const 1

/-- The `ℓ₁` penalty function of `min x` subject to `x - 1 ≥ 0` ([NW, Example 17.2]) is
`x + μ |min (x - 1) 0|`. -/
theorem pm_l1Penalty (μ : ℝ) :
    l1Penalty ∅ (fun x : ℝ ↦ x) pmC μ = fun x ↦ x + μ * |min (x - 1) 0| := by
  funext x
  simp [l1Penalty, l1Infeasibility, constraintViolation, pmC]

/-- For `μ ≥ 1` it is at least `1` everywhere. -/
theorem one_le_pm_l1Penalty {μ : ℝ} (hμ : 1 ≤ μ) (x : ℝ) :
    1 ≤ l1Penalty ∅ (fun x : ℝ ↦ x) pmC μ x := by
  simp only [pm_l1Penalty]
  rcases le_total (x - 1) 0 with h | h
  · rw [min_eq_left h, abs_of_nonpos h]
    nlinarith
  · rw [min_eq_right h, abs_zero, mul_zero]
    linarith

/-- [NW, Example 17.2]: for `μ ≥ 1`, `1` is a stationary point of `φ₁(·; μ)`. -/
theorem pm_isDirStationaryAt_l1Penalty {μ : ℝ} (hμ : 1 ≤ μ) :
    IsDirStationaryAt (l1Penalty ∅ (fun x : ℝ ↦ x) pmC μ) 1 := by
  intro p ε hε
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h1 : l1Penalty ∅ (fun x : ℝ ↦ x) pmC μ 1 = 1 := by simp [pm_l1Penalty]
  rw [h1]
  have := one_le_pm_l1Penalty hμ (1 + t • p)
  nlinarith

/-- [NW, Theorem 17.4] with an inequality constraint ([NW, Example 17.2]): the stationary point `1`
of `φ₁(·; 2)` is a KKT point. -/
example : ∃ lam, IsKKTPoint ∅ (fun x : ℝ ↦ x) pmC 1 lam :=
  (pm_isDirStationaryAt_l1Penalty one_le_two).exists_isKKTPoint_l1Penalty
    ⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ ↦ by simp [pmC]⟩ differentiableAt_id
    (fun _ _ ↦ differentiableAt_id.sub_const 1) fun i hi ↦ absurd (Or.inr (by simp [pmC])) hi

/-- [NW, Theorem 17.4], infeasibility part, for [NW, Example 17.2]: `1` is stationary for
`φ₁(·; μ)` for all `μ > 1`, hence for the measure of infeasibility. -/
example : IsDirStationaryAt (l1Infeasibility ∅ pmC) 1 :=
  isDirStationaryAt_l1Infeasibility (μhat := 1) (fun _ hμ ↦ pm_isDirStationaryAt_l1Penalty hμ.le)
    differentiableAt_id

/-- `1` is a KKT point of `min x` subject to `x - 1 ≥ 0` with `λ = 1`. -/
theorem pm_isKKTPoint_id : IsKKTPoint ∅ (fun x : ℝ ↦ x) pmC 1 fun _ ↦ 1 where
  mem_feasibleSet := ⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ ↦ by simp [pmC]⟩
  gradient_eq := by simp [pm_gradient_id, pm_gradient_c]
  nonneg _ _ := by norm_num
  complementary _ := by simp [pmC]

/-- The constraint `x - 1 ≥ 0` is active at `1`. -/
theorem pm_mem_activeSet (i : Unit) : i ∈ activeSet ∅ pmC 1 :=
  Or.inr (by simp [pmC])

/-- A `C²` function on `ℝ` is twice differentiable in the sense of the second-order theorems. -/
theorem pmTwice {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) ∧ DifferentiableAt ℝ (fderiv ℝ g) x :=
  ⟨.of_forall fun y ↦ hg.differentiable (by norm_num) y,
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x⟩

/-- The constraint is smooth. -/
theorem pmC_contDiff (i : Unit) : ContDiff ℝ 2 (pmC i) :=
  contDiff_id.sub contDiff_const

/-- Lagrange multipliers as sensitivities ([NW, Section 12.8]) with an active inequality: the
local optimal value of `min x` subject to `x - 1 ≥ u` is `1 + u`, with derivative `λ = 1`. -/
example : ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, nlpLocalValue ∅ (fun x : ℝ ↦ x) pmC 1 r 0 = 1 ∧
    HasFDerivAt (nlpLocalValue ∅ (fun x : ℝ ↦ x) pmC 1 r)
      (∑ i, (fun _ ↦ 1 : Unit → ℝ) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) i) 0 :=
  pm_isKKTPoint_id.exists_hasFDerivAt_nlpLocalValue
    ((linearIndependent_subsingleton_index_iff _).2 fun i ↦ by
      rw [pm_gradient_c]; exact one_ne_zero)
    (fun _ _ _ ↦ one_pos) (pmTwice contDiff_id 1).1 (pmTwice contDiff_id 1).2
    (fun i _ ↦ (pmC_contDiff i).contDiffAt.hasStrictFDerivAt_fderiv (by norm_num))
    (fun i _ ↦ (pmTwice (pmC_contDiff i) 1).1) (fun i _ ↦ (pmTwice (pmC_contDiff i) 1).2)
    (fun i hi ↦ absurd (pm_mem_activeSet i) hi)
    fun w hw hw0 ↦ absurd (by
      simpa [pm_gradient_c] using hw.2 () (notMem_empty _) (by simp [pmC]) one_pos) hw0

/-- [NW, Theorem 17.3], first part, strict form: the strict local solution `(-1, -1)` is a strict
local minimizer of `φ₁(·; 1)`. -/
example : ∀ᶠ y in 𝓝[≠] (-nwOne), l1Penalty univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle 1 (-nwOne) <
    l1Penalty univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle 1 y :=
  nwCircle_isKKTPoint.eventually_lt_l1Penalty_of_licqAt nwCircle_eventually_lt nwCircle_licqAt
    (fun _ ↦ by norm_num)
    (((innerSL ℝ nwOne).contDiff (n := 2)).contDiffAt.hasStrictFDerivAt_fderiv (by norm_num))
    (fun i _ ↦ (nwCircle_contDiff i).contDiffAt.hasStrictFDerivAt_fderiv (by norm_num))
    fun i hi ↦ absurd (Or.inl (mem_univ i)) hi

/-! [NW, Theorem 17.5] without LICQ: `min x₁² - x₂²` subject to `x₂² = 0` on `ℝ²` at `0`, where the
constraint gradient vanishes; the second-order sufficient conditions hold exactly for `λ < -1`. -/

/-- The objective `x₁² - x₂²`. -/
def alF : ℝ² → ℝ := fun y ↦ p₀ y ^ 2 - p₁ y ^ 2

/-- The constraint `x₂² = 0`. -/
def alC : Unit → ℝ² → ℝ := fun _ y ↦ p₁ y ^ 2

theorem alF_contDiff : ContDiff ℝ 2 alF := (p₀.contDiff.pow 2).sub (p₁.contDiff.pow 2)

theorem alC_contDiff (i : Unit) : ContDiff ℝ 2 (alC i) := p₁.contDiff.pow 2

/-- `y ↦ (p y)²` has derivative `0` at `0`. -/
theorem hasFDerivAt_sq_proj_zero (p : StrongDual ℝ ℝ²) :
    HasFDerivAt (fun y ↦ p y ^ 2) (0 : StrongDual ℝ ℝ²) 0 := by
  simpa using (p.hasFDerivAt (x := 0)).pow 2

theorem gradient_alF : gradient alF 0 = 0 := by
  have h := (hasFDerivAt_sq_proj_zero p₀).sub (hasFDerivAt_sq_proj_zero p₁)
  rw [sub_zero] at h
  exact (hasGradientAt_iff_hasFDerivAt.2 (by rw [map_zero]; exact h)).gradient

theorem gradient_alC (i : Unit) : gradient (alC i) 0 = 0 :=
  (hasGradientAt_iff_hasFDerivAt.2 (by rw [map_zero]; exact hasFDerivAt_sq_proj_zero p₁)).gradient

/-- LICQ fails at `0`. -/
theorem alC_not_licqAt : ¬ LICQAt univ alC 0 := fun h ↦
  h.ne_zero ⟨(), Or.inl (mem_univ _)⟩ (gradient_alC ())

/-- `0` is a KKT point with `λ = -2` (and with every other multiplier). -/
theorem al_isKKTPoint : IsKKTPoint univ alF alC 0 fun _ ↦ -2 where
  mem_feasibleSet := ⟨fun _ _ ↦ by simp [alC], fun i hi ↦ absurd (mem_univ i) hi⟩
  gradient_eq := by simp [gradient_alF, gradient_alC]
  nonneg i hi := absurd (mem_univ i) hi
  complementary i := by simp [alC]

/-- The Hessian of `L(·, -2) = ‖·‖²` is `2` times the identity. -/
theorem al_hessian (w : ℝ²) :
    fderiv ℝ (fderiv ℝ (nlpLagrangian alF alC fun _ ↦ -2)) 0 w w = 2 * ‖w‖ ^ 2 := by
  have hL : nlpLagrangian alF alC (fun _ ↦ -2) = fun y ↦ ‖y‖ ^ 2 := by
    funext y
    simp [nlpLagrangian, alF, alC, norm_sq_eq_p]
    ring
  have hD : fderiv ℝ (fun y : ℝ² ↦ ‖y‖ ^ 2) = fun y ↦ (2 : ℕ) • innerSL ℝ y :=
    funext fun y ↦ (hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv
  have h2 : HasFDerivAt (fun y : ℝ² ↦ (2 : ℕ) • innerSL ℝ y) ((2 : ℕ) • innerSL ℝ) 0 :=
    (innerSL ℝ).hasFDerivAt.const_smul (2 : ℕ)
  rw [hL, hD, h2.fderiv]
  simp
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

/-- [NW, Theorem 17.5] without LICQ: with `λ = -2`, `L_A(y, -2; μ) = ‖y‖² + (μ / 2) y₂⁴` grows
quadratically at `0`. (With `λ = 0` no `μ` works:
`ConvexAnalysis.not_isLocalMin_augmentedLagrangian_neg_sq`.) -/
example : ∃ μbar, ∃ σ > 0, ∀ μ ≥ μbar, ∀ᶠ y in 𝓝 (0 : ℝ²),
    augmentedLagrangian alF alC (fun _ ↦ -2) μ 0 + σ * ‖y - 0‖ ^ 2 ≤
      augmentedLagrangian alF alC (fun _ ↦ -2) μ y :=
  al_isKKTPoint.exists_forall_add_sq_le_augmentedLagrangian (nwTwice alF_contDiff 0).1
    (nwTwice alF_contDiff 0).2 (fun i ↦ (alC_contDiff i).differentiable (by norm_num) _)
    (fun i _ ↦ (nwTwice (alC_contDiff i) 0).1) (fun i _ ↦ (nwTwice (alC_contDiff i) 0).2)
    fun w _ hw ↦ by rw [al_hessian]; positivity

/-! The method of multipliers for `min x²` subject to `x - 1 = 0` with `μ k = k + 1` and
`λ 0 = 0`: the exact minimizers of `L_A(·, λ k; μ k)` and the multiplier updates. -/

/-- The gradient of `x²` on `ℝ` is `2 x`. -/
theorem sq_gradient (x : ℝ) : gradient (fun x : ℝ ↦ x ^ 2) x = 2 * x := by
  simpa using (hasDerivAt_pow 2 x).hasGradientAt.gradient

/-- The multiplier estimates `λ 0 = 0`, `λ (k + 1) = λ k - μ k (x k - 1)`, in closed form
`λ (k + 1) = (2 λ k + 2 μ k) / (2 + μ k)`. -/
def momLam : ℕ → ℝ
  | 0 => 0
  | k + 1 => (2 * momLam k + 2 * pmμ k) / (2 + pmμ k)

/-- The exact minimizers `x k = (λ k + μ k) / (2 + μ k)` of `L_A(·, λ k; μ k)`. -/
def momX (k : ℕ) : ℝ := (momLam k + pmμ k) / (2 + pmμ k)

theorem momLam_mem (k : ℕ) : 0 ≤ momLam k ∧ momLam k ≤ 2 := by
  induction k with
  | zero => simp [momLam]
  | succ k ih =>
    have hk := pmμ_pos k
    simp only [momLam]
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith

/-- The multiplier update of the method of multipliers produces `λ (k + 1)`. -/
theorem momLam_update (k : ℕ) :
    multiplierUpdate pmC (fun _ ↦ momLam k) (pmμ k) (momX k) = fun _ ↦ momLam (k + 1) := by
  funext i
  have hk := pmμ_pos k
  simp only [multiplierUpdate, pmC, momX, momLam]
  field_simp
  ring

/-- `x k` is stationary for `L_A(·, λ k; μ k)`. -/
theorem mom_gradient_eq_zero (k : ℕ) :
    gradient (augmentedLagrangian (fun x : ℝ ↦ x ^ 2) pmC (fun _ ↦ momLam k) (pmμ k)) (momX k) =
      0 := by
  rw [gradient_augmentedLagrangian (c := pmC) (differentiableAt_pow 2)
    fun _ ↦ differentiableAt_id.sub_const 1, momLam_update]
  have hk := pmμ_pos k
  simp only [sq_gradient, pm_gradient_c, Finset.univ_unique, Finset.sum_singleton, smul_eq_mul,
    mul_one, momX, momLam]
  field_simp
  ring

theorem momX_tendsto : Tendsto momX atTop (𝓝 1) := by
  have h1 : Tendsto (fun k ↦ 2 + pmμ k) atTop atTop := tendsto_atTop_add_const_left _ 2 pmμ_tendsto
  have h2 : Tendsto (fun k ↦ momX k - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using h1.inv_tendsto_atTop.const_mul 2)
    have hk := pmμ_pos k
    have := momLam_mem k
    have he : momX k - 1 = (momLam k - 2) * (2 + pmμ k)⁻¹ := by
      simp only [momX]; field_simp; ring
    rw [Real.norm_eq_abs, he, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < 2 + pmμ k)]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  simpa using h2.add_const 1

/-- The method of multipliers ([NW, Framework 17.3]) for `min x²` subject to `x = 1` with
`μ k = k + 1`, `λ 0 = 0` and the exact minimizers `x k` of `L_A(·, λ k; μ k)`: the updates
`λ (k + 1) = λ k - μ k c (x k)` are genuine (`λ 1 = 1`, `λ 2 = 3/2`, …) and converge to the
multiplier `2`. -/
example : (∀ k, multiplierUpdate pmC (fun _ ↦ momLam k) (pmμ k) (momX k) =
      fun _ ↦ momLam (k + 1)) ∧
    ∃ lam, IsKKTPoint univ (fun x : ℝ ↦ x ^ 2) pmC 1 lam ∧
      Tendsto (fun k ↦ multiplierUpdate pmC (fun _ ↦ momLam k) (pmμ k) (momX k)) atTop
        (𝓝 lam) :=
  ⟨momLam_update, exists_isKKTPoint_of_tendsto_augmentedLagrangian (lamk := fun k _ ↦ momLam k)
    pmμ_tendsto ⟨2, .of_forall fun k _ ↦ abs_le.2 ⟨by linarith [(momLam_mem k).1],
      (momLam_mem k).2⟩⟩ momX_tendsto
    (.of_forall fun _ ↦ differentiableAt_pow 2)
    (fun _ ↦ .of_forall fun _ ↦ differentiableAt_id.sub_const 1)
    (by
      rw [show gradient (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x from funext sq_gradient]
      exact (continuous_const.mul continuous_id).continuousAt)
    (fun i ↦ by rw [pm_gradient_c]; exact continuousAt_const)
    (tendsto_const_nhds.congr fun k ↦ (mom_gradient_eq_zero k).symm) pm_linearIndependent⟩

/-! [NW, Theorem 12.13] without LICQ: `min x²` subject to the constraint `x - 1 ≥ 0` stated twice.
The KKT multipliers at `1` are the `λ ≥ 0` with `λ₁ + λ₂ = 2`, and every such `λ` gives
`L(x, λ) = (x - 1)² + 1`. -/

/-- The constraint `x - 1 ≥ 0`, twice. -/
def dupC : Bool → ℝ → ℝ := fun _ x ↦ x - 1

/-- `(1, (1, 1))` is a KKT point. -/
theorem dup_isKKTPoint : IsKKTPoint ∅ (fun x : ℝ ↦ x ^ 2) dupC 1 fun _ ↦ 1 where
  mem_feasibleSet := ⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ ↦ by simp [dupC]⟩
  gradient_eq := by
    have h : ∀ b, gradient (dupC b) 1 = 1 := fun _ ↦ congrFun (pm_gradient_c ()) 1
    simp [sq_gradient, h]
  nonneg _ _ := by norm_num
  complementary _ := by simp [dupC]

/-- `L(x, λ) = (x - 1)² + 1` whenever `λ₁ + λ₂ = 2`. -/
theorem dup_nlpLagrangian (lam : Bool → ℝ) (hlam : lam true + lam false = 2) :
    nlpLagrangian (fun x : ℝ ↦ x ^ 2) dupC lam = fun x ↦ (x - 1) ^ 2 + 1 := by
  funext x
  simp only [nlpLagrangian, dupC, Fintype.sum_bool]
  linear_combination (-(x - 1)) * hlam

/-- The dual solution `λ̂ = (2, 0)`, different from `λ̄ = (1, 1)`. -/
def dupLamHat : Bool → ℝ := fun b ↦ if b then 2 else 0

/-- [NW, Theorem 12.13] with `λ̄ = (1, 1)`, `λ̂ = (2, 0)` and LICQ failing. -/
example : (1 : ℝ) = 1 ∧ (1 : ℝ) ^ 2 = nlpLagrangian (fun x : ℝ ↦ x ^ 2) dupC dupLamHat 1 := by
  have h1 := dup_nlpLagrangian (fun _ ↦ 1) (by norm_num)
  have h2 := dup_nlpLagrangian dupLamHat (by norm_num [dupLamHat])
  refine dup_isKKTPoint.eq_of_isMinOn_nlpLagrangian
    (by rw [h1]; exact strictConvexOn_sq_sub_one_add_one.convexOn) (differentiableAt_pow 2)
    (fun _ _ ↦ differentiableAt_id.sub_const 1) (fun b _ ↦ by cases b <;> norm_num [dupLamHat])
    (le_of_eq (by unfold nlpDual; rw [h1, h2])) ?_ ?_
  · rw [h2]; exact strictConvexOn_sq_sub_one_add_one
  · rw [h2]; exact isMinOn_sq_sub_one_add_one

/-- [NW, Theorem 12.13], uniqueness: every feasible `y` with `y² ≤ 1` is `1`. -/
example (y : ℝ) (hy : y ∈ feasibleSet ∅ dupC) (hfy : y ^ 2 ≤ 1 ^ 2) : y = 1 := by
  have h1 := dup_nlpLagrangian (fun _ ↦ 1) (by norm_num)
  have h2 := dup_nlpLagrangian dupLamHat (by norm_num [dupLamHat])
  refine dup_isKKTPoint.eq_of_le_of_isMinOn_nlpLagrangian (xhat := 1) (lamhat := dupLamHat)
    (by rw [h1]; exact strictConvexOn_sq_sub_one_add_one.convexOn) (differentiableAt_pow 2)
    (fun _ _ ↦ differentiableAt_id.sub_const 1) (fun b _ ↦ by cases b <;> norm_num [dupLamHat])
    (le_of_eq (by unfold nlpDual; rw [h1, h2])) ?_ ?_ hy hfy
  · rw [h2]; exact strictConvexOn_sq_sub_one_add_one
  · rw [h2]; exact isMinOn_sq_sub_one_add_one

/-- [NW, Theorem 12.13], general form, from a feasible point and a dual value without a KKT
point: `f 1 = 1 ≤ q (2, 0)` since `L(·, (2, 0)) ≥ 1`. -/
example : (1 : ℝ) = 1 ∧ (1 : ℝ) ^ 2 = nlpLagrangian (fun x : ℝ ↦ x ^ 2) dupC dupLamHat 1 := by
  have h2 := dup_nlpLagrangian dupLamHat (by norm_num [dupLamHat])
  refine eq_of_isMinOn_nlpLagrangian (f := fun x : ℝ ↦ x ^ 2) (lamhat := dupLamHat) (xhat := 1)
    dup_isKKTPoint.mem_feasibleSet
    (fun b _ ↦ by cases b <;> norm_num [dupLamHat]) ?_ ?_ ?_
  · unfold nlpDual
    rw [h2]
    exact le_iInf fun y ↦ EReal.coe_le_coe_iff.2 (by
      show (1 : ℝ) ^ 2 ≤ (y - 1) ^ 2 + 1
      nlinarith [sq_nonneg (y - 1)])
  · rw [h2]; exact strictConvexOn_sq_sub_one_add_one
  · rw [h2]; exact isMinOn_sq_sub_one_add_one

/-- [NW, Theorem 12.14] with LICQ failing: `(1, (1, 1))` solves the Wolfe dual. -/
example : ((1 : ℝ), fun _ ↦ (1 : ℝ)) ∈ wolfeDualFeasibleSet ∅ (fun x : ℝ ↦ x ^ 2) dupC ∧
    IsMaxOn (fun p : ℝ × (Bool → ℝ) ↦ nlpLagrangian (fun x : ℝ ↦ x ^ 2) dupC p.2 p.1)
      (wolfeDualFeasibleSet ∅ (fun x : ℝ ↦ x ^ 2) dupC) (1, fun _ ↦ 1) :=
  dup_isKKTPoint.isMaxOn_wolfeDualFeasibleSet
    (fun _ h ↦ convexOn_nlpLagrangian even_two.convexOn_pow (fun _ ↦ pmC_concaveOn ())
      fun i ↦ h i (notMem_empty i))
    (differentiableAt_pow 2) fun _ _ ↦ differentiableAt_id.sub_const 1

end PenaltyMethods

section SQP

open scoped InnerProductSpace Topology
open Metric Asymptotics

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The circle constraint of [NW, Example 12.1] has the gradient `2 y`. -/
theorem nwCircle_hasGradientAt (i : Fin 1) (y : ℝ²) :
    HasGradientAt (nwCircle i) ((2 : ℝ) • y) y := by
  have hdual : InnerProductSpace.toDual ℝ ℝ² ((2 : ℝ) • y) = (2 : ℕ) • innerSL ℝ y := by
    ext z
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 2

/-- [NW, Theorem 18.4] for [NW, Example 12.1], `min x₁ + x₂` on the circle `‖x‖² = 2`, at
`(-1, -1)` with `λ = -1/2`: the local SQP method runs from every `(x₀, λ₀)` near
`((-1, -1), -1/2)` and converges quadratically (`∇f = (1, 1)`, `∇c = 2 x`, `∇²c = 2 I`, the
Hessians are constant). -/
example := nwCircle_isKKTPoint.sqp_quadratic nwCircle_licqAt
  (fun w _ hw ↦ by rw [nwCircle_hessian]; positivity) one_pos
  (f' := fun _ ↦ nwOne) (Hf := fun _ ↦ 0) (c' := fun _ y ↦ (2 : ℝ) • y)
  (Hc := fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ²) (L := 0)
  (fun x _ ↦ hasGradientAt_of_forall_eq_inner_add (b := 0) (fun _ ↦ (add_zero _).symm) x)
  (fun x _ ↦ hasFDerivAt_const _ _) (fun i x _ ↦ nwCircle_hasGradientAt i x)
  (fun i x _ ↦ (hasFDerivAt_id x).const_smul (2 : ℝ))
  (fun x _ y _ ↦ by simp) (fun i x _ y _ ↦ by simp)

/-- An SQP step for [NW, Example 12.1] at the infeasible point `x = (-2, -2)` with `λ = -1/2`
(so `∇²ₓₓL = I`): `p = (3/4) (1, 1)` with the new multiplier `-7/16` solves (18.9). -/
theorem nwCircle_sqpStep :
    kktMatrix (ContinuousLinearMap.id ℝ ℝ²) (fun _ : Fin 1 ↦ (2 : ℝ) • ((-2 : ℝ) • nwOne))
      ((3 / 4 : ℝ) • nwOne, fun _ ↦ -7 / 16) =
      (-nwOne, fun i ↦ -nwCircle i ((-2 : ℝ) • nwOne)) := by
  rw [kktMatrix_apply]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only [ContinuousLinearMap.id_apply, Finset.univ_unique, Finset.sum_singleton, smul_smul]
    module
  · simp only [nwCircle, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, mul_pow, norm_nwOne_sq, RCLike.conj_to_real, Real.norm_eq_abs]
    norm_num

/-- [NW, Theorem 18.2] for this step: `φ₁(·; 1)` has the directional derivative
`⟪∇f, p⟫ - ‖c‖₁` along `p`. -/
example : HasDerivAt (fun t : ℝ ↦ l1Penalty univ (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle 1
      ((-2 : ℝ) • nwOne + t • ((3 / 4 : ℝ) • nwOne)))
      (⟪nwOne, (3 / 4 : ℝ) • nwOne⟫_ℝ - 1 * ∑ i, |nwCircle i ((-2 : ℝ) • nwOne)|) 0 :=
  (sqp_hasDerivAt_l1Penalty
    (hasGradientAt_of_forall_eq_inner_add (b := 0) (fun _ ↦ (add_zero _).symm) _)
    (fun i ↦ nwCircle_hasGradientAt i _) nwCircle_sqpStep).1

/-- [NW, Theorem 18.2] for this step: the derivative `3/2 - 6` is negative, since `B = I` is
positive definite and `μ = 1 ≥ 7/16`. -/
example :
    ⟪nwOne, (3 / 4 : ℝ) • nwOne⟫_ℝ - 1 * ∑ i, |nwCircle i ((-2 : ℝ) • nwOne)| < 0 := by
  refine inner_sub_mul_sum_abs_neg_of_kktMatrix nwCircle_sqpStep
    (fun w hw ↦ by simpa using pow_pos (norm_pos_iff.2 hw) 2) ?_ ?_
  · intro h
    have := congrArg (‖·‖ ^ 2) h
    simp [norm_smul, mul_pow, norm_nwOne_sq] at this
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro
    norm_num

/-- [NW, (18.7)–(18.9)] for this step: `p` minimizes the model `⟪∇f, p⟫ + ‖p‖² / 2` subject to the
linearized constraint. -/
example : IsMinOn (quadraticModel 0 nwOne (ContinuousLinearMap.id ℝ ℝ²))
    {p | ∀ i : Fin 1, ⟪(2 : ℝ) • ((-2 : ℝ) • nwOne), p⟫_ℝ + nwCircle i ((-2 : ℝ) • nwOne) = 0}
    ((3 / 4 : ℝ) • nwOne) :=
  isMinOn_quadraticModel_of_kktMatrix (fun _ _ ↦ rfl)
    (fun w _ ↦ by simp) nwCircle_sqpStep

/-- `e₀ = (1, 0)`. -/
def pdmE0 : ℝ² := EuclideanSpace.single 0 1

/-- `e₁ = (0, 1)`. -/
def pdmE1 : ℝ² := EuclideanSpace.single 1 1

/-- `⟪e₀, e₀⟫ = 1`. -/
theorem inner_pdmE0_pdmE0 : ⟪pdmE0, pdmE0⟫_ℝ = 1 := by simp [pdmE0]

/-- `⟪e₀, e₁⟫ = 0`. -/
theorem inner_pdmE0_pdmE1 : ⟪pdmE0, pdmE1⟫_ℝ = 0 := by
  simp [pdmE0, pdmE1, EuclideanSpace.inner_single_left]

/-- `⟪e₁, e₀⟫ = 0`. -/
theorem inner_pdmE1_pdmE0 : ⟪pdmE1, pdmE0⟫_ℝ = 0 := by
  simp [pdmE0, pdmE1, EuclideanSpace.inner_single_left]

/-- `⟪e₁, e₁⟫ = 1`. -/
theorem inner_pdmE1_pdmE1 : ⟪pdmE1, pdmE1⟫_ℝ = 1 := by simp [pdmE1]

/-- `‖e₀‖ = 1`. -/
theorem norm_pdmE0 : ‖pdmE0‖ = 1 := by simp [pdmE0]

/-- `‖e₁‖ = 1`. -/
theorem norm_pdmE1 : ‖pdmE1‖ = 1 := by simp [pdmE1]

/-- The second coordinates `y k = 1 / (k + 1)!` of the iterates. -/
noncomputable def pdmY (k : ℕ) : ℝ := ((k + 1).factorial : ℝ)⁻¹

/-- `y k > 0`. -/
theorem pdmY_pos (k : ℕ) : 0 < pdmY k := by
  unfold pdmY
  positivity

/-- `y (k + 1) = y k / (k + 2)`. -/
theorem pdmY_succ (k : ℕ) : pdmY (k + 1) = pdmY k / (k + 2) := by
  simp only [pdmY, Nat.factorial_succ (k + 1)]
  push_cast
  field_simp
  ring

/-- `y k → 0`. -/
theorem tendsto_pdmY : Tendsto pdmY atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (pdmY_pos k).le) (fun k ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [pdmY, one_div]
  refine inv_anti₀ (by positivity) ?_
  exact_mod_cast Nat.self_le_factorial (k + 1)

/-- The iterates `x k = (0, 1 / (k + 1)!)`. -/
noncomputable def pdmX (k : ℕ) : ℝ² := pdmY k • pdmE1

/-- `x k → 0`. -/
theorem tendsto_pdmX : Tendsto pdmX atTop (𝓝 0) := by
  have := tendsto_pdmY.smul_const pdmE1
  rw [zero_smul] at this
  exact this

/-- The multipliers, `λ (k + 1) = y (k + 1) - y k`. -/
noncomputable def pdmLam (k : ℕ) : Unit → ℝ := fun _ ↦ pdmY k - pdmY (k - 1)

/-- The quasi-Newton matrices `B k = [[1, 1], [1, 1 + 1/(k + 1)]]`. -/
noncomputable def pdmB (k : ℕ) : ℝ² →L[ℝ] ℝ² :=
  ContinuousLinearMap.id ℝ ℝ² + (innerSL ℝ pdmE1).smulRight pdmE0 +
    (innerSL ℝ pdmE0).smulRight pdmE1 + ((k : ℝ) + 1)⁻¹ • (innerSL ℝ pdmE1).smulRight pdmE1

/-- `B k (t e₁) = (1 + 1/(k + 1)) t e₁ + t e₀`. -/
theorem pdmB_smul_pdmE1 (k : ℕ) (t : ℝ) :
    pdmB k (t • pdmE1) = ((1 + ((k : ℝ) + 1)⁻¹) * t) • pdmE1 + t • pdmE0 := by
  simp only [pdmB, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_apply,
    inner_smul_right, inner_pdmE1_pdmE1, inner_pdmE0_pdmE1]
  module

/-- `(B k - I) (t e₁) = t e₀ + t / (k + 1) e₁`. -/
theorem pdmB_sub_id_smul_pdmE1 (k : ℕ) (t : ℝ) :
    (pdmB k - ContinuousLinearMap.id ℝ ℝ²) (t • pdmE1) =
      t • pdmE0 + (((k : ℝ) + 1)⁻¹ * t) • pdmE1 := by
  rw [sub_apply, pdmB_smul_pdmE1, ContinuousLinearMap.id_apply]
  module

/-- The steps `s k = (y (k + 1) - y k) e₁`. -/
theorem pdmX_succ_sub (k : ℕ) : pdmX (k + 1) - pdmX k = (pdmY (k + 1) - pdmY k) • pdmE1 := by
  simp [pdmX, sub_smul]

/-- The steps are nonzero: the iterates never reach the solution. -/
theorem pdmY_succ_sub_ne_zero (k : ℕ) : pdmY (k + 1) - pdmY k ≠ 0 := by
  have : pdmY (k + 1) < pdmY k := by
    rw [pdmY_succ]
    exact div_lt_self (pdmY_pos k) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  linarith

/-- The run solves (18.9) for `min ‖y‖² / 2` subject to `⟪e₀, y⟫ = 0` with `B k`. -/
theorem pdm_step (k : ℕ) :
    kktMatrix (pdmB k) (fun _ : Unit ↦ pdmE0) (pdmX (k + 1) - pdmX k, pdmLam (k + 1)) =
      (-pdmX k, fun _ ↦ -⟪pdmE0, pdmX k⟫_ℝ) := by
  have hy : (1 + ((k : ℝ) + 1)⁻¹) * (pdmY (k + 1) - pdmY k) = -pdmY k := by
    rw [pdmY_succ]
    field_simp
    ring
  rw [kktMatrix_apply, pdmX_succ_sub, pdmB_smul_pdmE1, hy]
  refine Prod.ext ?_ (funext fun _ ↦ ?_)
  · simp only [Finset.univ_unique, Finset.sum_singleton, pdmLam, pdmX, add_tsub_cancel_right]
    module
  · simp [pdmX, inner_smul_right, inner_pdmE0_pdmE1]

/-- The KKT matrix `[[I, -e₀], [e₀ᵀ, 0]]` at the solution is invertible (LICQ and `∇²ₓₓL⋆ = I`). -/
theorem pdm_isInvertible :
    (kktMatrix (ContinuousLinearMap.id ℝ ℝ²) fun _ : Unit ↦ pdmE0).IsInvertible :=
  isInvertible_kktMatrix (linearIndependent_unique_iff.2 (by
      rw [← norm_ne_zero_iff, norm_pdmE0]
      exact one_ne_zero))
    fun w _ hw ↦ by simpa using pow_pos (norm_pos_iff.2 hw) 2

/-- The projected Dennis–Moré condition (18.63) holds: `‖P k (B k - I) s k‖ ≤ ‖s k‖ / (k + 1)`. -/
theorem pdm_projected :
    (fun k ↦ nullSpaceProj (fun _ : Unit ↦ pdmE0)
      ((pdmB k - ContinuousLinearMap.id ℝ ℝ²) (pdmX (k + 1) - pdmX k)))
      =o[atTop] fun k ↦ pdmX (k + 1) - pdmX k := by
  rw [isLittleO_iff]
  intro ε hε
  have hδ : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  filter_upwards [hδ.eventually (gt_mem_nhds hε)] with k hk
  rw [pdmX_succ_sub, pdmB_sub_id_smul_pdmE1]
  refine (norm_nullSpaceProj_apply_le_sub _ (fun _ ↦ pdmY (k + 1) - pdmY k)).trans ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, add_sub_cancel_left, norm_smul,
    norm_pdmE1, mul_one, Real.norm_eq_abs, abs_mul]
  rw [abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
  exact mul_le_mul_of_nonneg_right hk.le (abs_nonneg _)

/-- The unprojected Dennis–Moré condition fails: `‖(B k - I) s k‖ ≥ ‖s k‖`. -/
theorem pdm_not_isLittleO :
    ¬ (fun k ↦ (pdmB k - ContinuousLinearMap.id ℝ ℝ²) (pdmX (k + 1) - pdmX k))
      =o[atTop] fun k ↦ pdmX (k + 1) - pdmX k := by
  intro h
  obtain ⟨k, hk⟩ := (h.def (by norm_num : (0 : ℝ) < 1 / 2)).exists
  rw [pdmX_succ_sub, pdmB_sub_id_smul_pdmE1] at hk
  have h1 := abs_real_inner_le_norm pdmE0
    ((pdmY (k + 1) - pdmY k) • pdmE0 + (((k : ℝ) + 1)⁻¹ * (pdmY (k + 1) - pdmY k)) • pdmE1)
  simp only [inner_add_right, inner_smul_right, inner_pdmE0_pdmE0, inner_pdmE0_pdmE1, mul_zero,
    add_zero, mul_one, norm_pdmE0, one_mul] at h1
  rw [norm_smul, norm_pdmE1, mul_one, Real.norm_eq_abs] at hk
  have := abs_pos.2 (pdmY_succ_sub_ne_zero k)
  linarith

/-- [NW, Theorem 18.5] for a quasi-Newton SQP run on `ℝ²`: `min ‖y‖² / 2` subject to `y₁ = 0`
(`x⋆ = 0`, `λ⋆ = 0`, `∇²ₓₓL⋆ = I`) with `B k = [[1, 1], [1, 1 + 1/(k + 1)]]` from `x 0 = (0, 1)`.
The iterates `(0, 1/(k + 1)!)` never reach `0` (`pdmY_succ_sub_ne_zero`); the projected
Dennis–Moré condition (18.63) holds, so they converge superlinearly by the sufficiency direction,
while the unprojected condition `(B k - I) s k = o(s k)` fails (`pdm_not_isLittleO`). -/
example : (fun k ↦ pdmX (k + 1) - 0) =o[atTop] fun k ↦ pdmX k - 0 :=
  (sqp_isLittleO_sub_iff_nullSpaceProj (f' := fun y ↦ y) (c := fun _ y ↦ ⟪pdmE0, y⟫_ℝ)
    (c' := fun _ _ ↦ pdmE0) (lams := 0) (lam := pdmLam) (B := pdmB)
    (by
      convert hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ²) using 1
      funext y
      simp)
    (fun _ ↦ (innerSL ℝ pdmE0).hasFDerivAt) (fun _ ↦ continuousAt_const) (by simp)
    (fun _ ↦ by simp) tendsto_pdmX pdm_step
    pdm_isInvertible).2 pdm_projected

end SQP

/-! ### `MeritFunctions`, `LineSearchSQP` -/

section MeritFunctions

open Metric Topology
open scoped InnerProductSpace

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The point `(3/5, 4/5)` of the unit circle, another one than `±(1, 0)`. -/
noncomputable def maratosX : ℝ² := (3 / 5 : ℝ) • pdmE0 + (4 / 5 : ℝ) • pdmE1

/-- `(3/5, 4/5)` is a unit vector. -/
theorem norm_maratosX : ‖maratosX‖ = 1 := by
  have h : ‖maratosX‖ ^ 2 = 1 := by
    rw [maratosX, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_pdmE0_pdmE1,
      norm_smul, norm_smul, norm_pdmE0, norm_pdmE1]
    norm_num
  have := norm_nonneg maratosX
  nlinarith

/-- `⟪(1, 0), (3/5, 4/5)⟫ = 3/5`. -/
theorem inner_pdmE0_maratosX : ⟪pdmE0, maratosX⟫_ℝ = 3 / 5 := by
  rw [maratosX, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_pdmE0_pdmE0,
    inner_pdmE0_pdmE1]
  norm_num

/-- `(3/5, 4/5) ≠ ±(1, 0)`. -/
theorem maratosX_ne : maratosX ≠ pdmE0 ∧ maratosX ≠ -pdmE0 := by
  constructor <;> intro h <;> have h1 := inner_pdmE0_maratosX <;> rw [h] at h1
  · rw [inner_pdmE0_pdmE0] at h1
    norm_num at h1
  · rw [inner_neg_right, inner_pdmE0_pdmE0] at h1
    norm_num at h1

/-- **The Maratos effect** [NW, Example 15.4] on `ℝ²` at the feasible point `(3/5, 4/5)`: the
`ℓ₁` merit function with `μ = 2` increases along the SQP step. -/
example : maratosObjective pdmE0 maratosX + 2 * |maratosConstraint () maratosX| <
    maratosObjective pdmE0 (maratosX + maratosStep pdmE0 maratosX) +
      2 * |maratosConstraint () (maratosX + maratosStep pdmE0 maratosX)| :=
  maratos_merit_lt norm_pdmE0 norm_maratosX maratosX_ne.1 maratosX_ne.2 (h := fun t ↦ |t|)
    (fun t ↦ abs_nonneg t) abs_zero zero_le_two

/-- LICQ holds at the solution of the Maratos problem. -/
theorem maratos_licqAt : LICQAt univ maratosConstraint pdmE0 := by
  refine (linearIndependent_subsingleton_index_iff _).2 fun i h ↦ ?_
  have h1 := congrArg norm h
  simp only [(hasGradientAt_maratosConstraint _ pdmE0).gradient, norm_smul, norm_pdmE0] at h1
  norm_num at h1

/-- The second-order sufficient conditions hold at the solution of the Maratos problem: the Hessian
of the Lagrangian is the identity. -/
theorem maratos_hessian (w : ℝ²) :
    fderiv ℝ (fderiv ℝ (nlpLagrangian (maratosObjective pdmE0) maratosConstraint
      fun _ ↦ 3 / 2)) pdmE0 w w = ‖w‖ ^ 2 := by
  rw [fderiv_fderiv_nlpLagrangian_apply_eq (f' := fun y ↦ (4 : ℝ) • y - pdmE0)
    (c' := fun _ y ↦ (2 : ℝ) • y) (Hf := fun _ ↦ (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ²)
    (Hc := fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ²)
    (Filter.Eventually.of_forall fun y ↦ hasGradientAt_maratosObjective _ y)
    (fun i ↦ Filter.Eventually.of_forall fun y ↦ hasGradientAt_maratosConstraint i y)
    (((hasFDerivAt_id _).const_smul (4 : ℝ)).sub_const _)
    fun _ ↦ (hasFDerivAt_id _).const_smul (2 : ℝ)]
  simp only [Finset.univ_unique, Finset.sum_singleton, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  rw [← sub_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
  norm_num

/-- **The second-order correction removes the Maratos effect**: near the solution `(1, 0)` of
Example 15.4 with `λ⋆ = 3/2`, for `μ = 2` and `η = 1/4`, the corrected full SQP step with the exact
Hessian of the Lagrangian satisfies the sufficient decrease condition. -/
example := (isKKTPoint_maratos norm_pdmE0).exists_forall_l1Penalty_secondOrderCorrection_lt
  maratos_licqAt (fun w _ hw ↦ by rw [maratos_hessian]; positivity) (r := 1) (L := 2)
  (μ := 2) (η := 1 / 4) one_pos
  (f' := fun y ↦ (4 : ℝ) • y - pdmE0) (c' := fun _ y ↦ (2 : ℝ) • y)
  (Hf := fun _ ↦ (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ²)
  (Hc := fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ²)
  (fun y _ ↦ hasGradientAt_maratosObjective _ y)
  (((hasFDerivAt_id _).const_smul (4 : ℝ)).sub_const _)
  (fun i y _ ↦ hasGradientAt_maratosConstraint i y)
  (fun _ ↦ (hasFDerivAt_id _).const_smul (2 : ℝ))
  (fun _ y _ z _ ↦ by rw [← smul_sub, norm_smul]; norm_num)
  continuousAt_const (fun _ ↦ continuousAt_const) (by norm_num)
  (lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)).2 fun _ ↦ by
    norm_num) (by norm_num : (3 / 2 : ℝ) < 2))

/-- The correction of [NW, Section 18.3][NW] (the subproblem solved again with the constraint values
at `x + p`) for the same data. -/
example := exists_forall_l1Penalty_resolvedStep_lt (xs := pdmE0) (lams := fun _ : Unit ↦ 3 / 2)
  (r := 1) (L := 2) (μ := 2) (η := 1 / 4) one_pos
  (f' := fun y ↦ (4 : ℝ) • y - pdmE0) (c' := fun _ y ↦ (2 : ℝ) • y)
  (Hf := (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ²)
  (Hc := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ²)
  (fun y _ ↦ hasGradientAt_maratosObjective _ y)
  (((hasFDerivAt_id _).const_smul (4 : ℝ)).sub_const _)
  (fun i y _ ↦ hasGradientAt_maratosConstraint i y)
  (fun _ ↦ (hasFDerivAt_id _).const_smul (2 : ℝ))
  (fun _ y _ z _ ↦ by rw [← smul_sub, norm_smul]; norm_num)
  (by rw [Finset.univ_unique, Finset.sum_singleton]; module)
  (fun i ↦ (isKKTPoint_maratos norm_pdmE0).mem_feasibleSet.1 i (mem_univ i))
  (by simpa only [(hasGradientAt_maratosConstraint _ _).gradient] using
    maratos_licqAt.linearIndependent_univ)
  (fun w _ hw ↦ by
    have : ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ² - ∑ _i : Unit, (3 / 2 : ℝ) •
        (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ²) w = w := by
      simp only [Finset.univ_unique, Finset.sum_singleton, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply]
      module
    rw [this]
    exact real_inner_self_pos.2 hw)
  (by norm_num)
  (lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)).2 fun _ ↦ by
    norm_num) (by norm_num : (3 / 2 : ℝ) < 2))

/-- **Fletcher's augmented Lagrangian** for the Maratos problem has a strict local minimum with
quadratic growth at `(1, 0)`, for all large `μ`. -/
example := (isKKTPoint_maratos norm_pdmE0).exists_forall_add_sq_le_fletcherPenalty
  maratos_licqAt (fun w _ hw ↦ by rw [maratos_hessian]; positivity)
  (f' := fun y ↦ (4 : ℝ) • y - pdmE0) (c' := fun _ y ↦ (2 : ℝ) • y)
  (Filter.Eventually.of_forall fun y ↦ hasGradientAt_maratosObjective _ y)
  (fun i ↦ Filter.Eventually.of_forall fun y ↦ hasGradientAt_maratosConstraint i y)
  (((hasFDerivAt_id _).const_smul (4 : ℝ)).sub_const _)
  fun _ ↦ (hasFDerivAt_id _).const_smul (2 : ℝ)

/-- The affine constraint `y - 1` has the gradient `1`. -/
theorem hasGradientAt_sub_one (y : ℝ) : HasGradientAt (fun z : ℝ ↦ z - 1) 1 y :=
  hasGradientAt_of_forall_eq_inner_add (b := -1) (fun z ↦ by simp; ring) y

/-- `y² / 2` has the gradient `y`. -/
theorem hasGradientAt_sq_half (y : ℝ) : HasGradientAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_hasDerivAt]
  convert (hasDerivAt_pow 2 y).div_const 2 using 1
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Exact merit functions** [NW, Definition 15.1]: for `min y² / 2` subject to `y = 1` on `ℝ`,
with multiplier `1`, the `ℓ₁` and the `ℓ₂` functions are exact. -/
example : IsExactMeritFunction (fun y : ℝ ↦ y ^ 2 / 2) (feasibleSet univ fun _ : Unit ↦ (· - 1))
      (l1Penalty univ (fun y ↦ y ^ 2 / 2) fun _ : Unit ↦ (· - 1)) ∧
    IsExactMeritFunction (fun y : ℝ ↦ y ^ 2 / 2) (feasibleSet univ fun _ : Unit ↦ (· - 1))
      (l2Penalty (fun y ↦ y ^ 2 / 2) fun _ : Unit ↦ (· - 1)) := by
  have hf : ∀ x : ℝ, HasStrictFDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (fderiv ℝ (fun y ↦ y ^ 2 / 2) x) x :=
    fun x ↦ ContDiffAt.hasStrictFDerivAt_fderiv (n := 1) (by fun_prop) one_ne_zero
  have hc : ∀ (_ : Unit) (x : ℝ), HasStrictFDerivAt (fun y : ℝ ↦ y - 1) (fderiv ℝ (· - 1) x) x :=
    fun _ x ↦ ContDiffAt.hasStrictFDerivAt_fderiv (n := 1) (by fun_prop) one_ne_zero
  have key : ∀ x ∈ feasibleSet univ fun _ : Unit ↦ fun y : ℝ ↦ y - 1,
      LICQAt univ (fun _ : Unit ↦ fun y : ℝ ↦ y - 1) x ∧
        IsKKTPoint univ (fun y : ℝ ↦ y ^ 2 / 2) (fun _ : Unit ↦ fun y ↦ y - 1) x fun _ ↦ 1 := by
    intro x hx
    have hx1 : x - 1 = 0 := hx.1 () (mem_univ _)
    refine ⟨(linearIndependent_subsingleton_index_iff _).2 fun i ↦ ?_, hx, ?_,
      fun i hi ↦ absurd (mem_univ i) hi, fun _ ↦ by rw [hx1, mul_zero]⟩
    · rw [(hasGradientAt_sub_one x).gradient]
      exact one_ne_zero
    · simp only [(hasGradientAt_sq_half x).gradient, (hasGradientAt_sub_one x).gradient,
        Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, mul_one]
      linarith
  exact ⟨isExactMeritFunction_l1Penalty (M := 1)
      (fun x hx _ ↦ ⟨(key x hx).1, _, (key x hx).2, fun _ ↦ by simp⟩) (fun x _ ↦ hf x)
      (fun x _ i _ ↦ hc i x) fun x _ i _ ↦ (hc i x).continuousAt,
    isExactMeritFunction_l2Penalty (M := 1)
      (fun x hx _ ↦ ⟨(key x hx).1, _, (key x hx).2, by simp⟩) (fun x _ ↦ hf x)
      fun x _ i ↦ hc i x⟩

/-- The SQP step for `min y² / 2` subject to `y - 1 ≥ 0` with `B = 1/4` at `y`: `p = -4 y`, with
multiplier `0`, if `-3 y ≥ 1`, and otherwise `p = 1 - y` with multiplier `(3 y + 1) / 4`. -/
theorem halfSq_isSQPStep (y : ℝ) :
    IsSQPStep (∅ : Set Unit) y ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ y - 1)
      (fun _ ↦ 1) (max (-4 * y) (1 - y)) fun _ ↦ max 0 ((3 * y + 1) / 4) := by
  have hin : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by simp [mul_comm]
  rcases le_total (-4 * y) (1 - y) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    refine ⟨by simp, fun _ _ ↦ ?_, ?_, fun _ _ ↦ by linarith, fun _ ↦ ?_⟩
    · rw [hin]; linarith
    · simp only [Finset.univ_unique, Finset.sum_singleton, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    · rw [hin]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    refine ⟨by simp, fun _ _ ↦ ?_, ?_, fun _ _ ↦ le_rfl, fun _ ↦ zero_mul _⟩
    · rw [hin]; linarith
    · simp only [Finset.univ_unique, Finset.sum_singleton, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring

/-- **Global convergence of line search SQP** [NW, Theorem 18.3] for `min y² / 2` subject to
`y ≥ 1`, whose constraint is active at the solution `1` with multiplier `1`: from the infeasible
point `-2`, with `B k = 1/4`, `μ = 6`, `η = τ = 1/2`, the method runs, the line search rejects the
unit step at `-2` (it leads to `6`), and the iterates converge to `1` (every limit point is a KKT
point, and `x k`, `x k + p k` lie in `[-2, 6]`). -/
example : ∃ (x : ℕ → ℝ) (α : ℕ → ℝ), x 0 = -2 ∧ α 0 < 1 ∧
    IsLineSearchSQPRun (∅ : Set Unit) (fun y ↦ y ^ 2 / 2) (fun y ↦ y) (fun _ y ↦ y - 1)
      (fun _ _ ↦ 1) (1 / 2) (1 / 2) 6 (fun _ ↦ (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x
      (fun k ↦ max (-4 * x k) (1 - x k)) (fun k _ ↦ max 0 ((3 * x k + 1) / 4)) α ∧
    Tendsto x atTop (𝓝 1) := by
  have hBv : ∀ v : ℝ, ⟪((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v, v⟫_ℝ = v ^ 2 / 4 := fun v ↦ by
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  -- the steps from `[-2, 6]` stay in `[-2, 6]`
  have hstay : ∀ y ∈ Icc (-2 : ℝ) 6, y + max (-4 * y) (1 - y) ∈ Icc (-2 : ℝ) 6 := fun y hy ↦ by
    rcases max_cases (-4 * y) (1 - y) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
      constructor <;> linarith [hy.1, hy.2]
  have hl : ∀ y ∈ Icc (-2 : ℝ) 6, ‖(fun _ ↦ max 0 ((3 * y + 1) / 4) : Unit → ℝ)‖ ≤ 5 :=
    fun y hy ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (by linarith [hy.2])
  obtain ⟨x, α, hx0, hmem, -, h⟩ := exists_isLineSearchSQPRun_of_state (E := (∅ : Set Unit))
    (I := Icc (-2 : ℝ) 6) (X := id) (U := fun y α ↦ y + α • max (-4 * y) (1 - y))
    (f := fun y : ℝ ↦ y ^ 2 / 2) (f' := fun y ↦ y) (c := fun _ y ↦ y - 1) (c' := fun _ _ ↦ 1)
    (Bm := fun _ ↦ (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (P := fun y ↦ max (-4 * y) (1 - y))
    (L := fun y _ ↦ max 0 ((3 * y + 1) / 4)) (μ := 6) (η := 1 / 2) (τ := 1 / 2)
    (fun y hy t ht0 ht1 ↦ ⟨by
      have := hstay y hy
      rw [smul_eq_mul]
      constructor <;> nlinarith [hy.1, hy.2, this.1, this.2], rfl⟩)
    (fun y _ ↦ halfSq_isSQPStep y) (fun y _ ↦ hasGradientAt_sq_half y)
    (fun _ y _ ↦ hasGradientAt_sub_one y)
    (fun y _ hy ↦ by rw [hBv]; positivity)
    (fun y hy ↦ (hl y hy).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (s₀ := -2) (by norm_num)
  simp only [id] at h
  have hrej : ¬SQPSufficientDecrease (∅ : Set Unit) (fun y : ℝ ↦ y ^ 2 / 2) (fun y ↦ y)
      (fun _ y ↦ y - 1) (fun _ _ ↦ 1) (1 / 2) 6 ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x 0)
      (max (-4 * x 0) (1 - x 0)) 1 := by
    rw [SQPSufficientDecrease, (h.isSQPStep 0).l1PenaltyModel_sub_eq, hBv, hx0]
    norm_num [l1Penalty, l1Infeasibility, constraintViolation]
  refine ⟨x, α, hx0, (h.le_one 0).lt_of_ne fun h0 ↦ hrej (h0 ▸ h.sufficientDecrease 0), h, ?_⟩
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem)
    fun y _ hy ↦ ?_
  obtain ⟨lam, hlam, -⟩ := h.exists_isKKTPoint_of_mapClusterPt (K := Icc (-2) 6) (β := 1) (ρ := 1)
    isCompact_Icc (convex_Icc _ _) (fun y _ ↦ hasGradientAt_sq_half y) continuousOn_id
    (fun _ y _ ↦ hasGradientAt_sub_one y) (fun _ ↦ continuousOn_const) hmem
    (fun k ↦ hstay _ (hmem k)) (by norm_num) (by norm_num) (by norm_num)
    (fun _ u v ↦ by simp [mul_comm, mul_left_comm]) (fun _ v ↦ by rw [hBv]; positivity)
    (fun _ ↦ by
      rw [norm_smul]
      have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
      rw [Real.norm_of_nonneg (by norm_num)]
      linarith)
    one_pos (fun k ↦ by linarith [hl _ (hmem k)]) hy
  have h2 : 0 ≤ y - 1 := hlam.mem_feasibleSet.2 () (by simp)
  have h3 := hlam.gradient_eq
  have h4 := hlam.complementary ()
  simp only [(hasGradientAt_sq_half y).gradient, (hasGradientAt_sub_one y).gradient,
    Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, mul_one] at h3
  have h5 : lam () = y := h3.symm
  rw [h5] at h4
  rcases mul_eq_zero.1 h4 with h6 | h6 <;> linarith

end MeritFunctions

/-! ### `NonlinearEquations`, `Broyden` -/

section NonlinearEquations

open Asymptotics Metric Topology
open scoped InnerProductSpace
open InnerProductSpace (rankOne)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The Hessian `1 + 3 x²` is continuous. -/
theorem continuous_quarticHess : Continuous quarticHess :=
  (continuous_const.add (continuous_const.mul (continuous_pow 2))).smul continuous_const

/-- The Lipschitz condition at `0` on the ball of radius `1/4`. -/
theorem quarticHess_lipschitz_zero (y : ℝ) (hy : y ∈ ball (0 : ℝ) (1 / 4)) :
    ‖quarticHess y - quarticHess 0‖ ≤ 3 / 2 * ‖y - 0‖ :=
  quarticHess_lipschitz (ball_subset_closedBall hy) (mem_closedBall_self (by norm_num))

/-- Broyden's method for `x + x³ = 0` (`J = 1 + 3 x²`) from `x₀ = 1/40` and `B₀ = J 0 = 1`. -/
noncomputable def quarticBroyden (k : ℕ) : ℝ × (ℝ →L[ℝ] ℝ) :=
  broydenSeq (fun x : ℝ ↦ x + x ^ 3) (1 / 40) (quarticHess 0) k

/-- **Local superlinear convergence of Broyden's method** [NW, Theorem 11.5] (in one variable,
the secant method) for `x + x³ = 0` from `x₀ = 1/40` and `B₀ = J 0`, with `β = 1`, `L = 3/2`,
`ε = 1/10`, `δ = 1/30` and `ρ = 1/4`: every `B k` is invertible, the error halves at each step,
and the iterates converge superlinearly to `0`. -/
example := broyden_superlinear (r := fun x : ℝ ↦ x + x ^ 3) (J := quarticHess) (xs := 0)
  (ρ := 1 / 4) (L := 3 / 2) (β := 1) (ε := 1 / 10) (δ := 1 / 30)
  (x := fun k ↦ (quarticBroyden k).1) (B := fun k ↦ (quarticBroyden k).2)
  (fun y _ ↦ quartic_hasFDerivAt y) quarticHess_lipschitz_zero (by norm_num)
  quarticHess_zero_isInvertible norm_inverse_quarticHess_zero (by norm_num) (by norm_num)
  (by norm_num) (fun k ↦ broydenSeq_succ_fst k) (fun k ↦ broydenSeq_succ_snd k)
  (by simp [quarticBroyden, broydenSeq]; norm_num)
  (by simp [quarticBroyden, broydenSeq, frobeniusNorm_eq_zero_iff.2])

/-- **Local quadratic convergence of inexact Newton methods** in NW's local form
[NW, Theorem 11.3 (iii)] for `x + x³ = 0` with `η = 1/2` and `C = 1`. -/
example := inexactNewton_quadratic_of_lt_one (r := fun x : ℝ ↦ x + x ^ 3) (J := quarticHess)
  (xs := 0) (ρ := 1 / 4) (L := 3 / 2) (C := 1) (η := 1 / 2) (by norm_num)
  (fun y _ ↦ quartic_hasFDerivAt y) quarticHess_lipschitz_zero (by norm_num)
  quarticHess_zero_isInvertible (by norm_num) (by norm_num)

/-- [NW, Theorem 11.5] in its existential form for `x + x³ = 0`. -/
example := broyden_exists_superlinear (r := fun x : ℝ ↦ x + x ^ 3) (J := quarticHess) (xs := 0)
  (ρ := 1 / 4) (L := 3 / 2) (by norm_num) (fun y _ ↦ quartic_hasFDerivAt y)
  quarticHess_lipschitz_zero (by norm_num) quarticHess_zero_isInvertible

/-- **Newton's method converges superlinearly** [NW, Theorem 11.2, (11.8)] for `x + x³ = 0`. -/
example := exists_forall_newtonSeq_superlinear (r := fun x : ℝ ↦ x + x ^ 3) (J := quarticHess)
  (xs := 0) (quartic_hasFDerivAt 0) (by norm_num) continuous_quarticHess.continuousAt
  quarticHess_zero_isInvertible

/-- `κ (J 0) η = 1/4 < 1/2` for `η = 1/4`. -/
theorem quarticHess_zero_cond :
    ‖(quarticHess 0).inverse‖ * ‖quarticHess 0‖ * (1 / 4) < 1 / 2 := by
  rw [quarticHess_zero, ContinuousLinearMap.inverse_id]
  have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
  nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ ℝ)]

/-- **Inexact Newton methods** [NW, Theorem 11.3 (i)] for `x + x³ = 0` with `η = 1/4` and
`q = 1/2` (`κ (J 0) η = 1/4 < 1/2`), and [Dembo–Eisenstat–Steihaug] with `η = 3/4 < q = 7/8`. -/
example := And.intro
  (inexactNewton_tendsto (r := fun x : ℝ ↦ x + x ^ 3) (J := quarticHess) (xs := 0)
    (quartic_hasFDerivAt 0) (by norm_num) continuous_quarticHess.continuousAt
    quarticHess_zero_isInvertible (η := 1 / 4) (q := 1 / 2) (by norm_num)
    quarticHess_zero_cond (by norm_num))
  (inexactNewton_tendsto_of_lt_one (r := fun x : ℝ ↦ x + x ^ 3) (J := quarticHess) (xs := 0)
    (quartic_hasFDerivAt 0) (by norm_num) continuous_quarticHess.continuousAt
    quarticHess_zero_isInvertible (η := 3 / 4) (q := 7 / 8) (by norm_num) (by norm_num)
    (by norm_num))

/-- The iterates `x k = (1/2) ^ 2 ^ k` of an inexact Newton method for `x = 0` with the forcing
terms `η k = x k = ‖r (x k)‖`: `x (k + 1) = x k + p k` with `p k = x k² - x k`. -/
noncomputable def sqRun (k : ℕ) : ℝ := (1 / 2) ^ 2 ^ k

/-- The iterates satisfy `x (k + 1) = x k + p k` with `p k = x k² - x k`. -/
theorem sqRun_succ (k : ℕ) : sqRun (k + 1) = sqRun k + (sqRun k ^ 2 - sqRun k) := by
  simp only [sqRun, pow_succ, pow_mul]
  ring

/-- The iterates are nonnegative. -/
theorem sqRun_nonneg (k : ℕ) : 0 ≤ sqRun k := by unfold sqRun; positivity

/-- The forcing condition `‖r (x k) + J p k‖ = x k² ≤ η k ‖r (x k)‖` with `η k = ‖x k‖`. -/
theorem sqRun_residual (k : ℕ) :
    ‖sqRun k + ContinuousLinearMap.id ℝ ℝ (sqRun k ^ 2 - sqRun k)‖ ≤ ‖sqRun k‖ * ‖sqRun k‖ := by
  simp [abs_mul_abs_self, sq]

/-- The iterates converge to `0`. -/
theorem tendsto_sqRun : Tendsto sqRun atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- **Superlinear and quadratic convergence of inexact Newton methods** [NW, Theorem 11.3 (ii),
(iii)] along `x k = (1/2) ^ 2 ^ k` for `r = id`, with `η k = ‖r (x k)‖ → 0` (`C = 1`, `L = 0`). -/
example := And.intro
  (inexactNewton_isLittleO (r := id) (J := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (xs := 0)
    (x := sqRun) (p := fun k ↦ sqRun k ^ 2 - sqRun k) (η := fun k ↦ ‖sqRun k‖)
    (hasFDerivAt_id 0) rfl continuousAt_const ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
    sqRun_succ sqRun_residual tendsto_sqRun (by simpa using tendsto_sqRun.norm))
  (inexactNewton_quadratic (r := id) (J := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (xs := 0)
    (x := sqRun) (p := fun k ↦ sqRun k ^ 2 - sqRun k) (η := fun k ↦ ‖sqRun k‖) (ρ := 1)
    (L := 0) (C := 1) one_pos (fun y _ ↦ hasFDerivAt_id y) (fun y _ ↦ by simp) rfl
    ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩ sqRun_succ sqRun_residual
    (Eventually.of_forall fun k ↦ by simp) tendsto_sqRun)

/-- Damped Newton steps `x (k + 1) = x k + ½ (-x k)` for `r = id` on `ℝ` satisfy the Wolfe
conditions on `‖r‖² / 2` with `c₁ = 1/4`, `c₂ = 3/4`. -/
theorem halfNewton_wolfe (k : ℕ) :
    WolfeConditions (fun y : ℝ ↦ ‖id y‖ ^ 2 / 2)
      (fun y ↦ (ContinuousLinearMap.id ℝ ℝ).adjoint (id y)) (1 / 4) (3 / 4)
      ((1 / 2) ^ k) (-(1 / 2) ^ k) (1 / 2) := by
  have h : 0 ≤ ((1 : ℝ) / 2) ^ k := by positivity
  refine ⟨?_, ?_⟩ <;>
    simp only [ArmijoCondition, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      id, inner_real, smul_eq_mul, Real.norm_eq_abs, sq_abs] <;>
    nlinarith [sq_nonneg (((1 : ℝ) / 2) ^ k)]

/-- **Global convergence of the line search Newton method** [NW, Theorem 11.6 and (11.42)]
for `r = id` on `ℝ` with Wolfe steps `α k = 1/2`: `∑ ‖r (x k)‖² < ∞` and `r (x k) → 0`
(`η = 0`, `γ = β = 1`, `L = 0`, `N = ℝ`), and Zoutendijk's sum. -/
example := inexactNewton_summable_and_tendsto_of_wolfeConditions (r := id)
  (J := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (x := fun k ↦ (1 / 2) ^ k)
  (p := fun k ↦ -(1 / 2) ^ k) (α := fun _ ↦ 1 / 2) (c₁ := 1 / 4) (c₂ := 3 / 4) (β := 1)
  (LJ := 0) (R₀ := 1) (N := univ) (η := 0) (γ := 1) one_pos (subset_univ _)
  (fun y _ ↦ hasFDerivAt_id y) one_pos (fun _ _ ↦ ContinuousLinearMap.norm_id_le)
  (fun _ _ _ _ ↦ by simp) (fun k ↦ by simp [pow_succ]; ring) (fun _ ↦ by norm_num)
  (fun k ↦ by simp) le_rfl one_pos one_pos (fun _ z ↦ by simp) halfNewton_wolfe (by norm_num)
  (by norm_num)

/-- The first unit vector of `ℝ²`. -/
noncomputable def bre₀ : ℝ² := EuclideanSpace.single 0 1

/-- The second unit vector of `ℝ²`. -/
noncomputable def bre₁ : ℝ² := EuclideanSpace.single 1 1

theorem norm_bre₀ : ‖bre₀‖ = 1 := by simp [bre₀]

theorem norm_bre₁ : ‖bre₁‖ = 1 := by simp [bre₁]

/-- The residual `r (u, v) = (u + v², v)` on `ℝ²`. -/
noncomputable def brR (x : ℝ²) : ℝ² := x + ⟪bre₁, x⟫_ℝ ^ 2 • bre₀

/-- Its Jacobian `[[1, 2 v], [0, 1]]`. -/
noncomputable def brJ (x : ℝ²) : ℝ² →L[ℝ] ℝ² :=
  1 + ((2 * ⟪bre₁, x⟫_ℝ) • innerSL ℝ bre₁).smulRight bre₀

theorem brR_hasFDerivAt (x : ℝ²) : HasFDerivAt brR (brJ x) x := by
  have h2 := (((innerSL ℝ bre₁).hasFDerivAt (x := x)).pow 2).smul_const bre₀
  have hf : brR = fun y ↦ id y + innerSL ℝ bre₁ y ^ 2 • bre₀ := by
    funext y
    simp [brR]
  rw [hf]
  convert (hasFDerivAt_id x).add h2 using 1
  ext z : 1
  simp [brJ]

theorem brJ_zero : brJ 0 = ContinuousLinearMap.id ℝ ℝ² := by
  ext z
  simp [brJ]

/-- The Jacobian is `2`-Lipschitz at `0`. -/
theorem brJ_lipschitz (y : ℝ²) : ‖brJ y - brJ 0‖ ≤ 2 * ‖y - 0‖ := by
  have e : brJ y - brJ 0 = ((2 * ⟪bre₁, y⟫_ℝ) • innerSL ℝ bre₁).smulRight bre₀ := by
    ext z
    simp [brJ]
  rw [e, ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm, norm_bre₀,
    norm_bre₁, sub_zero, mul_one, mul_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  have := abs_real_inner_le_norm bre₁ y
  rw [norm_bre₁, one_mul] at this
  linarith

theorem brJ_zero_isInvertible : (brJ 0).IsInvertible := by
  rw [brJ_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ ℝ², rfl⟩

theorem norm_inverse_brJ_zero : ‖(brJ 0).inverse‖ ≤ 1 := by
  rw [brJ_zero, ContinuousLinearMap.inverse_id]
  exact ContinuousLinearMap.norm_id_le

/-- The initial matrix `B₀ = J 0 + (1/20) (e₀ e₁ᵀ + e₁ e₀ᵀ) = [[1, 1/20], [1/20, 1]] ≠ J 0`. -/
noncomputable def brB₀ : ℝ² →L[ℝ] ℝ² :=
  brJ 0 + (1 / 20 : ℝ) • (rankOne ℝ bre₀ bre₁ + rankOne ℝ bre₁ bre₀)

theorem frobeniusNorm_brB₀_sub : frobeniusNorm (brB₀ - brJ 0) ≤ 1 / 10 := by
  rw [brB₀, add_sub_cancel_left, frobeniusNorm_smul]
  refine (mul_le_mul_of_nonneg_left (frobeniusNorm_add_le _ _) (abs_nonneg _)).trans ?_
  rw [frobeniusNorm_rankOne, frobeniusNorm_rankOne, norm_bre₀, norm_bre₁]
  norm_num

/-- Broyden's method for `(u + v², v) = 0` from `x₀ = (0, 1/50)` and `B₀`. -/
noncomputable def brSeq (k : ℕ) : ℝ² × (ℝ² →L[ℝ] ℝ²) :=
  broydenSeq brR ((1 / 50 : ℝ) • bre₁) brB₀ k

/-- **Local superlinear convergence of Broyden's method** [NW, Theorem 11.5] on `ℝ²` for the
nonlinear system `(u + v², v) = 0` with `J (u, v) = [[1, 2 v], [0, 1]]`, from `x₀ = (0, 1/50)` and
`B₀ = [[1, 1/20], [1/20, 1]] ≠ J 0` (Frobenius error `√2/20 ≤ 1/10`, operator error `1/20`), with
`β = 1`, `L = 2`, `ε = 1/10`, `δ = 1/40` and `ρ = 1`. -/
example := broyden_superlinear (r := brR) (J := brJ) (xs := 0) (ρ := 1) (L := 2) (β := 1)
  (ε := 1 / 10) (δ := 1 / 40) (x := fun k ↦ (brSeq k).1) (B := fun k ↦ (brSeq k).2)
  (fun y _ ↦ brR_hasFDerivAt y) (fun y _ ↦ brJ_lipschitz y) (by simp [brR])
  brJ_zero_isInvertible norm_inverse_brJ_zero (by norm_num) (by norm_num) (by norm_num)
  (fun k ↦ broydenSeq_succ_fst k) (fun k ↦ broydenSeq_succ_snd k)
  (by simp [brSeq, broydenSeq, norm_smul, norm_bre₁]; norm_num) frobeniusNorm_brB₀_sub

/-- The diagonal map `A = diag (1, 4)` on `ℝ × ℝ` (sup norm), with condition number `4`. -/
noncomputable def desA : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ)

theorem desA_isInvertible : desA.IsInvertible :=
  .of_inverse (g := (ContinuousLinearMap.id ℝ ℝ).prodMap ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ))
    (by ext <;> simp [desA]) (by ext <;> simp [desA])

/-- **Inexact Newton methods converge for every forcing bound `η < 1`**
[Dembo–Eisenstat–Steihaug] for the linear system `diag (1, 4) x = 0` with `η = 1/2`, where
`κ η = 2 ≥ 1`, so that `inexactNewton_tendsto` does not apply. -/
example := inexactNewton_tendsto_of_lt_one (r := desA) (J := fun _ ↦ desA) (xs := 0)
  desA.hasFDerivAt (map_zero _) continuousAt_const desA_isInvertible (η := 1 / 2) (q := 3 / 4)
  (by norm_num) (by norm_num) (by norm_num)

end NonlinearEquations

/-! ### `EstimateSequences`, `StronglyConvexLowerBound` -/

section EstimateSequences

open scoped lp

theorem two_mul_lipschitz_eight (x y : ℝ) : ‖2 * x - 2 * y‖ ≤ 8 * ‖x - y‖ := by
  linarith [two_mul_lipschitz x y, norm_nonneg (x - y)]

/-- The momentum `β = (1 - √(μ / L)) / (1 + √(μ / L)) = 1/3` for `μ = 2`, `L = 8`. -/
noncomputable def csBeta : ℝ := (1 - √(2 / 8)) / (1 + √(2 / 8))

/-- Nesterov's constant step scheme III for `x²` with `μ = 2`, `L = 8`: the pairs `(x k, y k)`. -/
noncomputable def csSeq (x₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, x₀)
  | k + 1 =>
    let x' := (csSeq x₀ k).2 - 8⁻¹ * (2 * (csSeq x₀ k).2)
    (x', x' + csBeta * (x' - (csSeq x₀ k).1))

/-- **The constant step scheme III** (2.2.22) for `x²` (`μ = 2`, `L = 8`, so `√(μ / L) = 1/2` and
`β = 1/3`): `f (x k) - f z ≤ 2⁻ᵏ (f (x 0) - f z + ‖x 0 - z‖²)`. -/
example (x₀ z : ℝ) (k : ℕ) :=
  constantStep_sub_le (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x) (μ := 2) (L := 8)
    (x := fun k ↦ (csSeq x₀ k).1) (y := fun k ↦ (csSeq x₀ k).2) sq_strongConvex
    sq_hasGradientAt two_mul_lipschitz_eight (by norm_num) (by norm_num) rfl (fun _ ↦ rfl)
    (fun _ ↦ rfl) k z

/-- A run of the general scheme of optimal methods (2.2.7) for `x²` with `μ = 2`, `L = 8` and
`γ 0 = 3 L + μ` exists (constant step scheme I), and it has the rate of
[Nesterov, Theorem 2.2.2][Nesterov]. -/
example (x₀ : ℝ) : ∃ x : ℕ → ℝ, x 0 = x₀ ∧
    ∀ k : ℕ, x k ^ 2 - 0 ^ 2 ≤ 2 * (4 * 8 + 2) * ‖x₀ - 0‖ ^ 2 / (3 * ((k : ℝ) + 1) ^ 2) := by
  obtain ⟨γ, α, x, y, v, hγ, hx0, -, h⟩ := exists_isOptimalMethodRun (f := fun x : ℝ ↦ x ^ 2)
    (μ := 2) (L := 8) sq_hasGradientAt two_mul_lipschitz_eight (by norm_num) (by norm_num)
    (by norm_num) (γ₀ := 3 * 8 + 2) (by norm_num) x₀
  refine ⟨x, hx0, fun k ↦ ?_⟩
  have := h.sub_le_div_sq sq_strongConvex sq_hasGradientAt two_mul_lipschitz_eight
    (by norm_num) (by norm_num) hγ isMinOn_sq k
  rw [hx0] at this
  exact this

theorem sqrt_four_div_one : √((4 : ℝ) / 1) = 2 := by
  rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The lower complexity bound** [Nesterov, Theorem 2.1.13][Nesterov] on `ℓ²` for `μ = 1`,
`L = 4`, so `q = 1/3`, applied to the iterates of gradient descent with step `1 / L` from `x0`;
these satisfy Assumption 2.1.4 (`ConvexAnalysis.sub_mem_span_of_accelerated` with momentum `0`). -/
example (x0 : ℓ²(ℕ, ℝ)) : ∃ (f : ℓ²(ℕ, ℝ) → ℝ) (f' : ℓ²(ℕ, ℝ) → ℓ²(ℕ, ℝ)) (xs : ℓ²(ℕ, ℝ)),
    xs ≠ x0 ∧ ∀ k, 1 / 2 * (1 / 3) ^ (2 * k) * ‖x0 - xs‖ ^ 2 ≤
      f ((fun x ↦ x - (4 : ℝ)⁻¹ • f' x)^[k] x0) - f xs := by
  obtain ⟨f, f', xs, -, -, -, -, -, -, hne, hlow⟩ :=
    LowerBound.exists_le_sub_of_mem_span_lp (μ := 1) (L := 4) one_pos (by norm_num) x0
  refine ⟨f, f', xs, hne, fun k ↦ ?_⟩
  set x : ℕ → ℓ²(ℕ, ℝ) := fun k ↦ (fun x ↦ x - (4 : ℝ)⁻¹ • f' x)^[k] x0 with hxdef
  have hx : ∀ k, x (k + 1) = x k - (4 : ℝ)⁻¹ • f' (x k) := fun k ↦
    Function.iterate_succ_apply' _ _ _
  have hs := sub_mem_span_of_accelerated (c := fun _ ↦ (4 : ℝ)⁻¹) (β := fun _ ↦ 0) (x := x)
    (y := x) rfl hx (fun _ ↦ by simp)
  have h := (hlow x k rfl (fun j _ ↦ (hs j).2) (x k) (hs k).1).2
  rw [sqrt_four_div_one, show ((2 : ℝ) - 1) / (2 + 1) = 1 / 3 by norm_num] at h
  exact h

theorem sqrt_one_div_four : √((1 : ℝ) / 4) = 1 / 2 := by
  rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Nesterov's constant step scheme is optimal**: on `ℓ²` with `μ = 1`, `L = 4`
(`√(μ / L) = 1/2`, `q = 1/3`, `β = 1/3`), the scheme III run on the worst function from `x0`
satisfies `(1/9)ᵏ ‖x0 - x*‖² / 2 ≤ f (x k) - f* ≤ 2⁻ᵏ 5 / 2 ‖x0 - x*‖²`. -/
example (x0 : ℓ²(ℕ, ℝ)) : ∃ (f : ℓ²(ℕ, ℝ) → ℝ) (xs : ℓ²(ℕ, ℝ)) (x : ℕ → ℓ²(ℕ, ℝ)),
    xs ≠ x0 ∧ x 0 = x0 ∧ ∀ k, 1 / 2 * (1 / 9) ^ k * ‖x0 - xs‖ ^ 2 ≤ f (x k) - f xs ∧
      f (x k) - f xs ≤ (1 / 2) ^ k * (5 / 2 * ‖x0 - xs‖ ^ 2) := by
  obtain ⟨f, f', xs, -, -, -, -, -, hne, h⟩ := LowerBound.exists_le_sub_le_of_constantStep
    LowerBound.lpRightShift LowerBound.norm_lp_single_zero
    LowerBound.inner_lp_single_zero_lpRightShift (μ := 1) (L := 4) one_pos (by norm_num) x0
  let β : ℝ := (1 - √(1 / 4)) / (1 + √(1 / 4))
  let step : ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ) → ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ) := fun p ↦
    (p.2 - (4 : ℝ)⁻¹ • f' p.2, p.2 - (4 : ℝ)⁻¹ • f' p.2 + β • (p.2 - (4 : ℝ)⁻¹ • f' p.2 - p.1))
  let s : ℕ → ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ) := fun k ↦ step^[k] (x0, x0)
  have hs : ∀ k, s (k + 1) = step (s k) := fun k ↦ Function.iterate_succ_apply' _ _ _
  refine ⟨f, xs, fun k ↦ (s k).1, hne, rfl, fun k ↦ ?_⟩
  have := h (fun k ↦ (s k).1) (fun k ↦ (s k).2) rfl rfl (fun k ↦ by rw [hs])
    (fun k ↦ by rw [hs]) k
  rw [sqrt_four_div_one, sqrt_one_div_four] at this
  refine ⟨le_of_eq_of_le ?_ this.1, this.2.trans_eq ?_⟩
  · rw [pow_mul]; norm_num
  · norm_num

/-- `IsEstimatingSequence` holds for Nesterov's recursion (2.2.4) on `x²` with `μ = 2`,
`α k = 1/2`, test points `y k = 0` and `φ₀ z = z² + 1`. -/
example : IsEstimatingSequence (fun x : ℝ ↦ x ^ 2)
    (estimateSeq (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) 2 (fun _ ↦ 1 / 2) (fun _ ↦ 0)
      (fun z ↦ z ^ 2 + 1)) fun k ↦ ∏ i ∈ Finset.range k, (1 - (fun _ ↦ (1 : ℝ) / 2) i) :=
  isEstimatingSequence_estimateSeq sq_strongConvex sq_hasGradientAt (fun _ ↦ by norm_num)
    (by rw [summable_const_iff]; norm_num)

/-- **The iteration bound (2.2.17)** and the hyperbolic bounds of Lemma 2.2.4 and Theorem 2.2.2
for a scheme I run on `x²` with `μ = 2`, `L = 8`, `γ 0 = 3 L + μ = 26` from `x 0 = 1`:
for `ε = 1/2 ≤ μ / 2`, `k = 8 > √(L / μ) (ln (μ / (2 ε)) + ln (23 / 3)) = 2 ln (46 / 3)`. -/
example : ∃ x : ℕ → ℝ, x 0 = 1 ∧ x 8 ^ 2 - 0 ^ 2 ≤ 1 / 2 := by
  obtain ⟨γ, α, x, y, v, hγ, hx0, -, h⟩ := exists_isOptimalMethodRun (f := fun x : ℝ ↦ x ^ 2)
    (μ := 2) (L := 8) sq_hasGradientAt two_mul_lipschitz_eight (by norm_num) (by norm_num)
    (by norm_num) (γ₀ := 3 * 8 + 2) (by norm_num) 1
  refine ⟨x, hx0, h.sub_le_of_lt_mul_log_add sq_strongConvex sq_hasGradientAt
    two_mul_lipschitz_eight (by norm_num) (by norm_num) hγ isMinOn_sq (ε := 1 / 2) (by norm_num)
    (by rw [hx0]; norm_num) ?_⟩
  have h82 : √((8 : ℝ) / 2) = 2 := by
    rw [show (8 : ℝ) / 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hx0, h82, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num
  rw [← lt_div_iff₀' (by norm_num), Real.log_lt_iff_lt_exp (by norm_num),
    show (8 : ℝ) / 2 = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  nlinarith [pow_le_pow_left₀ (by norm_num) h2 4]

end EstimateSequences

/-! ### `DampedNewton`, `LogisticRegression` -/

section LogisticRegression

open Real Metric
open scoped InnerProductSpace

/-- The Hessian `2 id` of `x²` on `ℝ`. -/
noncomputable def sqHess (_ : ℝ) : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

theorem sqHess_hasFDerivAt (x : ℝ) : HasFDerivAt (fun x : ℝ ↦ 2 * x) (sqHess x) x := by
  rw [sqHess]
  convert (hasFDerivAt_id x).const_mul (2 : ℝ) using 1
  rfl

theorem sqHess_le (x v : ℝ) : 2 * ‖v‖ ^ 2 ≤ ⟪sqHess x v, v⟫_ℝ := by
  simp [sqHess, Real.norm_eq_abs, sq_abs]
  nlinarith

theorem iInf_sq_real : ⨅ y : ℝ, y ^ 2 = 0 :=
  le_antisymm ((ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; positivity⟩ 0).trans (by simp))
    (le_ciInf fun y ↦ sq_nonneg y)

/-- **The iteration bound (9.36)** of damped Newton for `x²` (`m = M = 2`, `L = 1`, `α = 1/4`,
`β = 1/2`, `η = 4`, so `γ = 1`, `ε₀ = 16`) from `x₀ = 1`: for `ε = 1/16`,
`k = 1 + log₂ (max 1 (log₂ 256)) = 4` steps suffice. -/
example : (dampedNewtonSeq (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) sqHess (1 / 4) (1 / 2) 1 4) ^ 2 -
    ⨅ y : ℝ, y ^ 2 ≤ 1 / 16 := by
  have hrun := isDampedNewtonRun_dampedNewtonSeq (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
    (α := 1 / 4) (β := 1 / 2) (x₀ := 1) fun x ↦
      isInvertible_of_mul_norm_sq_le_inner two_pos (sqHess_le x)
  refine hrun.sub_iInf_le (M := 2) (m := 2) (L := 1) (η := 4) (S := univ) (k := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) sq_hasGradientAt
    sqHess_hasFDerivAt
    two_mul_lipschitz one_pos (fun _ _ ↦ by simp [sqHess]) convex_univ (subset_univ _) two_pos
    (fun y _ ↦ sqHess_le y) (by norm_num) (by norm_num) (by norm_num) ?_
  have h8 : logb 2 (2 * 2 ^ 3 / 1 ^ 2 / (1 / 16)) = 8 := by
    rw [show (2 : ℝ) * 2 ^ 3 / 1 ^ 2 / (1 / 16) = 2 ^ (8 : ℕ) by norm_num, logb_pow,
      logb_self_eq_one one_lt_two]
    norm_num
  have h3 : logb 2 (max 1 8) = 3 := by
    rw [show max (1 : ℝ) 8 = 2 ^ (3 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
    norm_num
  rw [h8, h3, iInf_sq_real]
  norm_num [dampedNewtonSeq]

/-- **R-quadratic convergence of damped Newton** for `x²` from `x₀ = 1` (the data above): the
gaps `f (x k) - ⨅ f` and the iterates converge R-quadratically to `0`. -/
example : ConvergesRQuadratically (fun k ↦ (dampedNewtonSeq (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x)
      sqHess (1 / 4) (1 / 2) 1 k) ^ 2 - ⨅ y : ℝ, y ^ 2) 0 ∧
    ConvergesRQuadratically
      (dampedNewtonSeq (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) sqHess (1 / 4) (1 / 2) 1) 0 := by
  have hrun := isDampedNewtonRun_dampedNewtonSeq (f := fun x : ℝ ↦ x ^ 2) (f' := fun x ↦ 2 * x)
    (α := 1 / 4) (β := 1 / 2) (x₀ := 1) fun x ↦
      isInvertible_of_mul_norm_sq_le_inner two_pos (sqHess_le x)
  exact ⟨hrun.convergesRQuadratically_sub_iInf (M := 2) (m := 2) (L := 1) (η := 4) (S := univ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) sq_hasGradientAt sqHess_hasFDerivAt
    two_mul_lipschitz one_pos (fun _ _ ↦ by simp [sqHess]) convex_univ (subset_univ _) two_pos
    (fun y _ ↦ sqHess_le y) (by norm_num) (by norm_num),
    hrun.convergesRQuadratically (M := 2) (m := 2) (L := 1) (η := 4) (S := univ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) sq_hasGradientAt sqHess_hasFDerivAt
    two_mul_lipschitz one_pos (fun _ _ ↦ by simp [sqHess]) convex_univ (subset_univ _) two_pos
    (fun y _ ↦ sqHess_le y) (by norm_num) (by norm_num) (by norm_num) (mem_univ 0)⟩

/-- Toy data in `ℝ`: the feature `0` with the label `0` and the feature `1` with the label `1`.
The data are separable, so only the penalty keeps the weight finite. -/
def lrX : Fin 2 → ℝ := ![0, 1]

/-- The labels of the toy data. -/
def lrY : Fin 2 → ℝ := ![0, 1]

/-- The penalty parameter `C = 6 log 2` of the toy problem. -/
noncomputable def lrC : ℝ := 6 * log 2

theorem lrC_pos : 0 < lrC := by unfold lrC; have := log_pos one_lt_two; positivity

/-- The toy objective `f (w, b) = C (l (0, b) + l (1, w + b)) + w² / 2`. -/
noncomputable abbrev lrF := logisticObjective lrC (fun _ ↦ 1) lrY (interceptFeature ∘ lrX)
  interceptPenalty

/-- The gradient of the toy objective. -/
noncomputable abbrev lrG := logisticGradient lrC (fun _ ↦ 1) lrY (interceptFeature ∘ lrX)
  interceptPenalty

/-- The Hessian of the toy objective. -/
noncomputable abbrev lrH := logisticHessian lrC (fun _ ↦ 1) (interceptFeature ∘ lrX)
  interceptPenalty

theorem lrY_mem (i : Fin 2) : lrY i = 0 ∨ lrY i = 1 := by
  fin_cases i <;> simp [lrY]

/-- The gradient of the toy objective at `(w, b)`. -/
theorem lrG_apply (w b : ℝ) : lrG (WithLp.toLp 2 (w, b)) =
    WithLp.toLp 2 (lrC * (sigmoid (w + b) - 1) + w, lrC * (sigmoid b + sigmoid (w + b) - 1)) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [logisticGradient, Fin.sum_univ_two, lrX, lrY, interceptFeature]; ring

theorem sigmoid_log {r : ℝ} (hr : 0 < r) : sigmoid (log r) = r / (1 + r) := by
  rw [sigmoid_eq_exp_div, exp_log hr]

/-- The Hessian of the toy objective is `⪰ I / 2` where `C l'' (b) ≥ 1/2`. -/
theorem lrH_le {z : WithLp 2 (ℝ × ℝ)} (hz : 1 / 2 ≤ lrC * logisticCurv z.snd)
    (v : WithLp 2 (ℝ × ℝ)) : 1 / 2 * ‖v‖ ^ 2 ≤ ⟪lrH z v, v⟫_ℝ := by
  rw [inner_logisticHessian_intercept, WithLp.prod_norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, lrX]
  simp
  have h1 := logisticCurv_pos (z.fst + z.snd)
  have := lrC_pos
  nlinarith [sq_nonneg v.fst, sq_nonneg v.snd, sq_nonneg (v.fst + v.snd),
    mul_nonneg (mul_nonneg this.le h1.le) (sq_nonneg (v.fst + v.snd))]

theorem lrCurv_half : 1 / 2 ≤ lrC * logisticCurv (log (1 / 2)) := by
  rw [logisticCurv_eq, exp_log (by norm_num), ← log_inv, exp_log (by norm_num), lrC]
  have := one_sub_inv_le_log_of_pos two_pos
  norm_num at this ⊢
  linarith

/-- The minimiser `z⋆ = (2 log 2, -log 2)` of the toy objective. -/
noncomputable def lrZs : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (2 * log 2, log (1 / 2))

theorem lrZs_curv : 1 / 2 ≤ lrC * logisticCurv lrZs.snd := by
  rw [show lrZs.snd = log (1 / 2) from rfl]
  exact lrCurv_half

/-- The gradient vanishes at `z⋆ = (2 log 2, -log 2)`: `σ (-log 2) = 1/3`, `σ (log 2) = 2/3`. -/
theorem lrG_zs : lrG lrZs = 0 := by
  have hb : 2 * log 2 + log (1 / 2) = log 2 := by
    rw [one_div, log_inv]; ring
  rw [lrZs, lrG_apply, hb, sigmoid_log two_pos, sigmoid_log (by norm_num), lrC]
  apply WithLp.ofLp_injective 2
  ext <;> norm_num
  ring

/-- **Existence and uniqueness of the minimiser** for the toy data, which have both classes. -/
example : ∃! z, IsMinOn lrF univ z :=
  existsUnique_isMinOn_logisticObjective_intercept lrX (fun _ ↦ zero_le_one) lrC_pos lrY_mem
    ⟨1, by simp [lrY], one_pos⟩ ⟨0, by simp [lrY], one_pos⟩

/-- **The missing-class counterexample**: one sample `x = 0` with the label `1` (and `C = 1`);
the objective `log (1 + e^{-b}) + w² / 2` has no minimiser. -/
example : ¬ ∃ z, IsMinOn (logisticObjective 1 (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
    (interceptFeature ∘ fun _ : Fin 1 ↦ (0 : ℝ)) interceptPenalty) univ z :=
  not_exists_isMinOn_logisticObjective_intercept _ (fun _ ↦ zero_le_one) one_pos (by simp)
    (Or.inr rfl) fun _ _ ↦ rfl

theorem lrA_le (i : Fin 2) : ‖(interceptFeature ∘ lrX) i‖ ≤ 3 / 2 := by
  show ‖interceptFeature (lrX i)‖ ≤ 3 / 2
  have h := norm_interceptFeature_sq (lrX i)
  have hx : ‖lrX i‖ ^ 2 ≤ 1 := by fin_cases i <;> simp [lrX]
  nlinarith [norm_nonneg (interceptFeature (lrX i))]

theorem log_two_le_one : log 2 ≤ 1 := by
  have := log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
  linarith

/-- The radius `ρ = 1/20` satisfies `L ρ ≤ μ / 2` for `μ = 1/2`. -/
theorem lrRho_le : lrC * (√3 / 18) * (∑ i, (fun _ : Fin 2 ↦ (1 : ℝ)) i *
    ‖(interceptFeature ∘ lrX) i‖ ^ 3) * (1 / 20) ≤ 1 / 2 / 2 := by
  have hs : ∑ i, (fun _ : Fin 2 ↦ (1 : ℝ)) i * ‖(interceptFeature ∘ lrX) i‖ ^ 3 ≤
      2 * (3 / 2) ^ 3 :=
    calc _ ≤ ∑ _i : Fin 2, (3 / 2 : ℝ) ^ 3 := Finset.sum_le_sum fun i _ ↦ by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (lrA_le i) 3
      _ = _ := by simp
  have h3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h0 : 0 ≤ ∑ i, (fun _ : Fin 2 ↦ (1 : ℝ)) i * ‖(interceptFeature ∘ lrX) i‖ ^ 3 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hC : lrC ≤ 6 := by unfold lrC; linarith [log_two_le_one]
  have hC0 := lrC_pos
  have hs3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  calc lrC * (√3 / 18) * _ * (1 / 20) ≤ 6 * (2 / 18) * (2 * (3 / 2) ^ 3) * (1 / 20) := by
        gcongr
    _ ≤ 1 / 2 / 2 := by norm_num

/-- **Local quadratic convergence of Newton's method** ([NW, Theorem 3.5][NW]) on the toy
objective at `z⋆ = (2 log 2, -log 2)` with `μ = 1/2`, from every `‖z₀ - z⋆‖ ≤ 1/20`. -/
example {z₀ : WithLp 2 (ℝ × ℝ)} (hz₀ : z₀ ∈ closedBall lrZs (1 / 20)) (k : ℕ) :=
  norm_newtonSeq_logistic_succ_sub_le lrC_pos.le (fun _ ↦ zero_le_one) lrG_zs
    (by norm_num) (lrH_le lrZs_curv) lrRho_le hz₀ k

/-- A point `z ≠ z⋆` near the minimiser of the toy problem, `(2 log 2 + log (21/20), -log 2)`,
where the sigmoid values are `1/3` and `21/31`. -/
noncomputable def lrZ : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (2 * log 2 + log (21 / 20), log (1 / 2))

theorem lrZ_curv : 1 / 2 ≤ lrC * logisticCurv lrZ.snd := by
  rw [show lrZ.snd = log (1 / 2) from rfl]
  exact lrCurv_half

/-- `‖∇f z‖ ≤ 1/6` at `z`, from `0 ≤ log 2 ≤ 1` and `0 ≤ log (21/20) ≤ 1/20`. -/
theorem lrZ_small : 2 * (3 / 2) * ‖lrG lrZ‖ ≤ 1 / 2 := by
  have hb : 2 * log 2 + log (21 / 20) + log (1 / 2) = log (21 / 10) := by
    rw [one_div, log_inv, show (21 / 10 : ℝ) = 2 * (21 / 20) by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  have hg : lrG lrZ = WithLp.toLp 2 (2 / 31 * log 2 + log (21 / 20), 2 / 31 * log 2) := by
    rw [lrZ, lrG_apply, hb, sigmoid_log (by norm_num), sigmoid_log (by norm_num), lrC]
    apply WithLp.ofLp_injective 2
    ext <;> norm_num <;> ring
  have h2 : 0 ≤ log 2 := log_nonneg one_le_two
  have h2' := log_two_le_one
  have h3 : 0 ≤ log (21 / 20 : ℝ) := log_nonneg (by norm_num)
  have h3' : log (21 / 20 : ℝ) ≤ 1 / 20 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 21 / 20 by norm_num)
    linarith
  have hn : ‖lrG lrZ‖ ^ 2 ≤ (1 / 6) ^ 2 := by
    rw [hg, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    nlinarith
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hn
  linarith

/-- **The error bound** `‖z - z⋆‖ ≤ 2 ‖∇f z‖ / μ` of generalised self-concordance at the point
`z ≠ z⋆` of the toy problem, with `R = 3/2`, `μ = 1/2` and `2 R ‖∇f z‖ ≤ μ`. -/
example : ‖lrZ - lrZs‖ ≤ 2 * ‖lrG lrZ‖ / (1 / 2) :=
  norm_sub_le_two_mul_of_logisticGradient lrC_pos.le (fun _ ↦ zero_le_one)
    (fun v ↦ by rw [inner_interceptPenalty_self]; positivity) (by norm_num) lrA_le lrG_zs
    (by norm_num) (lrH_le lrZ_curv) lrZ_small

/-- The Hessian of the toy objective is invertible everywhere. -/
theorem lrH_isInvertible (z : WithLp 2 (ℝ × ℝ)) : (lrH z).IsInvertible :=
  isInvertible_logisticHessian_intercept lrX lrC_pos (fun _ ↦ zero_le_one) (by simp) z

/-- **Damped Newton with scikit-learn's Armijo parameters** (`α = 2⁻¹¹`, `β = 1/2`) on the toy
objective, from any starting point: `ConvexAnalysis.dampedNewtonSeq` is a run, with a damped
phase of bounded length followed by unit steps and quadratic convergence. -/
example (z₀ : WithLp 2 (ℝ × ℝ)) :=
  IsDampedNewtonRun.exists_quadratic_logistic_intercept lrX lrC_pos (fun _ ↦ zero_le_one) lrY_mem
    ⟨1, by simp [lrY], one_pos⟩ ⟨0, by simp [lrY], one_pos⟩ (α := 1 / 2048) (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isDampedNewtonRun_dampedNewtonSeq (x₀ := z₀) lrH_isInvertible)

/-- The same iterates form a run on the **mean form** `f̄ = f / (C ∑ᵢ sᵢ)`, which converges
quadratically in `f̄`. -/
example (z₀ : WithLp 2 (ℝ × ℝ)) :=
  IsDampedNewtonRun.exists_quadratic_logistic_intercept_mean lrX lrC_pos (fun _ ↦ zero_le_one)
    lrY_mem ⟨1, by simp [lrY], one_pos⟩ ⟨0, by simp [lrY], one_pos⟩ (α := 1 / 2048)
    (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((isDampedNewtonRun_const_mul_iff (by have := lrC_pos; simp; positivity)).2
      (isDampedNewtonRun_dampedNewtonSeq (x₀ := z₀) lrH_isInvertible))

end LogisticRegression

/-! ### `BasicFeasible`, `SimplexMethod` -/

section SimplexMethod

open Matrix

/-- The constraint matrix of [NW, Example 13.1]: `x₁ + x₂ + x₃ = 5`, `2 x₁ + x₂ / 2 + x₄ = 8`
(indices `0, …, 3`). -/
noncomputable def nwA : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 1, 0; 2, 1 / 2, 0, 1]

/-- The right-hand side of [NW, Example 13.1]. -/
noncomputable def nwb : Fin 2 → ℝ := ![5, 8]

/-- The objective `-4 x₁ - 2 x₂` of [NW, Example 13.1]. -/
noncomputable def nwc : Fin 4 → ℝ := ![-4, -2, 0, 0]

theorem nwA_mulVec (v : Fin 4 → ℝ) :
    nwA *ᵥ v = ![v 0 + v 1 + v 2, 2 * v 0 + 1 / 2 * v 1 + v 3] := by
  ext i
  fin_cases i <;> simp [nwA, mulVec, dotProduct, Fin.sum_univ_four]

theorem vecMul_nwA (y : Fin 2 → ℝ) : y ᵥ* nwA = ![y 0 + 2 * y 1, y 0 + 1 / 2 * y 1, y 0, y 1] := by
  ext j
  fin_cases j <;> simp [nwA, vecMul, dotProduct, Fin.sum_univ_two] <;> ring

theorem nwA_isLPBasis {B : Finset (Fin 4)} (hcard : B.card = 2)
    (h : ∀ v : Fin 4 → ℝ, (∀ j ∉ B, v j = 0) → v 0 + v 1 + v 2 = 0 →
      2 * v 0 + 1 / 2 * v 1 + v 3 = 0 → v = 0) : IsLPBasis nwA B := by
  refine ⟨hcard, (linearIndepOn_col_iff nwA).2 fun v hv hAv ↦ h v hv ?_ ?_⟩
  · simpa [nwA_mulVec] using congrFun hAv 0
  · simpa [nwA_mulVec] using congrFun hAv 1

theorem nw_basis₀ : IsLPBasis nwA {2, 3} := nwA_isLPBasis rfl fun v hv h1 h2 ↦ by
  have h0 := hv 0 (by decide); have h1' := hv 1 (by decide)
  ext j; fin_cases j <;> simp <;> linarith

theorem nw_basis₁ : IsLPBasis nwA {0, 2} := nwA_isLPBasis rfl fun v hv h1 h2 ↦ by
  have h0 := hv 1 (by decide); have h1' := hv 3 (by decide)
  ext j; fin_cases j <;> simp <;> linarith

theorem nw_basis₂ : IsLPBasis nwA {0, 1} := nwA_isLPBasis rfl fun v hv h1 h2 ↦ by
  have h0 := hv 2 (by decide); have h1' := hv 3 (by decide)
  ext j; fin_cases j <;> simp <;> linarith

theorem nw_basicPoint₀ : basicPoint nwA nwb {2, 3} = ![0, 0, 5, 8] :=
  (nw_basis₀.eq_basicPoint (fun j hj ↦ by fin_cases j <;> simp_all)
    (by ext i; fin_cases i <;> norm_num [nwA_mulVec, nwb])).symm

theorem nw_basicPoint₁ : basicPoint nwA nwb {0, 2} = ![4, 0, 1, 0] :=
  (nw_basis₁.eq_basicPoint (fun j hj ↦ by fin_cases j <;> simp_all)
    (by ext i; fin_cases i <;> norm_num [nwA_mulVec, nwb])).symm

theorem nw_basicPoint₂ : basicPoint nwA nwb {0, 1} = ![11 / 3, 4 / 3, 0, 0] :=
  (nw_basis₂.eq_basicPoint (fun j hj ↦ by fin_cases j <;> simp_all)
    (by ext i; fin_cases i <;> norm_num [nwA_mulVec, nwb])).symm

theorem nw_reducedCost₀ : reducedCost nwA nwc {2, 3} = ![-4, -2, 0, 0] := by
  rw [nw_basis₀.reducedCost_eq (y := ![0, 0]) (fun j ↦ by
    fin_cases j <;> norm_num [vecMul_nwA, nwc])]
  ext j; fin_cases j <;> norm_num [vecMul_nwA, nwc]

theorem nw_reducedCost₁ : reducedCost nwA nwc {0, 2} = ![0, -1, 0, 2] := by
  rw [nw_basis₁.reducedCost_eq (y := ![0, -2]) (fun j ↦ by
    fin_cases j <;> norm_num [vecMul_nwA, nwc])]
  ext j; fin_cases j <;> norm_num [vecMul_nwA, nwc]

theorem nw_reducedCost₂ : reducedCost nwA nwc {0, 1} = ![0, 0, 4 / 3, 4 / 3] := by
  rw [nw_basis₂.reducedCost_eq (y := ![-4 / 3, -4 / 3]) (fun j ↦ by
    fin_cases j <;> norm_num [vecMul_nwA, nwc])]
  ext j; fin_cases j <;> norm_num [vecMul_nwA, nwc]

theorem nw_edgeDir₀ : edgeDir nwA {2, 3} 0 = ![1, 0, -1, -2] :=
  (nw_basis₀.eq_edgeDir (by decide) (by simp) (fun j hj hjq ↦ by fin_cases j <;> simp_all)
    (by ext i; fin_cases i <;> norm_num [nwA_mulVec])).symm

theorem nw_edgeDir₁ : edgeDir nwA {0, 2} 1 = ![-1 / 4, 1, -3 / 4, 0] :=
  (nw_basis₁.eq_edgeDir (by decide) (by simp) (fun j hj hjq ↦ by fin_cases j <;> simp_all)
    (by ext i; fin_cases i <;> norm_num [nwA_mulVec])).symm

/-- The first pivot of [NW, Example 13.1] (`x₁` enters, `x₄` leaves) is a pivot under Bland's
rule. -/
theorem nw_pivot₀ : IsBlandPivot nwA nwb nwc {2, 3} 0 3 := by
  refine ⟨⟨nw_basis₀, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [nw_basicPoint₀]; intro j; fin_cases j <;> simp
  · rw [nw_reducedCost₀]; simp
  · rw [nw_edgeDir₀]; norm_num
  · intro i
    simp only [pivotRatio, nw_basicPoint₀, nw_edgeDir₀]
    fin_cases i <;> norm_num
  · intro j
    rw [nw_reducedCost₀]
    fin_cases j <;> norm_num
  · intro i
    simp only [pivotRatio, nw_basicPoint₀, nw_edgeDir₀]
    fin_cases i <;> norm_num

/-- The second pivot of [NW, Example 13.1] (`x₂` enters, `x₃` leaves). -/
theorem nw_pivot₁ : IsBlandPivot nwA nwb nwc {0, 2} 1 2 := by
  refine ⟨⟨nw_basis₁, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [nw_basicPoint₁]; intro j; fin_cases j <;> simp
  · rw [nw_reducedCost₁]; simp
  · rw [nw_edgeDir₁]; norm_num
  · intro i
    simp only [pivotRatio, nw_basicPoint₁, nw_edgeDir₁]
    fin_cases i <;> norm_num
  · intro j
    rw [nw_reducedCost₁]
    fin_cases j <;> norm_num
  · intro i
    simp only [pivotRatio, nw_basicPoint₁, nw_edgeDir₁]
    fin_cases i <;> norm_num

/-- **The run of [NW, Example 13.1] under Bland's rule**: from the slack basis `{x₃, x₄}` two
pivots reach the basis `{x₁, x₂}`, which passes the optimality test; its basic point
`x = (11/3, 4/3, 0, 0)` solves the program, with value `-52/3`. The book prints the multipliers,
reduced costs and values for the objective `-3 x₁ - 2 x₂` (value `-41/3`), and prints
`d = (3/2, -1/2)` instead of `-w = (3/4, 1/4)` on `(x₃, x₁)` at the second basis
(`nw_edgeDir₁`). -/
example : Relation.ReflTransGen (IsBlandStep nwA nwb nwc) {2, 3} {0, 1} ∧
    0 ≤ reducedCost nwA nwc {0, 1} ∧
    IsMinOn (nwc ⬝ᵥ ·) {x | 0 ≤ x ∧ nwA *ᵥ x = nwb} ![11 / 3, 4 / 3, 0, 0] ∧
    nwc ⬝ᵥ ![11 / 3, 4 / 3, 0, 0] = -52 / 3 := by
  have hs : 0 ≤ reducedCost nwA nwc {0, 1} := by
    rw [nw_reducedCost₂]; intro j; fin_cases j <;> norm_num
  refine ⟨.tail (.single ⟨0, 3, nw_pivot₀, by decide⟩) ⟨1, 2, nw_pivot₁, by decide⟩, hs, ?_, ?_⟩
  · have := (nw_basis₂.isMinOn_of_reducedCost_nonneg (b := nwb)
      (by rw [nw_basicPoint₂]; intro j; fin_cases j <;> simp <;> norm_num) hs).2.2.1
    rwa [nw_basicPoint₂] at this
  · simp [nwc, dotProduct, Fin.sum_univ_four]; norm_num

/-- [NW, Theorem 13.3] for Example 13.1: the optimal point is a vertex of the feasible set. -/
example : ![(11 : ℝ) / 3, 4 / 3, 0, 0] ∈ {x | 0 ≤ x ∧ nwA *ᵥ x = nwb}.extremePoints ℝ :=
  (mem_extremePoints_lp_iff_exists_isLPBasis nwA nwb nw_basis₂.rank_eq).2
    ⟨{0, 1}, nw_basis₂, by rw [nw_basicPoint₂]; intro j; fin_cases j <;> simp <;> norm_num,
      nw_basicPoint₂⟩

/-- Bland's rule terminates on Example 13.1 (bounded below by weak duality with `y = (-2, -1)`). -/
example : ∃ B, Relation.ReflTransGen (IsBlandStep nwA nwb nwc) {2, 3} B ∧ IsLPBasis nwA B ∧
    0 ≤ basicPoint nwA nwb B ∧ 0 ≤ reducedCost nwA nwc B ∧
    IsMinOn (nwc ⬝ᵥ ·) {x | 0 ≤ x ∧ nwA *ᵥ x = nwb} (basicPoint nwA nwb B) ∧
    ∀ B', ¬IsBlandStep nwA nwb nwc B B' :=
  (bland_terminates (bddBelow_lp_of_dual_feasible nwA nwb nwc ⟨![-2, -1], fun j ↦ by
    fin_cases j <;> norm_num [vecMul_nwA, nwc]⟩) nw_basis₀
    (by rw [nw_basicPoint₀]; intro j; fin_cases j <;> simp)).2

/-- [NW, Example 13.1] is nondegenerate: no feasible basic point has a zero basic component, since
`b = (5, 8)` is not a multiple of a column of `A`. -/
theorem nw_nondegenerate (B : Finset (Fin 4)) (hB : IsLPBasis nwA B)
    (hx : 0 ≤ basicPoint nwA nwb B) (i : Fin 4) (hi : i ∈ B) : 0 < basicPoint nwA nwb B i := by
  refine lt_of_le_of_ne (hx i) fun h0 ↦ ?_
  have key : ∀ (x : Fin 4 → ℝ) (j k : Fin 4), (∀ l, l ≠ j → l ≠ k → x l = 0) →
      nwA *ᵥ x = nwb → i = j ∨ i = k → x i = 0 → False := by
    intro x j k hz hAx hi h0
    have e1 := congrFun hAx 0
    have e2 := congrFun hAx 1
    simp only [nwA_mulVec, nwb] at e1 e2
    norm_num at e1 e2
    have z0 := hz 0
    have z1 := hz 1
    have z2 := hz 2
    have z3 := hz 3
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hi z0 z1 z2 z3 h0 <;> linarith
  obtain ⟨j, k, -, rfl⟩ := Finset.card_eq_two.1 hB.1
  exact key (basicPoint nwA nwb {j, k}) j k
    (fun l h1 h2 ↦ hB.basicPoint_eq_zero nwb (by simp [h1, h2])) (hB.mulVec_basicPoint nwb)
    (by simpa using hi) h0.symm

/-- **[NW, Theorem 13.4] on Example 13.1**: the program is nondegenerate and bounded below, so no
run of the simplex method is infinite, and every run from the slack basis that cannot be
continued ends at a basic optimal point. -/
example := simplex_terminates nw_nondegenerate
  (bddBelow_lp_of_dual_feasible nwA nwb nwc ⟨![-2, -1], fun j ↦ by
    fin_cases j <;> norm_num [vecMul_nwA, nwc]⟩) nw_basis₀
  (by rw [nw_basicPoint₀]; intro j; fin_cases j <;> simp)

/-- **[NW, Theorem 13.2 (ii)] and the existence of an optimal basis** on Example 13.1. -/
example : (∃ B, IsLPBasis nwA B ∧ 0 ≤ basicPoint nwA nwb B ∧
      IsMinOn (nwc ⬝ᵥ ·) {x | 0 ≤ x ∧ nwA *ᵥ x = nwb} (basicPoint nwA nwb B)) ∧
    ∃ B, IsLPBasis nwA B ∧ 0 ≤ basicPoint nwA nwb B ∧ 0 ≤ reducedCost nwA nwc B := by
  have hbdd := bddBelow_lp_of_dual_feasible nwA nwb nwc ⟨![-2, -1], fun j ↦ by
    fin_cases j <;> norm_num [vecMul_nwA, nwc]⟩
  have hfeas : ∃ x, 0 ≤ x ∧ nwA *ᵥ x = nwb :=
    ⟨_, by rw [nw_basicPoint₀]; intro j; fin_cases j <;> simp, nw_basis₀.mulVec_basicPoint nwb⟩
  refine ⟨exists_isLPBasis_isMinOn nwA nwb nwc nw_basis₀.rank_eq ?_,
    exists_isLPBasis_reducedCost_nonneg nwA nwb nwc nw_basis₀.rank_eq hfeas hbdd⟩
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_lp nwA nwb nwc hfeas hbdd
  exact ⟨x, hx, hmin⟩

/-- A degenerate program: `min -x₁` s.t. `x₁ + x₂ + x₃ = 1`, `x₁ + x₄ = 0`, `x ≥ 0`. -/
noncomputable def degA : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 1, 0; 1, 0, 0, 1]

/-- The right-hand side of the degenerate program. -/
noncomputable def degb : Fin 2 → ℝ := ![1, 0]

/-- The objective `-x₁` of the degenerate program. -/
noncomputable def degc : Fin 4 → ℝ := ![-1, 0, 0, 0]

theorem degA_mulVec (v : Fin 4 → ℝ) : degA *ᵥ v = ![v 0 + v 1 + v 2, v 0 + v 3] := by
  ext i
  fin_cases i <;> simp [degA, mulVec, dotProduct, Fin.sum_univ_four]

theorem vecMul_degA (y : Fin 2 → ℝ) : y ᵥ* degA = ![y 0 + y 1, y 0, y 0, y 1] := by
  ext j
  fin_cases j <;> simp [degA, vecMul, dotProduct, Fin.sum_univ_two]

theorem deg_basis₀ : IsLPBasis degA {2, 3} := by
  refine ⟨rfl, (linearIndepOn_col_iff degA).2 fun v hv hAv ↦ ?_⟩
  have h0 := hv 0 (by decide); have h1 := hv 1 (by decide)
  have e1 := congrFun hAv 0; have e2 := congrFun hAv 1
  simp only [degA_mulVec] at e1 e2
  ext j; fin_cases j <;> norm_num at e1 e2 ⊢ <;> linarith

theorem deg_basicPoint₀ : basicPoint degA degb {2, 3} = ![0, 0, 1, 0] :=
  (deg_basis₀.eq_basicPoint (fun j hj ↦ by fin_cases j <;> simp_all)
    (by ext i; fin_cases i <;> norm_num [degA_mulVec, degb])).symm

theorem deg_edgeDir₀ : edgeDir degA {2, 3} 0 = ![1, 0, -1, -1] :=
  (deg_basis₀.eq_edgeDir (by decide) (by simp) (fun j hj hjq ↦ by fin_cases j <;> simp_all)
    (by ext i; fin_cases i <;> norm_num [degA_mulVec])).symm

/-- **A degenerate step**: at the degenerate basis `{x₃, x₄}` (with `x₄ = 0`), Bland's rule lets
`x₁` enter and `x₄` leave with step length `0`; the basic point and the objective do not change,
and the program violates the nondegeneracy hypothesis of `simplex_terminates`. -/
example : IsBlandPivot degA degb degc {2, 3} 0 3 ∧ pivotRatio degA degb {2, 3} 0 3 = 0 ∧
    basicPoint degA degb {0, 2} = basicPoint degA degb {2, 3} ∧
    ¬∀ B, IsLPBasis degA B → 0 ≤ basicPoint degA degb B →
      ∀ i ∈ B, 0 < basicPoint degA degb B i := by
  have hs : reducedCost degA degc {2, 3} = ![-1, 0, 0, 0] := by
    rw [deg_basis₀.reducedCost_eq (y := ![0, 0]) (fun j ↦ by
      fin_cases j <;> norm_num [vecMul_degA, degc])]
    ext j; fin_cases j <;> norm_num [vecMul_degA, degc]
  have hx0 : 0 ≤ basicPoint degA degb {2, 3} := by
    rw [deg_basicPoint₀]; intro j; fin_cases j <;> norm_num
  have hpiv : IsBlandPivot degA degb degc {2, 3} 0 3 := by
    refine ⟨⟨deg_basis₀, hx0, by rw [hs]; norm_num, by rw [deg_edgeDir₀]; norm_num, ?_⟩, ?_, ?_⟩
    · intro i
      simp only [pivotRatio, deg_basicPoint₀, deg_edgeDir₀]
      fin_cases i <;> norm_num
    · intro j
      rw [hs]
      fin_cases j <;> norm_num
    · intro i
      simp only [pivotRatio, deg_basicPoint₀, deg_edgeDir₀]
      fin_cases i <;> norm_num
  have hr : pivotRatio degA degb {2, 3} 0 3 = 0 := by
    simp [pivotRatio, deg_basicPoint₀, deg_edgeDir₀]
  refine ⟨hpiv, hr, ?_, fun h ↦ ?_⟩
  · rw [show ({0, 2} : Finset (Fin 4)) = insert 0 (({2, 3} : Finset (Fin 4)).erase 3) by decide,
      hpiv.basicPoint_insert_erase, hr, zero_smul, add_zero]
  · have := h _ deg_basis₀ hx0 3 (by decide)
    rw [deg_basicPoint₀] at this
    norm_num at this

/-- **Bland's rule on the degenerate program**: it terminates at an optimal basis; `y = (0, -1)`
is dual feasible, so the program is bounded below. -/
example := bland_terminates (A := degA) (b := degb) (c := degc)
  (bddBelow_lp_of_dual_feasible degA degb degc ⟨![0, -1], fun j ↦ by
    fin_cases j <;> norm_num [vecMul_degA, degc]⟩) deg_basis₀
  (by rw [deg_basicPoint₀]; intro j; fin_cases j <;> norm_num)

/-- An unbounded program: `min -x₂` s.t. `x₁ - x₂ = 1`, `x ≥ 0`. -/
noncomputable def ubA : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

/-- The right-hand side of the unbounded program. -/
noncomputable def ubb : Fin 1 → ℝ := ![1]

/-- The objective `-x₂` of the unbounded program. -/
noncomputable def ubc : Fin 2 → ℝ := ![0, -1]

theorem ubA_mulVec (v : Fin 2 → ℝ) : ubA *ᵥ v = ![v 0 - v 1] := by
  ext i
  fin_cases i
  simp [ubA, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem ub_basis : IsLPBasis ubA {0} := by
  refine ⟨rfl, (linearIndepOn_col_iff ubA).2 fun v hv hAv ↦ ?_⟩
  have h1 := hv 1 (by decide)
  have e := congrFun hAv 0
  simp only [ubA_mulVec] at e
  ext j; fin_cases j <;> norm_num at e ⊢ <;> linarith

theorem ub_basicPoint : basicPoint ubA ubb {0} = ![1, 0] :=
  (ub_basis.eq_basicPoint (fun j hj ↦ by fin_cases j <;> simp_all)
    (by ext i; fin_cases i; norm_num [ubA_mulVec, ubb])).symm

theorem ub_reducedCost : reducedCost ubA ubc {0} = ![0, -1] := by
  rw [ub_basis.reducedCost_eq (y := 0) (fun j hj ↦ by
    fin_cases j <;> simp_all [ubc])]
  simp [ubc]

theorem ub_edgeDir : edgeDir ubA {0} 1 = ![1, 1] :=
  (ub_basis.eq_edgeDir (by decide) (by simp) (fun j hj hjq ↦ by fin_cases j <;> simp_all)
    (by ext i; fin_cases i; norm_num [ubA_mulVec])).symm

/-- **The unboundedness test**: at the basis `{x₁}` the reduced cost of `x₂` is `-1` and the
edge direction `(1, 1)` is nonnegative, so the objective is unbounded below, the dual is
infeasible, and Bland's rule stops at once, in the unbounded case. -/
example : ¬BddBelow ((ubc ⬝ᵥ ·) '' {x | 0 ≤ x ∧ ubA *ᵥ x = ubb}) ∧ (¬∃ y, y ᵥ* ubA ≤ ubc) ∧
    ¬0 ≤ reducedCost ubA ubc {0} ∧ ∀ B', ¬IsBlandStep ubA ubb ubc {0} B' := by
  have hx : 0 ≤ basicPoint ubA ubb {0} := by
    rw [ub_basicPoint]; intro j; fin_cases j <;> norm_num
  have hq : reducedCost ubA ubc {0} 1 < 0 := by rw [ub_reducedCost]; norm_num
  have hw : 0 ≤ edgeDir ubA {0} 1 := by rw [ub_edgeDir]; intro j; fin_cases j <;> norm_num
  refine ⟨ub_basis.not_bddBelow_of_edgeDir_nonneg hx hq hw,
    ub_basis.not_exists_vecMul_le_of_edgeDir_nonneg hx hq hw, fun h ↦ (h 1).not_gt hq,
    fun B' ↦ not_isBlandStep_of_test (Or.inr ⟨1, hq, fun j hj ↦ ?_, hw⟩)⟩
  fin_cases j
  · rw [ub_reducedCost] at hj; norm_num at hj
  · exact le_rfl

end SimplexMethod

/-! ### `QuadraticProgramming`, `ActiveSetMethod` -/

section ActiveSetMethod

open scoped InnerProductSpace

/-- `⟪(u, v), (w, z)⟫ = u w + v z` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem qp_inner (u v w z : ℝ) :
    ⟪(!₂[u, v] : EuclideanSpace ℝ (Fin 2)), !₂[w, z]⟫_ℝ = u * w + v * z := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- `t (u, v) = (t u, t v)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem qp_smul (t u v : ℝ) : t • (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) = !₂[t * u, t * v] := by
  ext i; fin_cases i <;> simp

/-- `(u, v) + (w, z) = (u + w, v + z)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem qp_add (u v w z : ℝ) :
    (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) + !₂[w, z] = !₂[u + w, v + z] := by
  ext i; fin_cases i <;> simp

/-- The constraint normals of [NW, Example 16.4] (indices `0, …, 4` for NW's `1, …, 5`):
`x₁ - 2 x₂ ≥ -2`, `-x₁ - 2 x₂ ≥ -6`, `-x₁ + 2 x₂ ≥ -2`, `x₁ ≥ 0`, `x₂ ≥ 0`. -/
noncomputable def qpA : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, -2], !₂[-1, -2], !₂[-1, 2], !₂[1, 0], !₂[0, 1]]

/-- The right-hand sides of [NW, Example 16.4]. -/
noncomputable def qpB : Fin 5 → ℝ := ![-2, -6, -2, 0, 0]

/-- The Hessian `G = 2 I` of `q x = (x₁ - 1)² + (x₂ - 5/2)²` in [NW, Example 16.4]. -/
noncomputable def qpG : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ _

/-- The linear term `c = (-2, -5)`: `⟪G x, x⟫ / 2 + ⟪c, x⟫` is the objective of
[NW, Example 16.4] minus the constant `29/4`. -/
noncomputable def qpC : EuclideanSpace ℝ (Fin 2) := !₂[-2, -5]

theorem qpG_apply (x : EuclideanSpace ℝ (Fin 2)) : qpG x = (2 : ℝ) • x := rfl

theorem qpG_isSymmetric : (qpG : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _).IsSymmetric := fun x y ↦ by
  simp [qpG, real_inner_smul_left, real_inner_smul_right]

theorem qpG_pos (w : EuclideanSpace ℝ (Fin 2)) (hw : w ≠ 0) : 0 < ⟪qpG w, w⟫_ℝ := by
  rw [qpG_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 hw
  positivity

theorem qpG_nonneg (w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ⟪qpG w, w⟫_ℝ := by
  rw [qpG_apply, real_inner_smul_left]
  exact mul_nonneg zero_le_two real_inner_self_nonneg

/-- Solutions of the subproblem (16.39) of [NW, Example 16.4] from the first-order conditions. -/
theorem qp_isEQPSolution {W : Finset (Fin 5)} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i ∈ W, ⟪qpA i, p⟫_ℝ = 0) {μ : Fin 5 → ℝ}
    (hμ : ∑ i ∈ W, μ i • qpA i = qpG x + qpC + qpG p) : IsEQPSolution qpG qpC qpA W x p :=
  isEQPSolution_of_sum_eq qpG_isSymmetric (fun v _ ↦ qpG_nonneg v) hp hμ

/-- `0` solves the subproblem (16.39) of [NW, Example 16.4] if the multipliers (16.42) exist. -/
theorem qp_isEQPSolution_zero {W : Finset (Fin 5)} {x : EuclideanSpace ℝ (Fin 2)} {μ : Fin 5 → ℝ}
    (hμ : ∑ i ∈ W, μ i • qpA i = qpG x + qpC) : IsEQPSolution qpG qpC qpA W x 0 :=
  qp_isEQPSolution (by simp) (by rwa [map_zero, add_zero])

/-- The step from `(2, 0)` with `W₀ = {3, 5}` (NW's numbering): `0` solves (16.39), the
multipliers are `λ̂₃ = -2`, `λ̂₅ = -1`, and constraint `3` is dropped. -/
theorem qp_drop₀ :
    IsActiveSetDrop ∅ qpG qpC qpA qpB !₂[2, 0] {2, 4} (![0, 0, -2, 0, -1] : Fin 5 → ℝ) 2 := by
  have hsum : ∑ i ∈ ({2, 4} : Finset (Fin 5)), (![0, 0, -2, 0, -1] : Fin 5 → ℝ) i • qpA i =
      qpG !₂[2, 0] + qpC := by
    ext i; fin_cases i <;> norm_num [qpA, qpG_apply, qpC, Finset.sum_insert]
  refine ⟨fun i hi ↦ ?_, qp_isEQPSolution_zero hsum, hsum, by decide, by simp, by norm_num⟩
  fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *

/-- The move from `(2, 0)` with `W₁ = {5}`: `p¹ = (-1, 0)`, `α₁ = 1`. -/
theorem qp_move₁ : IsActiveSetMove qpG qpC qpA qpB !₂[2, 0] {4} !₂[-1, 0] 1 {4} := by
  refine ⟨fun i hi ↦ ?_, qp_isEQPSolution (μ := ![0, 0, 0, 0, -5]) (fun i hi ↦ ?_) ?_, ?_,
    ⟨zero_le_one, le_rfl, fun i _ hneg ↦ ?_, Or.inl rfl⟩,
    Or.inl ⟨rfl, fun i ⟨hi', hneg', heq⟩ ↦ ?_, rfl⟩⟩
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · fin_cases i <;> norm_num [qpA, qp_inner] at *
  · ext i; fin_cases i <;> norm_num [qpA, qpG_apply, qpC]
  · norm_num [quadraticModel, qpG_apply, qpC, qp_inner, qp_smul, qp_add]
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *

/-- The drop at `(1, 0)` with `W₂ = {5}`: `λ̂₅ = -5`. -/
theorem qp_drop₂ :
    IsActiveSetDrop ∅ qpG qpC qpA qpB !₂[1, 0] {4} (![0, 0, 0, 0, -5] : Fin 5 → ℝ) 4 := by
  have hsum : ∑ i ∈ ({4} : Finset (Fin 5)), (![0, 0, 0, 0, -5] : Fin 5 → ℝ) i • qpA i =
      qpG !₂[1, 0] + qpC := by
    ext i; fin_cases i <;> norm_num [qpA, qpG_apply, qpC]
  refine ⟨fun i hi ↦ ?_, qp_isEQPSolution_zero hsum, hsum, by decide, by simp, by norm_num⟩
  fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *

/-- The move from `(1, 0)` with `W₃ = ∅`: `p³ = (0, 5/2)`, `α₃ = 3/5`, blocked by constraint `1`.
-/
theorem qp_move₃ : IsActiveSetMove qpG qpC qpA qpB !₂[1, 0] ∅ !₂[0, 5 / 2] (3 / 5) {0} := by
  have hblock : IsBlockingConstraint qpA qpB ∅ !₂[1, 0] !₂[0, 5 / 2] (3 / 5) 0 :=
    ⟨Finset.notMem_empty _, by simp [qpA, qp_inner], by norm_num [qpA, qpB, qp_inner]⟩
  refine ⟨by simp, qp_isEQPSolution (μ := 0) (by simp) ?_, ?_,
    ⟨by norm_num, by norm_num, fun i _ hneg ↦ ?_, Or.inr ⟨0, hblock⟩⟩, Or.inr ⟨0, hblock, rfl⟩⟩
  · ext i; fin_cases i <;> norm_num [qpG_apply, qpC]
  · norm_num [quadraticModel, qpG_apply, qpC, qp_inner, qp_smul, qp_add]
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *

/-- The move from `(1, 3/2)` with `W₄ = {1}`: `p⁴ = (2/5, 1/5)`, `α₄ = 1`. -/
theorem qp_move₄ :
    IsActiveSetMove qpG qpC qpA qpB !₂[1, 3 / 2] {0} !₂[2 / 5, 1 / 5] 1 {0} := by
  refine ⟨fun i hi ↦ ?_, qp_isEQPSolution (μ := ![4 / 5, 0, 0, 0, 0]) (fun i hi ↦ ?_) ?_, ?_,
    ⟨zero_le_one, le_rfl, fun i _ hneg ↦ ?_, Or.inl rfl⟩,
    Or.inl ⟨rfl, fun i ⟨hi', hneg', heq⟩ ↦ ?_, rfl⟩⟩
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · fin_cases i <;> norm_num [qpA, qp_inner] at *
  · ext i; fin_cases i <;> norm_num [qpA, qpG_apply, qpC]
  · norm_num [quadraticModel, qpG_apply, qpC, qp_inner, qp_smul, qp_add]
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *

/-- The initial state of [NW, Example 16.4]: `x⁰ = (2, 0)`, `W₀ = {3, 5}`. -/
theorem qp_state₀ : IsActiveSetState (∅ : Set (Fin 5)) qpA qpB (!₂[2, 0], {2, 4}) := by
  refine ⟨⟨by simp, fun i _ ↦ ?_⟩, by simp, fun i hi ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner]
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · rw [linearIndepOn_finset_iff]
    intro f hf i hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hf
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hf
    simp [qpA, Finset.sum_insert] at h0 h1
    fin_cases i <;> simp_all

/-- **The run of [NW, Example 16.4]**: from `x⁰ = (2, 0)` with `W₀ = {3, 5}` (NW's numbering)
the active-set method drops `3`, moves to `(1, 0)`, drops `5`, moves to `(1, 3/2)` (blocked by
`1`) and to `(7/5, 17/10)`, where it stops with `λ̂₁ = 4/5`; the end point is the solution
(Theorem 16.4) and a state. -/
example :
    Relation.ReflTransGen (IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB)
      (!₂[2, 0], {2, 4}) (!₂[7 / 5, 17 / 10], {0}) ∧
    (∀ s', ¬IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB (!₂[7 / 5, 17 / 10], {0}) s') ∧
    IsMinOn (quadraticModel 0 qpC qpG) (qpFeasibleSet ∅ qpA qpB) !₂[7 / 5, 17 / 10] := by
  have h1 : IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB (!₂[2, 0], {2, 4}) (!₂[2, 0], {4}) :=
    Or.inl ⟨_, _, qp_drop₀, Prod.ext rfl (by decide)⟩
  have h2 : IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB (!₂[2, 0], {4}) (!₂[1, 0], {4}) :=
    Or.inr ⟨_, _, qp_move₁, by norm_num [qp_smul, qp_add]⟩
  have h3 : IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB (!₂[1, 0], {4}) (!₂[1, 0], ∅) :=
    Or.inl ⟨_, _, qp_drop₂, Prod.ext rfl (by decide)⟩
  have h4 : IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB (!₂[1, 0], ∅) (!₂[1, 3 / 2], {0}) :=
    Or.inr ⟨_, _, qp_move₃, by norm_num [qp_smul, qp_add]⟩
  have h5 : IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB (!₂[1, 3 / 2], {0})
      (!₂[7 / 5, 17 / 10], {0}) :=
    Or.inr ⟨_, _, qp_move₄, by norm_num [qp_smul, qp_add]⟩
  have hrun := ((((Relation.ReflTransGen.single h1).tail h2).tail h3).tail h4).tail h5
  have hsum : ∑ i ∈ ({0} : Finset (Fin 5)), (![4 / 5, 0, 0, 0, 0] : Fin 5 → ℝ) i • qpA i =
      qpG !₂[7 / 5, 17 / 10] + qpC := by
    ext i; fin_cases i <;> norm_num [qpA, qpG_apply, qpC]
  have hs := qp_state₀.of_reflTransGen hrun
  refine ⟨hrun, not_isActiveSetStep_of_nonneg hs.linearIndepOn (qp_isEQPSolution_zero hsum) hsum
    (fun i hi _ ↦ by rw [Finset.mem_singleton.1 hi]; norm_num), ?_⟩
  exact (hs.isQPKKTPoint hsum fun i hi _ ↦ by rw [Finset.mem_singleton.1 hi]; norm_num).isMinOn
    qpG_isSymmetric qpG_nonneg

/-- **[NW, Theorem 16.5]** at `x⁰ = (2, 0)`: with `λ̂₃ = -2 < 0` and linearly independent working
normals, the solution `p = (-1, 0)` of the subproblem with `3` dropped has `⟪a₃, p⟫ > 0` and is a
descent direction; the step length `1` is the largest feasible step in `[0, 1]`. -/
example : 0 < ⟪qpA 2, !₂[-1, 0]⟫_ℝ ∧ ⟪qpG !₂[2, 0] + qpC, !₂[-1, 0]⟫_ℝ < 0 ∧
    IsGreatest {t | t ∈ Icc (0 : ℝ) 1 ∧ !₂[2, 0] + t • !₂[-1, 0] ∈ qpFeasibleSet ∅ qpA qpB} 1 := by
  obtain ⟨h1, h2, -⟩ := inner_pos_of_isEQPSolution_erase qpG_isSymmetric qp_state₀.linearIndepOn
    qp_drop₀.sum_eq qp_drop₀.mem qp_drop₀.neg (by simpa using qp_move₁.isEQPSolution)
  exact ⟨h1, h2, qp_move₁.stepLength.isGreatest qp_state₀.mem_qpFeasibleSet (by simp)
    (mem_workingNullSpace.1 qp_move₁.isEQPSolution.1)⟩

/-- **The alternative start `W₀ = {3}`** of [NW, Example 16.4] ("Further remarks"): from
`(2, 0)` the first step is `p⁰ = (1/5, 1/10)` with `α = 1`, to `(11/5, 1/10)`. -/
example : IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB (!₂[2, 0], {2})
    (!₂[11 / 5, 1 / 10], {2}) := by
  refine Or.inr ⟨!₂[1 / 5, 1 / 10], 1, ⟨fun i hi ↦ ?_,
    qp_isEQPSolution (μ := ![0, 0, -12 / 5, 0, 0]) (fun i hi ↦ ?_) ?_, ?_,
    ⟨zero_le_one, le_rfl, fun i _ hneg ↦ ?_, Or.inl rfl⟩,
    Or.inl ⟨rfl, fun i ⟨hi', hneg', heq⟩ ↦ ?_, rfl⟩⟩, ?_⟩
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · fin_cases i <;> norm_num [qpA, qp_inner] at *
  · ext i; fin_cases i <;> norm_num [qpA, qpG_apply, qpC]
  · norm_num [quadraticModel, qpG_apply, qpC, qp_inner, qp_smul, qp_add]
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · norm_num [qp_smul, qp_add]

/-- **The alternative start `W₀ = ∅`** of [NW, Example 16.4]: from `(2, 0)` the step is
`p = (-1, 5/2)` with `α = 2/3`, blocked by constraint `1`, to `(4/3, 5/3)` with `W₁ = {1}`. -/
example : IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB (!₂[2, 0], ∅)
    (!₂[4 / 3, 5 / 3], {0}) := by
  have hblock : IsBlockingConstraint qpA qpB ∅ !₂[2, 0] !₂[-1, 5 / 2] (2 / 3) 0 :=
    ⟨Finset.notMem_empty _, by norm_num [qpA, qp_inner], by norm_num [qpA, qpB, qp_inner]⟩
  refine Or.inr ⟨!₂[-1, 5 / 2], 2 / 3, ⟨by simp, qp_isEQPSolution (μ := 0) (by simp) ?_, ?_,
    ⟨by norm_num, by norm_num, fun i _ hneg ↦ ?_, Or.inr ⟨0, hblock⟩⟩, Or.inr ⟨0, hblock, rfl⟩⟩,
    ?_⟩
  · ext i; fin_cases i <;> norm_num [qpG_apply, qpC]
  · norm_num [quadraticModel, qpG_apply, qpC, qp_inner, qp_smul, qp_add]
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · norm_num [qp_smul, qp_add]

/-- **A degenerate step** (`α = 0`) of the active-set method on [NW, Example 16.4]: at the vertex
`(0, 1)` with the working set `{4}`, the solution `p = (0, 3/2)` of (16.39) is blocked at once by
the active constraint `1`, which is added; the iterate does not move. -/
example : IsActiveSetStep (∅ : Set (Fin 5)) qpG qpC qpA qpB (!₂[0, 1], {3})
    (!₂[0, 1], {0, 3}) ∧ IsActiveSetState (∅ : Set (Fin 5)) qpA qpB (!₂[0, 1], {3}) := by
  have hblock : IsBlockingConstraint qpA qpB {3} !₂[0, 1] !₂[0, 3 / 2] 0 0 :=
    ⟨by decide, by norm_num [qpA, qp_inner], by norm_num [qpA, qpB, qp_inner]⟩
  refine ⟨Or.inr ⟨!₂[0, 3 / 2], 0, ⟨fun i hi ↦ ?_,
    qp_isEQPSolution (μ := ![0, 0, 0, -2, 0]) (fun i hi ↦ ?_) ?_, ?_,
    ⟨le_rfl, zero_le_one, fun i _ hneg ↦ ?_, Or.inr ⟨0, hblock⟩⟩, Or.inr ⟨0, hblock, rfl⟩⟩, ?_⟩,
    ⟨⟨by simp, fun i _ ↦ ?_⟩, by simp, fun i hi ↦ ?_, ?_⟩⟩
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · fin_cases i <;> norm_num [qpA, qp_inner] at *
  · ext i; fin_cases i <;> norm_num [qpA, qpG_apply, qpC]
  · norm_num [quadraticModel, qpG_apply, qpC, qp_inner, qp_smul, qp_add]
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · simp
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner]
  · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
  · rw [linearIndepOn_finset_iff]
    intro f hf i hi
    rw [Finset.mem_singleton.1 hi]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hf
    simpa [qpA] using h0

/-- The constraint normal of `x ≥ 0` on `ℝ`, indexed by `Unit`. -/
def qp1A : Unit → ℝ := fun _ ↦ 1

/-- The right-hand side of `x ≥ 0`. -/
def qp1B : Unit → ℝ := fun _ ↦ 0

@[simp] theorem qp1A_apply (i : Unit) : qp1A i = 1 := rfl

@[simp] theorem qp1B_apply (i : Unit) : qp1B i = 0 := rfl

/-- The Hessian `G = 2` of `q x = x² + 2 x` on `ℝ`. -/
noncomputable def qp1G : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

theorem qp1G_isSymmetric : (qp1G : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun x y ↦ by
  simp [qp1G]
  ring

theorem qp1G_pos (w : ℝ) (hw : w ≠ 0) : 0 < ⟪qp1G w, w⟫_ℝ := by
  rw [show qp1G w = (2 : ℝ) • w from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 hw
  positivity

theorem qp1G_nonneg (w : ℝ) : 0 ≤ ⟪qp1G w, w⟫_ℝ := by
  by_cases hw : w = 0
  · simp [hw]
  · exact (qp1G_pos w hw).le

/-- Every move of the active-set method for `min x² + 2 x` s.t. `x ≥ 0` from `(1, ∅)` has
`p = -2` (the subproblem has a unique solution) and the step length `1/2`, blocked by `x ≥ 0`. -/
theorem qp1_move₀ {p α : ℝ} {W' : Finset Unit}
    (hm : IsActiveSetMove qp1G 2 qp1A qp1B 1 ∅ p α W') : p = -2 ∧ α = 1 / 2 ∧ W' = {()} := by
  have hsol : IsEQPSolution qp1G 2 qp1A ∅ 1 (-2) :=
    isEQPSolution_of_sum_eq (ι := Unit) (W := ∅) (μ := 0) qp1G_isSymmetric
      (fun v _ ↦ qp1G_nonneg v) (by simp) (by norm_num [qp1G])
  obtain rfl := hm.isEQPSolution.unique qp1G_isSymmetric (fun v _ hv ↦ qp1G_pos v hv) hsol
  have hblock : IsBlockingConstraint qp1A qp1B ∅ 1 (-2) (1 / 2) () :=
    ⟨Finset.notMem_empty _, by norm_num, by norm_num⟩
  obtain rfl := hm.stepLength.unique ⟨by norm_num, by norm_num, fun i _ hneg ↦ by norm_num,
    Or.inr ⟨(), hblock⟩⟩
  refine ⟨rfl, rfl, ?_⟩
  rcases hm.next with ⟨h1, -, -⟩ | ⟨i, -, hW⟩
  · norm_num at h1
  · rw [hW]
    rfl

/-- Every step of the active-set method for `min x² + 2 x` s.t. `x ≥ 0` from `(1, ∅)` goes to
`(0, {()})`. -/
theorem qp1_step₀ {s' : ℝ × Finset Unit}
    (h : IsActiveSetStep ∅ qp1G 2 qp1A qp1B (1, ∅) s') : s' = (0, {()}) := by
  rcases h with ⟨lam, j, hd, -⟩ | ⟨p, α, hm, hx⟩
  · exact absurd hd.mem (Finset.notMem_empty _)
  obtain ⟨rfl, rfl, hW⟩ := qp1_move₀ hm
  exact Prod.ext (by rw [hx]; norm_num) hW

/-- The move of the active-set method for `min x² + 2 x` s.t. `x ≥ 0` from `(1, ∅)`: `p = -2`,
blocked by `x ≥ 0` at `α = 1/2`. -/
theorem qp1_move₀' : IsActiveSetMove qp1G 2 qp1A qp1B 1 ∅ (-2) (1 / 2) {()} := by
  have hblock : IsBlockingConstraint qp1A qp1B ∅ 1 (-2) (1 / 2) () :=
    ⟨Finset.notMem_empty _, by norm_num, by norm_num⟩
  exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
    isEQPSolution_of_sum_eq (ι := Unit) (W := ∅) (μ := 0) qp1G_isSymmetric
      (fun v _ ↦ qp1G_nonneg v) (by simp) (by norm_num [qp1G]),
    by norm_num [quadraticModel, qp1G],
    ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num, Or.inr ⟨(), hblock⟩⟩,
    Or.inr ⟨(), hblock, rfl⟩⟩

/-- No step is possible from `(0, {()})` for `min x² + 2 x` s.t. `x ≥ 0`: the multiplier is `2`. -/
theorem qp1_end (s' : ℝ × Finset Unit) : ¬IsActiveSetStep ∅ qp1G 2 qp1A qp1B (0, {()}) s' :=
  not_isActiveSetStep_of_nonneg (ι := Unit) (W := {()}) (lam := fun _ ↦ 2) (by simp)
    (isEQPSolution_of_sum_eq (ι := Unit) (W := {()}) (μ := fun _ ↦ 2) qp1G_isSymmetric
      (fun v _ ↦ qp1G_nonneg v) (by simp) (by norm_num [qp1G])) (by norm_num [qp1G])
    (fun _ _ _ ↦ by norm_num) s'

/-- The initial state `(1, ∅)` for `min x² + 2 x` s.t. `x ≥ 0`. -/
theorem qp1_state₀ : IsActiveSetState (∅ : Set Unit) qp1A qp1B ((1 : ℝ), ∅) :=
  ⟨⟨by simp, fun _ _ ↦ by norm_num⟩, by simp, by simp, by simp⟩

/-- **[NW, Section 16.5], finite termination**, applied to `min x² + 2 x` s.t. `x ≥ 0` on `ℝ` from
`x₀ = 1` with `W₀ = ∅`: the only run is `(1, ∅) → (0, {()})` (step length `1/2`), and it stops
at the solution `0` with multiplier `2`. -/
example :
    (¬∃ s : ℕ → ℝ × Finset Unit, s 0 = (1, ∅) ∧
      ∀ k, IsActiveSetStep ∅ qp1G 2 qp1A qp1B (s k) (s (k + 1))) ∧
    (∀ s : ℝ × Finset Unit,
      Relation.ReflTransGen (IsActiveSetStep ∅ qp1G 2 qp1A qp1B) (1, ∅) s →
      (∀ s', ¬IsActiveSetStep ∅ qp1G 2 qp1A qp1B s s') →
      IsMinOn (quadraticModel 0 2 qp1G) (qpFeasibleSet ∅ qp1A qp1B) s.1 ∧
        ∀ y ∈ qpFeasibleSet ∅ qp1A qp1B,
          quadraticModel 0 2 qp1G y ≤ quadraticModel 0 2 qp1G s.1 → y = s.1) ∧
    ∃ s : ℝ × Finset Unit,
      Relation.ReflTransGen (IsActiveSetStep ∅ qp1G 2 qp1A qp1B) (1, ∅) s ∧
      IsActiveSetState ∅ qp1A qp1B s ∧ (∀ s', ¬IsActiveSetStep ∅ qp1G 2 qp1A qp1B s s') ∧
      IsMinOn (quadraticModel 0 2 qp1G) (qpFeasibleSet ∅ qp1A qp1B) s.1 := by
  have hreach : ∀ s : ℝ × Finset Unit, Relation.ReflTransGen (IsActiveSetStep ∅ qp1G 2 qp1A qp1B)
      (1, ∅) s → s = (1, ∅) ∨ s = (0, {()}) := by
    intro s h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hst ih =>
      rcases ih with rfl | rfl
      · exact Or.inr (qp1_step₀ hst)
      · exact absurd hst (qp1_end _)
  obtain ⟨h1, h2, s, hs, hst, hend, hmin, -⟩ := activeSet_terminates qp1G_isSymmetric qp1G_pos
    qp1_state₀ fun s hs p α W' hm ↦ by
      rcases hreach s hs with rfl | rfl
      · obtain ⟨-, rfl, -⟩ := qp1_move₀ hm
        norm_num
      · exact absurd (Or.inr ⟨p, α, hm, rfl⟩) (qp1_end (0 + α • p, W'))
  exact ⟨h1, h2, s, hs, hst, hend, hmin⟩

/-- The run `(1, ∅) → (0, {()}) → (0, {()}) → …` of the active-set method for `min x² + 2 x`
s.t. `x ≥ 0`, continued constantly after it stops. -/
def qp1Run : ℕ → ℝ × Finset Unit
  | 0 => (1, ∅)
  | _ + 1 => (0, {()})

/-- **[NW, Section 16.5], finite termination of one run** (`activeSet_run_terminates`) on
`min x² + 2 x` s.t. `x ≥ 0`: the run `qp1Run` takes one move with step length `1/2` and then
cannot be continued; it stops at the unique solution `0`. -/
example : ∃ n, (∀ k < n, IsActiveSetStep ∅ qp1G 2 qp1A qp1B (qp1Run k) (qp1Run (k + 1))) ∧
    IsMinOn (quadraticModel 0 2 qp1G) (qpFeasibleSet ∅ qp1A qp1B) (qp1Run n).1 := by
  obtain ⟨n, h1, -, -, h2, -⟩ := activeSet_run_terminates qp1G_isSymmetric qp1G_pos
    (s := qp1Run) qp1_state₀ fun k ↦ by
      rcases k with _ | k
      · refine Or.inr ⟨Or.inr ⟨-2, 1 / 2, qp1_move₀', by norm_num [qp1Run]⟩,
          fun p α W' hm _ ↦ ?_⟩
        obtain ⟨-, rfl, -⟩ := qp1_move₀ hm
        norm_num
      · exact Or.inl (qp1_end)
  exact ⟨n, h1, h2⟩

/-- `G = diag (1, 0)` on `ℝ²`, positive semidefinite and singular. -/
noncomputable def soscG : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight !₂[1, 0]

theorem soscG_apply (u v : ℝ) : soscG !₂[u, v] = !₂[u, 0] := by
  ext i; fin_cases i <;> simp [soscG]

theorem soscG_isSymmetric : (soscG : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _).IsSymmetric :=
  fun x y ↦ by simp [soscG, PiLp.inner_apply, Fin.sum_univ_two]

/-- **[NW, Theorem 16.5] where the second-order sufficient condition fails**: on `ℝ²` with
`G = diag (1, 0)`, `c = (-1, 0)` and the constraint `x₁ ≥ 0` (`a = (1, 0)`), at `x = 0` with
`W = {1}` the multiplier is `λ = -1 < 0`. After dropping the constraint, every `p = (1, t)`
solves the subproblem (16.43), whose Hessian `G` is singular, so [NW]'s hypothesis fails; still
`⟪a, p⟫ = 1 > 0` and the model value is `-1/2 < 0` (`inner_pos_of_isEQPSolution_erase`). -/
example (t : ℝ) :
    IsEQPSolution soscG !₂[-1, 0] (fun _ : Fin 1 ↦ !₂[1, 0]) (({0} : Finset (Fin 1)).erase 0) 0
      !₂[1, t] ∧
    ⟪soscG !₂[0, 1], !₂[0, 1]⟫_ℝ = 0 ∧ 0 < ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, t]⟫_ℝ ∧
    quadraticModel 0 (soscG 0 + !₂[-1, 0]) soscG !₂[1, t] < 0 := by
  have hsol : IsEQPSolution soscG !₂[-1, 0] (fun _ : Fin 1 ↦ !₂[1, 0])
      (({0} : Finset (Fin 1)).erase 0) 0 !₂[1, t] :=
    isEQPSolution_of_sum_eq (μ := 0) soscG_isSymmetric (fun v _ ↦ by
      simp [soscG, PiLp.inner_apply, Fin.sum_univ_two, mul_self_nonneg]) (by simp)
      (by rw [soscG_apply, map_zero]; ext i; fin_cases i <;> simp)
  have ha : LinearIndepOn ℝ (fun _ : Fin 1 ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
      (({0} : Finset (Fin 1)) : Set (Fin 1)) := by
    rw [linearIndepOn_finset_iff]
    intro f hf i hi
    rw [Finset.mem_singleton.1 hi]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hf
    simpa using h0
  obtain ⟨h1, -, h3⟩ := inner_pos_of_isEQPSolution_erase (lam := fun _ ↦ -1) soscG_isSymmetric ha
    (by rw [map_zero, zero_add]; ext i; fin_cases i <;> simp) (Finset.mem_singleton_self 0)
    (by norm_num) hsol
  exact ⟨hsol, by rw [soscG_apply, qp_inner]; ring, h1, h3⟩

/-- **[NW, Example 16.4] with an equality constraint**: with the first constraint as an equality
(`E = {1}` in [NW]'s numbering), the solution `(7/5, 17/10)` with `W = {1}` is a state of the
active-set method from which no step is possible, a KKT point and a global solution
(`isMinOn_qpFeasibleSet_iff`); conversely the KKT conditions are necessary
(`IsLocalMinOn.exists_isQPKKTPoint`). -/
example : IsActiveSetState ({0} : Set (Fin 5)) qpA qpB (!₂[7 / 5, 17 / 10], {0}) ∧
    (∀ s', ¬IsActiveSetStep ({0} : Set (Fin 5)) qpG qpC qpA qpB (!₂[7 / 5, 17 / 10], {0}) s') ∧
    IsMinOn (quadraticModel 0 qpC qpG) (qpFeasibleSet {0} qpA qpB) !₂[7 / 5, 17 / 10] ∧
    ∃ lam, IsQPKKTPoint {0} qpG qpC qpA qpB !₂[7 / 5, 17 / 10] lam := by
  have hs : IsActiveSetState ({0} : Set (Fin 5)) qpA qpB (!₂[7 / 5, 17 / 10], {0}) := by
    refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ by simpa using hi, fun i hi ↦ ?_, ?_⟩
    · rw [Set.mem_singleton_iff.1 hi]
      norm_num [qpA, qpB, qp_inner]
    · fin_cases i <;> norm_num [qpA, qpB, qp_inner] at *
    · rw [Finset.mem_singleton.1 hi]
      norm_num [qpA, qpB, qp_inner]
    · rw [linearIndepOn_finset_iff]
      intro f hf i hi
      rw [Finset.mem_singleton.1 hi]
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hf
      simpa [qpA] using h0
  have hsum : ∑ i ∈ ({0} : Finset (Fin 5)), (![4 / 5, 0, 0, 0, 0] : Fin 5 → ℝ) i • qpA i =
      qpG !₂[7 / 5, 17 / 10] + qpC := by
    ext i; fin_cases i <;> norm_num [qpA, qpG_apply, qpC]
  have hnn : ∀ i ∈ ({0} : Finset (Fin 5)), i ∉ ({0} : Set (Fin 5)) →
      0 ≤ (![4 / 5, 0, 0, 0, 0] : Fin 5 → ℝ) i := fun i hi _ ↦ by
    rw [Finset.mem_singleton.1 hi]
    norm_num
  have hmin := (isMinOn_qpFeasibleSet_iff qpG_isSymmetric qpG_nonneg hs.mem_qpFeasibleSet).2
    ⟨_, hs.isQPKKTPoint hsum hnn⟩
  exact ⟨hs, not_isActiveSetStep_of_nonneg hs.linearIndepOn (qp_isEQPSolution_zero hsum) hsum hnn,
    hmin, IsLocalMinOn.exists_isQPKKTPoint qpG_isSymmetric hmin.isLocalMinOn hs.mem_qpFeasibleSet⟩

end ActiveSetMethod

/-! ### `InteriorPointLP` -/

section InteriorPointLP

open Matrix

/-- The constraint `x₁ + x₂ = 1` of the program `min x₁ + 2 x₂` s.t. `x₁ + x₂ = 1`, `x ≥ 0`. -/
def ipA : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

/-- The right-hand side `1`. -/
def ipb : Fin 1 → ℝ := ![1]

/-- The objective `x₁ + 2 x₂`. -/
def ipc : Fin 2 → ℝ := ![1, 2]

theorem ipA_mulVec (v : Fin 2 → ℝ) : ipA *ᵥ v = ![v 0 + v 1] := by
  ext i; fin_cases i; simp [ipA, mulVec, dotProduct, Fin.sum_univ_two]

theorem vecMul_ipA (y : Fin 1 → ℝ) : y ᵥ* ipA = ![y 0, y 0] := by
  ext j; fin_cases j <;> simp [ipA, vecMul, dotProduct]

theorem ipA_rank : ipA.rank = Fintype.card (Fin 1) := by
  refine IsLPBasis.rank_eq (B := {0}) ⟨rfl, (linearIndepOn_col_iff ipA).2 fun v hv hAv ↦ ?_⟩
  have h1 := hv 1 (by decide)
  have h0 := congrFun hAv 0
  simp [ipA_mulVec, h1] at h0
  ext j; fin_cases j <;> simp [h0, h1]

/-- The point `((2/3, 1/3), 0, (1, 2))` of the central path, with `τ = 2/3`. -/
def ipCentral : LPTriple (Fin 1) (Fin 2) := (![2 / 3, 1 / 3], ![0], ![1, 2])

/-- The search direction at `ipCentral` with `σ = 1/2`. -/
def ipDir : LPTriple (Fin 1) (Fin 2) := (![1 / 15, -1 / 15], ![3 / 5], ![-3 / 5, -3 / 5])

/-- The next iterate of Algorithm 14.2, with the unit step. -/
def ipNext : LPTriple (Fin 1) (Fin 2) := (![11 / 15, 4 / 15], ![3 / 5], ![2 / 5, 7 / 5])

theorem ip_dualityMeasure_central : dualityMeasure ipCentral.1 ipCentral.2.2 = 2 / 3 := by
  simp [dualityMeasure, ipCentral, dotProduct, Fin.sum_univ_two]; norm_num

theorem ip_dualityMeasure_next : dualityMeasure ipNext.1 ipNext.2.2 = 1 / 3 := by
  simp [dualityMeasure, ipNext, dotProduct, Fin.sum_univ_two]; norm_num

theorem ip_isCentralPathPoint : IsCentralPathPoint ipA ipb ipc (2 / 3) ipCentral := by
  refine ⟨⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · ext j; fin_cases j <;> simp [ipCentral, vecMul_ipA, ipc]
  · ext i; fin_cases i; simp [ipCentral, ipA_mulVec, ipb]; norm_num
  all_goals fin_cases i <;> norm_num [ipCentral]

theorem ip_isPrimalDualDirection : IsPrimalDualDirection ipA (1 / 2) ipCentral ipDir := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · ext j; fin_cases j <;> simp [ipDir, vecMul_ipA] <;> norm_num
  · ext i; fin_cases i; simp [ipDir, ipA_mulVec]; norm_num
  · rw [ip_dualityMeasure_central]
    fin_cases i <;> simp [ipCentral, ipDir] <;> norm_num

theorem ip_add_dir : ipCentral + (1 : ℝ) • ipDir = ipNext := by
  simp only [one_smul, ipCentral, ipDir, ipNext, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;> simp <;> norm_num

theorem ip_next_mem : ipNext ∈ lpWideNbhd ipA ipb ipc (1 / 2) := by
  refine ⟨⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · ext j; fin_cases j <;> simp [ipNext, vecMul_ipA, ipc] <;> norm_num
  · ext i; fin_cases i; simp [ipNext, ipA_mulVec, ipb]; norm_num
  · fin_cases i <;> norm_num [ipNext]
  · fin_cases i <;> norm_num [ipNext]
  · rw [ip_dualityMeasure_next]
    fin_cases i <;> simp [ipNext] <;> norm_num

/-- One step of [NW, Algorithm 14.2][NW] with `γ = 1/2`, `σ = 1/2`, unit step length, and
Theorem 14.3 and Lemma 14.2 for it. -/
example : IsLongStepMax ipA ipb ipc (1 / 2) (1 / 2) (1 / 2) ipCentral ipNext ∧
    dualityMeasure ipNext.1 ipNext.2.2 ≤
      (1 - longStepDelta (1 / 2) (1 / 2) (1 / 2) / 2) * (2 / 3) ∧
    √(∑ i, (ipDir.1 i * ipDir.2.2 i) ^ 2) ≤
      √2 / 4 * ((1 + 1 / (1 / 2)) * (2 * (2 / 3))) := by
  have hc := (ip_isCentralPathPoint.mem_lpWideNbhd (γ := 1 / 2) (by norm_num))
  have hstep : IsLongStepMax ipA ipb ipc (1 / 2) (1 / 2) (1 / 2) ipCentral ipNext :=
    ⟨1 / 2, ⟨le_rfl, le_rfl⟩, ipDir, ip_isPrimalDualDirection, 1,
      ⟨⟨⟨zero_le_one, le_rfl⟩, by rw [ip_add_dir]; exact ip_next_mem⟩, fun α hα ↦ hα.1.2⟩,
      ip_add_dir.symm.trans (by rw [one_smul])⟩
  refine ⟨hstep, ?_, ?_⟩
  · have := (hstep.isLongStep hc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).dualityMeasure_le (lpStrictPrimalDualSet_subset hc.1) (by norm_num)
      (by norm_num) (by norm_num)
    simpa [ip_dualityMeasure_central] using this
  · have := ip_isPrimalDualDirection.sqrt_sum_mul_sq_le_of_mem_lpWideNbhd hc (by norm_num)
      (by norm_num) (by norm_num)
    simpa [ip_dualityMeasure_central] using this

/-- The search direction at `ipCentral` with `σ = 1/4`. -/
def ipDir' : LPTriple (Fin 1) (Fin 2) := (![1 / 10, -1 / 10], ![9 / 10], ![-9 / 10, -9 / 10])

/-- The next iterate of Algorithm 14.2 with `γ = 3/4`, `σ = 1/4`: the largest step is `5/6`,
where `x₁ s₁ = γ μ`. -/
def ipNext' : LPTriple (Fin 1) (Fin 2) := (![3 / 4, 1 / 4], ![3 / 4], ![1 / 4, 5 / 4])

theorem ip_isPrimalDualDirection' : IsPrimalDualDirection ipA (1 / 4) ipCentral ipDir' := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · ext j; fin_cases j <;> simp [ipDir', vecMul_ipA] <;> norm_num
  · ext i; fin_cases i; simp [ipDir', ipA_mulVec]; norm_num
  · rw [ip_dualityMeasure_central]
    fin_cases i <;> simp [ipCentral, ipDir'] <;> norm_num

theorem ip_add_dir' : ipCentral + (5 / 6 : ℝ) • ipDir' = ipNext' := by
  simp only [ipCentral, ipDir', ipNext', Prod.smul_mk, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;> simp <;> norm_num

theorem ip_next_mem' : ipNext' ∈ lpWideNbhd ipA ipb ipc (3 / 4) := by
  have hμ : dualityMeasure ipNext'.1 ipNext'.2.2 = 1 / 4 := by
    simp [dualityMeasure, ipNext', dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · ext j; fin_cases j <;> simp [ipNext', vecMul_ipA, ipc] <;> norm_num
  · ext i; fin_cases i; simp [ipNext', ipA_mulVec, ipb]; norm_num
  · fin_cases i <;> norm_num [ipNext']
  · fin_cases i <;> norm_num [ipNext']
  · rw [hμ]
    fin_cases i <;> norm_num [ipNext']

/-- The largest step `5/6 < 1` of [NW, (14.20)][NW] from the central point with `γ = 3/4`,
`σ = 1/4`: the boundary of `N₋∞(3/4)` binds (`x₁ s₁ ≥ γ μ` fails for larger steps). -/
theorem ip_isGreatest : IsGreatest {α ∈ Icc (0 : ℝ) 1 |
    ipCentral + α • ipDir' ∈ lpWideNbhd ipA ipb ipc (3 / 4)} (5 / 6) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, by rw [ip_add_dir']; exact ip_next_mem'⟩, ?_⟩
  rintro α ⟨⟨hα0, -⟩, hα⟩
  have h := hα.2 0
  rw [ip_isPrimalDualDirection'.dualityMeasure_add_smul, ip_dualityMeasure_central] at h
  simp [ipCentral, ipDir'] at h
  nlinarith

/-- A step of [NW, Algorithm 14.2][NW] with `σ ∈ [σmin, σmax] = [1/4, 3/4]` where the
neighborhood binds: the largest step is `α = 5/6 ∈ [ᾱ, 1)`; Theorem 14.3 for NW's rule. -/
example : IsLongStepMax ipA ipb ipc (3 / 4) (1 / 4) (3 / 4) ipCentral ipNext' ∧
    longStepBound (3 / 4) (1 / 4) 2 ≤ 5 / 6 ∧ (5 / 6 : ℝ) < 1 ∧
    dualityMeasure ipNext'.1 ipNext'.2.2 ≤
      (1 - longStepDelta (3 / 4) (1 / 4) (3 / 4) / 2) * (2 / 3) := by
  have hc := ip_isCentralPathPoint.mem_lpWideNbhd (γ := 3 / 4) (by norm_num)
  have hstep : IsLongStepMax ipA ipb ipc (3 / 4) (1 / 4) (3 / 4) ipCentral ipNext' :=
    ⟨1 / 4, ⟨le_rfl, by norm_num⟩, ipDir', ip_isPrimalDualDirection', 5 / 6, ip_isGreatest,
      ip_add_dir'.symm⟩
  refine ⟨hstep, ?_, by norm_num, ?_⟩
  · -- the step `ᾱ` of (14.27) stays in the neighborhood, so the largest step is at least `ᾱ`
    have := ip_isGreatest.2 ⟨⟨longStepBound_nonneg (by norm_num) (by norm_num) (by norm_num) _,
      (longStepBound_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (N := 2) (by norm_num)).le⟩,
      ip_isPrimalDualDirection'.add_smul_mem_lpWideNbhd hc (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (longStepBound_nonneg (by norm_num) (by norm_num)
        (by norm_num) _) le_rfl⟩
    simpa using this
  · have := hstep.dualityMeasure_le hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [ip_dualityMeasure_central] using this

/-- [NW, Theorem 14.4][NW] on a run of Algorithm 14.2 from the central point, with `γ = 1/2` and
`σ ∈ [1/4, 3/4]`; the iterates `(x k, s k)` have a cluster point, it is a primal–dual solution,
and since `A` has full row rank the triples have a cluster point as well. -/
example : ∃ p : ℕ → LPTriple (Fin 1) (Fin 2), p 0 = ipCentral ∧
    (∀ k, IsLongStepMax ipA ipb ipc (1 / 2) (1 / 4) (3 / 4) (p k) (p (k + 1))) ∧
    (∀ k : ℕ, 2 / longStepDelta (1 / 2) (1 / 4) (3 / 4) * Real.log (1 / (1 / 10)) ≤ k →
      dualityMeasure (p k).1 (p k).2.2 ≤ 1 / 10 * (2 / 3)) ∧
    (∃ x' s', MapClusterPt (x', s') atTop (fun k ↦ ((p k).1, (p k).2.2)) ∧
      IsMinOn (fun x ↦ ipc ⬝ᵥ x) {x | 0 ≤ x ∧ ipA *ᵥ x = ipb} x') ∧
    ∃ p', MapClusterPt p' atTop p ∧
      IsMinOn (fun x ↦ ipc ⬝ᵥ x) {x | 0 ≤ x ∧ ipA *ᵥ x = ipb} p'.1 := by
  have hc := (ip_isCentralPathPoint.mem_lpWideNbhd (γ := 1 / 2) (by norm_num))
  obtain ⟨p, hp0, hp⟩ := exists_seq_isLongStepMax (σmin := 1 / 4) (σmax := 3 / 4) hc
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp0' : p 0 ∈ lpWideNbhd ipA ipb ipc (1 / 2) := hp0 ▸ hc
  have hrun := longStepMax_isLongStep hp0' hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨p, hp0, hp, fun k hk ↦ ?_, ?_, ?_⟩
  · have := longStepMax_dualityMeasure_le hp0' hp (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (ε := 1 / 10) (by norm_num) (k := k) (by simpa using hk)
    rwa [hp0, ip_dualityMeasure_central] at this
  · obtain ⟨⟨x', s'⟩, hz⟩ := longStep_exists_mapClusterPt hp0' hrun (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨y, -, hmin, -⟩ := longStep_isMinOn_of_mapClusterPt_fst_snd hp0' hrun (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz
    exact ⟨x', s', hz, hmin⟩
  · obtain ⟨p', hp'⟩ := longStep_exists_mapClusterPt_of_rank_eq ipA_rank hp0' hrun (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨p', hp', (longStep_isMinOn_of_mapClusterPt hp0' hrun (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hp').2.1⟩

/-- `σmin > 0` is needed for the largest step of [NW, (14.20)][NW]: for `min x` s.t. `x ≥ 0`
(no equality constraints), the triple `(1, –, 1)` and `σ = 0`, the steps that keep the triple in
`N₋∞(1/2)` form `[0, 1)`, which has no largest element. -/
example : IsPrimalDualDirection (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 (![1], 0, ![1]) (![-1], 0, 0) ∧
    ¬ ∃ α, IsGreatest {α ∈ Icc (0 : ℝ) 1 | ((![1], 0, ![1]) : LPTriple (Fin 0) (Fin 1)) +
      α • (![-1], 0, 0) ∈ lpWideNbhd (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 ![1] (1 / 2)} α := by
  have hd : IsPrimalDualDirection (0 : Matrix (Fin 0) (Fin 1) ℝ) 0
      ((![1], 0, ![1]) : LPTriple (Fin 0) (Fin 1)) (![-1], 0, 0) := by
    refine ⟨by simp, by simp, fun i ↦ ?_⟩
    fin_cases i
    simp [dualityMeasure, dotProduct]
  refine ⟨hd, fun ⟨α, ⟨hα, hmem⟩, hmax⟩ ↦ ?_⟩
  have hlt : α < 1 := by
    have := hmem.1.2.2.1 0
    simp at this
    linarith
  have hmem' : ∀ β ∈ Ico (0 : ℝ) 1, ((![1], 0, ![1]) : LPTriple (Fin 0) (Fin 1)) +
      β • (![-1], 0, 0) ∈ lpWideNbhd (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 ![1] (1 / 2) := by
    intro β hβ
    refine ⟨⟨by ext j; fin_cases j; simp, by ext i; exact i.elim0, fun i ↦ ?_, fun i ↦ ?_⟩,
      fun i ↦ ?_⟩ <;> fin_cases i
    · simp; linarith [hβ.2]
    · simp
    · simp [dualityMeasure, dotProduct]; linarith [hβ.2]
  have := hmax ⟨⟨by linarith [hα.1], by linarith⟩, hmem' ((α + 1) / 2)
    ⟨by linarith [hα.1], by linarith⟩⟩
  linarith

/-- The short-step method from the central point with `θ = 2/5`, `σ = 1 - 2 / (5 √2)`. -/
example : ∃ p : ℕ → LPTriple (Fin 1) (Fin 2), p 0 = ipCentral ∧
    (∀ k, IsShortStep ipA (1 - 2 / (5 * √(Fintype.card (Fin 2)))) (p k) (p (k + 1))) ∧
    ∀ k : ℕ, 5 * √(Fintype.card (Fin 2)) / 2 * Real.log (1 / (1 / 10)) ≤ k →
      dualityMeasure (p k).1 (p k).2.2 ≤ 1 / 10 * (2 / 3) := by
  have hc := ip_isCentralPathPoint.mem_lpTwoNormNbhd (θ := 2 / 5) (by norm_num)
  obtain ⟨hσ, hσ1, hcond⟩ := shortStep_classical_cond (Fintype.card (Fin 2)) (by simp)
  obtain ⟨p, hp0, hp⟩ := exists_seq_isShortStep hc (by norm_num) (by norm_num) (by linarith) hσ1
    hcond
  refine ⟨p, hp0, hp, fun k hk ↦ ?_⟩
  have := shortStep_dualityMeasure_le (hp0 ▸ hc) hp (ε := 1 / 10) (by norm_num) hk
  rwa [hp0, ip_dualityMeasure_central] at this

/-- The central path: unique existence for `τ = 2/3` (full row rank), the barrier problem, and
the nonsingular Newton matrix. -/
example : (∃! p, IsCentralPathPoint ipA ipb ipc (2 / 3) p) ∧
    IsMinOn (lpBarrier ipc (2 / 3)) {x | (∀ i, 0 < x i) ∧ ipA *ᵥ x = ipb} ipCentral.1 ∧
    ∃! d : LPTriple (Fin 1) (Fin 2), d.2.1 ᵥ* ipA + d.2.2 = 0 ∧ ipA *ᵥ d.1 = 0 ∧
      ∀ i, ipCentral.2.2 i * d.1 i + ipCentral.1 i * d.2.2 i = 1 :=
  ⟨existsUnique_isCentralPathPoint ipA_rank ⟨_, ip_isCentralPathPoint.1⟩ (by norm_num),
    ip_isCentralPathPoint.isMinOn_lpBarrier,
    existsUnique_lpNewton ipA_rank ip_isCentralPathPoint.1.2.2.1
      ip_isCentralPathPoint.1.2.2.2 0 0 fun _ ↦ 1⟩

/-- A primal–dual optimal point: `μ = 0` at the feasible triple `((1, 0), 1, (0, 1))`. -/
example : IsMinOn (fun x ↦ ipc ⬝ᵥ x) {x | 0 ≤ x ∧ ipA *ᵥ x = ipb} ![1, 0] := by
  have hF : ((![1, 0], ![1], ![0, 1]) : LPTriple (Fin 1) (Fin 2)) ∈
      lpPrimalDualSet ipA ipb ipc := by
    refine ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext j; fin_cases j <;> simp [vecMul_ipA, ipc]; norm_num
    · ext i; fin_cases i; simp [ipA_mulVec, ipb]
    all_goals fin_cases i <;> simp
  exact (lp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero hF
    (by simp [dualityMeasure, dotProduct, Fin.sum_univ_two])).1

end InteriorPointLP

/-! ### `InteriorPointQP` -/

section InteriorPointQP

open Matrix

/-- The singular positive semidefinite matrix `diag (1, 0)` of the program
`min ½ x₁² + x₂` s.t. `x ≥ 0`. -/
def iqG : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]

/-- The constraint matrix `1` (the constraints `x ≥ 0`). -/
def iqA : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- The right-hand side `0`. -/
def iqb : Fin 2 → ℝ := 0

/-- The linear term `x₂`. -/
def iqc : Fin 2 → ℝ := ![0, 1]

theorem iqG_posSemidef : iqG.PosSemidef :=
  PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp

theorem iqG_mulVec (v : Fin 2 → ℝ) : iqG *ᵥ v = ![v 0, 0] := by
  ext i; fin_cases i <;> simp [iqG, mulVec_diagonal]

theorem iqA_ker (v : Fin 2 → ℝ) (_ : iqG *ᵥ v = 0) (hA : iqA *ᵥ v = 0) : v = 0 := by
  simpa [iqA] using hA

/-- The point `((1, 1), (1, 1), (1, 1))` of the central path, with `τ = 1`. -/
def iqCentral : QPTriple (Fin 2) (Fin 2) := (![1, 1], ![1, 1], ![1, 1])

/-- The direction of the feasible methods at `iqCentral` with `σ = 1/2`; `Δyᵀ Δλ = 1/16 > 0`. -/
def iqDir : QPTriple (Fin 2) (Fin 2) := (![-1 / 4, -1 / 2], ![-1 / 4, -1 / 2], ![-1 / 4, 0])

/-- The next iterate, with the unit step. -/
def iqNext : QPTriple (Fin 2) (Fin 2) := (![3 / 4, 1 / 2], ![3 / 4, 1 / 2], ![3 / 4, 1])

theorem iq_dualityMeasure_central : dualityMeasure iqCentral.2.1 iqCentral.2.2 = 1 := by
  simp [dualityMeasure, iqCentral, dotProduct, Fin.sum_univ_two]

theorem iq_dualityMeasure_next : dualityMeasure iqNext.2.1 iqNext.2.2 = 17 / 32 := by
  simp [dualityMeasure, iqNext, dotProduct, Fin.sum_univ_two]; norm_num

theorem iq_isQPCentralPathPoint : IsQPCentralPathPoint iqG iqA iqb iqc 1 iqCentral := by
  refine ⟨⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · ext j; fin_cases j <;> simp [qpDualResidual, iqCentral, iqG_mulVec, iqA, iqc]
  · ext i; fin_cases i <;> simp [qpPrimalResidual, iqCentral, iqA, iqb]
  all_goals fin_cases i <;> norm_num [iqCentral]

theorem iq_isQPDirection : IsQPDirection iqG iqA 0 0 (1 / 2) iqCentral iqDir := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · ext j; fin_cases j <;> simp [iqDir, iqG_mulVec, iqA]
  · ext i; fin_cases i <;> simp [iqDir, iqA]
  · rw [iq_dualityMeasure_central]
    fin_cases i <;> simp [iqCentral, iqDir] <;> norm_num

theorem iq_add_dir : iqCentral + (1 : ℝ) • iqDir = iqNext := by
  simp only [one_smul, iqCentral, iqDir, iqNext, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;> simp <;> norm_num

theorem iq_next_mem : iqNext ∈ qpWideNbhd iqG iqA iqb iqc (1 / 2) := by
  refine ⟨⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · ext j; fin_cases j <;> simp [qpDualResidual, iqNext, iqG_mulVec, iqA, iqc]
  · ext i; fin_cases i <;> simp [qpPrimalResidual, iqNext, iqA, iqb]
  · fin_cases i <;> norm_num [iqNext]
  · fin_cases i <;> norm_num [iqNext]
  · rw [iq_dualityMeasure_next]
    fin_cases i <;> norm_num [iqNext]

/-- The quadratic term of `μ(α)` is exercised: for the singular `G = diag (1, 0)`,
`Δyᵀ Δλ = Δxᵀ G Δx = 1/16 > 0`, and `μ(α) = 1 - α / 2 + α² / 32`. -/
example : iqG *ᵥ ![0, 1] = 0 ∧
    iqDir.2.1 ⬝ᵥ iqDir.2.2 = iqDir.1 ⬝ᵥ iqG *ᵥ iqDir.1 ∧ 0 < iqDir.2.1 ⬝ᵥ iqDir.2.2 ∧
    ∀ α : ℝ, dualityMeasure (iqCentral + α • iqDir).2.1 (iqCentral + α • iqDir).2.2 =
      1 - α / 2 + α ^ 2 / 32 := by
  refine ⟨by simp [iqG_mulVec], iq_isQPDirection.dotProduct_eq, ?_, fun α ↦ ?_⟩
  · simp [iqDir, dotProduct, Fin.sum_univ_two]
  · rw [iq_isQPDirection.dualityMeasure_add_smul, iq_dualityMeasure_central]
    have : dualityMeasure iqDir.2.1 iqDir.2.2 = 1 / 32 := by
      simp [dualityMeasure, iqDir, dotProduct, Fin.sum_univ_two]; norm_num
    rw [this]
    ring

theorem iq_isQPLongStepMax :
    IsQPLongStepMax iqG iqA iqb iqc (1 / 2) (1 / 2) (1 / 2) iqCentral iqNext :=
  ⟨1 / 2, ⟨le_rfl, le_rfl⟩, iqDir, iq_isQPDirection, 1,
    ⟨⟨⟨zero_le_one, le_rfl⟩, by rw [iq_add_dir]; exact iq_next_mem, by
      rw [iq_add_dir, iq_dualityMeasure_next, iq_dualityMeasure_central]; norm_num⟩,
      fun _ hα ↦ hα.1.2⟩, iq_add_dir.symm⟩

/-- One step of the long-step method for convex quadratic programs with `γ = σ = 1/2` and unit
step length, as a step with the largest and with an admissible step length, and the decrease of
`μ` for it. -/
example : IsQPLongStep iqG iqA iqb iqc (1 / 2) (1 / 2) (1 / 2) iqCentral iqNext ∧
    dualityMeasure iqNext.2.1 iqNext.2.2 ≤
      (1 - qpLongStepDelta (1 / 2) (1 / 2) (1 / 2) / 2) * 1 := by
  have hc := iq_isQPCentralPathPoint.mem_qpWideNbhd (γ := 1 / 2) (by norm_num)
  refine ⟨iq_isQPLongStepMax.isQPLongStep iqG_posSemidef hc (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), ?_⟩
  have := iq_isQPLongStepMax.dualityMeasure_le iqG_posSemidef hc (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  simpa [iq_dualityMeasure_central] using this

/-- A run of the long-step method with the largest step lengths, `γ = 1/2` and
`σ ∈ [1/4, 3/4]`, from the central point: the complexity bound, the gap of the iterates, and a
cluster point of the triples (here `ker G ∩ ker A = 0`), which solves the program. -/
example : ∃ p : ℕ → QPTriple (Fin 2) (Fin 2), p 0 = iqCentral ∧
    (∀ k, IsQPLongStepMax iqG iqA iqb iqc (1 / 2) (1 / 4) (3 / 4) (p k) (p (k + 1))) ∧
    (∀ k : ℕ, 2 / qpLongStepDelta (1 / 2) (1 / 4) (3 / 4) * Real.log (1 / (1 / 10)) ≤ k →
      dualityMeasure (p k).2.1 (p k).2.2 ≤ 1 / 10) ∧
    (∀ k, qpObjective iqG iqc (p k).1 - qpWolfeDual iqG iqb (p k).1 (p k).2.2 ≤
      2 * (1 - qpLongStepDelta (1 / 2) (1 / 4) (3 / 4) / 2) ^ k) ∧
    ∃ p', MapClusterPt p' atTop p ∧
      IsMinOn (qpObjective iqG iqc) {x | iqb ≤ iqA *ᵥ x} p'.1 := by
  have hc := iq_isQPCentralPathPoint.mem_qpWideNbhd (γ := 1 / 2) (by norm_num)
  obtain ⟨p, hp0, hp⟩ := exists_seq_isQPLongStepMax iqG_posSemidef hc (σmin := 1 / 4)
    (σmax := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h0 : p 0 ∈ qpWideNbhd iqG iqA iqb iqc (1 / 2) := hp0 ▸ hc
  have hl := qpLongStepMax_isQPLongStep iqG_posSemidef h0 hp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨p', hp'⟩ := qpLongStep_exists_mapClusterPt_of_ker iqG_posSemidef iqA_ker h0 hl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p, hp0, hp, fun k hk ↦ ?_, fun k ↦ ?_, p', hp',
    (qpLongStep_isMinOn_of_mapClusterPt iqG_posSemidef h0 hl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hp').2.1⟩
  swap
  · have := (qpLongStep_value_le iqG_posSemidef h0 hl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) k).1
    simpa [hp0, iq_dualityMeasure_central] using this
  have := qpLongStepMax_dualityMeasure_le iqG_posSemidef h0 hp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (ε := 1 / 10) (by norm_num) (k := k)
    (by simpa using hk)
  rwa [hp0, iq_dualityMeasure_central, mul_one] at this

/-- **Different step lengths may increase the dual residual** [NW, (16.64), (16.65)][NW]: from
the feasible central point, the step with `αp = 1`, `αd = 0` gives `r_d = (αp - αd) G Δx ≠ 0`,
while the primal residual stays `0`. -/
example : qpDualResidual iqG iqA iqc iqCentral = 0 ∧
    qpDualResidual iqG iqA iqc (qpStep iqCentral iqDir 1 0) = ![-1 / 4, 0] ∧
    qpPrimalResidual iqA iqb (qpStep iqCentral iqDir 1 0) = 0 := by
  have hd := iq_isQPCentralPathPoint.1.1
  have hp := iq_isQPCentralPathPoint.1.2.1
  have hdir : IsQPDirection iqG iqA (qpDualResidual iqG iqA iqc iqCentral)
      (qpPrimalResidual iqA iqb iqCentral) (1 / 2) iqCentral iqDir := by
    rw [hd, hp]; exact iq_isQPDirection
  obtain ⟨h1, h2⟩ := hdir.qpResidual_qpStep_eq 1 0
  refine ⟨hd, ?_, by rw [h1, hp, smul_zero]⟩
  rw [h2, hd, smul_zero, zero_add, iqG_mulVec]
  ext i; fin_cases i <;> simp [iqDir]

/-- The fraction-to-the-boundary rule (16.66) with `τ = 1/2` allows the unit step for the
slacks, and keeps them positive. -/
example : IsGreatest (fractionToBoundarySet (1 / 2) iqCentral.2.1 iqDir.2.1) 1 ∧
    ∀ i, 0 < iqCentral.2.1 i + 1 * iqDir.2.1 i := by
  have h : (1 : ℝ) ∈ fractionToBoundarySet (1 / 2) iqCentral.2.1 iqDir.2.1 :=
    ⟨⟨one_pos, le_rfl⟩, fun i ↦ by fin_cases i <;> norm_num [iqCentral, iqDir]⟩
  exact ⟨⟨h, fun _ hα ↦ hα.1.2⟩, pos_of_mem_fractionToBoundarySet (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [iqCentral]) h⟩

/-- A binding fraction-to-the-boundary step: with `τ = 1/4` the largest step for the slacks is
`1/2`, the largest for the multipliers is `1`, and the step (16.64) with these step lengths
keeps `y` and `λ` positive. -/
example : IsGreatest (fractionToBoundarySet (1 / 4) iqCentral.2.1 iqDir.2.1) (1 / 2) ∧
    IsGreatest (fractionToBoundarySet (1 / 4) iqCentral.2.2 iqDir.2.2) 1 ∧
    (∀ i, 0 < (qpStep iqCentral iqDir (1 / 2) 1).2.1 i) ∧
    ∀ i, 0 < (qpStep iqCentral iqDir (1 / 2) 1).2.2 i := by
  have h1 : (1 / 2 : ℝ) ∈ fractionToBoundarySet (1 / 4) iqCentral.2.1 iqDir.2.1 :=
    ⟨⟨by norm_num, by norm_num⟩, fun i ↦ by fin_cases i <;> norm_num [iqCentral, iqDir]⟩
  have h2 : (1 : ℝ) ∈ fractionToBoundarySet (1 / 4) iqCentral.2.2 iqDir.2.2 :=
    ⟨⟨by norm_num, le_rfl⟩, fun i ↦ by fin_cases i <;> norm_num [iqCentral, iqDir]⟩
  have hpos := qpStep_pos_of_mem_fractionToBoundarySet (by norm_num) (by norm_num)
    iq_isQPCentralPathPoint.1.2.2.1 iq_isQPCentralPathPoint.1.2.2.2 h1 h2
  refine ⟨⟨h1, fun α hα ↦ ?_⟩, ⟨h2, fun α hα ↦ hα.1.2⟩, hpos.1.1, hpos.1.2⟩
  have := hα.2 1
  norm_num [iqCentral, iqDir] at this
  linarith

/-- A run with the step minimizing `μ(α)` (`γ = 1/2`, `σ ∈ [1/4, 3/4]`) is a run of the
long-step method, so the complexity bound applies to it. -/
example : ∃ p : ℕ → QPTriple (Fin 2) (Fin 2), p 0 = iqCentral ∧
    (∀ k, IsQPLongStepMin iqG iqA iqb iqc (1 / 2) (1 / 4) (3 / 4) (p k) (p (k + 1))) ∧
    ∀ k, dualityMeasure (p k).2.1 (p k).2.2 ≤
      (1 - qpLongStepDelta (1 / 2) (1 / 4) (3 / 4) / 2) ^ k := by
  have hc := iq_isQPCentralPathPoint.mem_qpWideNbhd (γ := 1 / 2) (by norm_num)
  obtain ⟨p, hp0, hp⟩ := exists_seq_isQPLongStepMin iqG_posSemidef hc (σmin := 1 / 4)
    (σmax := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h0 : p 0 ∈ qpWideNbhd iqG iqA iqb iqc (1 / 2) := hp0 ▸ hc
  have hl := qpLongStepMin_isQPLongStep iqG_posSemidef h0 hp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨p, hp0, hp, fun k ↦ ?_⟩
  have := (qpLongStep_dualityMeasure_le_pow h0 hl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) k).2
  simpa [hp0, iq_dualityMeasure_central] using this

/-- The Newton system is uniquely solvable for every right-hand side at the central point
(`ker G ∩ ker A = 0`), the central path exists for every `τ > 0` and is unique, and the barrier
problem is equivalent to it. -/
example : (∀ (r₁ : Fin 2 → ℝ) (r₂ r₃ : Fin 2 → ℝ), ∃! d : QPTriple (Fin 2) (Fin 2),
      iqG *ᵥ d.1 - d.2.2 ᵥ* iqA = r₁ ∧ iqA *ᵥ d.1 - d.2.1 = r₂ ∧
        ∀ i, iqCentral.2.2 i * d.2.1 i + iqCentral.2.1 i * d.2.2 i = r₃ i) ∧
    (∀ τ : ℝ, 0 < τ → ∃! p, IsQPCentralPathPoint iqG iqA iqb iqc τ p) ∧
    IsQPCentralPathPoint iqG iqA iqb iqc 1
      (iqCentral.1, iqA *ᵥ iqCentral.1 - iqb, fun i ↦ 1 / (iqA *ᵥ iqCentral.1 - iqb) i) := by
  have hF : (qpStrictPrimalDualSet iqG iqA iqb iqc).Nonempty := ⟨_, iq_isQPCentralPathPoint.1⟩
  have hx : ∀ i, iqb i < (iqA *ᵥ iqCentral.1) i := fun i ↦ by
    fin_cases i <;> simp [iqA, iqb, iqCentral]
  refine ⟨(existsUnique_qpNewton_iff iqG_posSemidef iq_isQPCentralPathPoint.1.2.2.1
    iq_isQPCentralPathPoint.1.2.2.2).2 iqA_ker,
    fun τ hτ ↦ (existsUnique_isQPCentralPathPoint_iff iqG_posSemidef iqA_ker hτ).2 hF,
    (isMinOn_qpBarrier_iff iqG_posSemidef one_pos hx).1
      (iq_isQPCentralPathPoint.isMinOn_qpBarrier iqG_posSemidef)⟩

/-- The KKT conditions are necessary: the solution `x = 0` of `min ½ x₁² + x₂` s.t. `x ≥ 0` has
a multiplier (here `λ = (0, 1)`). -/
example : ∃ lam : Fin 2 → ℝ, 0 ≤ lam ∧ iqG *ᵥ 0 + iqc = lam ᵥ* iqA ∧
    ∀ i, (iqA *ᵥ 0 - iqb) i * lam i = 0 := by
  have hmin : IsMinOn (qpObjective iqG iqc) {x | iqb ≤ iqA *ᵥ x} 0 := by
    refine (qp_isMinOn_iff iqG_posSemidef (by simp [iqA, iqb])).2
      ⟨0, ![0, 1], ⟨?_, ?_, ?_, ?_⟩, fun i ↦ by simp⟩
    · ext j; fin_cases j <;> simp [qpDualResidual, iqA, iqc]
    · ext i; fin_cases i <;> simp [qpPrimalResidual, iqA, iqb]
    · exact le_rfl
    · intro i; fin_cases i <;> simp
  exact IsLocalMinOn.exists_qp_kkt iqG_posSemidef.isHermitian.isSymm hmin.isLocalMinOn
    (by simp [iqA, iqb])

/-! The program `min ½ x₁²` s.t. `x₁ ≥ 0` on `ℝ²`, where `ker G ∩ ker A = span e₂ ≠ 0`. -/

/-- The constraint row `(1, 0)`. -/
def ikA : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

theorem ikA_mulVec (v : Fin 2 → ℝ) : ikA *ᵥ v = ![v 0] := by
  ext i; fin_cases i; simp [ikA, mulVec, dotProduct, Fin.sum_univ_two]

theorem vecMul_ikA (y : Fin 1 → ℝ) : y ᵥ* ikA = ![y 0, 0] := by
  ext j; fin_cases j <;> simp [ikA, vecMul, dotProduct]

/-- The central point `((1, 0), 1, 1)` with `τ = 1`. -/
def ikCentral : QPTriple (Fin 1) (Fin 2) := (![1, 0], ![1], ![1])

theorem ik_isQPCentralPathPoint : IsQPCentralPathPoint iqG ikA 0 0 1 ikCentral := by
  refine ⟨⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · ext j; fin_cases j <;> simp [qpDualResidual, ikCentral, iqG_mulVec, vecMul_ikA]
  · ext i; fin_cases i; simp [qpPrimalResidual, ikCentral, ikA_mulVec]
  all_goals fin_cases i; norm_num [ikCentral]

/-- With `ker G ∩ ker A ≠ 0` (`e₂` is in both kernels), a run of the long-step method has a
cluster point of `(y, λ)` (although `x` need not be bounded), which comes from a solution; and
with the linear term `c = (0, 1)` the Newton system with residuals has no solution at the
central point of `c = 0`, since `cᵀ e₂ ≠ 0`. -/
example : iqG *ᵥ ![0, 1] = 0 ∧ ikA *ᵥ ![0, 1] = 0 ∧
    (∃ p : ℕ → QPTriple (Fin 1) (Fin 2), p 0 = ikCentral ∧
      (∀ k, IsQPLongStepMax iqG ikA 0 0 (1 / 2) (1 / 4) (3 / 4) (p k) (p (k + 1))) ∧
      ∃ z : (Fin 1 → ℝ) × (Fin 1 → ℝ), MapClusterPt z atTop (fun k ↦ ((p k).2.1, (p k).2.2)) ∧
        ∃ x', (x', z.1, z.2) ∈ qpPrimalDualSet iqG ikA 0 0 ∧
          IsMinOn (qpObjective iqG 0) {x | 0 ≤ ikA *ᵥ x} x') ∧
    ¬ ∃ d, IsQPDirection iqG ikA (qpDualResidual iqG ikA ![0, 1] ikCentral)
      (qpPrimalResidual ikA 0 ikCentral) (1 / 2) ikCentral d := by
  have hc := ik_isQPCentralPathPoint.mem_qpWideNbhd (γ := 1 / 2) (by norm_num)
  refine ⟨by simp [iqG_mulVec], by simp [ikA_mulVec], ?_, fun hex ↦ ?_⟩
  · obtain ⟨p, hp0, hp⟩ := exists_seq_isQPLongStepMax iqG_posSemidef hc (σmin := 1 / 4)
      (σmax := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h0 : p 0 ∈ qpWideNbhd iqG ikA 0 0 (1 / 2) := hp0 ▸ hc
    have hl := qpLongStepMax_isQPLongStep iqG_posSemidef h0 hp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    obtain ⟨z, hz⟩ := qpLongStep_exists_mapClusterPt iqG_posSemidef h0 hl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨x', hx', hmin, -⟩ := qpLongStep_isMinOn_of_mapClusterPt_snd iqG_posSemidef h0 hl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz
    exact ⟨p, hp0, hp, z, hz, x', hx', hmin⟩
  · have := (exists_isQPDirection_qpResidual_iff (b := 0) (c := ![0, 1]) iqG_posSemidef
      ik_isQPCentralPathPoint.1.2.2.1 ik_isQPCentralPathPoint.1.2.2.2 (1 / 2)).1 hex ![0, 1]
      (by simp [iqG_mulVec]) (by simp [ikA_mulVec])
    simp [dotProduct, Fin.sum_univ_two] at this

/-! The data of `exists_qpWideNbhd_dualityMeasure_lt`: `G = A = 1`, `b = c = 0` on `ℝ²`. -/

/-- The point `(1/2, 2)`. -/
def icV₀ : Fin 2 → ℝ := ![1 / 2, 2]

/-- The direction `(43/32, -77/128)`. -/
def icV : Fin 2 → ℝ := ![43 / 32, -77 / 128]

theorem ic_dualityMeasure : dualityMeasure icV₀ icV₀ = 17 / 8 := by
  simp [icV₀, dualityMeasure, dotProduct, Fin.sum_univ_two]; norm_num

theorem ic_isQPDirection : IsQPDirection (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 (3 / 4)
    (icV₀, icV₀, icV₀) (icV, icV, icV) := by
  refine ⟨by simp, by simp, fun i ↦ ?_⟩
  simp only [ic_dualityMeasure]
  fin_cases i <;> simp [icV₀, icV] <;> norm_num

theorem ic_dualityMeasure_add_smul (α : ℝ) :
    dualityMeasure ((icV₀, icV₀, icV₀) + α • (icV, icV, icV) : QPTriple (Fin 2) (Fin 2)).2.1
      ((icV₀, icV₀, icV₀) + α • (icV, icV, icV) : QPTriple (Fin 2) (Fin 2)).2.2 =
      (1 - α / 4) * (17 / 8) + α ^ 2 * (35513 / 32768) := by
  rw [ic_isQPDirection.dualityMeasure_add_smul, ic_dualityMeasure]
  have : dualityMeasure icV icV = 35513 / 32768 := by
    simp [icV, dualityMeasure, dotProduct, Fin.sum_univ_two]; norm_num
  rw [this]
  ring

/-- **A binding step of `IsQPLongStepMax`** on the data where the rule (14.20) alone increases
`μ`: the sufficient-decrease condition binds at `α = 512/2089 < 1`, the unconstrained minimizer
`(1 - σ) μ / (2 μ_d)` of `μ(α)`, while the neighborhood still allows larger steps. -/
example : IsQPLongStepMax (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 (1 / 10) (3 / 4) (3 / 4)
    (icV₀, icV₀, icV₀) ((icV₀, icV₀, icV₀) + (512 / 2089 : ℝ) • (icV, icV, icV)) := by
  refine ⟨3 / 4, ⟨le_rfl, le_rfl⟩, _, ic_isQPDirection, 512 / 2089,
    ⟨⟨⟨by norm_num, by norm_num⟩, ⟨⟨by simp [qpDualResidual], by simp [qpPrimalResidual],
      fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩, ?_⟩, fun α hα ↦ ?_⟩, rfl⟩
  · fin_cases i <;> norm_num [icV₀, icV]
  · fin_cases i <;> norm_num [icV₀, icV]
  · rw [ic_dualityMeasure_add_smul]
    fin_cases i <;> norm_num [icV₀, icV]
  · rw [ic_dualityMeasure_add_smul, ic_dualityMeasure]; norm_num
  · obtain ⟨⟨h0, -⟩, -, hdec⟩ := hα
    rw [ic_dualityMeasure_add_smul, ic_dualityMeasure] at hdec
    nlinarith

/-- The central path: the point with `τ = 1` is unique (`ker G ∩ ker A = 0`) and minimizes the
barrier `q x - log x₁ - log x₂`. -/
example : (∃! p, IsQPCentralPathPoint iqG iqA iqb iqc 1 p) ∧
    IsMinOn (qpBarrier iqG iqA iqb iqc 1) {x | ∀ i, iqb i < (iqA *ᵥ x) i} iqCentral.1 :=
  ⟨⟨iqCentral, iq_isQPCentralPathPoint, fun _ hp ↦
      hp.eq iqG_posSemidef iqA_ker iq_isQPCentralPathPoint⟩,
    iq_isQPCentralPathPoint.isMinOn_qpBarrier iqG_posSemidef⟩

/-- The KKT form (16.55): `x = 0` with `y = 0`, `λ = (0, 1)` solves `min ½ x₁² + x₂` s.t.
`x ≥ 0`. -/
example : IsMinOn (qpObjective iqG iqc) {x | iqb ≤ iqA *ᵥ x} 0 := by
  refine (qp_isMinOn_iff iqG_posSemidef (by simp [iqA, iqb])).2 ⟨0, ![0, 1], ⟨?_, ?_, ?_, ?_⟩,
    fun i ↦ by simp⟩
  · ext j; fin_cases j <;> simp [qpDualResidual, iqA, iqc]
  · ext i; fin_cases i <;> simp [qpPrimalResidual, iqA, iqb]
  · exact le_rfl
  · intro i; fin_cases i <;> simp

end InteriorPointQP

/-! ### `InteriorPointNLP` and `BarrierMethods` -/

section InteriorPointNLP

open scoped InnerProductSpace Topology

/-! [NW, Chapter 19] on `min x` subject to `x ≥ 0` on `ℝ`: the central path `x = s = μ`, `z = 1`,
an actual run of Algorithm 19.1, and the primal barrier `P(x; μ) = x - μ log x` with minimizer
`x = μ`. -/

/-- The constraint `x ≥ 0` on `ℝ`. -/
def ipnC : Unit → ℝ → ℝ := fun _ x ↦ x

theorem ipn_gradient_c (i : Unit) : gradient (ipnC i) = fun _ ↦ 1 := pm_gradient_id

/-- The error function (19.10) at `(a, a, 1)` is `|a - μ|`. -/
theorem ipn_ipError (μ a : ℝ) :
    ipError ∅ (fun x : ℝ ↦ x) ipnC μ a (fun _ ↦ a) (fun _ ↦ 1) = |a - μ| := by
  have h1 : ipDualResidual (fun x : ℝ ↦ x) ipnC a (fun _ ↦ 1) = 0 := by
    simp [ipDualResidual, pm_gradient_id, ipn_gradient_c]
  have h2 : ipComplementarity (∅ : Set Unit) μ (fun _ ↦ a) (fun _ ↦ 1) = fun _ ↦ a - μ :=
    funext fun i ↦ by rw [ipComplementarity_of_notMem (notMem_empty i)]; ring
  have h3 : ipPrimalResidual ∅ ipnC a (fun _ ↦ a) = 0 :=
    funext fun i ↦ by rw [ipPrimalResidual_of_notMem (notMem_empty i)]; simp [ipnC]
  rw [ipError, h1, h2, h3, norm_zero, norm_zero, pi_norm_const, Real.norm_eq_abs]
  simp

theorem ipn_licqAt : LICQAt ∅ ipnC 0 :=
  (linearIndependent_subsingleton_index_iff _).2 fun i ↦ by
    rw [ipn_gradient_c]
    exact one_ne_zero

theorem ipn_mfcqAt : MFCQAt ∅ ipnC 0 :=
  ⟨linearIndependent_empty_type, 1, fun i hi ↦ absurd hi (notMem_empty i), fun i _ _ ↦ by
    rw [ipn_gradient_c]
    norm_num⟩

theorem ipn_tendsto : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- [NW, Theorem 19.1] for iterates obtained by any means, on the central path `x = s = μ k`,
`z = 1`, with `μ k = 4⁻ᵏ`: the limit `0` is a KKT point and the multipliers converge. -/
example : ∃ lamhat, IsKKTPoint ∅ (fun x : ℝ ↦ x) ipnC 0 lamhat ∧
    Tendsto (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℝ)) atTop (𝓝 lamhat) :=
  ipn_licqAt.exists_isKKTPoint_of_ipError_le (f := fun x : ℝ ↦ x) (s := fun k _ ↦ (1 / 4 : ℝ) ^ k)
    (μ := fun k ↦ (1 / 4 : ℝ) ^ k) (ε := fun _ ↦ 0) ipn_tendsto (fun _ ↦ continuousAt_id)
    (by rw [pm_gradient_id]; exact continuousAt_const)
    (fun i ↦ by rw [ipn_gradient_c]; exact continuousAt_const)
    (.of_forall fun k i _ ↦ by positivity) (.of_forall fun _ _ _ ↦ zero_le_one) ipn_tendsto
    tendsto_const_nhds (.of_forall fun k ↦ by rw [ipn_ipError, sub_self, abs_zero])

/-- [NW, Theorem 19.1] for cluster points, under MFCQ, on the same iterates. -/
example : (0 : ℝ) ∈ feasibleSet ∅ ipnC ∧ ∃ lamhat, IsKKTPoint ∅ (fun x : ℝ ↦ x) ipnC 0 lamhat ∧
    MapClusterPt lamhat (atTop ⊓ comap (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) (𝓝 0))
      fun (_ : ℕ) (_ : Unit) ↦ (1 : ℝ) := by
  have h := exists_isKKTPoint_of_mapClusterPt_of_ipError_le (s := fun k _ ↦ (1 / 4 : ℝ) ^ k)
    (μ := fun k ↦ (1 / 4 : ℝ) ^ k) (ε := fun _ ↦ 0) (lam := fun _ _ ↦ 1) (f := fun x : ℝ ↦ x)
    (c := ipnC) (E := ∅)
    ipn_tendsto.mapClusterPt (fun _ ↦ continuousAt_id)
    (by rw [pm_gradient_id]; exact continuousAt_const)
    (fun i ↦ by rw [ipn_gradient_c]; exact continuousAt_const)
    (.of_forall fun k i _ ↦ by positivity) (.of_forall fun _ _ _ ↦ zero_le_one) ipn_tendsto
    tendsto_const_nhds (.of_forall fun k ↦ by rw [ipn_ipError, sub_self, abs_zero])
  exact ⟨h.1, h.2.2 ipn_mfcqAt⟩

/-- The central-path triple `(a, a, 1)`. -/
def ipnV (a : ℝ) : IPTriple ℝ Unit := (a, fun _ ↦ a, fun _ ↦ 1)

/-- An actual step of the primal–dual iteration with `W = 0`, `μ = a/4` and `τ = 9/10`: the
direction `(-3a/4, -3a/4, 0)` solves (19.6), and the full steps `αs = αz = 1` are the largest
allowed by the fraction-to-the-boundary rule (19.9); the step lands on the central path at
`a/4`. -/
theorem ipn_isIPStep {a : ℝ} (ha : 0 < a) :
    IsIPStep ∅ (fun x : ℝ ↦ x) ipnC 0 (9 / 10) (a / 4) (ipnV a) (ipnV (a / 4)) := by
  refine ⟨(-(3 * a / 4), fun _ ↦ -(3 * a / 4), fun _ ↦ 0), ⟨?_, fun i _ ↦ ?_,
    fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ ?_, fun i hi ↦ absurd hi (notMem_empty i)⟩,
    1, 1, ⟨?_, fun α hα ↦ hα.1.2⟩,
    ⟨?_, fun α hα ↦ hα.1.2⟩, ?_⟩
  · simp [ipnV, ipDualResidual, pm_gradient_id, ipn_gradient_c]
  · simp only [ipnV]
    ring
  · simp [ipnV, ipn_gradient_c, ipnC]
  · exact mem_fractionToBoundarySet one_pos le_rfl fun i ↦ by simp only [ipnV]; linarith
  · exact one_mem_fractionToBoundarySet (by norm_num) (fun i ↦ by simp [ipnV])
      fun i ↦ by simp
  · simp only [ipnV, ipStep, one_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only; ring
    · funext i; simp only [Pi.add_apply]; ring
    · funext i; simp

/-- The run `(v 1, 1), (v 1, 1/4), (v (1/4), 1/4), (v (1/4), 1/16), …` of Algorithm 19.1 with
`σ = 1/2`, `τ = 9/10` and `W = 0`: outer iterations at the central-path points, then one inner
step. -/
def ipnRun (k : ℕ) : IPTriple ℝ Unit × ℝ :=
  (ipnV ((1 / 4) ^ (k / 2)), (1 / 4) ^ ((k + 1) / 2))

theorem ipnRun_step (k : ℕ) : IsBasicIPStep ∅ (fun x : ℝ ↦ x) ipnC (fun _ ↦ 0) (1 / 2) (9 / 10)
    (ipnRun k) (ipnRun (k + 1)) := by
  have hstop : ∀ μ a : ℝ, IPInnerStopTest ∅ (fun x : ℝ ↦ x) ipnC (ipnV a, μ) ↔ |a - μ| ≤ μ :=
    fun μ a ↦ by rw [IPInnerStopTest, ← ipn_ipError]; rfl
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h1 : 2 * j / 2 = j := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    have h3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have hj : (0 : ℝ) < (1 / 4) ^ j := by positivity
    refine Or.inl ⟨?_, ?_, ?_, ?_⟩
    · simp only [ipnRun, h1, h2, hstop, sub_self, abs_zero]
      exact hj.le
    · simp only [ipnRun, h1, h2]
    · simp only [ipnRun, h3]
      positivity
    · simp only [ipnRun, h2, h3, pow_succ]
      linarith
  · have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have h3 : (2 * j + 1 + 1 + 1) / 2 = j + 1 := by omega
    have hj : (0 : ℝ) < (1 / 4) ^ j := by positivity
    refine Or.inr ⟨?_, ?_, ?_⟩
    · simp only [ipnRun, h1, h2, hstop, pow_succ, not_le]
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [ipnRun, h2, h3]
    · simp only [ipnRun, h1, h2, h3, pow_succ]
      convert ipn_isIPStep hj using 2 <;> ring

theorem ipnRun_tendsto : Tendsto (fun k ↦ (ipnRun k).2) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    ((Nat.tendsto_div_const_atTop (by norm_num)).comp (tendsto_add_atTop_nat 1))

/-- [NW, Theorem 19.1] for a run of Algorithm 19.1: the outer iterates `x = 4⁻ʲ` converge to
`0`, a KKT point, and the multipliers converge along them. -/
example : (0 : ℝ) ∈ feasibleSet ∅ ipnC ∧ ∃ lamhat, IsKKTPoint ∅ (fun x : ℝ ↦ x) ipnC 0 lamhat := by
  have hpos : ∀ k, 0 < (ipnRun k).2 := fun k ↦ by simp only [ipnRun]; positivity
  have hfr := basicIP_frequently_innerStopTest ipnRun_step hpos ipnRun_tendsto
  have : (atTop ⊓ 𝓟 {k | IPInnerStopTest ∅ (fun x : ℝ ↦ x) ipnC (ipnRun k)}).NeBot :=
    frequently_mem_iff_neBot.1 hfr
  have hx : Tendsto (fun k ↦ (ipnRun k).1.1) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Nat.tendsto_div_const_atTop (by norm_num))
  have h := basicIP_exists_isKKTPoint ipnRun_step (by norm_num)
    (fun i _ ↦ by simp [ipnRun, ipnV]) (fun i _ ↦ by simp [ipnRun, ipnV]) (hpos 0)
    ipnRun_tendsto (hx.mono_left inf_le_left).mapClusterPt (fun _ ↦ continuousAt_id)
    (by rw [pm_gradient_id]; exact continuousAt_const)
    (fun i ↦ by rw [ipn_gradient_c]; exact continuousAt_const)
  obtain ⟨lamhat, hK, -⟩ := h.2.1 ipn_licqAt
  exact ⟨h.1, lamhat, hK⟩

/-! [NW, Example 19.2] (Wächter–Biegler): a run of Algorithm 19.1 for `min x` subject to
`x² - 1 ≥ 0`, `x - 1/2 ≥ 0` from `x = -2`, `s = z = (1, 1)`, `μ = 1`, with matrices `B v`
chosen so that the direction with `pₓ = 1` solves (19.6). -/

/-- A direction with `pₓ = 1` for (19.6) at `v` with `μ = 1`: the slack and multiplier parts
solve the last two block rows. -/
def wbD (v : IPTriple ℝ (Fin 2)) : IPTriple ℝ (Fin 2) :=
  (1, fun i ↦ gradient (waechterBieglerC i) v.1 + waechterBieglerC i v.1 - v.2.1 i,
    fun i ↦ (1 - v.2.1 i * v.2.2 i -
      v.2.2 i * (gradient (waechterBieglerC i) v.1 + waechterBieglerC i v.1 - v.2.1 i)) / v.2.1 i)

/-- The matrix `B v` (a scalar on `ℝ`) for which `wbD v` also solves the first block row. -/
def wbB (v : IPTriple ℝ (Fin 2)) : ℝ →L[ℝ] ℝ :=
  (-ipDualResidual (fun x : ℝ ↦ x) waechterBieglerC v.1 v.2.2 +
    ∑ i, (wbD v).2.2 i • gradient (waechterBieglerC i) v.1) • ContinuousLinearMap.id ℝ ℝ

theorem wb_isIPDirection (v : IPTriple ℝ (Fin 2)) (hs : ∀ i, 0 < v.2.1 i) :
    IsIPDirection ∅ (fun x : ℝ ↦ x) waechterBieglerC (wbB v) 1 v (wbD v) := by
  refine ⟨?_, fun i _ ↦ ?_, fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ ?_,
    fun i hi ↦ absurd hi (notMem_empty i)⟩
  · simp only [wbB, wbD, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one]
    ring
  · simp only [wbD]
    field_simp [(hs i).ne']
    ring
  · simp only [wbD, Real.inner_apply]
    ring

/-- The states of the run: `μ = 1`, `x < -1`, `x² - s₁ - 1 ≥ 0` and `s, z > 0`. -/
def wbS : Set (IPTriple ℝ (Fin 2) × ℝ) :=
  {p | p.2 = 1 ∧ p.1.1 < -1 ∧ 0 ≤ p.1.1 ^ 2 - p.1.2.1 0 - 1 ∧ (∀ i, 0 < p.1.2.1 i) ∧
    ∀ i, 0 < p.1.2.2 i}

theorem wb_exists_run : ∃ p : ℕ → IPTriple ℝ (Fin 2) × ℝ,
    p 0 = ((-2, fun _ ↦ 1, fun _ ↦ 1), 1) ∧
      ∀ k, IsBasicIPStep ∅ (fun x : ℝ ↦ x) waechterBieglerC wbB (1 / 2) (9 / 10) (p k)
        (p (k + 1)) :=
  exists_seq_of_forall_exists (S := wbS) (fun p ⟨hμ, hx, hg, hs, hz⟩ ↦ by
    obtain ⟨w, hw⟩ := exists_isIPStep (wb_isIPDirection p.1 hs) (by norm_num : (0 : ℝ) < 9 / 10)
      (fun i _ ↦ hs i) fun i _ ↦ hz i
    have hpos := hw.pos (by norm_num) (fun i _ ↦ hs i) fun i _ ↦ hz i
    have hwb := hw.waechterBiegler (by norm_num) (by linarith) hg hs hz
    refine ⟨(w, 1), ⟨rfl, hwb.1, hwb.2, fun i ↦ hpos.1 i (notMem_empty i),
      fun i ↦ hpos.2 i (notMem_empty i)⟩, Or.inr ⟨?_, hμ.symm, ?_⟩⟩
    · rw [IPInnerStopTest, hμ, not_le]
      exact lt_trans (by norm_num) (waechterBiegler_ipError_gt hx (hs 1).le).1
    · rw [hμ]
      exact hw) ⟨rfl, by norm_num, by norm_num, fun _ ↦ one_pos, fun _ ↦ one_pos⟩

/-- [NW, Example 19.2]: on this run, no iterate and no limit point is feasible, and `μ` does not
tend to `0`. -/
example : ∃ p : ℕ → IPTriple ℝ (Fin 2) × ℝ,
    (∀ k, IsBasicIPStep ∅ (fun x : ℝ ↦ x) waechterBieglerC wbB (1 / 2) (9 / 10) (p k) (p (k + 1))) ∧
      (∀ k, (p k).1.1 < -1 ∧ (p k).1.1 ∉ feasibleSet ∅ waechterBieglerC) ∧
      ¬ Tendsto (fun k ↦ (p k).2) atTop (𝓝 0) := by
  obtain ⟨p, h0, hrun⟩ := wb_exists_run
  have h := basicIP_waechterBiegler hrun (by norm_num) (by rw [h0]; norm_num)
    (by rw [h0]; norm_num) (fun i ↦ by rw [h0]; exact one_pos) (fun i ↦ by rw [h0]; exact one_pos)
    (by rw [h0]; exact one_pos)
  exact ⟨p, hrun, fun k ↦ ⟨(h.1 k).1, (h.1 k).2.1⟩, h.2.2⟩

/-- The inner iterates of Algorithm 19.1 can have an infeasible limit point (a theorem of the
library about a concrete run): its hypotheses hold for every `τ`. -/
example : ∃ p : ℕ → IPTriple (EuclideanSpace ℝ (Fin 2)) Unit × ℝ,
    0 < (p 0).2 ∧ Tendsto (fun k ↦ (p k).2) atTop (𝓝 0) ∧
      MapClusterPt !₂[(1 : ℝ), 0] atTop (fun k ↦ (p k).1.1) :=
  let ⟨p, _, h0, hμ, hcl, _⟩ := exists_basicIP_mapClusterPt_notMem_feasibleSet (1 / 2)
  ⟨p, h0, hμ, hcl⟩

/-! The primal log-barrier method (Section 19.6). -/

/-- `x = μ` minimizes the barrier `P(x; μ) = x - μ log x`: `∇P(μ; μ) = 1 - μ / μ = 0`. -/
theorem ipn_gradient_logBarrier {μ : ℝ} (hμ : 0 < μ) :
    gradient (logBarrier (fun x : ℝ ↦ x) ipnC μ) μ = 0 := by
  rw [gradient_logBarrier (f := fun x : ℝ ↦ x) (c := ipnC) differentiableAt_id
    (fun _ ↦ differentiableAt_id) fun _ ↦ hμ]
  simp [pm_gradient_id, ipn_gradient_c, ipnC, hμ.ne']

/-- [NW, (19.50)]: `x = μ` with `z = 1` solves the perturbed KKT system. -/
example {μ : ℝ} (hμ : 0 < μ) : ∃ z : Unit → ℝ,
    gradient (fun x : ℝ ↦ x) μ - ∑ i, z i • gradient (ipnC i) μ = 0 ∧ ∀ i, ipnC i μ * z i = μ :=
  (gradient_logBarrier_eq_zero_iff (f := fun x : ℝ ↦ x) (c := ipnC) differentiableAt_id
    (fun _ ↦ differentiableAt_id)
    fun _ ↦ hμ).1 (ipn_gradient_logBarrier hμ)

/-- [NW, Framework 19.5] with the exact barrier minimizers `x k = μ k = 4⁻ᵏ`. -/
example : (0 : ℝ) ∈ feasibleSet ∅ ipnC ∧ ∃ lamhat, IsKKTPoint ∅ (fun x : ℝ ↦ x) ipnC 0 lamhat ∧
    Tendsto (fun k i ↦ (1 / 4 : ℝ) ^ k / ipnC i ((1 / 4 : ℝ) ^ k)) atTop (𝓝 lamhat) := by
  have h := exists_isKKTPoint_of_norm_gradient_logBarrier_le (τ := fun _ ↦ 0)
    (μ := fun k ↦ (1 / 4 : ℝ) ^ k) (f := fun x : ℝ ↦ x) (c := ipnC) ipn_tendsto
    (.of_forall fun _ ↦ differentiableAt_id) (fun _ ↦ .of_forall fun _ ↦ differentiableAt_id)
    (by rw [pm_gradient_id]; exact continuousAt_const)
    (fun i ↦ by rw [ipn_gradient_c]; exact continuousAt_const)
    (.of_forall fun k _ ↦ by simp only [ipnC]; positivity) (.of_forall fun k ↦ by positivity)
    ipn_tendsto tendsto_const_nhds
    (.of_forall fun k ↦ by rw [ipn_gradient_logBarrier (by positivity), norm_zero])
  exact ⟨h.1, h.2.1 ipn_licqAt⟩

/-- The convex gap bound ([BV, Section 11.2.2]) for `min x` subject to `x ≥ 0`: the barrier
minimizer `μ` is `μ`-optimal, with equality at the solution `0`. -/
example {μ : ℝ} (hμ : 0 < μ) {y : ℝ} (hy : y ∈ feasibleSet ∅ ipnC) : μ ≤ y + 1 * μ := by
  have := le_add_card_mul_of_gradient_logBarrier_eq_zero (f := fun x : ℝ ↦ x) (c := ipnC)
    (convexOn_id convex_univ)
    (fun _ ↦ concaveOn_id convex_univ) differentiableAt_id (fun _ ↦ differentiableAt_id)
    (fun _ ↦ hμ) hμ.le (ipn_gradient_logBarrier hμ) hy
  simpa using this

/-- The constraints `x ≥ 0`, `1 - x ≥ 0` with the compact feasible set `[0, 1]`. -/
def ipnC₂ : Fin 2 → ℝ → ℝ := ![fun x ↦ x, fun x ↦ 1 - x]

theorem ipn_feasibleSet₂ : feasibleSet ∅ ipnC₂ = Icc 0 1 := by
  ext x
  simp [feasibleSet, ipnC₂, Fin.forall_fin_two]

/-- Barrier minimizers exist on `[0, 1]`. -/
example {μ : ℝ} (hμ : 0 < μ) : ∃ x ∈ strictFeasibleSet ipnC₂,
    IsMinOn (logBarrier (fun x : ℝ ↦ x) ipnC₂ μ) (strictFeasibleSet ipnC₂) x :=
  exists_isMinOn_logBarrier continuous_id
    (fun i ↦ by fin_cases i <;> simp [ipnC₂] <;> fun_prop)
    (ipn_feasibleSet₂ ▸ isCompact_Icc) ⟨1 / 2, fun i ↦ by fin_cases i <;> norm_num [ipnC₂]⟩ hμ

/-! The barrier function method ([Nesterov, Section 1.3.3]) for `min x` on `[0, ∞)` with the
barrier `1 / x` on `F₀ = (0, ∞)` and `t k = (k + 1)²`, whose auxiliary minimizers are
`x k = 1 / (k + 1)`. -/

/-- The corrected [Nesterov, Theorem 1.3.4]. -/
example : Tendsto (fun k : ℕ ↦ ⨅ x : Ioi (0 : ℝ), (x : ℝ) + 1 / (x : ℝ) / ((k : ℝ) + 1) ^ 2) atTop
    (𝓝 (⨅ x : Ici (0 : ℝ), (x : ℝ))) :=
  tendsto_iInf_add_div_of_subset_closure (f₀ := fun x ↦ x) (F' := fun x ↦ 1 / x)
    ⟨1, mem_Ioi.2 one_pos⟩ Ioi_subset_Ici_self (closure_Ioi (0 : ℝ)).symm.subset continuousOn_id
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact le_of_lt hx⟩
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact le_of_lt (one_div_pos.2 hx)⟩
    (tendsto_pow_atTop (by norm_num) |>.comp (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds))

/-- Cluster points of the auxiliary minimizers `x k = 1 / (k + 1)` are global solutions. -/
example : (0 : ℝ) ∈ Ici 0 ∧ IsMinOn (fun x : ℝ ↦ x) (Ici 0) 0 :=
  isMinOn_of_mapClusterPt_barrier (F₀ := Ioi 0) (f₀ := fun x ↦ x) (F' := fun x ↦ 1 / x)
    isClosed_Ici
    Ioi_subset_Ici_self (closure_Ioi (0 : ℝ)).symm.subset continuousOn_id
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact le_of_lt (one_div_pos.2 hx)⟩
    (t := fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) (x := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
    (tendsto_pow_atTop (by norm_num) |>.comp (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds))
    (.of_forall fun k ↦ ⟨by simp only [mem_Ioi]; positivity, fun y hy ↦ by
      have hy : 0 < y := hy
      have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have key : y + 1 / y / ((k : ℝ) + 1) ^ 2 -
          (1 / ((k : ℝ) + 1) + 1 / (1 / ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2) =
          (((k : ℝ) + 1) * y - 1) ^ 2 / (y * ((k : ℝ) + 1) ^ 2) := by
        field_simp
        ring
      have : 0 ≤ (((k : ℝ) + 1) * y - 1) ^ 2 / (y * ((k : ℝ) + 1) ^ 2) := by positivity
      linarith⟩)
    tendsto_one_div_add_atTop_nhds_zero_nat.mapClusterPt

/-- The density condition in the convex case, for `Q = ℝ` and `F = [0, 1]`. -/
example : univ ∩ Icc (0 : ℝ) 1 ⊆ closure (univ ∩ interior (Icc 0 1)) :=
  inter_subset_closure_inter_interior convex_univ (convex_Icc 0 1)
    ⟨1 / 2, trivial, by rw [interior_Icc]; norm_num⟩

/-- [Nesterov, Theorem 1.3.3] for `min x²` subject to `x = 1` with the penalty `(x - 1)²` and
`t k = k + 1`: the minimizers `x k = t k / (1 + t k)` of `x² + t k (x - 1)²`. -/
example : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) / (1 + ((k : ℝ) + 1))) ^ 2) atTop (𝓝 (1 ^ 2)) := by
  have h := tendsto_penaltyMethod (Q := univ) (f₀ := fun x : ℝ ↦ x ^ 2)
    (Φ := fun x ↦ (x - 1) ^ 2) (xstar := 1) (tbar := 1) (t := fun k ↦ (k : ℝ) + 1)
    (x := fun k ↦ ((k : ℝ) + 1) / (1 + ((k : ℝ) + 1))) isClosed_univ (by fun_prop) (by fun_prop)
    (fun _ ↦ sq_nonneg _) (mem_univ _) (by norm_num) (fun y _ hy ↦ by
      have : y = 1 := by nlinarith [sq_nonneg (y - 1)]
      rw [this])
    ((Metric.isBounded_Icc (-1 : ℝ) 1).subset fun y hy ↦ by
      have := hy.2
      constructor <;> nlinarith [sq_nonneg (y - 1)])
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (fun k ↦ ⟨mem_univ _, fun y _ ↦ by
      have hk : (0 : ℝ) < 1 + ((k : ℝ) + 1) := by positivity
      have key : y ^ 2 + ((k : ℝ) + 1) * (y - 1) ^ 2 -
          ((((k : ℝ) + 1) / (1 + ((k : ℝ) + 1))) ^ 2 +
            ((k : ℝ) + 1) * (((k : ℝ) + 1) / (1 + ((k : ℝ) + 1)) - 1) ^ 2) =
          (1 + ((k : ℝ) + 1)) * (y - ((k : ℝ) + 1) / (1 + ((k : ℝ) + 1))) ^ 2 := by
        field_simp
        ring
      have : 0 ≤ (1 + ((k : ℝ) + 1)) * (y - ((k : ℝ) + 1) / (1 + ((k : ℝ) + 1))) ^ 2 := by
        positivity
      linarith⟩)
  exact h.1

end InteriorPointNLP

section IntervalLinearSystems

open ConvexAnalysis.IntervalArith Matrix

/-! [Neumaier, Chapter 3]: linear interval equations, M- and H-matrices. The matrix
`ilsM = (2, [-1, 0]; [-1, 0], 2)` with the thin right-hand side `(6/5, -6/5)` is
[Neumaier, Example 3.4.2]; `ilsH = ([2, 4], [-1, 1]; [-1, 1], [2, 4])` is the matrix of
[Neumaier, Example 3.4.1]. -/

/-- The interval M-matrix of [Neumaier, Example 3.4.2]. -/
def ilsM : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  !![.pure 2, ⟨(-1, 0), by norm_num⟩; ⟨(-1, 0), by norm_num⟩, .pure 2]

/-- The right-hand side of [Neumaier, Example 3.4.2]. -/
noncomputable def ilsB : Fin 2 → NonemptyInterval ℝ := ![.pure (6 / 5), .pure (-6 / 5)]

/-- The interval matrix of [Neumaier, Example 3.4.1]. -/
def ilsH : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  !![⟨(2, 4), by norm_num⟩, ⟨(-1, 1), by norm_num⟩; ⟨(-1, 1), by norm_num⟩, ⟨(2, 4), by norm_num⟩]

/-- The right-hand side of [Neumaier, Example 3.4.1]. -/
def ilsC : Fin 2 → NonemptyInterval ℝ := ![⟨(-3, 3), by norm_num⟩, 0]

/-- The tridiagonal matrix of [Neumaier, Example 3.6.2] for `n = 3`. -/
def ilsT : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1, 0; -1, 2, -1; 0, -1, 2]

/-- Oettli–Prager on [Neumaier, Example 3.4.2]: `(3/5, -3/10)` is a solution, `0` is not. -/
example : ![3 / 5, -3 / 10] ∈ solutionSet ilsM ilsB ∧ (0 : Fin 2 → ℝ) ∉ solutionSet ilsM ilsB := by
  constructor
  · rw [mem_solutionSet_iff_abs_sub_le]
    intro i
    fin_cases i <;>
      norm_num [ilsM, ilsB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, IntervalArith.mid,
        IntervalArith.rad, abs_of_nonneg]
  · rw [mem_solutionSet_iff_abs_sub_le]
    intro h
    have := h 0
    norm_num [ilsM, ilsB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, IntervalArith.mid,
      IntervalArith.rad] at this

/-- [Neumaier, Example 3.4.2] is an interval M-matrix (with `u = (1, 1)`). -/
theorem ilsM_isMMatrix : IsMMatrix ilsM := by
  refine ⟨⟨fun i k hik ↦ ?_, fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ ?_⟩, fun i k hik ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num [ilsM]
  · fin_cases i <;> norm_num [ilsM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num [ilsM]

example : IntervalArith.IsRegular ilsM ∧ IsInversePositive ilsM ∧ IsHMatrix ilsM :=
  ⟨ilsM_isMMatrix.isRegular, ilsM_isMMatrix.isInversePositive, ilsM_isMMatrix.isHMatrix⟩

/-- A member of `ilsM`. -/
theorem ilsM_mem : !![2, -1 / 2; -1 / 2, 2] ∈ matrixBox ilsM := fun i k ↦ by
  fin_cases i <;> fin_cases k <;> norm_num [ilsM, NonemptyInterval.mem_def]

/-- [Neumaier, Theorem 3.6.5]: the inverse bounds for a member of `ilsM`. -/
example : (!![2, -1 / 2; -1 / 2, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ ∈
    matrixIcc (ilsM.map (·.snd))⁻¹ (ilsM.map (·.fst))⁻¹ :=
  ilsM_isMMatrix.inv_mem_matrixIcc ilsM_mem

/-- [Neumaier, Theorem 3.6.7] on [Neumaier, Example 3.4.2]: the hull is
`[3/10, 3/5] × [-3/5, -3/10]`. -/
example : IsLeast (solutionSet ilsM ilsB) ![3 / 10, -3 / 5] ∧
    IsGreatest (solutionSet ilsM ilsB) ![3 / 5, -3 / 10] := by
  refine ⟨ilsM_isMMatrix.isInversePositive.isLeast_of_signMatrix_mulVec_eq ?_,
    ilsM_isMMatrix.isInversePositive.isGreatest_of_signMatrix_mulVec_eq ?_⟩ <;>
  · ext i
    fin_cases i <;> norm_num [signMatrix, ilsM, ilsB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- [Neumaier, Theorem 3.7.7], (18) there, for `ilsM` with `u = v = (1, 1)`. -/
example (i k : Fin 2) : |(!![2, -1 / 2; -1 / 2, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ i k| ≤ 1 := by
  have h := ilsM_isMMatrix.isHMatrix.abs_inv_le_div (u := fun _ ↦ 1) (v := fun _ ↦ 1)
    (fun _ ↦ one_pos) (fun j ↦ ?_) ilsM_mem i k
  · simpa using h
  · rw [ilsM_isMMatrix.comparison_eq]
    fin_cases j <;> norm_num [ilsM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- [Neumaier, Example 3.4.1] is a strictly diagonally dominant H-matrix, but not an M-matrix
(its off-diagonal entries `[-1, 1]` are not `≤ 0`). -/
theorem ilsH_isStrictlyDiagDominant : IsStrictlyDiagDominant ilsH :=
  isStrictlyDiagDominant_butterfly

example : IsHMatrix ilsH ∧ ¬ IsMMatrix ilsH :=
  ⟨ilsH_isStrictlyDiagDominant.isHMatrix, not_isMMatrix_butterfly⟩

/-- [Neumaier, Theorem 3.7.8]: the Krawczyk inverse of `ilsH` contains the solution `(2, 1)` of
the butterfly. -/
example : ![2, 1] ∈ box (krawczykInverse ilsH ilsC) :=
  ilsH_isStrictlyDiagDominant.isHMatrix.solutionSet_subset_box_krawczykInverse ilsC
    ⟨!![2, -1; -1, 2], fun i k ↦ by
      fin_cases i <;> fin_cases k <;> norm_num [ilsH, NonemptyInterval.mem_def],
    mem_box.2 fun i ↦ by
      fin_cases i <;>
        norm_num [ilsC, NonemptyInterval.mem_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- A regular thin matrix that is not an H-matrix: `⟨A⟩ (2, 1) = (0, -2) ≤ 0`. -/
example : IntervalArith.IsRegular ((!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).map .pure) ∧
    ¬ IsHMatrix ((!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).map .pure) := by
  constructor
  · refine isRegular_iff_forall_isUnit.2 fun A hA ↦ ?_
    rw [matrixBox_map_pure, mem_singleton_iff] at hA
    rw [hA, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    norm_num
  · rw [isHMatrix_iff_forall_eq_zero]
    intro h
    have := congrFun (h ![2, 1] (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by
      fin_cases i <;> norm_num [comparison_map_pure, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two])) 0
    norm_num at this

/-- [Neumaier, Proposition 3.7.2]: `M = (1, [-1/4, 1/4]; [0, 1/4], 1)` has `‖M - I‖_e ≤ 1/4`. -/
example : IsHMatrix (!![.pure 1, ⟨(-1 / 4, 1 / 4), by norm_num⟩; ⟨(0, 1 / 4), by norm_num⟩,
    .pure 1] : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ)) := by
  refine (isHMatrix_of_matrixScaledNorm_lt_one (u := fun _ ↦ 1) (fun _ ↦ one_pos)
    (lt_of_le_of_lt ((scaledNorm_le_iff (fun _ ↦ one_pos) (by norm_num : (0 : ℝ) ≤ 1 / 4)).2
      fun i ↦ ?_) (by norm_num))).1
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mag, Matrix.one_apply,
    abs_of_nonneg]

/-- [Neumaier, Example 3.6.2] for `n = 3` is an M-matrix (and a Z-matrix). -/
example : ConvexAnalysis.IsMMatrix ilsT := by
  refine ⟨fun i k hik ↦ ?_, ![6, 6, 4], fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num [ilsT]
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num [ilsT, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- [Neumaier, Theorem 3.6.7]: the endpoints of the hull of [Neumaier, Example 3.4.2]. -/
example : (hull ilsM ilsB ilsM_isMMatrix.isInversePositive.1 0).fst = 3 / 10 ∧
    (hull ilsM ilsB ilsM_isMMatrix.isInversePositive.1 1).snd = -3 / 10 := by
  constructor
  · rw [ilsM_isMMatrix.isInversePositive.fst_hull (x := ![3 / 10, -3 / 5])]
    · norm_num
    · ext i
      fin_cases i <;> norm_num [signMatrix, ilsM, ilsB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ilsM_isMMatrix.isInversePositive.snd_hull (x := ![3 / 5, -3 / 10])]
    · norm_num
    · ext i
      fin_cases i <;> norm_num [signMatrix, ilsM, ilsB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The lower endpoint matrix of an inverse positive interval matrix that is not a Z-matrix. -/
noncomputable def ipL : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 8, -5 / 8, 3 / 8; 3 / 8, 3 / 8, -5 / 8; -5 / 8, 3 / 8, 3 / 8]

/-- The upper endpoint matrix: the inverse of the cyclic matrix `(1, 1, 0; 0, 1, 1; 1, 0, 1)`. -/
noncomputable def ipU : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, -1 / 2, 1 / 2; 1 / 2, 1 / 2, -1 / 2; -1 / 2, 1 / 2, 1 / 2]

/-- The inverse of `ipL`. -/
theorem ipL_mul : !![3, 3, 2; 2, 3, 3; 3, 2, 3] * ipL = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [ipL, Matrix.mul_apply, Fin.sum_univ_three]

/-- The inverse of `ipU`. -/
theorem ipU_mul : !![1, 1, 0; 0, 1, 1; 1, 0, 1] * ipU = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [ipU, Matrix.mul_apply, Fin.sum_univ_three]

/-- The interval matrix `[ipL, ipU]`; `ipL ≤ ipU` since `ipL = ipU - J / 8`. -/
noncomputable def ipM : Matrix (Fin 3) (Fin 3) (NonemptyInterval ℝ) :=
  fun i k ↦ ⟨(ipL i k, ipU i k), by fin_cases i <;> fin_cases k <;> norm_num [ipL, ipU]⟩

/-- **Kuttler's theorem** (⇐) on a matrix that is not a Z-matrix: the endpoint matrices have the
nonnegative inverses `(3, 3, 2; 2, 3, 3; 3, 2, 3)` and `(1, 1, 0; 0, 1, 1; 1, 0, 1)`. -/
theorem ipM_isInversePositive : IsInversePositive ipM := by
  have hL : ipM.map (·.fst) = ipL := Matrix.ext fun _ _ ↦ rfl
  have hU : ipM.map (·.snd) = ipU := Matrix.ext fun _ _ ↦ rfl
  rw [isInversePositive_iff, hL, hU, Matrix.inv_eq_left_inv ipL_mul, Matrix.inv_eq_left_inv ipU_mul]
  refine ⟨⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse ipL_mul),
    fun i k ↦ ?_⟩, ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse ipU_mul),
    fun i k ↦ ?_⟩⟩ <;> fin_cases i <;> fin_cases k <;> norm_num

/-- Neither endpoint matrix of `ipM` is a Z-matrix. -/
example : ¬ IsZMatrix (ipM.map (·.fst)) ∧ ¬ IsZMatrix (ipM.map (·.snd)) := by
  constructor <;> intro h <;> have := h 0 2 (by decide) <;>
    norm_num [ipM, ipL, ipU, Matrix.map_apply] at this

/-- [Neumaier, Theorem 3.6.7], (5) there, for `b = (1, 1, 1) ≥ 0`: the hull of `Σ(ipM, b)` is
`[sup ipM⁻¹ b, inf ipM⁻¹ b] = [(2, 2, 2), (8, 8, 8)]`. -/
example : IsLeast (solutionSet ipM fun _ ↦ .pure 1) ![2, 2, 2] ∧
    IsGreatest (solutionSet ipM fun _ ↦ .pure 1) ![8, 8, 8] := by
  have h := ipM_isInversePositive.isLeast_isGreatest_of_nonneg (b := fun _ ↦ .pure 1)
    fun _ ↦ by norm_num
  have hL : ipM.map (·.fst) = ipL := Matrix.ext fun _ _ ↦ rfl
  have hU : ipM.map (·.snd) = ipU := Matrix.ext fun _ _ ↦ rfl
  rw [hL, hU, Matrix.inv_eq_left_inv ipL_mul, Matrix.inv_eq_left_inv ipU_mul] at h
  convert h using 2 <;> ext i <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- [Neumaier, Theorem 3.7.5 (ii)] (⇐) on [Neumaier, Example 3.4.1]: `⟨M̌⟩ = 3 I` and
`⟨M̌⟩⁻¹ rad M (1, 1) = (2/3, 2/3) < (1, 1)`. -/
example : IsHMatrix ilsH := by
  have hc : comparison ((ilsH.map mid).map .pure) = !![3, 0; 0, 3] := by
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [comparison, ilsH, IntervalArith.mid]
  have hinv : (!![3, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 / 3, 0; 0, 1 / 3] :=
    Matrix.inv_eq_left_inv (by
      ext i k
      fin_cases i <;> fin_cases k <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  refine isHMatrix_iff_mid.2 ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ ?_⟩, fun _ ↦ 1,
    fun _ ↦ one_pos, fun i ↦ ?_⟩
  · rw [hc]
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hc, hinv]
    fin_cases i <;> norm_num [ilsH, IntervalArith.rad, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply]

/-- [Neumaier, Proposition 3.6.3 (iii)]: `2 I - (0, 1; 1, 0)` is an M-matrix, since
`(2 I)⁻¹ (0, 1; 1, 0) (1, 1) = (1/2, 1/2) < (1, 1)`. -/
example :
    ConvexAnalysis.IsMMatrix ((!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) - !![0, 1; 1, 0]) := by
  have h2 : ConvexAnalysis.IsMMatrix (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ⟨fun i k hik ↦ ?_, fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num
    · fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hinv : (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 / 2, 0; 0, 1 / 2] :=
    Matrix.inv_eq_left_inv (by
      ext i k
      fin_cases i <;> fin_cases k <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  refine (h2.sub_iff fun i k ↦ ?_).2 ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> norm_num
  · rw [hinv]
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

/-- The lower triangular interval matrix `([1, 2], 0; [-5, 5], [-3, -1])`. -/
def ilsLT : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  !![⟨(1, 2), by norm_num⟩, 0; ⟨(-5, 5), by norm_num⟩, ⟨(-3, -1), by norm_num⟩]

/-- [Neumaier, Corollary 3.7.4]: `ilsLT` is regular (every member has determinant
`A₀₀ A₁₁ ≠ 0`), hence an H-matrix. -/
example : IsHMatrix ilsLT := by
  have hlt : ilsLT.IsLowerTriangular := by
    intro i k hik
    fin_cases i <;> fin_cases k <;> first | rfl | exact absurd hik (by decide)
  refine IntervalArith.IsRegular.isHMatrix_of_isLowerTriangular ?_ hlt
  refine isRegular_iff_forall_isUnit.2 fun A hA ↦ ?_
  have h00 : (1 : ℝ) ≤ A 0 0 := (hA 0 0).1
  have h01 : A 0 1 = 0 := le_antisymm (hA 0 1).2 (hA 0 1).1
  have h11 : A 1 1 ≤ -1 := (hA 1 1).2
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, h01, zero_mul, sub_zero]
  exact isUnit_iff_ne_zero.2 (mul_neg_of_pos_of_neg (by linarith) (by linarith)).ne

end IntervalLinearSystems

section IntervalPreconditioning

open ConvexAnalysis.IntervalArith Matrix

/-! [Neumaier, Sections 4.1 and 4.2]: preconditioning and Krawczyk's iteration. The matrix
`psM = ([-1/10, 1/10], 1; 1, [-1/10, 1/10])` has midpoint `Ǎ = (0, 1; 1, 0) = Ǎ⁻¹` and
`|Ǎ⁻¹| IntervalArith.rad M = (0, 1/10; 1/10, 0)`. -/

/-- A strongly regular interval matrix that is not an H-matrix. -/
noncomputable def psM : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  !![⟨(-1 / 10, 1 / 10), by norm_num⟩, .pure 1; .pure 1, ⟨(-1 / 10, 1 / 10), by norm_num⟩]

/-- The midpoint matrix of `psM`. -/
theorem psM_mid : psM.map IntervalArith.mid = !![0, 1; 1, 0] := by
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [psM, IntervalArith.mid]

/-- `(0, 1; 1, 0)` is its own inverse. -/
theorem psM_inv : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![0, 1; 1, 0] :=
  Matrix.inv_eq_left_inv (by
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])

/-- `|Ǎ⁻¹| IntervalArith.rad psM = (0, 1/10; 1/10, 0)`. -/
theorem psM_r :
    (psM.map IntervalArith.mid)⁻¹.map abs * psM.map IntervalArith.rad =
      !![0, 1 / 10; 1 / 10, 0] := by
  rw [psM_mid, psM_inv]
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [psM, IntervalArith.rad, Matrix.mul_apply, Fin.sum_univ_two]

/-- The midpoint matrix of `psM` is invertible. -/
theorem psM_isUnit : IsUnit (psM.map IntervalArith.mid) := by
  rw [psM_mid, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  norm_num

/-- [Neumaier, Proposition 4.1.1] (i) ⇔ (iv) in `u`-form: `psM` is strongly regular. -/
theorem psM_isStronglyRegular : IsStronglyRegular psM := by
  refine isStronglyRegular_iff_exists.2 ⟨psM_isUnit, fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ ?_⟩
  rw [psM_r]
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A strongly regular matrix that is not an H-matrix (`0` lies in its diagonal entries). -/
example : IsStronglyRegular psM ∧ ¬ IsHMatrix psM :=
  ⟨psM_isStronglyRegular, fun h ↦ h.zero_notMem 0 (by norm_num [psM, NonemptyInterval.mem_def])⟩

/-- `‖Ǎ⁻¹ psM - I‖_e = 1/10`, bounded above. -/
theorem psM_norm : matrixScaledNorm (fun _ ↦ 1)
    (matMul ((psM.map IntervalArith.mid)⁻¹.map .pure) psM - 1) ≤ 1 / 10 := by
  rw [matrixScaledNorm, map_mag_sub_one_of_map_mid_eq_one (map_mid_matMul_inv psM_isUnit),
    map_rad_matMul_inv, psM_r, scaledNorm_le_iff (fun _ ↦ one_pos) (by norm_num)]
  intro i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, abs_of_nonneg]

/-- [Neumaier, Theorem 4.1.11] on `psM` with `C = Ǎ⁻¹`, `u = w = (1, 1)`, `β = 1/10`: every
`A ∈ psM` has `|A⁻¹ - Ǎ⁻¹| ≤ 1/9`. -/
example {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ∈ matrixBox psM) (i k : Fin 2) :
    |A⁻¹ i k - (psM.map IntervalArith.mid)⁻¹ i k| ≤ 1 / 9 := by
  have h := abs_inv_sub_le_of_matrixScaledNorm_le (u := fun _ ↦ 1) (w := fun _ ↦ 1)
    (fun _ ↦ one_pos) (by norm_num) psM_norm (fun _ ↦ zero_le_one) (fun i k ↦ by
      rw [psM_mid, psM_inv]
      fin_cases i <;> fin_cases k <;> norm_num) hA i k
  norm_num at h
  exact h

/-- [Neumaier, Theorem 4.2.6], (17) there, on `psM` with `β = 1/10`: the preconditioned Krawczyk
inverse overestimates the radius of the hull by a factor of at most `11/9`. -/
example (b : Fin 2 → NonemptyInterval ℝ) :
    scaledNorm (fun _ ↦ 1) (fun i ↦ IntervalArith.rad (krawczykInverse
      (matMul ((psM.map IntervalArith.mid)⁻¹.map .pure) psM)
      (mulVec ((psM.map IntervalArith.mid)⁻¹.map .pure) b) i)) ≤
      11 / 9 * scaledNorm (fun _ ↦ 1)
        (fun i ↦ IntervalArith.rad (hull psM b psM_isStronglyRegular.isRegular i)) := by
  have h := (psM_isStronglyRegular.scaledNorm_rad_krawczykInverse (b := b) (fun _ ↦ one_pos)
    (by norm_num) psM_norm).2
  norm_num at h
  exact h

/-- [Neumaier, Theorem 4.1.12] on `psM` and its midpoint matrix. -/
example : ∀ i k, (1 - ((psM.map IntervalArith.mid).map .pure |>.map IntervalArith.mid)⁻¹.map abs *
    ((psM.map IntervalArith.mid).map .pure).map IntervalArith.rad)⁻¹ i k ≤
      (1 - (psM.map IntervalArith.mid)⁻¹.map abs * psM.map IntervalArith.rad)⁻¹ i k :=
  (psM_isStronglyRegular.inv_one_sub_le_of_le fun i k ↦ by
    rw [Matrix.map_apply, Matrix.map_apply]
    exact NonemptyInterval.le_def.2 (mid_mem _)).2

/-- A proper interval submatrix of `psM` with a different midpoint `(1/20, 1; 1, 0)`. -/
noncomputable def psN : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  !![⟨(0, 1 / 10), by norm_num⟩, .pure 1; .pure 1, ⟨(-1 / 20, 1 / 20), by norm_num⟩]

/-- `psN ⊆ psM`. -/
theorem psN_le : ∀ i k, psN i k ≤ psM i k := fun i k ↦ by
  fin_cases i <;> fin_cases k <;> norm_num [psN, psM, NonemptyInterval.le_def]

/-- The interval right-hand side `psB = ([-1/2, 1/2], [0, 4/5])`. -/
noncomputable def psB : Fin 2 → NonemptyInterval ℝ :=
  ![⟨(-1 / 2, 1 / 2), by norm_num⟩, ⟨(0, 4 / 5), by norm_num⟩]

/-- `|Ǎ⁻¹ psB| ≤ u - r(psM) u = (9/10, 9/10)` for `u = (1, 1)`. -/
theorem psB_le : mag ∘ mulVec ((psM.map IntervalArith.mid)⁻¹.map .pure) psB ≤ (fun _ ↦ 1) -
    ((psM.map IntervalArith.mid)⁻¹.map abs * psM.map IntervalArith.rad) *ᵥ fun _ ↦ 1 := by
  intro i
  rw [psM_r, Function.comp_apply]
  refine mag_mulVec_map_pure_le fun y hy ↦ ?_
  have h0 := mem_box.1 hy 0
  have h1 := mem_box.1 hy 1
  simp only [psB, NonemptyInterval.mem_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [psM_mid, psM_inv, abs_le]
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- [Neumaier, Theorem 4.1.12 (i), (ii), (iii)] on `psN ⊆ psM`, whose midpoints differ, and the
interval right-hand side `psB`, with `u = (1, 1)` in (i). -/
example : mag ∘ mulVec ((psN.map IntervalArith.mid)⁻¹.map .pure) psB ≤ (fun _ ↦ 1) -
      ((psN.map IntervalArith.mid)⁻¹.map abs * psN.map IntervalArith.rad) *ᵥ (fun _ ↦ 1) ∧
    (1 - (psN.map IntervalArith.mid)⁻¹.map abs * psN.map IntervalArith.rad)⁻¹ *ᵥ
        (mag ∘ mulVec ((psN.map IntervalArith.mid)⁻¹.map .pure) psB) ≤
      (1 - (psM.map IntervalArith.mid)⁻¹.map abs * psM.map IntervalArith.rad)⁻¹ *ᵥ
        (mag ∘ mulVec ((psM.map IntervalArith.mid)⁻¹.map .pure) psB) ∧
    ∀ i k, (1 - (psN.map IntervalArith.mid)⁻¹.map abs * psN.map IntervalArith.rad)⁻¹ i k ≤
      (1 - (psM.map IntervalArith.mid)⁻¹.map abs * psM.map IntervalArith.rad)⁻¹ i k :=
  ⟨psM_isStronglyRegular.abs_inv_mulVec_le_of_le psN_le (fun _ ↦ zero_le_one) psB_le,
    (psM_isStronglyRegular.inv_one_sub_le_of_le psN_le).1 psB,
    (psM_isStronglyRegular.inv_one_sub_le_of_le psN_le).2⟩

/-- `psM` with its columns exchanged: `psM (0, 1; 1, 0) = (1, [-1/10, 1/10]; [-1/10, 1/10], 1)`. -/
theorem psM_matMul_swap :
    matMul (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) psM)
        ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map .pure) =
      !![.pure 1, ⟨(-1 / 10, 1 / 10), by norm_num⟩; ⟨(-1 / 10, 1 / 10), by norm_num⟩, .pure 1] := by
  rw [one_map_pure_matMul]
  ext1 i k
  fin_cases i <;> fin_cases k <;>
    ext <;> simp [matMul, Fin.sum_univ_two, psM, mul] <;> norm_num

/-- [Neumaier, Theorem 4.1.2] with `C = I`, `C' = (0, 1; 1, 0)`: `psM C'` is an H-matrix, so `psM`
is strongly regular and `psMᴴ b ⊆ C' (psM C')ᴴ b`, although `psM` is not an H-matrix. -/
example (b : Fin 2 → NonemptyInterval ℝ) : ∃ h : IsHMatrix (matMul (matMul
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) psM)
      ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map .pure)),
    IsStronglyRegular psM ∧ hull psM b psM_isStronglyRegular.isRegular ≤
      mulVec ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map .pure)
        (hull _ (mulVec ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) b) h.isRegular) := by
  have h : IsHMatrix (matMul (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) psM)
      ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map .pure)) := by
    rw [psM_matMul_swap]
    exact ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ by
      fin_cases i <;> norm_num [comparison, mig, mag, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]⟩
  exact ⟨h, h.isStronglyRegular_of_matMul_matMul, h.hull_le_mulVec_hull _ b⟩

/-- The interval matrix `kwM = ([9/10, 1], [-1/10, 1/10]; [-1/10, 1/10], [9/10, 1])`, whose
midpoint is not `I`; Krawczyk's iteration is run on it with `C = I ≠ Ǎ⁻¹`. -/
noncomputable def kwM : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  !![⟨(9 / 10, 1), by norm_num⟩, ⟨(-1 / 10, 1 / 10), by norm_num⟩;
    ⟨(-1 / 10, 1 / 10), by norm_num⟩, ⟨(9 / 10, 1), by norm_num⟩]

/-- `|kwM - I|` has all entries `1/10`. -/
theorem kwM_E : (kwM - 1).map mag = !![1 / 10, 1 / 10; 1 / 10, 1 / 10] := by
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [kwM, mag, Matrix.one_apply]

/-- `kwM` is an H-matrix: `⟨kwM⟩ (1, 1) = (4/5, 4/5) > 0`. -/
theorem kwM_isHMatrix : IsHMatrix kwM := ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ by
  fin_cases i <;> norm_num [kwM, comparison, mig, mag, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]⟩

/-- [Neumaier, Theorem 4.2.4] with `C = I` on `kwM`, `u = (1, 1)`, `β = 1/5`: the limit of
Krawczyk's iteration started at the hull overestimates its radius by a factor of at most `3/2`. -/
example (b : Fin 2 → NonemptyInterval ℝ) :
    scaledNorm (fun _ ↦ 1) (fun i ↦ IntervalArith.rad (krawczykLimit 1 kwM b
      (hull kwM b kwM_isHMatrix.isRegular) i)) ≤
      3 / 2 * scaledNorm (fun _ ↦ 1)
        (fun i ↦ IntervalArith.rad (hull kwM b kwM_isHMatrix.isRegular i)) := by
  have hE : matrixScaledNorm (fun _ ↦ 1)
      (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) kwM - 1) ≤ 1 / 5 := by
    rw [matrixScaledNorm, one_map_pure_matMul, kwM_E,
      scaledNorm_le_iff (fun _ ↦ one_pos) (by norm_num)]
    intro i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := (scaledNorm_rad_krawczykLimit (C := 1) (b := b) kwM_isHMatrix.isRegular
    (u := fun _ ↦ 1) (fun _ ↦ one_pos) (by norm_num) hE le_rfl).2
  norm_num at h
  exact h

/-- [Neumaier, Section 4.2], (16') there, with `C = I` on `kwM`: `I - |kwM - I|` is an
M-matrix, so the limit of Krawczyk's iteration lies in `b + (I - |E|)⁻¹ |E| |b| [-1, 1]`. -/
example (b : Fin 2 → NonemptyInterval ℝ) :
    krawczykLimit 1 kwM b (hull kwM b kwM_isHMatrix.isRegular) ≤ fun i ↦
      mulVec ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) b i +
        symmInterval (((1 - (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) kwM - 1).map mag)⁻¹
          *ᵥ ((matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) kwM - 1).map mag *ᵥ
            (mag ∘ mulVec ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) b))) i) :=
  krawczykLimit_le_of_isMMatrix _ le_rfl (by
    rw [one_map_pure_matMul, kwM_E]
    refine ⟨fun i k hik ↦ ?_, fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num
    · fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- [Neumaier, Example 4.1.8]: a regular matrix that is not strongly regular. -/
example : IntervalArith.IsRegular !![(⟨(0, 2), by norm_num⟩ : NonemptyInterval ℝ), .pure 1;
      .pure (-1), ⟨(0, 2), by norm_num⟩] ∧
    ¬ IsStronglyRegular !![(⟨(0, 2), by norm_num⟩ : NonemptyInterval ℝ), .pure 1;
      .pure (-1), ⟨(0, 2), by norm_num⟩] :=
  ⟨isRegular_example_4_1_8, not_isStronglyRegular_example_4_1_8⟩

/-- [Neumaier, Corollary 4.1.6] on [Neumaier, Example 3.4.2]: preconditioning with `(sup M)⁻¹` or
with `D = diag(sup M) = 2 I` keeps the hull. -/
example : hull ilsM ilsB ilsM_isMMatrix.isInversePositive.1 =
      hull (matMul ((ilsM.map (·.snd))⁻¹.map .pure) ilsM)
        (mulVec ((ilsM.map (·.snd))⁻¹.map .pure) ilsB)
        ilsM_isMMatrix.isInversePositive.isMMatrix_matMul_inv_snd.isRegular ∧
    ∃ hD : IsMMatrix (matMul ((!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.map .pure) ilsM),
      hull ilsM ilsB ilsM_isMMatrix.isRegular = hull _
        (mulVec ((!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.map .pure) ilsB) hD.isRegular :=
  by
  have hdiag : ∀ i, (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) i i = (ilsM i i).snd := fun i ↦ by
    fin_cases i <;> rfl
  have hoff : ∀ i k, i ≠ k → (ilsM i k).snd ≤ (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) i k ∧
      (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) i k ≤ 0 := fun i k hik ↦ by
    fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num [ilsM]
  exact ⟨ilsM_isMMatrix.isInversePositive.hull_eq_hull_matMul ilsB,
    (ilsM_isMMatrix.isMMatrix_matMul_inv hdiag hoff).2,
    ilsM_isMMatrix.hull_eq_hull_matMul_inv hdiag hoff ilsB⟩

/-- [Neumaier, Section 4.2], (6) there: Krawczyk's iteration on [Neumaier, Example 3.4.2] with
`C = Ǎ⁻¹`, started at the Krawczyk inverse, encloses the hull in every step. -/
example (l : ℕ) : hull ilsM ilsB ilsM_isMMatrix.isRegular ≤
    krawczykIter (ilsM.map IntervalArith.mid)⁻¹ ilsM ilsB (krawczykInverse ilsM ilsB) l :=
  hull_le_krawczykIter _ (ilsM_isMMatrix.isHMatrix.hull_le_krawczykInverse ilsB) l

end IntervalPreconditioning

section IntervalGaussElimination

open ConvexAnalysis.IntervalArith Matrix

/-! [Neumaier, Section 4.5]: interval Gauss elimination, on the H-matrix `ilsH`, the M-matrix
`ilsM`, the thin M-matrix `ilsT` and the tridiagonal interval M-matrix `geT` with diagonal
`[2, 3]` and off-diagonal entries `[-1, 0]`. -/

/-- A tridiagonal `3 × 3` interval M-matrix. -/
def geT : Matrix (Fin 3) (Fin 3) (NonemptyInterval ℝ) :=
  !![⟨(2, 3), by norm_num⟩, ⟨(-1, 0), by norm_num⟩, 0;
    ⟨(-1, 0), by norm_num⟩, ⟨(2, 3), by norm_num⟩, ⟨(-1, 0), by norm_num⟩;
    0, ⟨(-1, 0), by norm_num⟩, ⟨(2, 3), by norm_num⟩]

/-- `geT` is an interval M-matrix: `inf geT (3, 4, 3) = (2, 2, 2) > 0`. -/
theorem geT_isMMatrix : IsMMatrix geT := by
  refine ⟨⟨fun i k hik ↦ ?_, ![3, 4, 3], fun i ↦ ?_, fun i ↦ ?_⟩, fun i k hik ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num [geT]
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num [geT, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num [geT]

/-- [Neumaier, Theorems 4.5.7 and 4.5.1 (ii)]: `geT` has a triangular decomposition, and its
Gauss inverse applied to `b = (1, 1, 1)` contains the solution `(3/2, 2, 3/2)` of `inf geT x = b`
and encloses the hull. -/
example : HasTriangularDecomp geT ∧ ![3 / 2, 2, 3 / 2] ∈ box (gaussInv geT fun _ ↦ .pure 1) ∧
    hull geT (fun _ ↦ .pure 1) geT_isMMatrix.isRegular ≤ gaussInv geT fun _ ↦ .pure 1 := by
  have hT := geT_isMMatrix.isHMatrix.hasTriangularDecomp
  refine ⟨hT, hT.solutionSet_subset _ ⟨!![2, -1, 0; -1, 2, -1; 0, -1, 2], fun i k ↦ ?_,
    mem_box.2 fun i ↦ ?_⟩, hT.hull_le _⟩
  · fin_cases i <;> fin_cases k <;> norm_num [geT, NonemptyInterval.mem_def]
  · fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, NonemptyInterval.mem_def]

/-- [Neumaier, Theorem 4.5.8] (Barth–Nuding) on `geT`: `geTᴴ b ⊆ geTᴳ b ⊆ geT⁻¹ b` for every
`b`, with equality for `b = (1, 1, 1) ≥ 0` and for `b = ([-1, 1], 0, [-1, 1]) ∋ 0`. -/
example (b : Fin 3 → NonemptyInterval ℝ) :
    (hull geT b geT_isMMatrix.isRegular ≤ gaussInv geT b ∧
      gaussInv geT b ≤ mulVec geT_isMMatrix.isInversePositive.invMatrix b) ∧
    gaussInv geT (fun _ ↦ .pure 1) =
      mulVec geT_isMMatrix.isInversePositive.invMatrix (fun _ ↦ .pure 1) ∧
    hull geT ![⟨(-1, 1), by norm_num⟩, 0, ⟨(-1, 1), by norm_num⟩] geT_isMMatrix.isRegular =
      gaussInv geT ![⟨(-1, 1), by norm_num⟩, 0, ⟨(-1, 1), by norm_num⟩] :=
  ⟨geT_isMMatrix.hull_le_gaussInv_le b,
    (geT_isMMatrix.hull_eq_gaussInv_of_nonneg fun _ ↦ by norm_num).2,
    (geT_isMMatrix.hull_eq_gaussInv_of_zero_mem fun i ↦ by
      fin_cases i <;> norm_num [NonemptyInterval.mem_def]).1⟩

/-- [Neumaier, Theorem 4.5.8], the equality case `b ≤ 0`, on `geT` with
`b = ([-1, 0], -1, [-2, -1])`. -/
example : hull geT ![⟨(-1, 0), by norm_num⟩, .pure (-1), ⟨(-2, -1), by norm_num⟩]
      geT_isMMatrix.isRegular =
      gaussInv geT ![⟨(-1, 0), by norm_num⟩, .pure (-1), ⟨(-2, -1), by norm_num⟩] ∧
    gaussInv geT ![⟨(-1, 0), by norm_num⟩, .pure (-1), ⟨(-2, -1), by norm_num⟩] =
      mulVec geT_isMMatrix.isInversePositive.invMatrix
        ![⟨(-1, 0), by norm_num⟩, .pure (-1), ⟨(-2, -1), by norm_num⟩] :=
  geT_isMMatrix.hull_eq_gaussInv_of_nonpos fun i ↦ by fin_cases i <;> norm_num

/-- [Neumaier, Lemma 4.5.6 (ii)], corrected: the H-matrix
`([2, 3], [-1, 1/2]; [-1, 1/2], [2, 3])`, which is not an M-matrix, has `⟨A⟩ = inf A`, and
`⟨Σ(A)⟩ = Σ(inf A) = inf Σ(A)`. -/
example : let A : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
      !![⟨(2, 3), by norm_num⟩, ⟨(-1, 1 / 2), by norm_num⟩;
        ⟨(-1, 1 / 2), by norm_num⟩, ⟨(2, 3), by norm_num⟩]
    ¬ IsMMatrix A ∧ comparison (IntervalArith.schur A) = ConvexAnalysis.schur (A.map (·.fst)) ∧
      comparison (IntervalArith.schur A) = (IntervalArith.schur A).map (·.fst) := by
  intro A
  have hA : comparison A = A.map (·.fst) := by
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [A, comparison, mig, mag]
  have hH : IsHMatrix A := ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ by
    fin_cases i <;> norm_num [A, comparison, mig, mag, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]⟩
  exact ⟨fun h ↦ by have := h.2 0 1 (by decide); norm_num [A] at this,
    hH.comparison_schur_eq hA⟩

/-- [Neumaier, Theorem 4.5.7] (Alefeld) on the H-matrix `ilsH`, which is not an M-matrix: the
Gauss inverse contains the solution `(2, 1)` of the butterfly and `|Aᴳ b| ≤ ⟨A⟩⁻¹ |b|`. -/
example : HasTriangularDecomp ilsH ∧ ![2, 1] ∈ box (gaussInv ilsH ilsC) ∧
    mag ∘ gaussInv ilsH ilsC ≤ (comparison ilsH)⁻¹ *ᵥ (mag ∘ ilsC) := by
  have hH := ilsH_isStrictlyDiagDominant.isHMatrix
  refine ⟨hH.hasTriangularDecomp, hH.hasTriangularDecomp.solutionSet_subset ilsC
    ⟨!![2, -1; -1, 2], fun i k ↦ ?_, mem_box.2 fun i ↦ ?_⟩, hH.mag_gaussInv_le ilsC⟩
  · fin_cases i <;> fin_cases k <;> norm_num [ilsH, NonemptyInterval.mem_def]
  · fin_cases i <;>
      norm_num [ilsC, NonemptyInterval.mem_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- [Neumaier, Proposition 4.5.4] (Alefeld–Reichmann): `ilsM` has a triangular decomposition,
while the regular thin matrix `(0, 1; 1, 0)` has none. -/
example : HasTriangularDecomp ilsM ∧
    IntervalArith.IsRegular ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map .pure) ∧
    ¬ HasTriangularDecomp ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map .pure) := by
  refine ⟨hasTriangularDecomp_fin_two_iff.2 ⟨ilsM_isMMatrix.isRegular, by norm_num [ilsM]⟩,
    isRegular_iff_forall_isUnit.2 fun A hA ↦ ?_, fun h ↦ ?_⟩
  · rw [matrixBox_map_pure, Set.mem_singleton_iff] at hA
    rw [hA, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    norm_num
  · exact (hasTriangularDecomp_fin_two_iff.1 h).2 (by simp [NonemptyInterval.mem_def])

/-- [Neumaier, Theorem 4.5.1 (iv)]: on the thin M-matrix `ilsT`, interval Gauss elimination is
Gauss elimination. -/
example (b : Fin 3 → ℝ) : gaussInv (ilsT.map .pure) (fun k ↦ .pure (b k)) =
    fun i ↦ .pure ((ilsT⁻¹ *ᵥ b) i) := by
  have hT : ConvexAnalysis.IsMMatrix ilsT := by
    refine ⟨fun i k hik ↦ ?_, ![3, 4, 3], fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num [ilsT]
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num [ilsT, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ((isMMatrix_map_pure_iff.2 hT).isHMatrix.hasTriangularDecomp.gaussInv_map_pure b).2

end IntervalGaussElimination

section GeneralizedInteriors

/-! [BC, Section 6.2], [R, Section 6]: generalized interiors of the segment
`seg = [0, 1] × {0}` in `ℝ × ℝ`, of intervals, and of hyperplanes of discontinuous functionals
on `ℓ²`. -/

/-- The segment `[0, 1] × {0}` in the plane. -/
def seg : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {0}

theorem seg_convex : Convex ℝ seg := (convex_Icc 0 1).prod (convex_singleton 0)

/-- No point `p` with `p + t • (0, 1) ∈ C` for some `t > 0` lies in a subset of the axis. -/
theorem notMem_core_of_subset_axis {C : Set (ℝ × ℝ)} (hC : ∀ p ∈ C, p.2 = 0) (p : ℝ × ℝ) :
    p ∉ core C := fun hp ↦ by
  obtain ⟨hpC, h⟩ := mem_core_iff.1 hp
  obtain ⟨t, ht, hm⟩ := h (0, 1)
  have h1 := hC _ hm
  have h2 := hC _ hpC
  simp [h2] at h1
  exact ht.ne' h1

/-- The prolongation criterion [R, Theorem 6.4] on the segment: `(1/2, 0) ∈ ri seg`. -/
theorem half_mem_intrinsicInterior_seg : ((1 / 2 : ℝ), (0 : ℝ)) ∈ intrinsicInterior ℝ seg := by
  rw [Convex.mem_intrinsicInterior_iff seg_convex]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, rfl⟩, fun x ⟨⟨hx0, hx1⟩, hx2⟩ ↦ ⟨1 / 2, by norm_num, ?_⟩⟩
  simp only [mem_singleton_iff] at hx2
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [hx2] <;> linarith

/-- The segment has empty interior but nonempty relative interior; its points `(1/2, 0)` lie in
the strong relative interior, the relative interior and the quasirelative interior of [BC], but
no point lies in its core. -/
example : interior seg = ∅ ∧ ((1 / 2 : ℝ), (0 : ℝ)) ∈ strongRelativeInterior seg ∧
    ((1 / 2 : ℝ), (0 : ℝ)) ∈ algebraicRelativeInterior seg ∧
    ((1 / 2 : ℝ), (0 : ℝ)) ∈ quasiRelativeInterior seg ∧ core seg = ∅ := by
  have hcore : core seg = ∅ :=
    eq_empty_of_forall_notMem (notMem_core_of_subset_axis fun p hp ↦ hp.2)
  refine ⟨eq_empty_of_subset_empty (hcore ▸ interior_subset_core), ?_, ?_, ?_, hcore⟩
  · rw [Convex.strongRelativeInterior_eq_intrinsicInterior seg_convex]
    exact half_mem_intrinsicInterior_seg
  · rw [Convex.algebraicRelativeInterior_eq_intrinsicInterior seg_convex]
    exact half_mem_intrinsicInterior_seg
  · rw [Convex.quasiRelativeInterior_eq_intrinsicInterior seg_convex]
    exact half_mem_intrinsicInterior_seg

/-- [BC, Remark 15.6]: for `dom f = dom g = [0, 1] × {0}`, `0 ∈ sri (dom f - dom g)` by
[BC, Proposition 6.19 (viii)], while `0 ∉ core (dom f - dom g)`. -/
example : (0 : ℝ × ℝ) ∈ strongRelativeInterior (seg - seg) ∧ (0 : ℝ × ℝ) ∉ core (seg - seg) := by
  refine ⟨?_, notMem_core_of_subset_axis (fun p hp ↦ ?_) 0⟩
  · have := zero_mem_strongRelativeInterior_sub_image_of_intrinsicInterior
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) seg_convex seg_convex
      ⟨_, half_mem_intrinsicInterior_seg, by simpa using half_mem_intrinsicInterior_seg⟩
    simpa using this
  · obtain ⟨a, ⟨-, ha⟩, b, ⟨-, hb⟩, rfl⟩ := hp
    simp only [mem_singleton_iff] at ha hb
    simp [ha, hb]

/-- [BC, Remark 15.6]: for `dom f = ℝ × {0}` and `dom g = {0} × ℝ`, both with empty interior,
`dom f - dom g` is the plane, so `0 ∈ sri (dom f - dom g)` by [BC, Proposition 6.19 (vi)]. -/
example :
    (0 : ℝ × ℝ) ∈ strongRelativeInterior ((univ : Set ℝ) ×ˢ {(0 : ℝ)} - {(0 : ℝ)} ×ˢ univ) := by
  have : (univ : Set ℝ) ×ˢ {(0 : ℝ)} - {(0 : ℝ)} ×ˢ univ = univ :=
    eq_univ_of_forall fun p ↦ ⟨(p.1, 0), by simp, (0, -p.2), by simp, by ext <;> simp⟩
  rw [this]
  exact zero_mem_strongRelativeInterior_of_mem_interior (by simp)

/-- [BC, Proposition 6.19 (vii)]: `1 ∈ [0, 1]` lies in the interior of `[1/2, 2]`, so
`0 ∈ sri ([0, 1] - [1/2, 2])`. -/
example : (0 : ℝ) ∈ strongRelativeInterior (Icc (0 : ℝ) 1 - Icc (1 / 2) 2) := by
  have := zero_mem_strongRelativeInterior_sub_image_of_mem_interior_image (D := Icc (0 : ℝ) 1)
    (C := Icc (1 / 2 : ℝ) 2) (ContinuousLinearMap.id ℝ ℝ)
    ⟨1, ⟨by norm_num, by norm_num⟩, by simp; norm_num⟩
  simpa using this

/-- [BC, Example 6.11 (ii)]: the axis `ℝ × {0}`, a proper closed subspace, has empty core and is
its own strong relative interior. -/
example : core (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) : Set (ℝ × ℝ)) = ∅ ∧
    strongRelativeInterior (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) : Set (ℝ × ℝ)) =
      LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) :=
  core_eq_empty_and_strongRelativeInterior_eq _
    (Submodule.isClosed_of_finiteDimensional _)
    fun h ↦ one_ne_zero (LinearMap.mem_ker.1
      (h ▸ Submodule.mem_top : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)))

/-- The conical hull of the segment contains `(5, 0)`. -/
example : ((5 : ℝ), (0 : ℝ)) ∈ conicalHull seg :=
  mem_conicalHull.2 ⟨1 / 5, by norm_num, by norm_num [seg]⟩

/-- [R, Theorem 6.5]: `ri ([0, 2] ∩ [1, 3]) = ri [0, 2] ∩ ri [1, 3]`, as `3/2` lies in both. -/
example : intrinsicInterior ℝ (Icc (0 : ℝ) 2 ∩ Icc 1 3) =
    intrinsicInterior ℝ (Icc (0 : ℝ) 2) ∩ intrinsicInterior ℝ (Icc 1 3) :=
  Convex.intrinsicInterior_inter (convex_Icc 0 2) (convex_Icc 1 3)
    ⟨3 / 2, interior_subset_intrinsicInterior (by rw [interior_Icc]; norm_num),
      interior_subset_intrinsicInterior (by rw [interior_Icc]; norm_num)⟩

/-- [R, Theorem 6.7]: the preimage of `[0, 1]` under the first projection. -/
example : intrinsicInterior ℝ (LinearMap.fst ℝ ℝ ℝ ⁻¹' Icc 0 1) =
    LinearMap.fst ℝ ℝ ℝ ⁻¹' intrinsicInterior ℝ (Icc 0 1) :=
  Convex.intrinsicInterior_preimage_linearMap (convex_Icc 0 1) _
    ⟨(1 / 2, 0), interior_subset_intrinsicInterior (by rw [interior_Icc]; norm_num)⟩

/-- `0` lies in the core of `[-1, 1]`. -/
example : (0 : ℝ) ∈ core (Icc (-1) 1) :=
  interior_subset_core (by rw [interior_Icc]; norm_num)

/-- [BC, Proposition 6.19 (iii)]: `D = [0, ∞)` is a cone and `D - cone {1} = ℝ`, so
`0 ∈ sri (D - {1})`. -/
example : (0 : ℝ) ∈ strongRelativeInterior (Ici (0 : ℝ) - ContinuousLinearMap.id ℝ ℝ '' {1}) := by
  refine zero_mem_strongRelativeInterior_sub_image_of_isCone _
    (fun t ht y hy ↦ mem_Ici.2 (smul_nonneg ht.le hy)) ⊤ (by simp) ?_
  rw [Submodule.top_coe]
  refine eq_univ_of_forall fun x ↦ ⟨|x| + 1 + x, ?_, |x| + 1, ?_, by ring⟩
  · simp only [mem_Ici]
    linarith [neg_abs_le x]
  · have hx : |x| + 1 ≠ 0 := by positivity
    exact mem_conicalHull.2 ⟨(|x| + 1)⁻¹, by positivity, by simp [hx]⟩

/-- [BC, Proposition 15.5 (iv)]: `f = ‖·‖` is continuous and finite at `0 ∈ dom ι_seg`. -/
example : (0 : ℝ × ℝ) ∈ strongRelativeInterior
    (effectiveDomain (fun x : ℝ × ℝ ↦ ((‖x‖ : ℝ) : EReal)) -
      effectiveDomain (convexIndicator seg)) :=
  zero_mem_strongRelativeInterior_effectiveDomain_sub_of_continuousAt (x := 0)
    (by rw [effectiveDomain_convexIndicator]; exact ⟨⟨le_rfl, zero_le_one⟩, rfl⟩)
    (EReal.coe_lt_top _) (continuous_coe_real_ereal.comp continuous_norm).continuousAt

/-- [BC, Proposition 15.5 (v)] and [BC, Remark 15.6]: `f = g = ι_seg`, whose domains have empty
interior and meeting relative interiors. -/
example : (0 : ℝ × ℝ) ∈ strongRelativeInterior
    (effectiveDomain (convexIndicator seg) - effectiveDomain (convexIndicator seg)) := by
  have hf : ConvexFun (convexIndicator seg) := convexFun_convexIndicator_iff.2 seg_convex
  refine zero_mem_strongRelativeInterior_effectiveDomain_sub_of_intrinsicInterior hf hf ?_
  rw [effectiveDomain_convexIndicator]
  exact ⟨_, half_mem_intrinsicInterior_seg, half_mem_intrinsicInterior_seg⟩

/-- [BC, Proposition 6.19 (iv)] fails as stated: on `ℓ²` there is a nonempty convex set `D`
with `span D = ℓ²` and `0 ∉ sri (D - D)`. -/
example : ∃ D : Set (lp (fun _ : ℕ ↦ ℝ) 2), Convex ℝ D ∧ D.Nonempty ∧
    Submodule.span ℝ D = ⊤ ∧ (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉ strongRelativeInterior (D - D) := by
  have ho := (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal
  obtain ⟨φ, hφ⟩ := exists_not_continuous_of_linearIndependent ho.linearIndependent
  exact ⟨_, zero_notMem_strongRelativeInterior_sub_of_not_continuous φ hφ⟩

/-- [BC, Proposition 6.19 (ii) (c)] needs a closed subspace: on `ℓ²` the kernel `D` of a
discontinuous functional is a linear subspace of codimension one, `C = {0}` is a linear subspace,
and with `L = id`, `0 ∉ sri (D - L C)`; still `0 ∈ ri D`. -/
example : ∃ D : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
    Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2 ⧸ D) = 1 ∧
    (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ algebraicRelativeInterior (D : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉ strongRelativeInterior ((D : Set (lp (fun _ : ℕ ↦ ℝ) 2)) -
      ContinuousLinearMap.id ℝ _ '' ((⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) : Set _)) := by
  have ho := (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal
  obtain ⟨φ, hφ⟩ := exists_not_continuous_of_linearIndependent ho.linearIndependent
  have hne : φ ≠ 0 := by
    rintro rfl
    exact hφ (continuous_zero : Continuous (0 : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ))
  refine ⟨LinearMap.ker φ, finrank_quotient_ker φ hne, ?_, ?_⟩
  · rw [algebraicRelativeInterior_submodule]
    exact (LinearMap.ker φ).zero_mem
  · simpa using zero_notMem_strongRelativeInterior_ker φ hφ

end GeneralizedInteriors

section SriQualification

open scoped InnerProductSpace InnerProduct

/-! [BC, Sections 15.1, 15.3, 16.4]: the `sri` qualification on the segment
`segE = [0, 1] × {0}` in the Euclidean plane, where `0 ∈ sri (segE - segE)` but the domains have
empty interior, so that the continuity forms do not apply. -/

/-- The segment `[l, r] × {0}` in the Euclidean plane. -/
def axisSeg (l r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {v | l ≤ v 0 ∧ v 0 ≤ r ∧ v 1 = 0}

theorem axisSeg_convex (l r : ℝ) : Convex ℝ (axisSeg l r) := fun x hx y hy a b ha hb hab ↦ by
  simp only [axisSeg, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have h1 := mul_nonneg ha (sub_nonneg.2 hx.1)
  have h2 := mul_nonneg hb (sub_nonneg.2 hy.1)
  have h3 := mul_nonneg ha (sub_nonneg.2 hx.2.1)
  have h4 := mul_nonneg hb (sub_nonneg.2 hy.2.1)
  have e1 : a * x 0 + b * y 0 - l = a * (x 0 - l) + b * (y 0 - l) := by
    linear_combination l * hab
  have e2 : r - (a * x 0 + b * y 0) = a * (r - x 0) + b * (r - y 0) := by
    linear_combination (-r) * hab
  refine ⟨by linarith, by linarith, by rw [hx.2.2, hy.2.2]; ring⟩

theorem axisSeg_isClosed (l r : ℝ) : IsClosed (axisSeg l r) := by
  have h : ∀ i : Fin 2, Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v i := fun i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  exact (isClosed_le continuous_const (h 0)).inter
    ((isClosed_le (h 0) continuous_const).inter (isClosed_eq (h 1) continuous_const))

/-- The segment `[0, 1] × {0}` in the Euclidean plane. -/
abbrev segE : Set (EuclideanSpace ℝ (Fin 2)) := axisSeg 0 1

theorem segE_convex : Convex ℝ segE := axisSeg_convex 0 1

theorem segE_isClosed : IsClosed segE := axisSeg_isClosed 0 1

theorem zero_mem_segE : (0 : EuclideanSpace ℝ (Fin 2)) ∈ segE := by simp [axisSeg]

/-- In finite dimension, `0 ∈ sri (C - C)` for every nonempty convex `C`
([BC, Proposition 6.19 (iv)] corrected). -/
theorem zero_mem_strongRelativeInterior_segE_sub :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ strongRelativeInterior (segE - segE) :=
  (Convex.zero_mem_strongRelativeInterior_sub_self_iff segE_convex ⟨0, zero_mem_segE⟩).2
    (Submodule.isClosed_of_finiteDimensional _)

/-- No point lies in the core of a subset of the axis `{v | v 1 = 0}`. -/
theorem notMem_core_of_subset_axisE {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : ∀ p ∈ C, p 1 = 0) (p : EuclideanSpace ℝ (Fin 2)) : p ∉ core C := fun hp ↦ by
  obtain ⟨hpC, h⟩ := mem_core_iff.1 hp
  obtain ⟨t, ht, hm⟩ := h (EuclideanSpace.single 1 1)
  have h1 := hC _ hm
  have h2 := hC _ hpC
  simp [h2] at h1
  exact ht.ne' h1

theorem interior_segE : interior segE = ∅ :=
  eq_empty_of_subset_empty fun p hp ↦
    notMem_core_of_subset_axisE (fun q (hq : q ∈ segE) ↦ hq.2.2) p (interior_subset_core hp)

/-- The tilted indicator `ι_[l, r] × {0} + ⟪a, ·⟫`. -/
noncomputable def tiltSeg (l r : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → EReal :=
  fun v ↦ convexIndicator (axisSeg l r) v + ((⟪a, v⟫_ℝ : ℝ) : EReal)

theorem convexFun_tiltSeg (l r : ℝ) (a : EuclideanSpace ℝ (Fin 2)) : ConvexFun (tiltSeg l r a) :=
  (convexFun_convexIndicator_iff.2 (axisSeg_convex l r)).add_inner a

theorem lowerSemicontinuous_tiltSeg (l r : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    LowerSemicontinuous (tiltSeg l r a) :=
  LowerSemicontinuous.add_inner (lowerSemicontinuous_convexIndicator_iff.2 (axisSeg_isClosed l r)) a

theorem effectiveDomain_tiltSeg (l r : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    effectiveDomain (tiltSeg l r a) = axisSeg l r :=
  (effectiveDomain_add_inner _ a).trans (effectiveDomain_convexIndicator _)

/-- The tilted indicator `ι_segE + ⟪a, ·⟫`. -/
noncomputable abbrev tiltSegE (a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → EReal :=
  tiltSeg 0 1 a

theorem convexFun_tiltSegE (a : EuclideanSpace ℝ (Fin 2)) : ConvexFun (tiltSegE a) :=
  convexFun_tiltSeg 0 1 a

theorem lowerSemicontinuous_tiltSegE (a : EuclideanSpace ℝ (Fin 2)) :
    LowerSemicontinuous (tiltSegE a) :=
  lowerSemicontinuous_tiltSeg 0 1 a

theorem effectiveDomain_tiltSegE (a : EuclideanSpace ℝ (Fin 2)) :
    effectiveDomain (tiltSegE a) = segE :=
  effectiveDomain_tiltSeg 0 1 a

/-- **Attouch–Brézis** [BC, Theorem 15.3] in the situation of [BC, Remark 15.6]: for
`f = ι_segE + ⟪a, ·⟫` and `g = ι_segE`, `0 ∈ sri (dom f - dom g)` but `0 ∉ core (dom f - dom g)`,
and both domains have empty interior, so neither function is bounded above near any point and the
continuity form `fenchelConjugate_add_eq_infimalConvolution` does not apply; still
`(f + g)* = f* □ g*`. -/
example (a : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
        core (effectiveDomain (tiltSegE a) - effectiveDomain (tiltSegE 0)) ∧
      interior (effectiveDomain (tiltSegE a)) = ∅ ∧
      fenchelConjugate (tiltSegE a + tiltSegE 0) =
        infimalConvolution (fenchelConjugate (tiltSegE a)) (fenchelConjugate (tiltSegE 0)) := by
  rw [effectiveDomain_tiltSegE, effectiveDomain_tiltSegE]
  refine ⟨notMem_core_of_subset_axisE (fun p hp ↦ ?_) 0, interior_segE, ?_⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := hp
    simp [hx.2.2, hy.2.2]
  · refine fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_strongRelativeInterior
      (convexFun_tiltSegE a) (convexFun_tiltSegE 0) (lowerSemicontinuous_tiltSegE a)
      (lowerSemicontinuous_tiltSegE 0) ?_
    rw [effectiveDomain_tiltSegE, effectiveDomain_tiltSegE]
    exact zero_mem_strongRelativeInterior_segE_sub

/-- **Sum rule** [BC, Corollary 16.48 (i)] for `f = ι_segE + ⟪a, ·⟫` and `g = ι_segE`, where the
continuity forms (`subdifferential_add` and its variants) do not apply. -/
example (a x : EuclideanSpace ℝ (Fin 2)) :
    subdifferential (tiltSegE a + tiltSegE 0) x =
      subdifferential (tiltSegE a) x + subdifferential (tiltSegE 0) x := by
  refine subdifferential_add_of_zero_mem_strongRelativeInterior (convexFun_tiltSegE a)
    (convexFun_tiltSegE 0) (lowerSemicontinuous_tiltSegE a) (lowerSemicontinuous_tiltSegE 0) ?_ x
  rw [effectiveDomain_tiltSegE, effectiveDomain_tiltSegE]
  exact zero_mem_strongRelativeInterior_segE_sub

/-- **Sum rule for three functions** [BC, Corollary 16.50 (i)] with `f i = ι_segE + ⟪a i, ·⟫`. -/
example (a : ℕ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    subdifferential (∑ i ∈ Finset.range 3, tiltSegE (a i)) x =
      ∑ i ∈ Finset.range 3, subdifferential (tiltSegE (a i)) x := by
  refine subdifferential_sum_range_of_zero_mem_strongRelativeInterior
    (fun i _ ↦ convexFun_tiltSegE (a i)) (fun i _ ↦ lowerSemicontinuous_tiltSegE (a i))
    (fun i hi hi1 ↦ ?_) x
  have e : (⋂ j < i, effectiveDomain (tiltSegE (a j))) = segE := by
    simp only [effectiveDomain_tiltSegE]
    ext v
    simp only [mem_iInter]
    exact ⟨fun hv ↦ hv 0 (by omega), fun hv _ _ ↦ hv⟩
  rw [effectiveDomain_tiltSegE, e]
  exact zero_mem_strongRelativeInterior_segE_sub

/-- The midpoint `(1/2, 0)` lies in the relative interior of the segment (prolongation
criterion, [R, Theorem 6.4]). -/
theorem half_mem_intrinsicInterior_segE :
    (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin 2)) ∈ intrinsicInterior ℝ segE := by
  rw [Convex.mem_intrinsicInterior_iff segE_convex]
  refine ⟨by simp [axisSeg]; norm_num, fun x ⟨hx0, hx1, hx2⟩ ↦ ⟨1 / 2, by norm_num, ?_⟩⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [hx2] <;> linarith

/-- [BC, Corollary 16.49]: `ι_segE + ⟪a, ·⟫` has a subgradient at `(1/2, 0) ∈ sri (dom f)`, a
point outside the interior of the domain; and [BC, Corollary 16.48 (iv)] for this function and
`ι_segE`. -/
example (a x : EuclideanSpace ℝ (Fin 2)) :
    (subdifferential (tiltSegE a) (EuclideanSpace.single 0 (1 / 2))).Nonempty ∧
      subdifferential (tiltSegE a + tiltSegE 0) x =
        subdifferential (tiltSegE a) x + subdifferential (tiltSegE 0) x := by
  have hm := half_mem_intrinsicInterior_segE
  refine ⟨(convexFun_tiltSegE a).nonempty_subdifferential_of_mem_strongRelativeInterior
    (lowerSemicontinuous_tiltSegE a) ?_ ?_, subdifferential_add_of_intrinsicInterior
    (convexFun_tiltSegE a) (convexFun_tiltSegE 0) (lowerSemicontinuous_tiltSegE a)
    (lowerSemicontinuous_tiltSegE 0) ?_ x⟩
  · rw [effectiveDomain_tiltSegE, Convex.strongRelativeInterior_eq_intrinsicInterior segE_convex]
    exact hm
  · exact EReal.bot_lt_add_iff.2 ⟨bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ _),
      EReal.bot_lt_coe _⟩
  · rw [effectiveDomain_tiltSegE, effectiveDomain_tiltSegE]
    exact ⟨_, hm, hm⟩

/-- **Sum rule for three functions in finite dimension** [BC, Corollary 16.50 (v)] with
`f i = ι_segE + ⟪a i, ·⟫`: `(1/2, 0)` lies in the relative interior of every domain, which have
empty interior, so `subdifferential_sum_of_mem_interior` does not apply. -/
example (a : ℕ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    subdifferential (∑ i ∈ Finset.range 3, tiltSegE (a i)) x =
      ∑ i ∈ Finset.range 3, subdifferential (tiltSegE (a i)) x :=
  subdifferential_sum_range_of_intrinsicInterior (fun i _ ↦ convexFun_tiltSegE (a i))
    (fun i _ ↦ lowerSemicontinuous_tiltSegE (a i))
    ⟨_, mem_iInter₂.2 fun i _ ↦ by
      rw [effectiveDomain_tiltSegE]
      exact half_mem_intrinsicInterior_segE⟩ x

/-- The support function of `segE`, the conjugate of `ι_segE`, is finite everywhere. -/
theorem fenchelConjugate_convexIndicator_segE_lt_top (u : EuclideanSpace ℝ (Fin 2)) :
    fenchelConjugate (convexIndicator segE) u < ⊤ := by
  rw [fenchelConjugate_convexIndicator]
  refine lt_of_le_of_lt (b := ((|u 0| : ℝ) : EReal)) (iSup₂_le fun x hx ↦ ?_) (EReal.coe_lt_top _)
  rw [EReal.coe_le_coe_iff]
  obtain ⟨hx0, hx1, hx2⟩ := hx
  have key : x 0 * u 0 ≤ |u 0| := by
    rcases abs_cases (u 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith
  simp [PiLp.inner_apply, Fin.sum_univ_two, hx2]
  linarith

/-- **Exact infimal convolution** [BC, Proposition 15.7 (i)] for `f = g = ι_segE`, whose
conjugate, the support function of `segE`, is finite everywhere. -/
example (u : EuclideanSpace ℝ (Fin 2)) :
    infimalConvolution (convexIndicator segE) (convexIndicator segE) =
        fenchelConjugate (fenchelConjugate (convexIndicator segE) +
          fenchelConjugate (convexIndicator segE)) ∧
      ∃ w, infimalConvolution (convexIndicator segE) (convexIndicator segE) u =
        convexIndicator segE w + convexIndicator segE (u - w) := by
  have hdom : effectiveDomain (fenchelConjugate (convexIndicator segE)) = univ :=
    eq_univ_of_forall fenchelConjugate_convexIndicator_segE_lt_top
  have h : (0 : EuclideanSpace ℝ (Fin 2)) ∈ strongRelativeInterior
      (effectiveDomain (fenchelConjugate (convexIndicator segE)) -
        effectiveDomain (fenchelConjugate (convexIndicator segE))) := by
    rw [hdom]
    exact zero_mem_strongRelativeInterior_of_mem_core
      (zero_mem_core_iff.2 fun z ↦ ⟨1, one_pos, z, mem_univ _, 0, mem_univ _, by simp⟩)
  have hc := convexFun_convexIndicator_iff.2 segE_convex
  have hl := lowerSemicontinuous_convexIndicator_iff.2 segE_isClosed
  exact ⟨infimalConvolution_eq_fenchelConjugate_add_of_zero_mem_strongRelativeInterior hc hc hl hl
    h, exists_infimalConvolution_eq_add_of_zero_mem_strongRelativeInterior hc hc hl hl h u⟩

/-- The embedding `t ↦ (t, 0)` of `ℝ` into the plane, which is not surjective. -/
noncomputable def axisMap : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)

theorem axisMap_apply (t : ℝ) : axisMap t = EuclideanSpace.single 0 t := by
  ext i; fin_cases i <;> simp [axisMap]

theorem not_surjective_axisMap : ¬ Function.Surjective axisMap := fun h ↦ by
  obtain ⟨t, ht⟩ := h (EuclideanSpace.single 1 1)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
  simp [axisMap_apply] at this

theorem zero_mem_strongRelativeInterior_segE_sub_range :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ strongRelativeInterior (segE - range axisMap) := by
  refine zero_mem_strongRelativeInterior_iff_exists_submodule.2
    ⟨LinearMap.range (axisMap : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      Submodule.isClosed_of_finiteDimensional _, ?_, fun z hz ↦ ⟨1, one_pos, ?_⟩⟩
  · rintro _ ⟨x, hx, _, ⟨s, rfl⟩, rfl⟩
    refine ⟨x 0 - s, ?_⟩
    ext i; fin_cases i <;> simp [axisMap_apply, hx.2.2]
  · obtain ⟨s, rfl⟩ := hz
    exact ⟨0, zero_mem_segE, axisMap (-s), mem_range_self _, by simp⟩

/-- **Chain rule** [BC, Corollary 16.53 (i)] with the non-surjective `axisMap`: for
`g = ι_segE + ⟪a, ·⟫`, `0 ∈ sri (dom g - range axisMap)`, while `g` is bounded above near no
point of `dom g ∩ range axisMap`, so the continuity form does not apply. -/
example (a : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    ¬ Function.Surjective axisMap ∧
      subdifferential (tiltSegE a ∘ axisMap) x =
        (axisMap†) '' subdifferential (tiltSegE a) (axisMap x) := by
  refine ⟨not_surjective_axisMap,
    subdifferential_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior
      (convexFun_tiltSegE a) (lowerSemicontinuous_tiltSegE a) axisMap ?_ x⟩
  rw [effectiveDomain_tiltSegE]
  exact zero_mem_strongRelativeInterior_segE_sub_range

/-- **Fenchel–Rockafellar duality** [BC, Theorem 15.23] with the non-surjective `axisMap`, `f = 0`
and `g = ι_segE + ⟪a, ·⟫`: the dual problem attains its supremum and there is no duality gap. -/
example (a : EuclideanSpace ℝ (Fin 2)) :
    ∃ w : EuclideanSpace ℝ (Fin 2), -fenchelConjugate (0 : ℝ → EReal) ((axisMap†) w) -
      fenchelConjugate (tiltSegE a) (-w) = ⨅ x, (0 : ℝ → EReal) x + tiltSegE a (axisMap x) := by
  refine exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior
    convexFun_zero (convexFun_tiltSegE a) lowerSemicontinuous_const
    (lowerSemicontinuous_tiltSegE a) axisMap ?_
  have : effectiveDomain (0 : ℝ → EReal) = univ := by
    ext; simp [mem_effectiveDomain]
  rw [effectiveDomain_tiltSegE, this, image_univ]
  exact zero_mem_strongRelativeInterior_segE_sub_range

theorem zero_mem_strongRelativeInterior_segE_sub_axisSeg :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ strongRelativeInterior (segE - axisSeg (-1 / 2) (1 / 2)) := by
  refine zero_mem_strongRelativeInterior_iff_exists_submodule.2
    ⟨LinearMap.range (axisMap : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      Submodule.isClosed_of_finiteDimensional _, ?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨x 0 - y 0, ?_⟩
    ext i; fin_cases i <;> simp [axisMap_apply, hx.2.2, hy.2.2]
  · obtain ⟨s, rfl⟩ := hz
    set t := (2 * |s| + 2)⁻¹
    have ht : 0 < t := by positivity
    have hts : |t * s| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      linarith [abs_nonneg s]
    obtain ⟨h1, h2⟩ := abs_le.1 hts
    refine ⟨t, ht, 0, zero_mem_segE, axisMap (-(t * s)), ?_, ?_⟩
    · simp only [axisSeg, axisMap_apply, mem_ofPred_eq]
      norm_num
      constructor <;> linarith
    · show (0 : EuclideanSpace ℝ (Fin 2)) - axisMap (-(t * s)) = t • axisMap s
      rw [zero_sub, map_neg, neg_neg, ← smul_eq_mul, map_smul]

/-- **Sum rule** [BC, Corollary 16.48 (i)] for tilted indicators of the different segments
`[0, 1] × {0}` and `[-1/2, 1/2] × {0}`, with arbitrary tilts. -/
example (a b x : EuclideanSpace ℝ (Fin 2)) :
    subdifferential (tiltSegE a + tiltSeg (-1 / 2) (1 / 2) b) x =
      subdifferential (tiltSegE a) x + subdifferential (tiltSeg (-1 / 2) (1 / 2) b) x := by
  refine subdifferential_add_of_zero_mem_strongRelativeInterior (convexFun_tiltSegE a)
    (convexFun_tiltSeg _ _ b) (lowerSemicontinuous_tiltSegE a) (lowerSemicontinuous_tiltSeg _ _ b)
    ?_ x
  rw [effectiveDomain_tiltSegE, effectiveDomain_tiltSeg]
  exact zero_mem_strongRelativeInterior_segE_sub_axisSeg

/-- **Duality for minimization over a cone** [BC, Corollary 15.14] for `ι_segE + ⟪a, ·⟫` and the
cone `K = ℝ²` (degenerate: `K⊕ = {0}`). -/
example (a : EuclideanSpace ℝ (Fin 2)) :
    ∃ w, -w ∈ polarCone ((⊤ : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))) : Set _) ∧
      -fenchelConjugate (tiltSegE a) w =
        ⨅ x ∈ ((⊤ : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))) : Set _), tiltSegE a x := by
  refine exists_neg_fenchelConjugate_eq_iInf_of_zero_mem_strongRelativeInterior_sub_cone
    (convexFun_tiltSegE a) (lowerSemicontinuous_tiltSegE a) ⊤ (by simp) ?_
  refine zero_mem_strongRelativeInterior_of_mem_core (zero_mem_core_iff.2 fun z ↦
    ⟨1, one_pos, 0, ?_, -z, by simp, by simp⟩)
  rw [effectiveDomain_tiltSegE]
  exact zero_mem_segE

/-- [BC, Remark 15.4 (iii)] on `ℓ²`: without lower semicontinuity the Attouch–Brézis theorem
fails even under the core condition. -/
example : ∃ f g : lp (fun _ : ℕ ↦ ℝ) 2 → EReal, ConvexFun f ∧ ConvexFun g ∧
      ¬ LowerSemicontinuous f ∧ LowerSemicontinuous g ∧ IsProper f ∧ IsProper g ∧
      (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ core (effectiveDomain f - effectiveDomain g) ∧
      fenchelConjugate (f + g) = 0 ∧
      infimalConvolution (fenchelConjugate f) (fenchelConjugate g) = fun _ ↦ ⊤ := by
  refine exists_fenchelConjugate_add_ne_infimalConvolution_of_not_finiteDimensional fun _ ↦ ?_
  have ho := (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal
  have := ho.linearIndependent.finite_of_isNoetherian
  exact not_finite ℕ

end SriQualification

section ConvergenceRates

/-- `2⁻ᵏ` converges Q-linearly to `0` with factor `1/2`, but not Q-superlinearly. -/
example : ConvergesQLinearly (1 / 2) (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 ∧
    ¬ConvergesQSuperlinearly (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 := by
  refine ⟨⟨by norm_num, Eventually.of_forall fun k ↦ ?_⟩, ?_⟩
  · simp [pow_succ, mul_comm]
  · exact not_isLittleO_of_ratio (r := 1 / 2) (by norm_num) (fun k ↦ by simp [pow_succ, mul_comm])
      fun k ↦ by positivity

/-- `2^(-2ᵏ)` converges Q-quadratically to `0` (with `C = 1`, an equality), hence with Q-order
`3/2`, Q-superlinearly, R-quadratically, R-superlinearly and R-linearly with factor `1/10`. -/
example : ConvergesQQuadratically (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) 0 ∧
    ConvergesWithQOrder (3 / 2) (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) 0 ∧
    ConvergesQSuperlinearly (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) 0 ∧
    ConvergesRQuadratically (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) 0 ∧
    ConvergesRLinearly (1 / 10) (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) 0 := by
  have hq : ConvergesQQuadratically (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) 0 := by
    refine ⟨(convergesQSuperlinearly_pow_two_pow (by norm_num)).tendsto, 1,
      Eventually.of_forall fun k ↦ ?_⟩
    show ‖(1 / 2 : ℝ) ^ 2 ^ (k + 1) - 0‖ ≤ 1 * ‖(1 / 2 : ℝ) ^ 2 ^ k - 0‖ ^ 2
    rw [sub_zero, sub_zero, one_mul, ← norm_pow, ← pow_mul, ← pow_succ]
  exact ⟨hq, (convergesQQuadratically_iff_convergesWithQOrder_two.1 hq).mono (by norm_num)
    (by norm_num), hq.convergesQSuperlinearly, hq.convergesRQuadratically,
    hq.convergesRQuadratically.convergesRSuperlinearly.convergesRLinearly (by norm_num)
      (by norm_num)⟩

/-- **The constructors from the bound alone** for `2^(-2ᵏ)`: `‖x (k + 1)‖ = 1 · ‖x k‖ ^ 2` with
`1 · ‖x 0‖ = 1/2 < 1`, so it converges Q-quadratically and with Q-order `2` (real exponent); by
the index shift, so does `2^(-2^(k + 3))`, and it converges R-quadratically. -/
example : ConvergesQQuadratically (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) 0 ∧
    ConvergesWithQOrder 2 (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) 0 ∧
    ConvergesQQuadratically (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ (k + 3)) 0 ∧
    ConvergesRQuadratically (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ (k + 3)) 0 := by
  have h : ∀ k ≥ 0, ‖(1 / 2 : ℝ) ^ 2 ^ (k + 1) - 0‖ ≤ 1 * ‖(1 / 2 : ℝ) ^ 2 ^ k - 0‖ ^ 2 :=
    fun k _ ↦ by rw [sub_zero, sub_zero, one_mul, ← norm_pow, ← pow_mul, ← pow_succ]
  have hq := convergesQQuadratically_of_forall_le (x := fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) (xs := 0)
    (K := 0) (C := 1) h (by norm_num)
  have hq3 := (convergesQQuadratically_comp_add_iff (x := fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k)
    (xs := 0) 3).2 hq
  refine ⟨hq, convergesWithQOrder_of_forall_le (x := fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 ^ k) (xs := 0)
    (K := 0) (C := 1) one_le_two
    (fun k hk ↦ by rw [Real.rpow_two]; exact h k hk) ?_, hq3, hq3.convergesRQuadratically⟩
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  norm_num

/-- R-linear convergence does not imply Q-linear convergence, and the factor of Q-linear
convergence depends on the norm (concrete sequences in the proofs). -/
example : (∃ x : ℕ → ℝ, ConvergesRLinearly (1 / 2) x 0 ∧ ∀ q, ¬ConvergesQLinearly q x 0) ∧
    ∃ (x : ℕ → ℝ × ℝ) (e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ),
      ConvergesQLinearly (1 / 2) x 0 ∧ ∀ q, ¬ConvergesQLinearly q (fun k ↦ e (x k)) (e 0) :=
  ⟨exists_convergesRLinearly_not_convergesQLinearly,
    exists_convergesQLinearly_not_convergesQLinearly_map⟩

/-- **Newton's method converges Q-quadratically** [NW, Theorem 3.5] for `x² / 2 + x⁴ / 4` from
`1/4` (the data of `quarticNewton`), the iterates to `0` and the gradients to `0`. -/
example : ConvergesQQuadratically quarticNewton 0 ∧
    ConvergesQQuadratically (fun k ↦ quarticNewton k + quarticNewton k ^ 3) 0 :=
  ⟨newtonSeq_convergesQQuadratically (f' := fun x : ℝ ↦ x + x ^ 3) (A := quarticHess) (xs := 0)
    (x₀ := 1 / 4) (ρ := 1 / 4) (β := 1) (L := 3 / 2) (by norm_num) quarticHess_zero_isInvertible
    norm_inverse_quarticHess_zero (by norm_num) quartic_hasFDerivWithinAt
    (fun x hx y hy ↦ quarticHess_lipschitz hx hy) (by norm_num) (by norm_num),
  newtonSeq_convergesQQuadratically_gradient (f' := fun x : ℝ ↦ x + x ^ 3) (A := quarticHess)
    (xs := 0) (x₀ := 1 / 4) (ρ := 1 / 4) (β := 1) (L := 3 / 2) (by norm_num)
    quarticHess_zero_isInvertible norm_inverse_quarticHess_zero (by norm_num)
    quartic_hasFDerivWithinAt (fun x hx y hy ↦ quarticHess_lipschitz hx hy) (by norm_num)
    (by norm_num)⟩

end ConvergenceRates

/-! ### `TrustRegionLocal` -/

section TrustRegionLocal

open Metric Topology
open scoped InnerProductSpace

/-! The function `f (y) = y² / 2 + y⁴ / 4` on `ℝ`, with the gradient `y + y³` and the Hessian
`1 + 3 y²`, and the trust-region Newton run from `1` with constant radius `2`. -/

/-- `f (y) = y² / 2 + y⁴ / 4`. -/
noncomputable def tlF (y : ℝ) : ℝ := y ^ 2 / 2 + y ^ 4 / 4

/-- The Hessian `1 + 3 y²` of `tlF` as an operator on `ℝ`. -/
noncomputable def tlH (y : ℝ) : ℝ →L[ℝ] ℝ := (1 + 3 * y ^ 2) • ContinuousLinearMap.id ℝ ℝ

theorem tlH_apply (y z : ℝ) : tlH y z = (1 + 3 * y ^ 2) * z := by simp [tlH]

theorem tlF_hasGradientAt (y : ℝ) : HasGradientAt tlF (y + y ^ 3) y := by
  have h : HasDerivAt tlF (y + y ^ 3) y :=
    (((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 4)).congr_deriv
      (by norm_num)
  simpa using h.hasGradientAt

theorem tlH_hasFDerivAt (y : ℝ) : HasFDerivAt (fun y : ℝ ↦ y + y ^ 3) (tlH y) y := by
  refine (((hasDerivAt_id y).add (hasDerivAt_pow 3 y)).hasFDerivAt).congr_fderiv ?_
  ext
  simp [tlH_apply]

theorem tlH_isSymmetric (y : ℝ) : ((tlH y : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe, tlH_apply, inner_real]; ring

theorem tlH_nonneg (y z : ℝ) : 0 ≤ ⟪tlH y z, z⟫_ℝ := by
  rw [tlH_apply, inner_real, mul_assoc]
  exact mul_nonneg (by positivity) (mul_self_nonneg z)

/-- `‖H (y) - H (0)‖ ≤ 3 |y|` for `|y| < 1`. -/
theorem norm_tlH_sub_le {y : ℝ} (hy : y ∈ ball (0 : ℝ) 1) : ‖tlH y - tlH 0‖ ≤ 3 * ‖y - 0‖ := by
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [sub_apply, tlH_apply, tlH_apply, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, show (1 + 3 * y ^ 2) * z - (1 + 3 * 0 ^ 2) * z = 3 * y ^ 2 * z by ring,
    abs_mul, abs_mul, abs_pow]
  have hy2 : y ^ 2 ≤ |y| := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hy2 (abs_nonneg z)]

/-- The Newton step `-(y + y³) / (1 + 3 y²)`. -/
noncomputable def tlN (y : ℝ) : ℝ := -(y + y ^ 3) / (1 + 3 * y ^ 2)

theorem tlH_tlN (y : ℝ) : tlH y (tlN y) = -(y + y ^ 3) := by
  rw [tlH_apply, tlN]; field_simp

theorem add_tlN (y : ℝ) : y + tlN y = 2 * y ^ 3 / (1 + 3 * y ^ 2) := by
  rw [tlN]; field_simp; ring

theorem norm_tlN_le {y : ℝ} (hy : 0 < y) : ‖tlN y‖ ≤ y := by
  rw [Real.norm_eq_abs, tlN, abs_div, abs_neg, abs_of_pos (by positivity : 0 < y + y ^ 3),
    abs_of_pos (by positivity : (0 : ℝ) < 1 + 3 * y ^ 2), div_le_iff₀ (by positivity)]
  nlinarith [pow_pos hy 3]

/-- The predicted reduction of the Newton step, `(y + y³)² / (2 (1 + 3 y²))`. -/
theorem tl_pred (y : ℝ) :
    quadraticModel (tlF y) (y + y ^ 3) (tlH y) 0 - quadraticModel (tlF y) (y + y ^ 3) (tlH y)
      (tlN y) = (y + y ^ 3) ^ 2 / (2 * (1 + 3 * y ^ 2)) := by
  rw [quadraticModel_zero_sub_quadraticModel, tlH_tlN, inner_real, inner_real, tlN]
  field_simp
  ring

/-- The ratio of the Newton step is at least `3/4` on `(0, 1]`. -/
theorem tl_ratio {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    3 / 4 ≤ reductionRatio tlF (y + y ^ 3) (tlH y) y (tlN y) := by
  have hD : 0 < 1 + 3 * y ^ 2 := by positivity
  have hz0 : 0 ≤ 2 * y ^ 3 / (1 + 3 * y ^ 2) := by positivity
  have hz : 2 * y ^ 3 / (1 + 3 * y ^ 2) ≤ y / 2 := by
    rw [div_le_iff₀ hD]; nlinarith [pow_pos h0 3]
  have hpos : 0 < (y + y ^ 3) ^ 2 / (2 * (1 + 3 * y ^ 2)) := by positivity
  have hle : (y + y ^ 3) ^ 2 / (2 * (1 + 3 * y ^ 2)) ≤ y ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_of_le_one h0.le h1 (show 4 ≤ 6 by norm_num)]
  have hact : 3 / 8 * y ^ 2 ≤ tlF y - tlF (y + tlN y) := by
    rw [add_tlN]
    unfold tlF
    have h2 := pow_le_pow_left₀ hz0 hz 2
    have h4 := pow_le_pow_left₀ hz0 hz 4
    nlinarith [pow_nonneg h0.le 4]
  rw [reductionRatio, tl_pred, le_div_iff₀ hpos]
  linarith

/-- The iterates `x 0 = 1`, `x (k + 1) = 2 x k³ / (1 + 3 x k²)` of Newton's method. -/
noncomputable def tlX : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 * tlX k ^ 3 / (1 + 3 * tlX k ^ 2)

theorem tlX_succ (k : ℕ) : tlX (k + 1) = tlX k + tlN (tlX k) := by
  rw [add_tlN]; rfl

theorem tlX_bounds (k : ℕ) : 0 < tlX k ∧ tlX k ≤ (1 / 2) ^ k := by
  induction k with
  | zero => norm_num [tlX]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have hle : tlX k ≤ 1 := h1.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hD : 0 < 1 + 3 * tlX k ^ 2 := by positivity
    have h2 : 2 * tlX k ^ 3 ≤ tlX k / 2 * (1 + 3 * tlX k ^ 2) := by nlinarith [pow_pos h0 3]
    refine ⟨by rw [tlX]; positivity, ?_⟩
    have h3 : tlX k / 2 ≤ (1 / 2) ^ (k + 1) := by rw [pow_succ]; linarith
    rw [tlX, div_le_iff₀ hD]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 hD.le)

theorem tlX_le_one (k : ℕ) : tlX k ≤ 1 :=
  (tlX_bounds k).2.trans (pow_le_one₀ (by norm_num) (by norm_num))

theorem tendsto_tlX : Tendsto tlX atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ (tlX_bounds k).1.le) (fun k ↦ (tlX_bounds k).2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- **A trust-region Newton run** [NW, Algorithm 4.1] for `y² / 2 + y⁴ / 4` from `1` with the
Hessians as model Hessians, `Δ k = 2`, `Δmax = 4` and any `η < 3/4`: every step is the Newton
step, it lies inside the trust region (`|p k| ≤ x k ≤ 1`), its ratio is at least `3/4`, so it is
taken and the radius is kept. -/
theorem tlRun (η : ℝ) (hη : η < 3 / 4) :
    IsTrustRegionRun tlF (fun y ↦ y + y ^ 3) (fun k ↦ tlH (tlX k)) 4 η tlX
      (fun k ↦ tlN (tlX k)) (fun _ ↦ 2) where
  radius_zero_pos := by norm_num
  radius_zero_lt := by norm_num
  radius_succ k := by
    have hr := tl_ratio (tlX_bounds k).1 (tlX_le_one k)
    have hp : ‖tlN (tlX k)‖ ≠ 2 :=
      ((norm_tlN_le (tlX_bounds k).1).trans_lt ((tlX_le_one k).trans_lt one_lt_two)).ne
    have h14 : ¬reductionRatio tlF (tlX k + tlX k ^ 3) (tlH (tlX k)) (tlX k) (tlN (tlX k)) <
        1 / 4 := not_lt.2 (by linarith)
    simp only [h14, hp, and_false, ↓reduceIte]
  step_succ k := by
    simp only [hη.trans_le (tl_ratio (tlX_bounds k).1 (tlX_le_one k)), ↓reduceIte]
    exact tlX_succ k

/-- The Newton steps of `tlRun` satisfy (4.20) with `c₁ = 1/2`, `β = 4`. -/
theorem tl_decrease (k : ℕ) :
    1 / 2 * ‖tlX k + tlX k ^ 3‖ * min 2 (‖tlX k + tlX k ^ 3‖ / 4) ≤
      quadraticModel (tlF (tlX k)) (tlX k + tlX k ^ 3) (tlH (tlX k)) 0 -
        quadraticModel (tlF (tlX k)) (tlX k + tlX k ^ 3) (tlH (tlX k)) (tlN (tlX k)) := by
  have h0 := (tlX_bounds k).1
  have h1 := tlX_le_one k
  set y := tlX k
  rw [tl_pred, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < y + y ^ 3)]
  have hD : 1 + 3 * y ^ 2 ≤ 4 := by nlinarith
  calc 1 / 2 * (y + y ^ 3) * min 2 ((y + y ^ 3) / 4)
      ≤ 1 / 2 * (y + y ^ 3) * ((y + y ^ 3) / 4) := by
        gcongr
        exact min_le_right _ _
    _ = (y + y ^ 3) ^ 2 / (2 * 4) := by ring
    _ ≤ _ := by gcongr

/-- **[NW, Theorem 4.9]** along `tlRun` (`η = 1/8`): the steps are the Newton steps, the Hessian
`1 + 3 y²` is continuous with `H (0) = 1`, (4.20) holds with `c₁ = 1/2`, `β = 4`; the trust region
becomes inactive and the iterates converge Q-superlinearly to `0`. -/
example : (∀ᶠ k in atTop, ‖tlN (tlX k)‖ < 2 ∧ tlX (k + 1) = tlX k + tlN (tlX k)) ∧
    ConvergesQSuperlinearly tlX 0 := by
  have hHc : ContinuousAt tlH 0 := by unfold tlH; fun_prop
  obtain ⟨h1, h2⟩ := (tlRun (1 / 8) (by norm_num)).convergesQSuperlinearly_of_hessian (xs := 0)
    (H := tlH) (μ := 1) (β := 4) (c₁ := 1 / 2) (γ := 1) (pN := fun k ↦ tlN (tlX k))
    (by norm_num) (Eventually.of_forall tlF_hasGradientAt) (Eventually.of_forall tlH_hasFDerivAt)
    hHc (by norm_num) one_pos
    (fun z ↦ by rw [tlH_apply, inner_real, Real.norm_eq_abs, sq_abs]; nlinarith)
    tendsto_tlX (Eventually.of_forall fun k ↦ rfl) (by norm_num) (by norm_num)
    (Eventually.of_forall tl_decrease)
    (Eventually.of_forall fun k ↦ by
      rw [one_mul]
      exact (norm_tlN_le (tlX_bounds k).1).trans ((tlX_le_one k).trans one_le_two))
    (Eventually.of_forall fun k ↦ tlH_tlN _)
    (fun ε hε ↦ Eventually.of_forall fun k _ ↦ by simp; positivity)
  exact ⟨h1.mono fun k hk ↦ hk.2, h2⟩

/-- **Dogleg runs converge quadratically** (the remark after [NW, Theorem 4.9]) along `tlRun`:
its Newton steps are dogleg steps, and the Hessian is `3`-Lipschitz at `0` on `ball 0 1`. -/
example : (∀ᶠ k in atTop, tlX (k + 1) = tlX k + tlN (tlX k)) ∧ ConvergesQQuadratically tlX 0 :=
  (tlRun (1 / 8) (by norm_num)).convergesQQuadratically_of_isDoglegStep (xs := 0) (H := tlH)
    (ρ := 1) (L := 3) (μ := 1) (by norm_num) (Eventually.of_forall tlF_hasGradientAt) one_pos
    (fun y _ ↦ tlH_hasFDerivAt y) (fun y hy ↦ norm_tlH_sub_le hy) (by norm_num) one_pos
    (fun z ↦ by rw [tlH_apply, inner_real, Real.norm_eq_abs, sq_abs]; nlinarith) tendsto_tlX
    (Eventually.of_forall fun k ↦ rfl) (Eventually.of_forall fun k ↦ tlH_tlN _)
    (Eventually.of_forall fun k ↦ isDoglegStep_of_norm_le (tlH_isSymmetric _) (tlH_nonneg _)
      (tlH_tlN _) ((norm_tlN_le (tlX_bounds k).1).trans ((tlX_le_one k).trans one_le_two)))

/-- The exact steps of `tlRun`: the Newton step minimizes the model on the trust region, since
`m (q) - m (p_kᴺ) = ⟪H (q - p_kᴺ), q - p_kᴺ⟫ / 2 ≥ 0`. -/
theorem tl_isMinOn (y : ℝ) :
    IsMinOn (quadraticModel (tlF y) (y + y ^ 3) (tlH y)) (closedBall 0 2) (tlN y) := by
  refine isMinOn_iff.2 fun q _ ↦ ?_
  have e := quadraticModel_sub_quadraticModel_of_add_smul_eq (c := tlF y) (g := y + y ^ 3)
    (p := tlN y) (lam := 0) (tlH_isSymmetric y) (by rw [zero_smul, add_zero]; exact tlH_tlN y) q
  simp only [zero_mul, add_zero, zero_div] at e
  linarith [tlH_nonneg y (q - tlN y)]

/-- **Runs with exact steps converge quadratically** (the remark after [NW, Theorem 4.9]) along
`tlRun`: its Newton steps solve the subproblem exactly. -/
example : (∀ᶠ k in atTop, tlH (tlX k) (tlX (k + 1) - tlX k) = -(tlX k + tlX k ^ 3)) ∧
    ConvergesQQuadratically tlX 0 :=
  (tlRun (1 / 8) (by norm_num)).convergesQQuadratically_of_isMinOn (xs := 0) (H := tlH)
    (ρ := 1) (L := 3) (μ := 1) (by norm_num) (Eventually.of_forall tlF_hasGradientAt) one_pos
    (fun y _ ↦ tlH_hasFDerivAt y) (fun y hy ↦ norm_tlH_sub_le hy) (by norm_num) one_pos
    (fun z ↦ by rw [tlH_apply, inner_real, Real.norm_eq_abs, sq_abs]; nlinarith) tendsto_tlX
    (Eventually.of_forall fun k ↦ rfl)
    (Eventually.of_forall fun k ↦ ⟨tl_isMinOn _,
      (norm_tlN_le (tlX_bounds k).1).trans ((tlX_le_one k).trans one_le_two)⟩)

/-! The equation `r (y) = y + y³ = 0` on `ℝ` with `J = tlH`: the Gauss–Newton and Newton steps
are the steps `tlN` of `tlRun`, so the iterates are again `tlX`. -/

/-- `‖tlH y‖ ≤ 4` for `|y| ≤ 1`. -/
theorem norm_tlH_le {y : ℝ} (hy : |y| ≤ 1) : ‖tlH y‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦ ?_
  rw [tlH_apply, norm_mul, Real.norm_eq_abs (1 + 3 * y ^ 2), abs_of_pos (by positivity)]
  gcongr
  nlinarith [sq_abs y, abs_nonneg y]

/-- `tlH` is `6`-Lipschitz on `ball 0 1`. -/
theorem norm_tlH_sub_tlH_le {y z : ℝ} (hy : y ∈ ball (0 : ℝ) 1) (hz : z ∈ ball (0 : ℝ) 1) :
    ‖tlH y - tlH z‖ ≤ 6 * ‖y - z‖ := by
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [sub_apply, tlH_apply, tlH_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    show (1 + 3 * y ^ 2) * w - (1 + 3 * z ^ 2) * w = 3 * (y + z) * (y - z) * w by ring,
    abs_mul, abs_mul, abs_mul]
  have : |y + z| ≤ 2 := (abs_add_le y z).trans (by linarith)
  have h3 : |(3 : ℝ)| = 3 := by norm_num
  rw [h3]
  have := mul_le_mul_of_nonneg_right this (mul_nonneg (abs_nonneg (y - z)) (abs_nonneg w))
  nlinarith [abs_nonneg (y - z), abs_nonneg w]

/-- The ratio (11.47) of the step `tlN y` for `‖r‖² / 2` is at least `3/4` on `(0, 1]`: the step
zeroes the model, and `r (y + tlN y) ≤ r (y) / 2`. -/
theorem nt_ratio {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    3 / 4 ≤ reductionRatio (fun y ↦ ‖y + y ^ 3‖ ^ 2 / 2) ((tlH y).adjoint (y + y ^ 3))
      ((tlH y).adjoint ∘L tlH y) y (tlN y) := by
  simp only [reductionRatio]
  rw [quadraticModel_adjoint_comp_self, quadraticModel_adjoint_comp_self, tlH_tlN, map_zero,
    zero_add, neg_add_cancel, norm_zero, add_tlN, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  set z := 2 * y ^ 3 / (1 + 3 * y ^ 2)
  have hD : 0 < 1 + 3 * y ^ 2 := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hz : z ≤ y / 2 := by
    simp only [z]
    rw [div_le_iff₀ hD]
    nlinarith [pow_pos h0 3]
  have hr : z + z ^ 3 ≤ (y + y ^ 3) / 2 := by
    have := pow_le_pow_left₀ hz0 hz 3
    nlinarith [pow_pos h0 3]
  have hr0 : 0 ≤ z + z ^ 3 := by positivity
  have hpos : 0 < (y + y ^ 3) ^ 2 / 2 - 0 ^ 2 / 2 := by
    rw [zero_pow two_ne_zero, zero_div, sub_zero]
    positivity
  rw [le_div_iff₀ hpos]
  nlinarith [mul_le_mul hr hr hr0 (by positivity : (0 : ℝ) ≤ (y + y ^ 3) / 2)]

/-- **A run of Algorithm 11.5** [NW, Algorithm 11.5] for `r (y) = y + y³` from `1` with
`J = tlH`, `Δ k = 2`, `Δmax = 4` and any `η < 3/4`: every step is the Newton step `tlN`, it lies
inside the trust region, its ratio is at least `3/4`, so it is taken and the radius is kept; the
iterates `tlX` converge to the root `0` without reaching it. -/
theorem ntRun (η : ℝ) (hη : η < 3 / 4) :
    IsEquationTrustRegionRun (fun y : ℝ ↦ y + y ^ 3) tlH 4 η tlX (fun k ↦ tlN (tlX k))
      (fun _ ↦ 2) where
  radius_zero_pos := by norm_num
  radius_zero_lt := by norm_num
  radius_succ k := by
    have hr := nt_ratio (tlX_bounds k).1 (tlX_le_one k)
    have hp : ‖tlN (tlX k)‖ ≠ 2 :=
      ((norm_tlN_le (tlX_bounds k).1).trans_lt ((tlX_le_one k).trans_lt one_lt_two)).ne
    have h14 : ¬reductionRatio (fun y ↦ ‖y + y ^ 3‖ ^ 2 / 2)
        ((tlH (tlX k)).adjoint (tlX k + tlX k ^ 3)) ((tlH (tlX k)).adjoint ∘L tlH (tlX k))
        (tlX k) (tlN (tlX k)) < 1 / 4 := not_lt.2 (by linarith)
    simp only [h14, hp, and_false, ↓reduceIte]
  step_succ k := by
    simp only [hη.trans_le (nt_ratio (tlX_bounds k).1 (tlX_le_one k)), ↓reduceIte]
    exact tlX_succ k

/-- `|tlX k| ≤ 1`. -/
theorem tlX_abs_le_one (k : ℕ) : |tlX k| ≤ 1 := by
  rw [abs_of_pos (tlX_bounds k).1]
  exact tlX_le_one k

/-- The steps of `ntRun` satisfy (10.42) with `c₁ = 1/2`, `β = 4`. -/
theorem nt_decrease (k : ℕ) :
    1 / 2 * ‖(tlH (tlX k)).adjoint (tlX k + tlX k ^ 3)‖ *
      min 2 (‖(tlH (tlX k)).adjoint (tlX k + tlX k ^ 3)‖ / 4 ^ 2) ≤
        (‖tlX k + tlX k ^ 3‖ ^ 2 - ‖tlH (tlX k) (tlN (tlX k)) + (tlX k + tlX k ^ 3)‖ ^ 2) / 2 := by
  have hg : ‖(tlH (tlX k)).adjoint (tlX k + tlX k ^ 3)‖ ≤ 4 * ‖tlX k + tlX k ^ 3‖ :=
    (((tlH (tlX k)).adjoint.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])).trans
      (mul_le_mul_of_nonneg_right (norm_tlH_le (tlX_abs_le_one k)) (norm_nonneg _))
  rw [tlH_tlN, neg_add_cancel, norm_zero]
  set g := ‖(tlH (tlX k)).adjoint (tlX k + tlX k ^ 3)‖
  have hg0 : 0 ≤ g := norm_nonneg _
  calc 1 / 2 * g * min 2 (g / 4 ^ 2) ≤ 1 / 2 * g * (g / 4 ^ 2) := by
        gcongr
        exact min_le_right _ _
    _ ≤ 1 / 2 * (4 * ‖tlX k + tlX k ^ 3‖) * (4 * ‖tlX k + tlX k ^ 3‖ / 4 ^ 2) := by gcongr
    _ = _ := by ring

/-- `ntRun` is a local trust-region run. -/
theorem ntRun_isLocal :
    IsLocalTrustRegionRun (fun y ↦ ‖y + y ^ 3‖ ^ 2 / 2) (fun y ↦ (tlH y).adjoint (y + y ^ 3))
      (fun k ↦ (tlH (tlX k)).adjoint ∘L tlH (tlX k)) (1 / 8) tlX (fun k ↦ tlN (tlX k))
      (fun _ ↦ 2) :=
  (ntRun (1 / 8) (by norm_num)).isLocalTrustRegionRun (xs := 0)
    (Eventually.of_forall fun k ↦
      (norm_tlN_le (tlX_bounds k).1).trans ((tlX_le_one k).trans one_le_two))
    tendsto_tlX (by norm_num)

/-- `J (0) = tlH 0` has full rank with `γ = 1`. -/
theorem tlH_zero_fullRank (z : ℝ) : 1 * ‖z‖ ≤ ‖tlH 0 z‖ := by simp [tlH_apply]

/-- **Local quadratic convergence of the Levenberg–Marquardt method** [NW, Section 10.3] along
`ntRun` for `r (y) = y + y³` (`η = 1/8`): `r (0) = 0`, `J` is `6`-Lipschitz on `ball 0 1`,
`J (0)` has full rank with `γ = 1`, the steps satisfy (10.42) with `c₁ = 1/2`, `β = 4`, and they
are the Gauss–Newton steps. -/
example : (∀ᶠ k in atTop, tlX (k + 1) = tlX k + tlN (tlX k)) ∧ ConvergesQQuadratically tlX 0 :=
  levenbergMarquardt_convergesQQuadratically (r := fun y : ℝ ↦ y + y ^ 3) (J := tlH) (ρ := 1)
    (L := 6) (β := 4) (c₁ := 1 / 2) (γ := 1) (γJ := 1) ntRun_isLocal (by norm_num) one_pos
    (fun y _ ↦ tlH_hasFDerivAt y) (fun y hy z hz ↦ norm_tlH_sub_tlH_le hy hz) (by norm_num)
    one_pos tlH_zero_fullRank tendsto_tlX (by norm_num) (by norm_num)
    (Eventually.of_forall nt_decrease)
    (Eventually.of_forall fun k ↦ by
      rw [one_mul]
      exact (norm_tlN_le (tlX_bounds k).1).trans ((tlX_le_one k).trans one_le_two))
    (Eventually.of_forall fun k ↦ by rw [tlH_tlN, map_neg])
    (Eventually.of_forall fun _ _ ↦ rfl)

/-- **Local superlinear convergence of the Levenberg–Marquardt method with inexact steps** along
`ntRun`, with the Gauss–Newton steps as steps. -/
example : ConvergesQSuperlinearly tlX 0 :=
  levenbergMarquardt_convergesQSuperlinearly (r := fun y : ℝ ↦ y + y ^ 3) (J := tlH) (ρ := 1)
    (L := 6) (β := 4) (c₁ := 1 / 2) (γ := 1) (γJ := 1) ntRun_isLocal (by norm_num) one_pos
    (fun y _ ↦ tlH_hasFDerivAt y) (fun y hy z hz ↦ norm_tlH_sub_tlH_le hy hz) (by norm_num)
    one_pos tlH_zero_fullRank tendsto_tlX (by norm_num) (by norm_num)
    (Eventually.of_forall nt_decrease)
    (Eventually.of_forall fun k ↦ by
      rw [one_mul]
      exact (norm_tlN_le (tlX_bounds k).1).trans ((tlX_le_one k).trans one_le_two))
    (Eventually.of_forall fun k ↦ by rw [tlH_tlN, map_neg])
    (fun ε hε ↦ Eventually.of_forall fun k _ ↦ by simp; positivity)

/-- The steps of `ntRun` solve the subproblem (11.46) exactly: they zero the model. -/
theorem nt_isMinOn (k : ℕ) :
    IsMinOn (fun q ↦ ‖tlH (tlX k) q + (tlX k + tlX k ^ 3)‖ ^ 2) (closedBall 0 2)
      (tlN (tlX k)) ∧ ‖tlN (tlX k)‖ ≤ 2 := by
  refine ⟨isMinOn_iff.2 fun q _ ↦ ?_,
    (norm_tlN_le (tlX_bounds k).1).trans ((tlX_le_one k).trans one_le_two)⟩
  simp only [tlH_tlN, neg_add_cancel, norm_zero]
  rw [zero_pow two_ne_zero]
  positivity

/-- **[NW, Theorem 11.8] for least squares** along `ntRun`: exact steps. -/
example : (∀ᶠ k in atTop, (tlH (tlX k)).adjoint (tlH (tlX k) (tlX (k + 1) - tlX k)) =
      -(tlH (tlX k)).adjoint (tlX k + tlX k ^ 3)) ∧ ConvergesQQuadratically tlX 0 :=
  levenbergMarquardt_convergesQQuadratically_of_isMinOn (r := fun y : ℝ ↦ y + y ^ 3) (J := tlH)
    (ρ := 1) (L := 6) (γJ := 1) ntRun_isLocal (by norm_num) one_pos
    (fun y _ ↦ tlH_hasFDerivAt y) (fun y hy z hz ↦ norm_tlH_sub_tlH_le hy hz) (by norm_num)
    one_pos tlH_zero_fullRank tendsto_tlX (Eventually.of_forall nt_isMinOn)

/-- **[NW, Theorem 11.8]** along the run `ntRun` of Algorithm 11.5 (`η = 1/8`): `J (0) = 1` is
invertible, `J` is `6`-Lipschitz on `ball 0 1`, and the steps are exact. -/
example : (∀ᶠ k in atTop, tlH (tlX k) (tlX (k + 1) - tlX k) = -(tlX k + tlX k ^ 3)) ∧
    ConvergesQQuadratically tlX 0 :=
  (ntRun (1 / 8) (by norm_num)).convergesQQuadratically_of_isMinOn (xs := 0) (ρ := 1) (L := 6)
    (by norm_num) one_pos (fun y _ ↦ tlH_hasFDerivAt y)
    (fun y hy z hz ↦ norm_tlH_sub_tlH_le hy hz) (by norm_num)
    ⟨ContinuousLinearEquiv.refl ℝ ℝ, by ext; simp [tlH_apply]⟩ tendsto_tlX
    (Eventually.of_forall nt_isMinOn)

end TrustRegionLocal

/-! ### `LipschitzOptimization` -/

section LipschitzOptimization

/-- `|t - 1/3|`, which is `1`-Lipschitz with the minimizer `1/3` on `[0, 1]`. -/
def lpF (t : ℝ) : ℝ := |t - 1 / 3|

/-- The run `1/2, 0, 1, 1/3, 1/3, …` of Piyavskii's algorithm for `lpF` on `[0, 1]`, `L = 1`. -/
def lpX (n : ℕ) : ℝ := if n = 0 then 1 / 2 else if n = 1 then 0 else if n = 2 then 1 else 1 / 3

theorem lpF_lipschitzWith : LipschitzWith 1 lpF := LipschitzWith.of_le_add_mul 1 fun t s ↦ by
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  unfold lpF
  linarith [abs_sub_le t s (1 / 3)]

theorem lpX_mem (n : ℕ) : lpX n ∈ Icc (0 : ℝ) 1 := by
  unfold lpX; split_ifs <;> norm_num

theorem lp_sawtooth_zero_ge {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    -1 / 3 ≤ sawtooth lpF 1 lpX 0 u := by
  rw [sawtooth_zero]
  have : |u - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  norm_num [lpF, lpX]
  linarith

theorem lp_sawtooth_two_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ sawtooth lpF 1 lpX 2 u := by
  rcases le_total u (1 / 3) with h | h
  · refine le_trans ?_ (sub_mul_abs_le_sawtooth (j := 1) (by norm_num))
    norm_num [lpF, lpX, abs_of_nonneg hu.1]
    linarith
  rcases le_total u (1 / 2) with h' | h'
  · refine le_trans ?_ (sub_mul_abs_le_sawtooth (j := 0) (by norm_num))
    norm_num [lpF, lpX, abs_of_nonpos (by linarith : u - 1 / 2 ≤ 0)]
    linarith
  · refine le_trans ?_ (sub_mul_abs_le_sawtooth (j := 2) le_rfl)
    norm_num [lpF, lpX, abs_of_nonpos (by linarith [hu.2] : u - 1 ≤ 0)]
    linarith

theorem lp_run : IsPiyavskiiRun lpF 1 0 1 lpX where
  mem_Icc := lpX_mem
  isMinOn k := isMinOn_iff.2 fun u hu ↦ by
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
    · refine le_trans ?_ (lp_sawtooth_zero_ge hu)
      rw [sawtooth_zero]; norm_num [lpF, lpX]
    · refine le_trans ?_ ((lp_sawtooth_zero_ge hu).trans (sawtooth_mono zero_le_one))
      rw [sawtooth_succ, sawtooth_zero]; norm_num [lpF, lpX]
    · have hx : lpX (k + 1) = 1 / 3 := by
        simp [lpX, show k ≠ 0 by omega, show k ≠ 1 by omega]
      refine le_trans ?_ ((lp_sawtooth_two_nonneg hu).trans (sawtooth_mono hk))
      rw [hx]
      refine (sawtooth_le lpF_lipschitzWith.lipschitzOnWith le_rfl (fun j _ ↦ lpX_mem j)
        ⟨by norm_num, by norm_num⟩).trans ?_
      simp [lpF]

theorem lp_isMinOn : IsMinOn lpF (Icc 0 1) (1 / 3) :=
  isMinOn_iff.2 fun u _ ↦ by simp [lpF]

/-- The tooth formula on concrete data: the tooth on `[0, 1/2]` has its downward peak at the
minimizer `1/3` of `lpF`, with value `0`. -/
example : toothPoint lpF 1 0 (1 / 2) = 1 / 3 ∧ toothValue lpF 1 0 (1 / 2) = 0 := by
  norm_num [toothPoint, toothValue, lpF, abs_of_pos, abs_of_neg]

/-- **[HT, (15), (16)]** for the run `lp_run` at `k = 2`. -/
example := exists_eq_toothPoint_of_isMinOn (f := lpF) (x := lpX) (k := 2) one_pos
  lpF_lipschitzWith.lipschitzOnWith le_rfl (fun j _ ↦ lpX_mem j) ⟨1, by norm_num [lpX]⟩
  ⟨0, by norm_num [lpX]⟩ (lp_run.isMinOn 2)

/-- **[HT, Proposition XI.2]** along `lp_run`. -/
example : Tendsto (fun k ↦ sawtooth lpF 1 lpX k (lpX (k + 1))) atTop (nhds 0) ∧
    Tendsto (bestValue lpF lpX) atTop (nhds 0) := by
  have h := lp_run.tendsto_bound lpF_lipschitzWith.lipschitzOnWith le_rfl
    ⟨by norm_num, by norm_num⟩ lp_isMinOn
  have h' := lp_run.tendsto_incumbent lpF_lipschitzWith.lipschitzOnWith le_rfl
    ⟨by norm_num, by norm_num⟩ lp_isMinOn
  simp only [lpF, sub_self, abs_zero] at h h'
  exact ⟨h, h'⟩

/-- The cluster point `1/3` of `lp_run` is a minimizer. -/
example := lp_run.isMinOn_of_mapClusterPt lpF_lipschitzWith.lipschitzOnWith le_rfl
  (z := 1 / 3) (Tendsto.mapClusterPt (tendsto_atTop_of_eventually_const (i₀ := 3) fun n hn ↦ by
    have h1 : n ≠ 0 := by omega
    have h2 : n ≠ 1 := by omega
    have h3 : n ≠ 2 := by omega
    simp [lpX, h1, h2, h3]))

/-- **[HT, Proposition XI.2] as stated**, for evaluation points of least value along `lp_run`:
they have a cluster point, and it is a minimizer. -/
example : ∃ c ∈ Icc (0 : ℝ) 1, IsMinOn lpF (Icc 0 1) c ∧ MapClusterPt c atTop
    fun k ↦ lpX (Classical.choose (exists_le_and_apply_eq_bestValue lpF lpX k)) := by
  obtain ⟨c, hc, hcl⟩ := isCompact_Icc.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := fun k ↦
      lpX (Classical.choose (exists_le_and_apply_eq_bestValue lpF lpX k)))
    (tendsto_principal.2 (Eventually.of_forall fun k ↦ lpX_mem _))
  exact ⟨c, hc, (lp_run.isMinOn_of_mapClusterPt_of_incumbent lpF_lipschitzWith.lipschitzOnWith
    le_rfl (fun k ↦ ⟨lpX_mem _, (Classical.choose_spec
      (exists_le_and_apply_eq_bestValue lpF lpX k)).2⟩) hcl).2, hcl⟩

/-- The iteration bound with `ε = 1/10`. -/
example := lp_run.exists_incumbent_sub_bound_le (ε := 1 / 10) (by norm_num)

/-- **Every minimizer is a cluster point** for `L = 2 > 1 = K`, along a run from the midpoint. -/
example : ∃ x : ℕ → ℝ, IsPiyavskiiRun lpF 2 0 1 x ∧ MapClusterPt (1 / 3 : ℝ) atTop x := by
  obtain ⟨x, -, hx⟩ := exists_isPiyavskiiRun lpF 2 (a := 0) (b := 1) (x₀ := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  exact ⟨x, hx, hx.mapClusterPt_of_isMinOn lpF_lipschitzWith.lipschitzOnWith (by norm_num)
    ⟨by norm_num, by norm_num⟩ lp_isMinOn⟩

open scoped NNReal in
/-- **[HT, Proposition XI.1], corrected,** along `lp_run` at `k = 2`, after `0` and `1`. -/
example (t y : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
  (show IsPiyavskiiRun lpF ((1 : ℝ≥0) : ℝ) 0 1 lpX by simpa using lp_run).exists_error_le
    (k := 2) (by norm_num) ⟨1, by norm_num [lpX]⟩
    ⟨2, by norm_num [lpX]⟩ ⟨lpF_lipschitzWith.lipschitzOnWith, fun _ _ ↦ rfl⟩ ht y

end LipschitzOptimization

/-! ### `McCormick` -/

section McCormick

open Topology BranchAndBound Box

/-- The convex envelope of `x y` on the unit square at `(3/4, 1/2)` is `1/4`, the McCormick
underestimator ([HT, Proposition X.17][HT]). -/
example :
    convexEnvelope (Icc 0 1 ×ˢ Icc 0 1) (fun w : ℝ × ℝ ↦ w.1 * w.2) (3 / 4, 1 / 2) = 1 / 4 := by
  rw [convexEnvelope_fst_mul_snd ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩]
  norm_num [mcCormickLower]

/-- The concave envelope of `x y` on the unit square at `(3/4, 1/2)` is `1/2`, the McCormick
overestimator. -/
example :
    -convexEnvelope (Icc 0 1 ×ˢ Icc 0 1) (fun w : ℝ × ℝ ↦ -(w.1 * w.2)) (3 / 4, 1 / 2) = 1 / 2 := by
  rw [convexEnvelope_neg_fst_mul_snd ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩]
  norm_num [mcCormickUpper]

/-- The maximal gap `1/4` of the convex envelope of `x y` on the unit square, attained at the
center `(1/2, 1/2)`, where the envelope is `0`. -/
example : convexEnvelope (Icc 0 1 ×ˢ Icc 0 1) (fun w : ℝ × ℝ ↦ w.1 * w.2) (1 / 2, 1 / 2) = 0 ∧
    IsMaxOn (fun w ↦ w.1 * w.2 - convexEnvelope (Icc 0 1 ×ˢ Icc 0 1) (fun v ↦ v.1 * v.2) w)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (1 / 2, 1 / 2) := by
  have h := mul_sub_convexEnvelope_center (l₁ := 0) (u₁ := 1) (l₂ := 0) (u₂ := 1) zero_le_one
    zero_le_one
  have hm := isMaxOn_mul_sub_convexEnvelope (l₁ := 0) (u₁ := 1) (l₂ := 0) (u₂ := 1) zero_le_one
    zero_le_one
  constructor
  · norm_num at h ⊢
    linarith
  · norm_num at hm ⊢
    exact hm

/-- The convex envelope of `x₀ x₁` on the unit square in `Fin 2 → ℝ`. -/
example : convexEnvelope (Icc 0 1) (fun y : Fin 2 → ℝ ↦ y 0 * y 1) ![3 / 4, 1 / 2] = 1 / 4 := by
  rw [convexEnvelope_apply_mul_apply (by decide)
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩]
  norm_num [mcCormickLower]

/-- The concave envelope of `x y` on the unit square has its maximal gap at the center. -/
example : IsMaxOn
    (fun w ↦ -convexEnvelope (Icc 0 1 ×ˢ Icc 0 1) (fun v : ℝ × ℝ ↦ -(v.1 * v.2)) w - w.1 * w.2)
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ((0 + 1) / 2, (0 + 1) / 2) :=
  isMaxOn_neg_convexEnvelope_neg_sub_mul zero_le_one zero_le_one

/-- The convex envelope of the concave `-x₀²` on the unit square in `Fin 2 → ℝ` is the negative
secant `-x₀`, here `-1/2` at `(1/2, 0)`. -/
example : convexEnvelope (Icc 0 1) (fun y : Fin 2 → ℝ ↦ -(y 0 * y 0)) ![1 / 2, 0] = -1 / 2 := by
  rw [convexEnvelope_neg_apply_mul_apply 0 0
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩]
  norm_num [mcCormickUpper]

/-- A relaxation that increases from a box to a subbox gives increasing bounds: the function
itself as its relaxation, on `[0, 1]` and `[0, 1/2]` in `Fin 1 → ℝ`. -/
example : relaxationBoxBound (Icc 0 1) (fun _ (y : Fin 1 → ℝ) ↦ y 0) (0, 1) ≤
    relaxationBoxBound (Icc 0 1) (fun _ (y : Fin 1 → ℝ) ↦ y 0) (0, fun _ ↦ 1 / 2) :=
  relaxationBoxBound_le_relaxationBoxBound (f := fun y : Fin 1 → ℝ ↦ y 0) (a := 0) (b := 1)
    (ω := fun _ ↦ 0) ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ by simp⟩
    (continuous_apply 0).continuousOn zero_le_one subset_rfl
    (Icc_subset_Icc le_rfl fun _ ↦ by norm_num) ⟨0, ⟨le_rfl, fun _ ↦ by norm_num⟩, le_rfl,
      zero_le_one⟩ fun _ _ ↦ le_rfl

/-- The convex envelope of `-2 x y` on the unit square at `(3/4, 1/2)` is the McCormick term `-1`,
`-2` times the overestimator. -/
example :
    convexEnvelope (Icc 0 1 ×ˢ Icc 0 1) (fun w : ℝ × ℝ ↦ -2 * (w.1 * w.2)) (3 / 4, 1 / 2) = -1 := by
  rw [convexEnvelope_mul_fst_mul_snd _ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩]
  norm_num [mcCormickTerm, mcCormickUpper]

/-- The McCormick relaxation of `x₀ + x₀ x₁` is a box relaxation on `[-1, 1]²`. -/
example : IsBoxRelaxation (fun y : Fin 2 → ℝ ↦ y 0 + ∑ i, ∑ j,
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j * (y i * y j)) (fun _ ↦ -1) (fun _ ↦ 1)
    (fun B ↦ mcCormickRelaxation (fun y ↦ y 0) !![0, 1; 0, 0] B.1 B.2)
    fun t ↦ (∑ i, ∑ j, |(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j|) / 4 * t ^ 2 :=
  isBoxRelaxation_mcCormick _ _ _ _

/-- `min x y` over `[-1, 1]²`, a function concave (here linear) in each variable, attains its
minimum at a pair of extreme points. -/
example : ∃ v ∈ (convexHull ℝ ({-1, 1} : Set ℝ)).extremePoints ℝ,
    ∃ w ∈ (convexHull ℝ ({-1, 1} : Set ℝ)).extremePoints ℝ,
      IsMinOn (fun z : ℝ × ℝ ↦ z.1 * z.2) (convexHull ℝ {-1, 1} ×ˢ convexHull ℝ {-1, 1}) (v, w) :=
  exists_mem_extremePoints_isMinOn_convexHull_prod (toFinite _) (toFinite _) ⟨1, Or.inr rfl⟩
    ⟨1, Or.inr rfl⟩
    (fun y _ ↦ by
      convert ((LinearMap.mul ℝ ℝ).flip y).concaveOn (convex_convexHull ℝ ({-1, 1} : Set ℝ))
        using 1
      funext x
      simp [mul_comm])
    fun v _ ↦ by
      convert (LinearMap.mul ℝ ℝ v).concaveOn (convex_convexHull ℝ ({-1, 1} : Set ℝ)) using 1
      funext y
      simp

/-- The bilinear program `min x y` over `[-1, 1]²` attains its minimum at a pair of vertices
([HT, Proposition IX.1][HT]). -/
example : ∃ v ∈ ({-1, 1} : Set ℝ), ∃ w ∈ ({-1, 1} : Set ℝ),
    IsMinOn (fun z : ℝ × ℝ ↦ (0 : ℝ →ₗ[ℝ] ℝ) z.1 + LinearMap.mul ℝ ℝ z.1 z.2 +
      (0 : ℝ →ₗ[ℝ] ℝ) z.2) (convexHull ℝ {-1, 1} ×ˢ convexHull ℝ {-1, 1}) (v, w) :=
  exists_isMinOn_convexHull_prod _ _ _ (toFinite _) (toFinite _) ⟨1, Or.inr rfl⟩ ⟨1, Or.inr rfl⟩

/-- The box `[-1, 1]²` in `Fin 2 → ℝ` is nonempty. -/
theorem mc_hab : (fun _ : Fin 2 ↦ (-1 : ℝ)) ≤ fun _ ↦ 1 := fun _ ↦ by norm_num

/-- The centers of the boxes of the bisection tree of `[-1, 1]²`. -/
noncomputable def mcPt (p : List Bool) : Fin 2 → ℝ :=
  midpoint ℝ (bisectionTree (fun _ ↦ -1) (fun _ ↦ 1) p).1
    (bisectionTree (fun _ ↦ -1) (fun _ ↦ 1) p).2

/-- The centers lie in their boxes. -/
theorem mcPt_mem (p : List Bool) :
    mcPt p ∈ bisectionSet (fun _ ↦ -1) (fun _ ↦ 1) p ∩ Icc (fun _ ↦ -1) fun _ ↦ 1 :=
  ⟨midpoint_mem_Icc (bisectionTree_fst_le_snd mc_hab p),
    bisectionSet_subset mc_hab p (midpoint_mem_Icc (bisectionTree_fst_le_snd mc_hab p))⟩

/-- **Spatial branch and bound with McCormick bounds** for the nonconvex objective
`x₀ + x₀ x₁` on `[-1, 1]²` (`g x = x₀`, `A = [[0, 1], [0, 0]]`), evaluating at the centers of the
selected boxes: the McCormick bounds and the incumbent values converge to the minimum. -/
example := exists_isMinOn_and_tendsto_mcCormick
  (isRun_mcCormick (A := !![0, 1; 0, 0]) (g := fun y : Fin 2 → ℝ ↦ y 0) mc_hab subset_rfl
    ⟨_, left_mem_Icc.2 mc_hab⟩ (continuous_apply 0).continuousOn (pt := mcPt)
    fun p _ ↦ mcPt_mem p)
  mc_hab subset_rfl isClosed_Icc (continuous_apply 0).continuousOn

/-- The boxes selected by the McCormick run. -/
noncomputable def mcSel (k : ℕ) : List Bool :=
  bestFirstPrunedNode (Icc (fun _ ↦ -1) fun _ ↦ 1)
    (fun y : Fin 2 → ℝ ↦ y 0 + ∑ i, ∑ j, (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j *
      (y i * y j))
    (bisectionSet (fun _ ↦ -1) fun _ ↦ 1)
    (mcCormickBound (Icc (fun _ ↦ -1) fun _ ↦ 1) (fun y ↦ y 0) !![0, 1; 0, 0] (fun _ ↦ -1)
      fun _ ↦ 1) mcPt k

/-- Every cluster point of the centers evaluated by the McCormick run is a global minimizer. -/
example {z : Fin 2 → ℝ} (hz : MapClusterPt z atTop fun k ↦ mcPt (mcSel k)) :=
  isMinOn_of_mapClusterPt_mcCormick
    (isRun_mcCormick (A := !![0, 1; 0, 0]) (g := fun y : Fin 2 → ℝ ↦ y 0) mc_hab subset_rfl
      ⟨_, left_mem_Icc.2 mc_hab⟩ (continuous_apply 0).continuousOn (pt := mcPt)
      fun p _ ↦ mcPt_mem p)
    mc_hab subset_rfl isClosed_Icc (continuous_apply 0).continuousOn hz

/-- The incumbent points of the McCormick run, the best centers evaluated so far. -/
noncomputable def mcInc (k : ℕ) : Fin 2 → ℝ :=
  mcPt (mcSel (exists_le_and_apply_eq_bestValue (fun y : Fin 2 → ℝ ↦ y 0 + ∑ i, ∑ j,
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j * (y i * y j)) (fun k ↦ mcPt (mcSel k))
      k).choose)

/-- The incumbent points of the McCormick run have cluster points, and all of them are global
minimizers ([HT, Proposition X.18][HT]). -/
example := isMinOn_of_mapClusterPt_of_le_incumbent_mcCormick
  (isRun_mcCormick (A := !![0, 1; 0, 0]) (g := fun y : Fin 2 → ℝ ↦ y 0) mc_hab subset_rfl
    ⟨_, left_mem_Icc.2 mc_hab⟩ (continuous_apply 0).continuousOn (pt := mcPt)
    fun p _ ↦ mcPt_mem p)
  mc_hab subset_rfl isClosed_Icc (continuous_apply 0).continuousOn (y := mcInc)
  (fun _ ↦ (mcPt_mem _).2) fun k ↦ (exists_le_and_apply_eq_bestValue (fun y : Fin 2 → ℝ ↦
    y 0 + ∑ i, ∑ j, (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j * (y i * y j))
      (fun k ↦ mcPt (mcSel k)) k).choose_spec.2.le

/-- The centers evaluated by the McCormick run have a cluster point, and it is a global
minimizer. -/
example : ∃ z ∈ Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1), IsMinOn
    (fun y : Fin 2 → ℝ ↦ y 0 + ∑ i, ∑ j,
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j * (y i * y j))
    (Icc (fun _ ↦ -1) fun _ ↦ 1) z := by
  obtain ⟨z, -, hz⟩ :=
    (isCompact_Icc (a := fun _ : Fin 2 ↦ (-1 : ℝ)) (b := fun _ ↦ 1)).exists_mapClusterPt
    (u := fun k ↦ mcPt (mcSel k)) (f := atTop)
    (tendsto_principal.2 (Eventually.of_forall fun k ↦ (mcPt_mem _).2))
  exact ⟨z, isMinOn_of_mapClusterPt_mcCormick
    (isRun_mcCormick (A := !![0, 1; 0, 0]) (g := fun y : Fin 2 → ℝ ↦ y 0) mc_hab subset_rfl
      ⟨_, left_mem_Icc.2 mc_hab⟩ (continuous_apply 0).continuousOn (pt := mcPt)
      fun p _ ↦ mcPt_mem p)
    mc_hab subset_rfl isClosed_Icc (continuous_apply 0).continuousOn hz⟩

/-- The stopping test of the McCormick run with `ε = 1/10` holds after finitely many steps. -/
example := exists_incumbent_sub_bound_le_mcCormick
  (isRun_mcCormick (A := !![0, 1; 0, 0]) (g := fun y : Fin 2 → ℝ ↦ y 0) mc_hab subset_rfl
    ⟨_, left_mem_Icc.2 mc_hab⟩ (continuous_apply 0).continuousOn (pt := mcPt)
    fun p _ ↦ mcPt_mem p)
  mc_hab subset_rfl (continuous_apply 0).continuousOn (ε := 1 / 10) (by norm_num)

/-- The McCormick relaxation of `x₀ x₁ - x₁ x₀ = 0` is `-1/2` at the center of the unit square,
below the convex envelope `0`. -/
example := exists_mcCormickRelaxation_lt_convexEnvelope

/-- The McCormick relaxation of the convex `(x₀ - x₁)²` is `-1` at the center of the unit square,
below the envelope `0`, the full gap bound. -/
example := exists_convexOn_mcCormickRelaxation_lt_convexEnvelope

end McCormick

/-! ### `IntervalGlobalOptimization` -/

section IntervalGlobalOptimization

open Topology Metric BranchAndBound Box IntervalArith

/-- The expression `x * x - x` in one variable. -/
noncomputable def igoE : ArithExpr (Fin 1) :=
  .add (.mul (.var 0) (.var 0)) (.neg (.var 0))

/-- The natural interval extension of `x * x - x` is defined on every box. -/
theorem igoE_intervalEval (X : Fin 1 → NonemptyInterval ℝ) :
    igoE.intervalEval X = some (IntervalArith.mul (X 0) (X 0) + -X 0) := rfl

/-- `0 ≤ 2` in `Fin 1 → ℝ`. -/
theorem igo_hab : (0 : Fin 1 → ℝ) ≤ fun _ ↦ 2 := fun _ ↦ by norm_num

/-- The natural interval extension of `x * x - x` has order `1` in the width form on `[0, 2]`,
with the constant `5`: its width on `[l, u]` is `(u - l) (u + l + 1)`. -/
theorem igo_hasWidthOrder : HasWidthOrder (naturalInclusion igoE) 0 (fun _ ↦ 2) 5 1 := by
  refine ⟨fun B hB hBab ↦ ?_⟩
  set X := ofCorners B.1 B.2 0 with hX
  have hn : naturalInclusion igoE B = IntervalArith.mul X X + -X := by
    rw [naturalInclusion, igoE_intervalEval]; rfl
  have h1 := hBab (left_mem_Icc.2 hB)
  have h2 := hBab (right_mem_Icc.2 hB)
  have hm : mag X ≤ 2 := mag_le_of_forall fun y hy ↦ by
    have := NonemptyInterval.mem_def.1 hy
    simp only [hX, ofCorners, min_eq_left (hB 0), max_eq_right (hB 0)] at this
    have := h1.1 0
    have := h2.2 0
    rw [abs_le]
    simp only [Pi.zero_apply] at *
    constructor <;> linarith
  have hl : X.length ≤ ‖B.2 - B.1‖ := by
    have := length_le_width (ofCorners B.1 B.2) 0
    rwa [width_ofCorners, norm_sub_rev] at this
  have hl0 := X.length_nonneg
  have hmul := length_mul_le X X
  have hm0 := mag_nonneg X
  rw [hn, NonemptyInterval.length_add, NonemptyInterval.length_neg, Real.rpow_one]
  nlinarith

/-- `x * x - x ≥ -1/4`. -/
theorem igo_le (y : Fin 1 → ℝ) : -1 / 4 ≤ igoE.eval y := by
  show -1 / 4 ≤ y 0 * y 0 + -y 0
  nlinarith [sq_nonneg (y 0 - 1 / 2)]

/-- The lower bounds of the natural interval extension of `x * x - x` are those of its natural
inclusion function. -/
theorem igo_bound :
    inclusionBound (naturalInclusion igoE) 0 (fun _ ↦ 2) = intervalBound igoE 0 fun _ ↦ 2 :=
  (inclusionBound_naturalInclusion igoE 0 _).1

/-- The interval branch and bound run for `x * x - x` on `[0, 2]`, with the bounds of the natural
inclusion function. -/
theorem igo_isRun : IsRun (Icc 0 fun _ ↦ 2) (fun y ↦ igoE.eval y) (bisectionSet 0 fun _ ↦ 2)
    (inclusionBound (naturalInclusion igoE) 0 fun _ ↦ 2)
    (bestFirstPartition (intervalBound igoE 0 fun _ ↦ 2)) (intervalNode igoE 0 fun _ ↦ 2)
    (intervalPoint igoE 0 fun _ ↦ 2) :=
  igo_bound ▸ isRun_interval igo_hab

/-- **Rate of interval branch and bound** for `x * x - x` on `[0, 2]`: the lower bound of the
`k`-th selected box is within `20 / (k + 1)` of the minimum `-1/4`. -/
example (k : ℕ) :
    -1 / 4 - intervalBound igoE 0 (fun _ ↦ 2) (intervalNode igoE 0 (fun _ ↦ 2) k) ≤
      20 * ((k : ℝ) + 1)⁻¹ := by
  have h := (sub_inclusionBound_le igo_isRun
    (isInclusionIsotone_naturalInclusion (igoE_intervalEval _))
    (igo_hasWidthOrder.hasInclusionModulus (isInclusionFunction_naturalInclusion
      (igoE_intervalEval _))) (by norm_num) one_pos igo_hab (fun y _ ↦ igo_le y) k).2
  rw [igo_bound] at h
  have hn : ‖(fun _ : Fin 1 ↦ (2 : ℝ)) - 0‖ = 2 := by
    rw [sub_zero, pi_norm_const]; norm_num
  rw [hn, Fintype.card_fin, Nat.cast_one, div_one, Real.rpow_neg_one, Real.rpow_one] at h
  linarith

/-- **Iteration bound** for `x * x - x` on `[0, 2]` with `ε = 1/10`: the stopping test holds
after fewer than `max 1 (2 · (5 · 2 / (1/10)))` steps. -/
example : ∃ k : ℕ, (k : ℝ) < max 1 ((2 : ℝ) ^ (Fintype.card (Fin 1) : ℕ) *
      (5 * ‖(fun _ : Fin 1 ↦ (2 : ℝ)) - 0‖ ^ (1 : ℝ) / (1 / 10)) ^
        ((Fintype.card (Fin 1) : ℝ) / 1)) ∧
    bestValue (fun y ↦ igoE.eval y) (intervalPoint igoE 0 fun _ ↦ 2) k -
        inclusionBound (naturalInclusion igoE) 0 (fun _ ↦ 2) (intervalNode igoE 0 (fun _ ↦ 2) k)
      ≤ 1 / 10 ∧
      ∀ y ∈ Icc 0 fun _ ↦ 2,
        bestValue (fun y ↦ igoE.eval y) (intervalPoint igoE 0 fun _ ↦ 2) k ≤ igoE.eval y + 1 / 10 :=
  exists_lt_incumbent_sub_inclusionBound_le igo_isRun
    (isInclusionFunction_naturalInclusion (igoE_intervalEval _)) igo_hasWidthOrder (by norm_num)
    one_pos igo_hab subset_rfl (by norm_num)

/-- The expression `(x * x - 1)²` in one variable, with the two global minimizers `±1` on
`[-2, 2]`. -/
noncomputable def igoQ : ArithExpr (Fin 1) :=
  .mul (.add (.mul (.var 0) (.var 0)) (.const (-1))) (.add (.mul (.var 0) (.var 0)) (.const (-1)))

/-- `-2 ≤ 2` in `Fin 1 → ℝ`. -/
theorem igoQ_hab : (fun _ ↦ -2 : Fin 1 → ℝ) ≤ fun _ ↦ 2 := fun _ ↦ by norm_num

/-- The global minimizers of `(x * x - 1)²` on `[-2, 2]` are `-1` and `1`. -/
theorem igoQ_minimizers :
    {z | z ∈ Icc (fun _ ↦ -2 : Fin 1 → ℝ) (fun _ ↦ 2) ∧
      IsMinOn (fun y ↦ igoQ.eval y) (Icc (fun _ ↦ -2) fun _ ↦ 2) z} =
      {fun _ ↦ -1, fun _ ↦ 1} := by
  have hev : ∀ y : Fin 1 → ℝ, igoQ.eval y = (y 0 * y 0 + -1) * (y 0 * y 0 + -1) := fun _ ↦ rfl
  have hfun : ∀ (y : Fin 1 → ℝ) (c : ℝ), y 0 = c → y = fun _ ↦ c := fun y c h ↦ by
    funext i; rw [Subsingleton.elim i 0, h]
  ext z
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, hmin⟩
    have h1 := hmin (show (fun _ ↦ 1 : Fin 1 → ℝ) ∈ Icc (fun _ ↦ -2) fun _ ↦ 2 from
      ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩)
    simp only [mem_ofPred_eq, hev] at h1
    have h0 : (z 0 * z 0 + -1) * (z 0 * z 0 + -1) = 0 := by
      nlinarith [mul_self_nonneg (z 0 * z 0 + -1)]
    have h2 : (z 0 + 1) * (z 0 - 1) = 0 := by
      have := mul_self_eq_zero.1 h0
      linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl (hfun z _ (by linarith))
    · exact Or.inr (hfun z _ (by linarith))
  · rintro (rfl | rfl) <;>
    · refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, isMinOn_iff.2 fun y _ ↦ ?_⟩
      simp only [hev]
      norm_num
      exact mul_self_nonneg _

/-- **The breadth-first list with the cut-off test keeps both global minimizers** `±1` of
`(x * x - 1)²` on `[-2, 2]` in every generation, its upper bounds decrease, and it converges to
the minimizers in the Hausdorff distance. -/
example : Antitone (inclusionCutoffUpper (naturalInclusion igoQ)
      (Icc (fun _ ↦ -2) fun _ ↦ 2) (fun _ ↦ -2) (fun _ ↦ 2)) ∧
    (∀ k, ({fun _ ↦ -1, fun _ ↦ 1} : Set (Fin 1 → ℝ)) ⊆
      ⋃ p ∈ inclusionCutoffList (naturalInclusion igoQ) (Icc (fun _ ↦ -2) fun _ ↦ 2)
        (fun _ ↦ -2) (fun _ ↦ 2) k, bisectionSet (fun _ ↦ -2) (fun _ ↦ 2) p) ∧
    Tendsto (fun k ↦ hausdorffDist
      (⋃ p ∈ inclusionCutoffList (naturalInclusion igoQ) (Icc (fun _ ↦ -2) fun _ ↦ 2)
        (fun _ ↦ -2) (fun _ ↦ 2) k, bisectionSet (fun _ ↦ -2) (fun _ ↦ 2) p)
      ({fun _ ↦ -1, fun _ ↦ 1} : Set (Fin 1 → ℝ))) atTop (𝓝 0) := by
  obtain ⟨-, -, -, hanti, -, -, hcov, -, hH⟩ :=
    exists_isMinOn_and_tendsto_intervalCutoffList (e := igoQ) igoQ_hab rfl
  rw [igoQ_minimizers] at hcov hH
  exact ⟨hanti, hcov, hH⟩

/-- **Cut-off lists**: the generations of `ConvexAnalysis.BranchAndBound.cutoffList` for the
fixed upper bound `0 = min (x * x - 1)²` on `[-2, 2]` form a cut-off list, and so do those of the
breadth-first method with the cut-off test and the feasibility test. -/
example : IsCutoffList (Icc (fun _ ↦ -2) fun _ ↦ 2) (fun y ↦ igoQ.eval y)
      (bisectionSet (fun _ ↦ -2) fun _ ↦ 2) (intervalBound igoQ (fun _ ↦ -2) fun _ ↦ 2)
      (fun _ ↦ 0) (cutoffList (intervalBound igoQ (fun _ ↦ -2) fun _ ↦ 2) fun _ ↦ 0) ∧
    IsCutoffList (Icc (fun _ ↦ -2) fun _ ↦ 2) (fun y ↦ igoQ.eval y)
      (bisectionSet (fun _ ↦ -2) fun _ ↦ 2)
      (inclusionBound (naturalInclusion igoQ) (fun _ ↦ -2) fun _ ↦ 2)
      (inclusionCutoffUpper (naturalInclusion igoQ) (Icc (fun _ ↦ -2) fun _ ↦ 2) (fun _ ↦ -2)
        fun _ ↦ 2)
      (inclusionCutoffList (naturalInclusion igoQ) (Icc (fun _ ↦ -2) fun _ ↦ 2) (fun _ ↦ -2)
        fun _ ↦ 2) :=
  ⟨isCutoffList_cutoffList, isCutoffList_cutoffNodes⟩

/-- The square `x²` in one variable. -/
noncomputable def igoSq (y : Fin 1 → ℝ) : ℝ := y 0 * y 0

/-- The derivative of `x²` at `x`: `v ↦ 2 x v`, written as the derivative of a product. -/
noncomputable def igoSq' (x : Fin 1 → ℝ) : StrongDual ℝ (Fin 1 → ℝ) :=
  x 0 • ContinuousLinearMap.proj 0 + x 0 • ContinuousLinearMap.proj 0

/-- The enclosure `X + X` of the derivative `2 x` of `x²` on the box `X`. -/
noncomputable def igoSqG (X : Fin 1 → NonemptyInterval ℝ) (_ : Fin 1) : NonemptyInterval ℝ :=
  X 0 + X 0

/-- `0 ≤ 1` in `Fin 1 → ℝ`. -/
theorem igoSq_hab : (0 : Fin 1 → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ by norm_num

/-- `x²` has the derivative `igoSq'`. -/
theorem igoSq_hasFDerivWithinAt :
    ∀ x ∈ Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1), HasFDerivWithinAt igoSq (igoSq' x)
      (Icc (0 : Fin 1 → ℝ) fun _ ↦ 1) x := fun x _ ↦
  ((hasFDerivAt_apply 0 x).mul (hasFDerivAt_apply 0 x)).hasFDerivWithinAt

/-- `X + X` encloses the derivative `2 x` of `x²` on the box `X`. -/
theorem igoSq_hG : ∀ X ≤ ofCorners (0 : Fin 1 → ℝ) (fun _ ↦ 1), ∀ x ∈ box X, ∀ i,
    igoSq' x (Pi.single i 1) ∈ igoSqG X i := fun X _ x hx i ↦ by
  have h : igoSq' x (Pi.single i 1) = x 0 + x 0 := by
    rw [Subsingleton.elim i 0]
    simp [igoSq']
  rw [h]
  exact add_mem_add (mem_box.1 hx 0) (mem_box.1 hx 0)

/-- `X ↦ X + X` is inclusion isotone. -/
theorem igoSq_hGmono : ∀ X Y : Fin 1 → NonemptyInterval ℝ, X ≤ Y →
    Y ≤ ofCorners (0 : Fin 1 → ℝ) (fun _ ↦ 1) → igoSqG X ≤ igoSqG Y := fun X Y hXY _ i ↦ by
  have h := NonemptyInterval.le_def.1 (hXY 0)
  refine NonemptyInterval.le_def.2 ⟨?_, ?_⟩ <;>
    simp only [igoSqG, NonemptyInterval.fst_add, NonemptyInterval.snd_add] <;> linarith [h.1, h.2]

/-- The length of `X + X` is at most `2 · width X`. -/
theorem igoSq_hGw : ∀ X ≤ ofCorners (0 : Fin 1 → ℝ) (fun _ ↦ 1), ∀ i,
    (igoSqG X i).length ≤ 2 * width X := fun X _ _ ↦ by
  have := length_le_width X 0
  rw [igoSqG, NonemptyInterval.length_add]
  linarith

/-- **The mean value form of `x²` has order `2`** in the endpoint form on `[0, 1]`, with the
constant `n L = 2`. -/
example : HasInclusionOrder igoSq 0 (fun _ ↦ 1) (meanValueInclusion igoSq igoSqG)
    (Fintype.card (Fin 1) * 2) 2 :=
  hasInclusionOrder_meanValueInclusion igoSq_hasFDerivWithinAt igoSq_hG igoSq_hGw

/-- **The mean value form of `x²` is inclusion isotone** on `[0, 1]`. -/
example : IsInclusionIsotone (meanValueInclusion igoSq igoSqG) 0 fun _ ↦ 1 :=
  isInclusionIsotone_meanValueInclusion igoSq_hasFDerivWithinAt igoSq_hG igoSq_hGmono

/-- **Rate of order `2` of the Moore–Skelboe algorithm with the mean value form** for `x²` on
`[0, 1]`: the lower bound of the `k`-th selected box is within `8 / (k + 1)²` of the minimum
`0`. -/
example (k : ℕ) :
    -meanValueBound igoSq igoSqG 0 (fun _ ↦ 1) (meanValueNode igoSq igoSqG 0 (fun _ ↦ 1) k) ≤
      8 / ((k : ℝ) + 1) ^ 2 := by
  have h := (sub_meanValueBound_le
    (isRun_bestFirst (D := Icc 0 fun _ ↦ 1) (f := igoSq) (pt := bisectionCenter 0 fun _ ↦ 1)
      (bisectionCenter_mem igoSq_hab)) igoSq_hasFDerivWithinAt igoSq_hG igoSq_hGmono igoSq_hGw
    zero_le_two igoSq_hab (m := 0) (fun y _ ↦ mul_self_nonneg (y 0)) k).2
  have hn : ‖(fun _ : Fin 1 ↦ (1 : ℝ)) - 0‖ = 1 := by
    rw [sub_zero, pi_norm_const]; norm_num
  rw [hn, Fintype.card_fin, Nat.cast_one, div_one] at h
  norm_num at h
  rw [div_eq_mul_inv]
  exact h

end IntervalGlobalOptimization

section IntervalGaussSeidel

open ConvexAnalysis.IntervalArith Matrix

/-! [Neumaier, Sections 4.3 to 4.5]: the Gauss–Seidel operator, the fixed point inverse and the
counterexample to Theorem 4.5.12. -/

/-- **Example 4.3.6 of Neumaier**, Gauss–Seidel half: for `A = [1/2, 3/2]`, `b = 1` and
`x = [-2, 2]`, one Gauss–Seidel step gives `[2/3, 2]`. -/
example : gaussSeidelOp (!![⟨(1 / 2, 3 / 2), by norm_num⟩] : Matrix (Fin 1) (Fin 1) _)
    ![.pure 1] [0] ![⟨(-2, 2), by norm_num⟩] = some ![⟨(2 / 3, 2), by norm_num⟩] := by
  have h0 : (0 : ℝ) ∉ (⟨(1 / 2, 3 / 2), by norm_num⟩ : NonemptyInterval ℝ) := by
    rw [NonemptyInterval.mem_def]; norm_num
  have hd : div (.pure 1) ⟨(1 / 2, 3 / 2), by norm_num⟩ = ⟨(2 / 3, 2), by norm_num⟩ := by
    refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
      norm_num [div, mul, ConvexAnalysis.IntervalArith.inv, NonemptyInterval.mem_def, min_def,
        max_def]
  have hr : rowRhs (!![⟨(1 / 2, 3 / 2), by norm_num⟩] : Matrix (Fin 1) (Fin 1) _) ![.pure 1]
      ![⟨(-2, 2), by norm_num⟩] 0 = .pure 1 := by
    simp [rowRhs]
  rw [gaussSeidelOp_cons, gaussSeidelRow, hr]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  have hinf : ((⟨(-2, 2), by norm_num⟩ : NonemptyInterval ℝ) : _root_.Interval ℝ) ⊓
      ↑(⟨(2 / 3, 2), by norm_num⟩ : NonemptyInterval ℝ) =
        ↑(⟨(2 / 3, 2), by norm_num⟩ : NonemptyInterval ℝ) :=
    inf_eq_right.2 (WithBot.coe_le_coe.2 (NonemptyInterval.le_def.2 ⟨by norm_num, le_rfl⟩))
  rw [gaussSeidelHull_of_zero_notMem h0, hd, hinf]
  show some (Function.update _ 0 _) = some _
  congr 1
  funext i
  fin_cases i
  rfl

/-- **Example 4.3.6 of Neumaier**, Krawczyk half: with `C = 1`, Krawczyk's iteration
(`ConvexAnalysis.IntervalArith.krawczykIter`) for the same data reaches `[0, 2]` in one step and
stays there. -/
example (l : ℕ) :
    krawczykIter 1 (!![⟨(1 / 2, 3 / 2), by norm_num⟩] : Matrix (Fin 1) (Fin 1) _) ![.pure 1]
      ![⟨(-2, 2), by norm_num⟩] (l + 1) = ![⟨(0, 2), by norm_num⟩] := by
  have hs : ∀ a : ℝ, (h : a ≤ 2) → -2 ≤ a → a ≤ 0 →
      krawczykStep 1 (!![⟨(1 / 2, 3 / 2), by norm_num⟩] : Matrix (Fin 1) (Fin 1) _) ![.pure 1]
        ![⟨(a, 2), h⟩] = ![⟨(0, 2), by norm_num⟩] := by
    intro a h h1 h2
    funext i
    fin_cases i
    unfold krawczykStep
    rw [one_map_pure_matMul, mulVec_one_map_pure]
    have e : ConvexAnalysis.IntervalArith.mulVec
        ((!![⟨(1 / 2, 3 / 2), by norm_num⟩] : Matrix (Fin 1) (Fin 1) _) - 1) ![⟨(a, 2), h⟩] 0 =
          (⟨(-1, 1), by norm_num⟩ : NonemptyInterval ℝ) := by
      simp only [ConvexAnalysis.IntervalArith.mulVec, Fin.sum_univ_one]
      refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
        simp [ConvexAnalysis.IntervalArith.mul, min_def, max_def] <;> split_ifs <;> linarith
    have e2 : (![NonemptyInterval.pure 1] 0 - (⟨(-1, 1), by norm_num⟩ : NonemptyInterval ℝ)) =
        ⟨(0, 2), by norm_num⟩ := by
      refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;> norm_num
    simp only [Fin.zero_eta, Fin.isValue, e, e2]
    unfold inter
    split_ifs with hc
    · refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;> simp [max_eq_left h2]
    · exact absurd (by simp [max_eq_left h2]) hc
  rw [krawczykIter, Function.iterate_succ_apply,
    hs (-2) (by norm_num) le_rfl (by norm_num)]
  exact Function.iterate_fixed (hs 0 (by norm_num) (by norm_num) le_rfl) l

/-- The matrix `(1, 0; 2, 1)` of [Neumaier, Example 4.3.3 (ii)]. -/
def gsA : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) := !![.pure 1, .pure 0; .pure 2, .pure 1]

/-- The box `[-1, 1]²`. -/
def gsX : Fin 2 → NonemptyInterval ℝ := ![⟨(-1, 1), by norm_num⟩, ⟨(-1, 1), by norm_num⟩]

/-- **Example 4.3.3 (ii) of Neumaier**: for `A = (1, 0; 2, 1)`, `b = (0, 2)` and
`x = [-1, 1]²`, the Gauss–Seidel operator is empty, although each `(A x)ᵢ` meets `bᵢ`. -/
example : gaussSeidelOp gsA ![.pure 0, .pure 2] [0, 1] gsX = none := by
  have h0 : (0 : ℝ) ∉ (NonemptyInterval.pure 1 : NonemptyInterval ℝ) := by
    intro h; rw [NonemptyInterval.mem_pure] at h; norm_num at h
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hd : ∀ c : ℝ, div (.pure c) (.pure 1) = .pure c := fun c ↦ by
    refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
      norm_num [div, mul, ConvexAnalysis.IntervalArith.inv, NonemptyInterval.mem_def, min_def,
        max_def]
  have hr0 : rowRhs gsA ![.pure 0, .pure 2] gsX 0 = .pure 0 := by
    simp only [rowRhs, e0, Finset.sum_singleton]
    refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
      norm_num [gsA, gsX, mul, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub]
  have hrow0 : gaussSeidelRow gsA ![.pure 0, .pure 2] gsX 0 =
      some (Function.update gsX 0 (.pure 0)) := by
    refine gaussSeidelRow_eq_some_iff.2 ⟨.pure 0, ?_, rfl⟩
    rw [hr0, show gsA 0 0 = .pure 1 from rfl, gaussSeidelHull_of_zero_notMem h0, hd]
    exact inf_eq_right.2 (WithBot.coe_le_coe.2 (NonemptyInterval.le_def.2
      ⟨by norm_num [gsX], by norm_num [gsX]⟩))
  have hr1 : rowRhs gsA ![.pure 0, .pure 2] (Function.update gsX 0 (.pure 0)) 1 = .pure 2 := by
    simp only [rowRhs, e1, Finset.sum_singleton, Function.update_self]
    refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
      norm_num [gsA, mul, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub]
  have hrow1 : gaussSeidelRow gsA ![.pure 0, .pure 2] (Function.update gsX 0 (.pure 0)) 1 =
      none := by
    unfold gaussSeidelRow
    rw [hr1, show gsA 1 1 = .pure 1 from rfl, gaussSeidelHull_of_zero_notMem h0, hd,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    have hbot : ((gsX 1 : NonemptyInterval ℝ) : _root_.Interval ℝ) ⊓
        ↑(NonemptyInterval.pure (2 : ℝ)) = ⊥ := by
      rw [interval_eq_bot_iff, Interval.coe_inf, Interval.coe_coe, Interval.coe_coe]
      ext t
      simp only [Set.mem_inter_iff, SetLike.mem_coe, NonemptyInterval.mem_def,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h⟩, h2, -⟩
      norm_num [gsX] at h h2
      linarith
    rw [hbot]
    rfl
  rw [gaussSeidelOp_cons, hrow0, Option.bind_some, gaussSeidelOp_cons, hrow1]
  rfl

/-- A thin H-matrix that is not an M-matrix. -/
def fpH : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  !![.pure 2, .pure 1; .pure (-1), .pure 2]

/-- `fpH` is strictly diagonally dominant, hence an H-matrix. -/
theorem fpH_isHMatrix : IsHMatrix fpH := by
  refine IsStrictlyDiagDominant.isHMatrix fun i ↦ ?_
  fin_cases i <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, fpH, mag, mig]

/-- `fpH` is not an M-matrix (its entry `(0, 1)` is positive). -/
example : ¬ IsMMatrix fpH := fun h ↦ by
  have := (isMMatrix_iff.1 h).1 0 1 (by decide)
  norm_num [fpH] at this

/-- **The fixed point inverse of an H-matrix that is not an M-matrix**
([Neumaier, Theorems 4.4.4 and 4.4.5]): `Aᴴ b ⊆ Aᶠ b`, `|Aᶠ b| ≤ ⟨A⟩⁻¹ |b|`, and the
Gauss–Seidel sweep fixes `Aᶠ b`. -/
example (b : Fin 2 → NonemptyInterval ℝ) :
    hull fpH b fpH_isHMatrix.isRegular ≤ fixedPointInv fpH b fpH_isHMatrix ∧
      (fun i ↦ mag (fixedPointInv fpH b fpH_isHMatrix i)) ≤
        (comparison fpH)⁻¹ *ᵥ (fun k ↦ mag (b k)) ∧
      gaussSeidelOp fpH b [0, 1] (fixedPointInv fpH b fpH_isHMatrix) =
        some (fixedPointInv fpH b fpH_isHMatrix) :=
  ⟨fpH_isHMatrix.hull_le_fixedPointInv, mag_fixedPointInv_le fpH_isHMatrix b,
    fpH_isHMatrix.gaussSeidelOp_fixedPointInv⟩

/-- **The Barth–Nuding theorem for the fixed point inverse** ([Neumaier, Theorem 4.4.8]) on the
M-matrix `geT`, with a right-hand side that contains `0` and is not symmetric. -/
example : fixedPointInv geT ![⟨(-1, 2), by norm_num⟩, .pure 1, .pure 0]
      geT_isMMatrix.isHMatrix = hull geT ![⟨(-1, 2), by norm_num⟩, .pure 1, .pure 0]
      geT_isMMatrix.isRegular :=
  geT_isMMatrix.fixedPointInv_eq_hull

/-- `C = I` as a thin interval matrix, for the counterexample. -/
theorem counterexample_isHMatrix_one :
    IsHMatrix (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) counterexampleMatrix) := by
  rw [one_map_pure_matMul]
  exact isHMatrix_counterexample

/-- **[Neumaier, Theorem 4.4.9] holds where Theorem 4.5.12 fails**: for the strictly diagonally
dominant counterexample (`β = 1/2`, `C = I`), the fixed point inverse is thin, like the hull
`(0, 1)`, while the Gauss inverse is not
(`ConvexAnalysis.IntervalArith.gaussInv_counterexample`). -/
example (i : Fin 2) :
    ConvexAnalysis.IntervalArith.rad (fixedPointInv
      (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) counterexampleMatrix)
      (mulVec ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) counterexampleRhs)
      counterexample_isHMatrix_one i) ≤ 0 := by
  have hdd : ∀ i, ∑ k ∈ Finset.univ.erase i,
      mag (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) counterexampleMatrix i k) /
        mig (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) counterexampleMatrix i i) ≤
          1 / 2 := by
    simpa only [one_map_pure_matMul] using counterexample_ratio
  have hr : ∀ k, ConvexAnalysis.IntervalArith.rad (hull counterexampleMatrix counterexampleRhs
      counterexample_isHMatrix_one.isRegular.of_matMul_map_pure k) ≤ 0 := fun k ↦ by
    have := rad_le_rad (hull_counterexample_le k)
    fin_cases k <;> exact this.trans_eq (rad_pure _)
  have := (rad_fixedPointInv_matMul_le counterexample_isHMatrix_one (by norm_num) hdd hr i).2
  simpa using this

/-- An H-matrix with diagonal midpoint: `([2, 3], [-1, 1]; [-1, 1], [2, 3])`. -/
def gdA : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  !![⟨(2, 3), by norm_num⟩, ⟨(-1, 1), by norm_num⟩; ⟨(-1, 1), by norm_num⟩, ⟨(2, 3), by norm_num⟩]

/-- `gdA` (preconditioned with `C = I`) is strictly diagonally dominant with ratio `1/2`. -/
theorem gdA_ratio (i : Fin 2) :
    ∑ k ∈ Finset.univ.erase i,
      mag (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) gdA i k) /
        mig (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) gdA i i) ≤ 1 / 2 := by
  rw [one_map_pure_matMul]
  fin_cases i <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, gdA, mag, mig]

/-- `gdA` is an H-matrix. -/
theorem gdA_isHMatrix : IsHMatrix (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) gdA) := by
  rw [one_map_pure_matMul]
  refine IsStrictlyDiagDominant.isHMatrix fun i ↦ ?_
  fin_cases i <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, gdA, mag, mig]

/-- **The corrected [Neumaier, Theorem 4.5.12]** applied to `gdA` (diagonal midpoint, `β = 1/2`)
with `b = 0`, whose hull is `0`. -/
example (i : Fin 2) :
    ConvexAnalysis.IntervalArith.rad
      (gaussInv (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) gdA)
      (mulVec ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) fun _ ↦ .pure 0) i) ≤ 0 := by
  have hmid : ∀ i k, i ≠ k →
      mid (matMul ((1 : Matrix (Fin 2) (Fin 2) ℝ).map .pure) gdA i k) = 0 := by
    rw [one_map_pure_matMul]
    intro i k hik
    fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | norm_num [gdA, mid]
  have hr : ∀ k, ConvexAnalysis.IntervalArith.rad (hull gdA (fun _ ↦ .pure 0)
      gdA_isHMatrix.isRegular.of_matMul_map_pure k) ≤ 0 := fun k ↦ by
    have hle : hull gdA (fun _ ↦ .pure 0) gdA_isHMatrix.isRegular.of_matMul_map_pure ≤
        fun _ ↦ .pure 0 := by
      refine (hull_le_iff _).2 fun x ⟨A, hA, hx⟩ ↦ ?_
      have h0 : A *ᵥ x = 0 := funext fun i ↦ NonemptyInterval.mem_pure.1 ((mem_box.1 hx) i)
      rw [gdA_isHMatrix.isRegular.of_matMul_map_pure A hA x h0]
      exact mem_box.2 fun _ ↦ NonemptyInterval.mem_pure_self 0
    exact (rad_le_rad (hle k)).trans_eq (rad_pure _)
  have := (rad_gaussInv_le_of_mid_eq_zero gdA_isHMatrix hmid (by norm_num) gdA_ratio hr i).2
  simpa using this

/-- The midpoint inverse `Ǎ⁻¹ = (1/2, -1/4; -1/4, 5/8)` of the counterexample to
[Neumaier, Theorem 4.5.12]. -/
theorem counterexample_mid_inv :
    (counterexampleMatrix.map mid)⁻¹ = !![1 / 2, -1 / 4; -1 / 4, 5 / 8] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [counterexampleMatrix, mid, Matrix.mul_apply, Fin.sum_univ_two]

/-- **[Neumaier, Theorem 4.5.12], case (24)**, on the counterexample to the general statement:
with `C = Ǎ⁻¹ = (1/2, -1/4; -1/4, 5/8)`, `|Ǎ⁻¹| rad A = (1/4, 0; 1/8, 0)`, so (24) holds with
`β = 1/4`; `C A = ([3/4, 5/4], 0; [-1/8, 1/8], 1)` and `C b = (0, 1)`. The corollary
`ConvexAnalysis.IntervalArith.rad_gaussInv_le_of_inv_mid` gives that `(C A)ᴳ (C b)` is thin, so it
equals `Aᴴ b = (0, 1)`, while without preconditioning `Aᴳ b` is not thin. -/
example (i : Fin 2) :
    ConvexAnalysis.IntervalArith.rad
      (gaussInv (matMul ((counterexampleMatrix.map mid)⁻¹.map .pure) counterexampleMatrix)
        (mulVec ((counterexampleMatrix.map mid)⁻¹.map .pure) counterexampleRhs) i) ≤ 0 := by
  have hA : IsUnit (counterexampleMatrix.map mid) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    norm_num [counterexampleMatrix, mid]
  have h24 : ∀ i, ∑ k, ((counterexampleMatrix.map mid)⁻¹.map abs *
      counterexampleMatrix.map ConvexAnalysis.IntervalArith.rad) i k ≤ 1 / 4 := by
    rw [counterexample_mid_inv]
    intro i
    fin_cases i <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, counterexampleMatrix,
      ConvexAnalysis.IntervalArith.rad, abs_of_neg]
  have hr : ∀ k, ConvexAnalysis.IntervalArith.rad (hull counterexampleMatrix counterexampleRhs
      isHMatrix_counterexample.isRegular k) ≤ 0 := fun k ↦ by
    have := rad_le_rad (hull_counterexample_le k)
    fin_cases k <;> exact this.trans_eq (rad_pure _)
  have := (rad_gaussInv_le_of_inv_mid hA (by norm_num) h24 hr i).2
  simpa using this

end IntervalGaussSeidel

/-! ### `RectangularBranchAndBound` -/

section RectangularBranchAndBound

open Topology BranchAndBound Box

/-- The polytope of [HT, Example VII.2, Section VII.4.4][HT] (from Kalantari and Rosen), with
the vertices `(0, 1)`, `(4, 0)`, `(8, 2)`, `(7, 3)`, `(2, 4)`. -/
abbrev rbD : Set (Fin 2 → ℝ) :=
  {y | y 0 + y 1 ≤ 10} ∩ {y | y 0 + 5 * y 1 ≤ 22} ∩ {y | -3 * y 0 + 2 * y 1 ≤ 2} ∩
    {y | -y 0 - 4 * y 1 ≤ -4} ∩ {y | y 0 - 2 * y 1 ≤ 4}

/-- The summands `-t²` and `-4 t²` of `f x = -(2 x₁² + 8 x₂²) / 2`, in the form
`q j t - c j / 2 · t²` with `q = 0`, `c = (2, 8)`. -/
abbrev rbF : Fin 2 → ℝ → ℝ := fun j t ↦ (0 : Fin 2 → ℝ) j * t - ![2, 8] j / 2 * t ^ 2

/-- The lower corner `(0, 0)` of the box `M₁` of the example. -/
abbrev rbA : Fin 2 → ℝ := 0

/-- The upper corner `(8, 4)` of the box `M₁` of the example. -/
abbrev rbB : Fin 2 → ℝ := ![8, 4]

/-- The box `M₁` is nonempty. -/
theorem rb_hab : rbA ≤ rbB := fun i ↦ by fin_cases i <;> norm_num [rbA, rbB]

/-- The polytope is closed. -/
theorem rb_closed : IsClosed rbD :=
  ((((isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- The polytope lies in `M₁ = [0, 8] × [0, 4]`. -/
theorem rb_sub : rbD ⊆ Icc rbA rbB := by
  rintro y ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  simp only [mem_ofPred_eq] at h1 h2 h3 h4 h5
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [rbA, rbB] <;> linarith

/-- `(7, 3)` is feasible. -/
theorem rb_mem : (![7, 3] : Fin 2 → ℝ) ∈ rbD := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp <;> norm_num

/-- The summands are concave. -/
theorem rb_concave : ∀ j, ConcaveOn ℝ (Icc (rbA j) (rbB j)) (rbF j) := fun j ↦
  (concaveOn_quadratic (by fin_cases j <;> norm_num)).subset (subset_univ _) (convex_Icc _ _)

/-- The summands are continuous. -/
theorem rb_cont : ∀ j, ContinuousOn (rbF j) (Icc (rbA j) (rbB j)) := fun j ↦ by
  fun_prop

/-- The Falk–Soland relaxation on `M₁ = [0, 8] × [0, 4]` is `-8 y₁ - 16 y₂`. -/
theorem rb_relax (y : Fin 2 → ℝ) : falkSolandRelax rbF (rbA, rbB) y = -8 * y 0 - 16 * y 1 := by
  simp [falkSolandRelax, secant, slope_def_field, Fin.sum_univ_two, rbA, rbB, rbF]
  ring

/-- **The first bound of Example VII.2** is `β(M₁) = -104`, attained at `ω¹ = (7, 3)`
([HT, Section VII.4.4][HT], where it is written `β₀`, `ω₀`), with the certificate
`8 y₁ + 16 y₂ ≤ 104` from `6 (y₁ + y₂ ≤ 10) + 2 (y₁ + 5 y₂ ≤ 22)`. -/
example : falkSolandBound rbD rbF (rbA, rbB) = -104 := by
  have hmin : IsMinOn (falkSolandRelax rbF (rbA, rbB)) (Icc rbA rbB ∩ rbD) ![7, 3] := by
    rintro y ⟨-, ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩⟩
    simp only [mem_ofPred_eq] at h1 h2 ⊢
    rw [rb_relax, rb_relax]
    simp
    linarith
  rw [falkSolandBound_eq_of_isMinOn ⟨rb_sub rb_mem, rb_mem⟩ hmin, rb_relax]
  norm_num

/-- `ω¹ = (7, 3)` is the only minimizer of the relaxation on `M₁`. -/
theorem rb_eq {y : Fin 2 → ℝ} (hy : y ∈ Icc rbA rbB ∩ rbD)
    (hmin : IsMinOn (falkSolandRelax rbF (rbA, rbB)) (Icc rbA rbB ∩ rbD) y) : y = ![7, 3] := by
  have h := hmin ⟨rb_sub rb_mem, rb_mem⟩
  simp only [mem_ofPred_eq, rb_relax] at h
  obtain ⟨-, ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩⟩ := hy
  simp only [mem_ofPred_eq] at h1 h2
  simp at h
  funext i
  fin_cases i <;> simp <;> linarith

/-- **The gaps at `ω¹ = (7, 3)`** are `7` and `12`, so every ω-subdivision (rule (i) of
[HT, Proposition VII.17][HT]) cuts `M₁` along the second coordinate; Horst and Tuy take `j₁ = 1`
in their run with the ω-subdivision ([HT, Section VII.4.4][HT], p. 379). -/
example : falkSolandGap rbF (rbA, rbB) 0 7 = 7 ∧ falkSolandGap rbF (rbA, rbB) 1 3 = 12 ∧
    ∀ {pt rule}, IsFalkSolandRule rbD rbF pt rule → (rule (rbA, rbB)).1 = 1 := by
  have g0 : falkSolandGap rbF (rbA, rbB) 0 7 = 7 := by
    norm_num [falkSolandGap, secant, slope_def_field, rbA, rbB, rbF]
  have g1 : falkSolandGap rbF (rbA, rbB) 1 3 = 12 := by
    norm_num [falkSolandGap, secant, slope_def_field, rbA, rbB, rbF]
  refine ⟨g0, g1, fun {pt rule} hr ↦ ?_⟩
  have hne : (Icc (rbA, rbB).1 (rbA, rbB).2 ∩ rbD).Nonempty := ⟨_, rb_sub rb_mem, rb_mem⟩
  have hpt := rb_eq (hr.mem _ hne) (hr.isMinOn _ hne)
  have hg := hr.gap_le (rbA, rbB) hne 1
  rw [hpt] at hg
  generalize hj : (rule (rbA, rbB)).1 = j at hg
  fin_cases j
  · simp at hg
    rw [g1, g0] at hg
    norm_num at hg
  · rfl

/-- The maximal gap of the relaxation on `M₁` is `∑ j, c j (s j - r j)² / 8 = 16 + 16 = 32`, at
the center `(4, 2)`; the estimates (49) of Kalantari and Rosen tie at `16`. -/
example : ∑ j, rbF j (midpoint ℝ rbA rbB j) - falkSolandRelax rbF (rbA, rbB)
    (midpoint ℝ rbA rbB) = 32 := by
  refine (sub_falkSolandRelax_quadratic_midpoint (q := 0) (c := ![2, 8]) (B := (rbA, rbB))
    rb_hab).trans ?_
  norm_num [Fin.sum_univ_two, rbA, rbB]

/-- **The algorithm of Falk and Soland on Example VII.2**: the best-first run with the
ω-subdivision converges ([HT, Theorem VII.11][HT], [HT, Corollary VII.9][HT]). -/
example := exists_isMinOn_and_tendsto_falkSoland (f := rbF) (D := rbD) (a := rbA) (b := rbB)
  (pt := falkSolandPoint rbD rbF) (rule := falkSolandRule rbD rbF)
  (isRun_falkSoland rb_hab rb_sub ⟨_, rb_mem⟩ rb_concave
    (isFalkSolandPoint_falkSolandPoint rb_closed)) (fun _ ↦ le_rfl) rb_hab rb_sub rb_closed
  rb_concave rb_cont (isFalkSolandRule_falkSolandRule rb_closed)

/-- The tree of the rule of Kalantari and Rosen on Example VII.2. -/
abbrev rbKR : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 × ℝ :=
  midpointRule fun B j ↦ ![2, 8] j * (B.2 j - B.1 j) ^ 2 / 8

/-- **The algorithm of Kalantari and Rosen on Example VII.2** ([HT, Algorithm VII.7, Section
VII.4.3][HT]): the best-first run with rule (ii) and the estimates (49) converges. -/
example :=
  have hc : (0 : Fin 2 → ℝ) ≤ ![2, 8] := fun j ↦ by fin_cases j <;> norm_num
  exists_isMinOn_and_tendsto_kalantariRosen (q := 0) (c := ![2, 8]) (D := rbD) (a := rbA)
    (b := rbB) (pt := falkSolandPoint rbD rbF) (rule := rbKR)
    (isRun_falkSoland rb_hab rb_sub ⟨_, rb_mem⟩ rb_concave
      (isFalkSolandPoint_falkSolandPoint rb_closed)) (fun _ ↦ le_rfl) rb_hab rb_sub rb_closed
    hc (isMidpointRule_quadratic hc (isFalkSolandPoint_falkSolandPoint rb_closed))

/-- The minimum of Example VII.2 is `f (7, 3) = -85`. -/
example : IsMinOn (fun y ↦ ∑ j, rbF j (y j)) rbD ![7, 3] := by
  rintro y ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  simp only [mem_ofPred_eq] at h1 h2 h3 h4 h5 ⊢
  simp [Fin.sum_univ_two, rbF]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1)
    (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h5)]

end RectangularBranchAndBound

/-! ### `SimplicialSubdivision`, `ConicalBranchAndBound` -/

section SimplicialSubdivision

open Topology Metric Function BranchAndBound Simplicial Conical

/-- The ratio `ρ = 1 - 1 / 3` of [HT, Example VII.2][HT] for triangles. -/
noncomputable abbrev utkinRho : ℝ := 1 - 1 / ((2 : ℕ) + 1 : ℝ)

/-- The new vertex of the process of [HT, Example VII.2][HT]: the centroid of the far vertices,
or a vertex if the simplex is a point. -/
noncomputable def utkinW (U : Fin 3 → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if 0 < diam (range U) then farCentroid utkinRho U else U 0

/-- The vertex replaced in the process: an endpoint of a longest edge. -/
noncomputable def utkinI (U : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Fin 3 :=
  (exists_edgeMax_eq_diam U).choose

/-- The process of [HT, Example VII.2][HT] started at the triangle. -/
noncomputable def utkinSeq : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => triangle
  | s + 1 => update (utkinSeq s) (utkinI (utkinSeq s)) (utkinW (utkinSeq s))

theorem utkinW_mem (U : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    utkinW U ∈ convexHull ℝ (range U) := by
  unfold utkinW
  split_ifs with h
  · exact (isUtkinPoint_farCentroid h).mem_convexHull
  · exact subset_convexHull ℝ _ (mem_range_self 0)

theorem isNestedSeq_utkinSeq :
    IsNestedSeq utkinSeq (fun s ↦ utkinI (utkinSeq s)) fun s ↦ utkinW (utkinSeq s) :=
  ⟨fun _ ↦ rfl, fun _ ↦ utkinW_mem _⟩

theorem utkin_hw (s : ℕ) (h : 0 < diam (range (utkinSeq s))) :
    IsUtkinPoint utkinRho (utkinSeq s) (utkinW (utkinSeq s)) ∧
      utkinI (utkinSeq s) ∈ farSet utkinRho (utkinSeq s) := by
  refine ⟨by simpa only [utkinW, h, ↓reduceIte] using isUtkinPoint_farCentroid h,
    mem_farSet.2 ?_⟩
  rw [utkinI, (exists_edgeMax_eq_diam _).choose_spec]
  norm_num
  linarith

/-- **[HT, Proposition VII.6][HT]** for the process of [HT, Example VII.2][HT] on the triangle: the
diameters tend to `0`, and the triangle shrinks to within `ρ` of its diameter in `3` steps
([HT, Lemma VII.6][HT]). -/
example : Tendsto (fun s ↦ diam (range (utkinSeq s))) atTop (𝓝 0) ∧
    diam (range (utkinSeq ((2 + 1) * 2 / 2))) ≤ utkinRho * diam (range (utkinSeq 0)) :=
  ⟨isNestedSeq_utkinSeq.tendsto_diam_of_isUtkinPoint (by norm_num) (by norm_num) utkin_hw,
    by simpa using isNestedSeq_utkinSeq.diam_add_le_of_isUtkinPoint (by norm_num) utkin_hw 0⟩

/-- **[HT, Proposition VII.4][HT]** for the same process: every step replaces an endpoint of a
longest edge by a point within `ρ` times the diameter of all vertices. -/
example : Tendsto (fun s ↦ diam (range (utkinSeq s))) atTop (𝓝 0) := by
  refine isNestedSeq_utkinSeq.tendsto_diam (ρ := utkinRho) (by norm_num) (by norm_num)
    (fun s k ↦ ?_) (Frequently.of_forall fun s ↦ ?_)
  · by_cases h : 0 < diam (range (utkinSeq s))
    · exact (utkin_hw s h).1.dist_le k
    · have h0 : diam (range (utkinSeq s)) = 0 := le_antisymm (not_lt.1 h) diam_nonneg
      rw [h0, mul_zero]
      refine (dist_le_diam_of_mem_convexHull (utkinW_mem _)
        (subset_convexHull ℝ _ (mem_range_self k))).trans h0.le
  · rw [utkinI, (exists_edgeMax_eq_diam _).choose_spec]

/-- A `D`-bisection exists, and the corrected [HT, Proposition VII.11][HT] applies to it. -/
example : ∃ (g : Fin 4 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (U U' : Fin 4 → Fin 3 → ℝ) (s s' : Fin 4),
    IsDBisection g U U' ∧ IsTestIndex g U s ∧ IsTestIndex g U' s' ∧
      (s < s' ∨ (s = s' ∧ zeroCount (g s) U < zeroCount (g s') U')) := by
  obtain ⟨g, U, p, q, v, -, -, h0, hpq, hv, hv0, h1, -⟩ := exists_htPotential_lt
  have hD : IsDBisection g U (update U p v) := ⟨0, p, q, v, h0, hpq, hv, hv0, Or.inl rfl⟩
  exact ⟨g, U, _, 0, 1, hD, h0, h1, hD.lt_or_eq_and_lt h0 h1⟩

/-- The sides `e₀`, `e₁` of the triangle: generators of the cone over the triangle. -/
def coneGen : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![triangle 1, triangle 2]

/-- The functional `x₀ + x₁`, equal to `1` on the generators. -/
noncomputable def coneEll : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.proj 0 + EuclideanSpace.proj 1

theorem coneEll_gen (i : Fin 2) : coneEll (coneGen i) = 1 := by
  fin_cases i <;> simp [coneEll, coneGen, triangle]

theorem triangle_subset_coneSet :
    convexHull ℝ (range triangle) ⊆ coneSet (bisectionTree coneGen) [] := by
  refine convexHull_min (range_subset_iff.2 fun i ↦ ?_) (convex_cone _)
  fin_cases i
  exacts [zero_mem_cone _, subset_cone _ (mem_range_self 0), subset_cone _ (mem_range_self 1)]

/-- **The tree of the subdivisions of [HT, Example VII.2][HT] on the triangle is exhaustive**. -/
example : IsExhaustive fun p ↦ convexHull ℝ
    (range (radialTree (utkinWeights (1 - 1 / ((2 : ℕ) + 1 : ℝ))) triangle p)) :=
  isExhaustive_radialTree_utkinWeights triangle

/-- **A chain of `D`-bisections of length `n m = 8`** in `ℝ²` with `m = 4` constraints, longer than
HT's `m + r = 7`, within the bound of [HT, Corollary VII.6][HT]. -/
example : ∃ (g : Fin 4 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) (U : ℕ → Fin 3 → Fin 2 → ℝ),
    (∀ j < 8, IsDBisection g (U j) (U (j + 1))) ∧ 4 + 3 < 8 ∧ 8 ≤ 2 * 4 := by
  obtain ⟨g, U, h⟩ := exists_dBisection_chain
  exact ⟨g, U, h, by norm_num, length_le_of_isDBisection h⟩

/-- The generators `e₀`, `e₁` lie on the hyperplane `x₀ + x₁ = 1`, are affinely and hence
linearly independent, and the point `e₀ + e₁ / 2` lies in the simplex with vertices `0`, `2 e₀`,
`2 e₁` (the concavity cut of [HT, Section V.1][HT]): `1 / 2 + 1 / 4 ≤ 1`. -/
example : LinearIndependent ℝ coneGen ∧ (1 : ℝ) • coneGen 0 + (1 / 2 : ℝ) • coneGen 1 ∈
    convexHull ℝ (insert 0 (range fun i ↦ (2 : ℝ) • coneGen i)) := by
  have hne : coneGen 0 ≠ coneGen 1 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [coneGen, triangle] at this
  have hV : LinearIndependent ℝ coneGen := linearIndependent_of_affineIndependent
    (by simpa [coneGen] using affineIndependent_of_ne ℝ hne) coneEll_gen
  refine ⟨hV, ?_⟩
  have := (sum_smul_mem_convexHull_insert_zero_iff hV (θ := fun _ ↦ 2) (c := ![1, 1 / 2])
    (fun _ ↦ by norm_num) (fun i ↦ by fin_cases i <;> norm_num)).2
    (by simp [Fin.sum_univ_two]; norm_num)
  simpa [Fin.sum_univ_two] using this

/-- **The conical algorithm of Thoai and Tuy** ([HT, Theorem VII.3][HT]) for `-‖x‖²` on the
triangle, in the cone generated by `e₀` and `e₁` with conical bisection: the bounds and incumbent
values converge to the minimum. -/
example := exists_isMinOn_and_tendsto_thoaiTuy (f := fun x ↦ -‖x‖ ^ 2)
  (D := convexHull ℝ (range triangle)) coneEll_gen
  ((finite_range triangle).isCompact_convexHull ℝ) (subset_convexHull ℝ _ (mem_range_self 0))
  triangle_subset_coneSet
  (concaveOn_neg_norm_sq.subset (subset_univ _) (convex_convexHull ℝ _))
  (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2).continuousOn

/-- Exhaustive conical bisection is normal for the conical bound of `-‖x‖²` on the triangle
([HT, Corollary VII.1 (1)][HT]). -/
example := isNormal_conicalBound (isSectionTree_bisectionTree coneEll_gen)
  ((finite_range triangle).isCompact_convexHull ℝ) (isExhaustive_bisectionSet coneGen)
  (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2).continuousOn
  (fun p hp ↦ coneMaxPoint_spec (isSectionTree_bisectionTree coneEll_gen)
    ((finite_range triangle).isCompact_convexHull ℝ) hp)
  (fun p _ ↦ conicalPoint_le (fun x ↦ -‖x‖ ^ 2) _ p)

end SimplicialSubdivision

/-! ### `PolyhedronVertices`, `SpecialConcaveProblems` -/

section SpecialConcaveProblems

open Topology Matrix

/-- **The minimum principle on an unbounded polyhedron**: `min (x₀, 1)` on the half-line
`{x ≥ 0, x₀ - x₁ = 0}`. -/
example : ∃ v ∈ {x : Fin 2 → ℝ | 0 ≤ x ∧ !![1, -1] *ᵥ x = ![0]}.extremePoints ℝ,
    IsMinOn (fun x ↦ min (x 0) 1) {x : Fin 2 → ℝ | 0 ≤ x ∧ !![1, -1] *ᵥ x = ![0]} v :=
  ConcaveOn.exists_mem_extremePoints_isMinOn_lp
    (((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).concaveOn ((convex_Ici _).inter
      ((convex_singleton _).linear_preimage (Matrix.mulVecLin _)))).inf
      (concaveOn_const _ ((convex_Ici _).inter
        ((convex_singleton _).linear_preimage (Matrix.mulVecLin _)))))
    ⟨0, forall_mem_image.2 fun x hx ↦ le_min (hx.1 0) zero_le_one⟩
    ⟨0, le_rfl, by ext i; fin_cases i; simp⟩

/-- `[0, 1]` by two inequalities. -/
noncomputable def scpA : Fin 2 → ℝ →ₗ[ℝ] ℝ := ![-LinearMap.id, LinearMap.id]

theorem scpA_set : {x | ∀ k, scpA k x ≤ (![0, 1] : Fin 2 → ℝ) k} = Icc 0 1 := by
  ext x; simp [scpA, Fin.forall_fin_two]

/-- **A bilinear program with an unbounded factor** ([HT, Proposition IX.1][HT]): `x y - x` for
`x ∈ [0, 1]`, `y ≥ 0`. -/
example : ∃ v ∈ {x | ∀ k, scpA k x ≤ (![0, 1] : Fin 2 → ℝ) k}.extremePoints ℝ,
    ∃ w ∈ {y : ℝ | ∀ k : Unit, (fun _ ↦ -LinearMap.id : Unit → ℝ →ₗ[ℝ] ℝ) k y ≤
      (fun _ ↦ 0 : Unit → ℝ) k}.extremePoints ℝ,
      ∀ x ∈ {x | ∀ k, scpA k x ≤ (![0, 1] : Fin 2 → ℝ) k},
        ∀ y ∈ {y : ℝ | ∀ k : Unit, (fun _ ↦ -LinearMap.id : Unit → ℝ →ₗ[ℝ] ℝ) k y ≤
          (fun _ ↦ 0 : Unit → ℝ) k}, v * w - v ≤ x * y - x := by
  have hY : {y : ℝ | ∀ k : Unit, (fun _ ↦ -LinearMap.id : Unit → ℝ →ₗ[ℝ] ℝ) k y ≤
      (fun _ ↦ 0 : Unit → ℝ) k} = Ici 0 := by ext y; simp
  refine exists_mem_extremePoints_isMinOn_polyhedron_prod (φ := fun x y ↦ x * y - x) (m := -1)
    (fun y _ ↦ ?_) (fun x _ ↦ ?_) (fun v hv ↦ by simpa [scpA] using hv 1)
    (fun v hv ↦ by simpa using hv ()) ⟨0, by rw [scpA_set]; simp⟩ ⟨0, by rw [hY]; simp⟩ ?_
  · rw [scpA_set]
    exact ⟨convex_Icc _ _, fun x _ x' _ p q _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  · rw [hY]
    refine ⟨convex_Ici _, fun y _ y' _ p q _ _ h ↦ le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination -x * h
  · rw [scpA_set, hY]
    intro x hx y hy
    have := mul_nonneg hx.1 (mem_Ici.1 hy)
    linarith [hx.2]

/-- **A local minimizer that is not global** ([HT, Proposition IX.2][HT]):
`φ x y = -4 (x - 1/2) (y - 1/2) + x / 2` on the unit square, at `(1, 1)` with the value `-1/2`; the
value at `(0, 0)` is `-1`. -/
example : (∀ᶠ x in 𝓝[Icc 0 1] (1 : ℝ), ∀ y ∈ convexHull ℝ {(0 : ℝ), 1},
      -4 * ((1 : ℝ) - 1 / 2) * (1 - 1 / 2) + 1 / 2 ≤ -4 * (x - 1 / 2) * (y - 1 / 2) + x / 2) ∧
    -4 * ((0 : ℝ) - 1 / 2) * (0 - 1 / 2) + 0 / 2 <
      -4 * ((1 : ℝ) - 1 / 2) * (1 - 1 / 2) + 1 / 2 := by
  refine ⟨eventually_forall_le_convexHull (φ := fun x y : ℝ ↦
    -4 * (x - 1 / 2) * (y - 1 / 2) + x / 2) (toFinite _) (fun w _ ↦ by fun_prop)
    (fun x _ ↦ ⟨convex_convexHull ℝ _, fun y _ y' _ p q _ _ h ↦ le_of_eq ?_⟩)
    (fun x hx ↦ by linarith [hx.2]) (fun w hw hne ↦ ?_), by norm_num⟩
  · simp only [smul_eq_mul]
    linear_combination (2 * (x - 1 / 2) + x / 2) * h
  · rcases hw with rfl | rfl
    · norm_num
    · exact absurd rfl hne

/-- The local form of a unique best response for the unbounded `Y = [0, ∞)`: the objective
`(x - 1)² + x y` at `(1, 0)`. -/
example : ∀ᶠ x in 𝓝[Ici 0] (1 : ℝ), ∀ y : ℝ,
    (∀ k : Unit, (fun _ ↦ -ContinuousLinearMap.id ℝ ℝ : Unit → ℝ →L[ℝ] ℝ) k y ≤
      (fun _ ↦ 0 : Unit → ℝ) k) →
    ((1 : ℝ) - 1) ^ 2 + ContinuousLinearMap.mul ℝ ℝ 1 0 ≤
      (x - 1) ^ 2 + ContinuousLinearMap.mul ℝ ℝ x y :=
  eventually_forall_le_polyhedron (B := fun x ↦ ContinuousLinearMap.mul ℝ ℝ x)
    (c := fun x ↦ (x - 1) ^ 2) (by fun_prop) (by fun_prop)
    (fun k ↦ by simp) (fun x _ ↦ by simp; positivity) fun y hy hne ↦ by
      have : 0 ≤ y := by simpa using hy ()
      simpa using lt_of_le_of_ne this hne.symm

/-- [HT, Proposition IX.4][HT] with infinitely many affine functions `x / (j + 1)`. -/
example : ∃ m, ∀ θ : ℝ, 0 ≤ θ → ∀ j : ℕ,
    m ≤ (((j : ℝ) + 1)⁻¹ • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (0 + θ • 1) + 0 :=
  (forall_le_add_smul_iff (r := fun j : ℕ ↦ (((j : ℝ) + 1)⁻¹ • LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (s := fun _ ↦ 0) (x₀ := 0) (u := 1) ⟨0, by rintro _ ⟨j, rfl⟩; simp⟩).2
    fun j ↦ by simp; positivity

/-- **A linear complementarity problem**: `M = 1`, `q = (-1, 1)`, with the solution `(1, 0)`. -/
theorem scp_lcp : ∃ z : Fin 2 → ℝ, 0 ≤ z ∧ 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z + ![-1, 1] ∧
    z ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z + ![-1, 1]) = 0 :=
  ⟨![1, 0], by simp [Pi.le_def, Fin.forall_fin_two], by simp [Pi.le_def, Fin.forall_fin_two],
    by simp [dotProduct, Fin.sum_univ_two]⟩

/-- It has a solution at a vertex ([HT, Proposition IX.6][HT]), and its mixed integer form is
solvable ([HT, Proposition IX.8][HT]). -/
example := And.intro (exists_mem_extremePoints_isComplementaritySolution_lcp 1 ![-1, 1] scp_lcp)
  ((exists_lcp_iff_exists_mip 1 ![-1, 1]).1 scp_lcp)

/-- **The optimality criterion for a reverse convex constraint** ([HT, Theorem IX.4][HT]):
`min -x` for `x ∈ [0, 1]`, `x (2 - x) ≤ 3 / 4`, with the solution `1 / 2`. -/
example : IsMinOn (-ContinuousLinearMap.id ℝ ℝ) (Icc 0 1 ∩ {x : ℝ | x * (2 - x) ≤ 3 / 4})
    (1 / 2) := by
  have hreg : IsRegularLRCP (Icc 0 1) (fun x : ℝ ↦ x * (2 - x)) (3 / 4) := by
    rintro x ⟨hx, hfx⟩
    have hx2 : x ≤ 1 / 2 := by
      have : x * (2 - x) ≤ 3 / 4 := hfx
      nlinarith [hx.1, hx.2]
    have h : x ∈ closure (Ico (0 : ℝ) (1 / 2)) := by
      rw [closure_Ico (by norm_num)]
      exact ⟨hx.1, hx2⟩
    have hsub : Ico (0 : ℝ) (1 / 2) ⊆ Icc 0 1 ∩ {x | x * (2 - x) < 3 / 4} := fun y hy ↦
      ⟨⟨hy.1, by linarith [hy.2]⟩, by
        show y * (2 - y) < 3 / 4
        nlinarith [hy.1, hy.2]⟩
    exact closure_mono hsub h
  refine (isMinOn_reverseConvex_iff (w := 1) (convex_Icc _ _) (by fun_prop) (by simp)
    (by norm_num) (fun x hx hfx ↦ ?_) hreg).2 fun x hx hcx ↦ ?_
  · have : x ≠ 1 := by rintro rfl; norm_num at hfx
    simpa using lt_of_le_of_ne hx.2 this
  · have : 1 / 2 ≤ x := by simpa using hcx
    nlinarith [hx.2]

/-- **Convergence under perturbation** ([HT, Theorem IX.5][HT]): `min -x` for `x ∈ [0, 1]`,
`x ≤ 1 / 2`, with the perturbations `1 / (k + 2)`. -/
example : IsMinOn (-ContinuousLinearMap.id ℝ ℝ) (Icc 0 1 ∩ {x : ℝ | x ≤ 1 / 2}) (1 / 2) := by
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hle : ∀ k : ℕ, ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := fun k ↦ by
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith [k.cast_nonneg (α := ℝ)])
  refine (isMinOn_of_mapClusterPt_reverseConvex (f := fun x ↦ x) (ε := fun k _ ↦ ((k : ℝ) + 2)⁻¹)
    (δ := fun k ↦ ((k : ℝ) + 2)⁻¹) (x := fun k ↦ 1 / 2 + ((k : ℝ) + 2)⁻¹) isClosed_Icc
    continuousOn_id (fun k _ _ ↦ by positivity) (fun _ _ _ ↦ le_rfl) hlim
    (fun k ↦ ⟨by positivity, by linarith [hle k]⟩) (fun k ↦ by simp) (fun k y _ hy ↦ ?_) ?_).2
  · have : 1 / 2 + ((k : ℝ) + 2)⁻¹ ≤ y := by simpa using hy
    linarith
  · have h := hlim.const_add (1 / 2 : ℝ)
    rw [add_zero] at h
    exact h.mapClusterPt

/-- `min (x, 2 - x)` is concave. -/
theorem scp_concave : ConcaveOn ℝ (Icc (0 : ℝ) 2) fun x : ℝ ↦ min x (2 - x) :=
  (concaveOn_id (convex_Icc _ _)).inf
    ⟨convex_Icc _ _, fun x _ y _ p q _ _ h ↦ le_of_eq (by
      show p * (2 - x) + q * (2 - y) = 2 - (p * x + q * y)
      linear_combination 2 * h)⟩

/-- **Regularization** ([HT, Proposition IX.13][HT]): the feasible set `{0, 2}` of
`x ∈ [0, 2]`, `min (x, 2 - x) ≤ 0` consists of isolated points, so the problem is not regular; small
perturbations are. -/
example : ¬ IsRegularLRCP (Icc 0 2) (fun x : ℝ ↦ min x (2 - x)) 0 ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsRegularLRCP (Icc 0 2) (fun x : ℝ ↦ min x (2 - x) - ε * (‖x‖ ^ 2 + 1)) 0 := by
  refine ⟨fun h ↦ ?_, eventually_isRegularLRCP_sub scp_concave ?_⟩
  · have h0 := h (show (0 : ℝ) ∈ _ from ⟨by simp, by simp⟩)
    have he : Icc (0 : ℝ) 2 ∩ {x | min x (2 - x) < 0} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        not_lt, and_imp]
      exact fun h1 h2 ↦ le_min h1 (by linarith)
    rw [he, closure_empty] at h0
    exact h0
  · rw [← segment_eq_Icc zero_le_two, ← convexHull_pair]
    exact (toFinite _).subset extremePoints_convexHull_subset

/-- The unit square by four inequalities. -/
noncomputable def scpSq : Fin 2 ⊕ Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  Sum.elim (fun i ↦ -LinearMap.proj i) fun i ↦ LinearMap.proj i

theorem scpSq_set :
    {x | ∀ k, scpSq k x ≤ (Sum.elim 0 1 : Fin 2 ⊕ Fin 2 → ℝ) k} = Icc 0 1 := by
  ext x; simp [scpSq, Sum.forall, Pi.le_def]

/-- The objective `-x₀ - x₁`. -/
noncomputable def scpC : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  -(LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)

theorem scpC_apply (x : Fin 2 → ℝ) : scpC x = -x 0 - x 1 := rfl

/-- **A solution on an edge** ([HT, Proposition IX.11][HT]): `min -x₀ - x₁` on the unit square with
`min (x₀, x₁) ≤ 1 / 2`; the point `(1 / 2, 1)` is a solution. -/
example := exists_isMinOn_reverseConvex_edge (a := scpSq) (β := Sum.elim 0 1)
  (f := fun x ↦ min (x 0) (x 1)) (α := 1 / 2) (w := 1) (x₀ := ![1 / 2, 1])
  (c := scpC)
  (by
    rw [scpSq_set]
    exact ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).concaveOn (convex_Icc _ _)).inf
      ((LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).concaveOn (convex_Icc _ _)))
  (by fun_prop)
  ((Metric.isBounded_Icc (0 : Fin 2 → ℝ) 1).subset fun x hx ↦ scpSq_set ▸ hx.1)
  (by simp [scpSq, Sum.forall])
  (by norm_num [scpC_apply])
  ⟨scpSq_set.symm ▸ (by simp [Pi.le_def, Fin.forall_fin_two]; norm_num :
    (![1 / 2, 1] : Fin 2 → ℝ) ∈ Icc 0 1), by simp⟩
  (isMinOn_iff.2 fun x hx ↦ by
    have h : x ∈ Icc (0 : Fin 2 → ℝ) 1 := scpSq_set ▸ hx.1
    have h0 := h.2 0
    have h1 := h.2 1
    simp only [Pi.one_apply] at h0 h1
    rw [scpC_apply, scpC_apply, show (![1 / 2, 1] : Fin 2 → ℝ) 0 = 1 / 2 from rfl,
      show (![1 / 2, 1] : Fin 2 → ℝ) 1 = 1 from rfl]
    rcases min_le_iff.1 (show min (x 0) (x 1) ≤ 1 / 2 from hx.2) with h2 | h2 <;> linarith)

end SpecialConcaveProblems

/-! ### `Decomposition` -/

section Decomposition

open Topology Matrix BranchAndBound Box

/-- The data of a small Benders decomposition: `min y` for `y ≥ x`, `0 ≤ y ≤ 2`. -/
def decA : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- The matrix of `y`. -/
def decB : Matrix (Fin 2) (Fin 1) ℝ := !![-1; 1]

/-- The vertex `(1, 0)` of the dual polyhedron `{w ≥ 0, w₁ - w₀ ≥ -1}`. -/
theorem dec_vertex : ![1, 0] ∈ (bendersPolyhedron decB ![1]).extremePoints ℝ := by
  have key : ∀ w ∈ bendersPolyhedron decB ![1], 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 ≤ 1 + w 1 := by
    intro w hw
    have h := hw.2 0
    simp [decB, vecMul, dotProduct, Fin.sum_univ_two] at h
    exact ⟨hw.1 0, hw.1 1, by linarith⟩
  rw [mem_extremePoints]
  refine ⟨⟨by simp [Pi.le_def, Fin.forall_fin_two], fun i ↦ ?_⟩,
    fun u hu v hv ⟨p, q, hp, hq, hpq, h⟩ ↦ ?_⟩
  · fin_cases i
    simp [decB, vecMul, dotProduct, Fin.sum_univ_two]
  · obtain ⟨hu0, hu1, hu2⟩ := key u hu
    obtain ⟨hv0, hv1, hv2⟩ := key v hv
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    have e1 : u 1 = 0 := by nlinarith [mul_nonneg hp.le hu1, mul_nonneg hq.le hv1]
    have e2 : v 1 = 0 := by nlinarith [mul_nonneg hp.le hu1, mul_nonneg hq.le hv1]
    have e3 : u 0 = 1 := by nlinarith
    have e4 : v 0 = 1 := by nlinarith
    constructor <;> ext i <;> fin_cases i <;> simp [*]

/-- **One Benders cut**: the vertex `(1, 0)` gives the cut `x ≤ t`, violated by `(x, t) = (1, 0)`,
so a run of the decomposition algorithm of length `1` exists ([HT, Theorem VIII.4][HT]). -/
example : 1 ≤ Nat.card (BendersIndex decB ![1]) :=
  benders_length_le decA decB ![0, 2] ![1] (X := univ) (N := 1)
    (i := fun _ ↦ .inr ⟨_, dec_vertex⟩) fun k ↦ .inl ⟨(![1], 0), ⟨mem_univ _, by
      rintro _ ⟨j, hj, rfl⟩
      exact absurd hj (by simp [Subsingleton.elim j k])⟩, by
      simp [bendersCut, bendersRhs, bendersForm_apply, decA, mulVec, dotProduct,
        Fin.sum_univ_two]⟩

/-- The set of the pairs `(x, x)`, `x ∈ [0, 1]`. -/
def decΩ : Set ((Fin 1 → ℝ) × ℝ) := {z | z.1 ∈ Icc 0 1 ∧ z.2 = z.1 0}

/-- **The Pardalos–Rosen bound is attained** ([HT, Corollary VIII.1][HT]): for
`f x = -x² / 2`, `d y = y / 2` on `decΩ` the relaxed objective vanishes, so `x = 1 / 2` is one of
its minimizers. Its error `1 / 8` is the bound `σ Δf` with `σ = 1 / 4` and `Δf = 1 / 2`. -/
example : (∀ w ∈ decΩ,
      (∑ j, ((0 : Fin 1 → ℝ) j * (1 / 2) - (1 : Fin 1 → ℝ) j / 2 * (1 / 2) ^ 2) + (1 / 2) / 2) -
        (∑ j, ((0 : Fin 1 → ℝ) j * w.1 j - (1 : Fin 1 → ℝ) j / 2 * w.1 j ^ 2) + w.2 / 2) ≤
      (∑ j : Fin 1, (1 : Fin 1 → ℝ) j * (1 : Fin 1 → ℝ) j ^ 2) /
        (∑ j : Fin 1, (1 : Fin 1 → ℝ) j * (1 : Fin 1 → ℝ) j ^ 2 *
          (1 + pardalosRosenEta ((0 : Fin 1 → ℝ) j) ((1 : Fin 1 → ℝ) j) ((1 : Fin 1 → ℝ) j)) ^ 2) *
        (1 / 2)) ∧
    (∑ j : Fin 1, (1 : Fin 1 → ℝ) j * (1 : Fin 1 → ℝ) j ^ 2) /
      (∑ j : Fin 1, (1 : Fin 1 → ℝ) j * (1 : Fin 1 → ℝ) j ^ 2 *
        (1 + pardalosRosenEta ((0 : Fin 1 → ℝ) j) ((1 : Fin 1 → ℝ) j) ((1 : Fin 1 → ℝ) j)) ^ 2) =
        1 / 4 := by
  refine ⟨sub_le_mul_of_isMinOn_secant (q := 0) (lam := 1) (β := 1) (Ω := decΩ)
    (d := fun y : ℝ ↦ y / 2) (z := (fun _ ↦ 1 / 2, 1 / 2)) (δ := 1 / 2)
    (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun w hw ↦ hw.1)
    ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, rfl⟩ (isMinOn_iff.2 fun w hw ↦ ?_)
    fun u hu v hv ↦ ?_, sum_div_sum_pardalosRosenEta_eq (fun _ ↦ one_pos) (fun _ ↦ one_pos)
      fun _ ↦ by simp⟩
  · have h2 : w.2 = w.1 0 := hw.2
    simp [secant, slope_def_field, h2]
    linarith
  · have h1 := hv.1 0
    have h2 := hv.2 0
    simp at h1 h2 ⊢
    nlinarith [sq_nonneg (u 0)]

/-- **The number of cells for a given accuracy** ([HT, Corollary VIII.2][HT]): for `f x = -x² / 2`,
`d y = -y` on `decΩ` with `k = 2` cells, the minimizer `x = 1` of the interpolated problem is
optimal up to `ε Δf` with `ε = 1 / 16` and `Δf = 1 / 2`. The condition on `k` holds with
equality. -/
example := sub_le_mul_of_isMinOn_of_le_sq (q := (0 : Fin 1 → ℝ)) (lam := 1) (β := 1) (Ω := decΩ)
  (k := fun _ ↦ 2) (d := fun y : ℝ ↦ -y) (z := (1, 1)) (δ := 1 / 2) (ε := 1 / 16) (by norm_num)
  (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun w hw ↦ hw.1) ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
  (isMinOn_iff.2 fun w hw ↦ by
    have h0 := hw.1.1 0
    have h1 := hw.1.2 0
    have h2 : w.2 = w.1 0 := hw.2
    have e1 := uniformInterpolant_node (fun t : ℝ ↦ 0 * t - 1 / 2 * t ^ 2) one_pos two_ne_zero 2
    norm_num at e1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    rcases le_total (w.1 0) (1 / 2) with h | h
    · have e2 := uniformInterpolant_eq_secant (fun t : ℝ ↦ 0 * t - 1 / 2 * t ^ 2) one_pos
        two_ne_zero 0 (t := w.1 0) ⟨by simpa using h0, by norm_num; linarith⟩
      norm_num [secant, slope_def_field] at e1 e2 ⊢
      rw [e1, e2, h2]
      linarith
    · have e2 := uniformInterpolant_eq_secant (fun t : ℝ ↦ 0 * t - 1 / 2 * t ^ 2) one_pos
        two_ne_zero 1 (t := w.1 0) ⟨by norm_num; linarith, by norm_num; linarith⟩
      norm_num [secant, slope_def_field] at e1 e2 ⊢
      rw [e1, e2, h2]
      linarith)
  (fun u hu v hv ↦ by
    have h1 := hv.1 0
    have h2 := hv.2 0
    simp at h1 h2 ⊢
    nlinarith [sq_nonneg (u 0)])
  (fun j ↦ by norm_num [pardalosRosenEta])

/-- The set `{(x, y) | x ∈ [0, 1], y ∈ [0, 1], x ≤ 2 y}`. -/
def decΩ' : Set ((Fin 1 → ℝ) × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ∩ {z | z.1 0 ≤ 2 * z.2}

theorem decΩ'_isCompact : IsCompact decΩ' :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) (by fun_prop))

/-- The function `-t ^ 2`. -/
def decF : Fin 1 → ℝ → ℝ := fun _ t ↦ -t ^ 2

theorem continuous_decF (j : Fin 1) : Continuous (decF j) := by unfold decF; fun_prop

/-- `-t ^ 2` is concave. -/
theorem dec_concave (j : Fin 1) :
    ConcaveOn ℝ (Icc ((0 : Fin 1 → ℝ) j) ((1 : Fin 1 → ℝ) j)) (decF j) :=
  (even_two.convexOn_pow (𝕜 := ℝ)).neg.subset (subset_univ _) (convex_Icc _ _)

/-- **Branch and bound in the nonlinear variable only**, with bisection, for `-x² + y` on `decΩ'`:
there is a run whose points minimize the relaxed node problems; its
incumbent values converge, and a positive tolerance is reached. -/
example : ∃ x : ℕ → (Fin 1 → ℝ) × ℝ, (∀ k, x k ∈ decΩ') ∧
    Tendsto (bestValue (fun z ↦ ∑ j, decF j (z.1 j) + z.2) x) atTop
      (𝓝 (sInf ((fun z ↦ ∑ j, decF j (z.1 j) + z.2) '' decΩ'))) ∧
    ∃ k, ∃ j ≤ k, ∀ z ∈ decΩ', ∑ i, decF i ((x j).1 i) + (x j).2 ≤
      ∑ i, decF i (z.1 i) + z.2 + 1 / 100 := by
  have hab : (0 : Fin 1 → ℝ) ≤ 1 := zero_le_one
  have hfj : ∀ j, ContinuousOn (decF j) (Icc ((0 : Fin 1 → ℝ) j) ((1 : Fin 1 → ℝ) j)) :=
    fun j ↦ (continuous_decF j).continuousOn
  have hΩ : ∀ z ∈ decΩ', z.1 ∈ Icc (0 : Fin 1 → ℝ) 1 := fun z hz ↦ hz.1.1
  have hne : decΩ'.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, hab⟩, by simp⟩, by simp⟩
  have hg : BddBelow ((fun z : (Fin 1 → ℝ) × ℝ ↦ z.2) '' decΩ') :=
    ⟨0, forall_mem_image.2 fun z hz ↦ hz.1.2.1⟩
  have hbdd : BddBelow ((fun z : (Fin 1 → ℝ) × ℝ ↦ ∑ j, decF j (z.1 j) + z.2) '' decΩ') :=
    decΩ'_isCompact.bddBelow_image ((continuous_finsetSum _ fun j _ ↦ (continuous_decF j).comp
      ((continuous_apply j).comp continuous_fst)).add continuous_snd).continuousOn
  obtain ⟨P, sel, x, hrun, hx⟩ := exists_isRun_falkSoland_partialBoxBound (g := fun y : ℝ ↦ y)
    hab dec_concave hfj hΩ hne hg fun B hB ↦
      exists_isMinOn_falkSolandRelax_of_isCompact decΩ'_isCompact continuous_id decF B hB
  obtain ⟨ω, hω, hR⟩ := exists_isBoxRelaxation_falkSolandRelax dec_concave hfj
  have hlim := tendsto_incumbent_partialBoxBound (g := fun y : ℝ ↦ y) hrun hx hR hω hab hΩ
    (continuousOn_sum_apply hfj) hg (isGLB_csInf (hne.image _) hbdd)
  obtain ⟨k, -, h⟩ := exists_incumbent_sub_bound_le_partialBoxBound (g := fun y : ℝ ↦ y) hrun hx
    hR hω hab hΩ (continuousOn_sum_apply hfj) hg (ε := 1 / 100) (by norm_num)
  exact ⟨x, fun k ↦ (hrun.point_mem k).2, hlim, k, h⟩

/-- **The method with the ω-subdivision** ([HT, Algorithm VIII.2 and Theorem VIII.2][HT]) for
`-x² + y` on `decΩ'`: a run exists, and every cluster point of the evaluated incumbent points is
optimal. -/
example : ∃ x : ℕ → (Fin 1 → ℝ) × ℝ, (∀ k, x k ∈ decΩ') ∧
    (∀ (y : ℕ → (Fin 1 → ℝ) × ℝ) z, (∀ k, y k ∈ decΩ') →
      (∀ k, ∑ j, decF j ((y k).1 j) + (y k).2 ≤
        bestValue (fun z ↦ ∑ j, decF j (z.1 j) + z.2) x k) → MapClusterPt z atTop y →
      IsMinOn (fun z ↦ ∑ j, decF j (z.1 j) + z.2) decΩ' z) ∧
    ∃ k, ∃ j ≤ k, ∀ z ∈ decΩ', ∑ i, decF i ((x j).1 i) + (x j).2 ≤
      ∑ i, decF i (z.1 i) + z.2 + 1 / 100 := by
  have hab : (0 : Fin 1 → ℝ) ≤ 1 := zero_le_one
  have hfj : ∀ j, ContinuousOn (decF j) (Icc ((0 : Fin 1 → ℝ) j) ((1 : Fin 1 → ℝ) j)) :=
    fun j ↦ (continuous_decF j).continuousOn
  have hΩ : ∀ z ∈ decΩ', z.1 ∈ Icc (0 : Fin 1 → ℝ) 1 := fun z hz ↦ hz.1.1
  have hne : decΩ'.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, hab⟩, by simp⟩, by simp⟩
  have hg : BddBelow ((fun z : (Fin 1 → ℝ) × ℝ ↦ z.2) '' decΩ') :=
    ⟨0, forall_mem_image.2 fun z hz ↦ hz.1.2.1⟩
  obtain ⟨pt, rule, hr⟩ := exists_isPartialFalkSolandRule (g := fun y : ℝ ↦ y) (f := decF) hne
    fun B hB ↦ exists_isMinOn_falkSolandRelax_of_isCompact decΩ'_isCompact continuous_id decF B hB
  obtain ⟨P, sel, hrun⟩ := isRun_partialFalkSoland hab dec_concave hfj hΩ hne hg hr
  obtain ⟨k, -, h⟩ := exists_incumbent_sub_bound_le_partialFalkSoland hrun (fun _ ↦ le_rfl) hab
    dec_concave hfj hΩ hg hr (ε := 1 / 100) (by norm_num)
  exact ⟨_, fun k ↦ (hrun.point_mem k).2, fun y z hy hyz hz ↦
    (isMinOn_of_mapClusterPt_partialFalkSoland (g := fun y : ℝ ↦ y) hrun (fun _ ↦ le_rfl) hab
      dec_concave hfj hΩ decΩ'_isCompact.isClosed hg
      (continuous_id.lowerSemicontinuous.lowerSemicontinuousOn _) hr hy hyz hz).2, k, h⟩

end Decomposition

/-! ### Self-concordant functions -/

section SelfConcordant

open Topology Real
open scoped InnerProductSpace

/-- `x - log x` on `(0, ∞)`, standard self-concordant with minimizer `1`. -/
theorem selfConcordant_sub_log : IsSelfConcordantOn (Ioi (0 : ℝ)) 1
    (fun x ↦ -log x + (⟪(1 : ℝ), x⟫_ℝ + 0))
    (fun x ↦ -x⁻¹ + 1) (fun x ↦ (x⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ)
    (fderiv ℝ fun x : ℝ ↦ (x⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ) :=
  isSelfConcordantOn_neg_log.add_inner 1 0

/-- [Nesterov, Theorem 5.1.13][Nesterov] at `x = 1/2`, where the decrement is `1/2 < 1`: a minimizer
of `x - log x` exists. -/
example : ∃ z ∈ Ioi (0 : ℝ), IsMinOn (fun x ↦ -log x + (⟪(1 : ℝ), x⟫_ℝ + 0)) (Ioi 0) z := by
  refine selfConcordant_sub_log.exists_isMinOn (x := 1 / 2) (p := -1 / 4) (μ := 4) (by norm_num)
    (by norm_num) (fun v ↦ ?_) (by norm_num) ?_
  · simp
    norm_num
    nlinarith [sq_nonneg v]
  · have : localNorm (((1 / 2 : ℝ)⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ) (-1 / 4) = 1 / 2 := by
      rw [localNorm, show ⟪(((1 / 2 : ℝ)⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ) (-1 / 4),
        (-1 / 4 : ℝ)⟫_ℝ = (1 / 2) ^ 2 by simp; norm_num, sqrt_sq (by norm_num)]
    rw [this]
    norm_num

/-- **The damped Newton method** for `x - log x` from `x₀ = 1/10`, with the threshold `β = 1/4`:
a run exists, and it converges at the rate of `newton_complexity`. -/
example : ∃ x : ℕ → ℝ, x 0 = 1 / 10 ∧ ∃ k₀ : ℕ, ∀ j, 0 < x (k₀ + j) ∧ ∀ y, 0 < y →
    (-log (x (k₀ + j)) + x (k₀ + j)) - (-log y + y) ≤ (1 / 2) ^ 2 ^ (j + 1) / 4 := by
  obtain ⟨x, p, h0, -, hrun⟩ := selfConcordant_sub_log.exists_isScaledNewtonRun (x₀ := 1 / 10)
    (μ := 100) (ρ := fun l ↦ l) (by norm_num) (by norm_num) (fun v ↦ by
      simp
      norm_num
      nlinarith [sq_nonneg v]) fun l hl ↦ ⟨hl, by linarith⟩
  obtain ⟨k₀, -, h⟩ := selfConcordant_sub_log.newton_complexity (β := 1 / 4) (fs := 1) one_pos
    (by rw [h0]; norm_num) hrun (by norm_num) (by norm_num) (fun k ↦ .inl (one_mul _).symm)
    fun y (hy : 0 < y) ↦ by
      have := log_le_sub_one_of_pos hy
      simp
      linarith
  refine ⟨x, h0, k₀, fun j ↦ ⟨(h j).1, fun y hy ↦ ?_⟩⟩
  have := (h j).2 y hy
  norm_num at this ⊢
  linarith

/-- [Nesterov, Example 5.1.1 (6)][Nesterov] for `x² + sin x`: `μ = 1`, `|f'''| ≤ 1`, so the constant
is `1/2`. -/
example : IsSelfConcordantOn univ (1 / (2 * √1 ^ 3)) (fun x : ℝ ↦ x ^ 2 + sin x)
    (fun x ↦ 2 * x + cos x) (fun x ↦ (2 - sin x) • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ (ContinuousLinearMap.toSpanSingleton ℝ (-cos x)).smulRight
      (ContinuousLinearMap.id ℝ ℝ)) := by
  refine isSelfConcordantOn_of_strongly_convex one_pos (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x u ↦ ?_) fun x ↦ ?_
  · have h := (hasDerivAt_pow 2 x).add (hasDerivAt_sin x)
    exact hasGradientAt_iff_hasFDerivAt.2 (h.hasFDerivAt.congr_fderiv (by ext; simp))
  · have h := ((hasDerivAt_id x).const_mul 2).add (hasDerivAt_cos x)
    exact h.hasFDerivAt.congr_fderiv (by ext; simp; ring)
  · have h := (hasDerivAt_sin x).const_sub 2
    exact h.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)
  · have := sin_le_one x
    simp
    nlinarith [sq_nonneg u]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    change ‖(u • (-cos x)) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 * ‖u‖
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_smul, norm_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_cos_le_one x) (norm_nonneg u)

/-- One step of **the intermediate Newton method** (variant C) for `x - log x` at `x = 1/2`, where
`λ = 1/2`, `p = -1/4` and `ξ = 1/6`: the numeric condition of [Nesterov, Theorem 5.2.2][Nesterov]
holds, and the new point `5/7`, with `q = 5/7 * (5/7 - 1)`, has a decrement of at most `1/2`. -/
example : localNorm (((5 / 7 : ℝ)⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ) (-10 / 49) ≤ 1 / 2 := by
  have hl : localNorm (((1 / 2 : ℝ)⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ) (-1 / 4) = 1 / 2 := by
    rw [localNorm, show ⟪(((1 / 2 : ℝ)⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ) (-1 / 4),
      (-1 / 4 : ℝ)⟫_ℝ = (1 / 2) ^ 2 by simp; norm_num, sqrt_sq (by norm_num)]
  have e : (1 / 2 : ℝ) - (1 + 1 / 6 : ℝ)⁻¹ • (-1 / 4 : ℝ) = 5 / 7 := by norm_num
  have h := selfConcordant_sub_log.intermediateNewton_decrement_le' (x := 1 / 2) (p := -1 / 4)
    (q := -10 / 49) (ξ := 1 / 6) (by norm_num) (by norm_num) (by rw [hl]; norm_num)
    (by rw [hl]; norm_num) (by rw [e]; norm_num)
  rw [e, hl] at h
  exact h.trans (by norm_num)

/-- [Nesterov, Theorem 5.1.4][Nesterov] with `M = 1`: `-log (2 - (x - log x))` is self-concordant on
the level set `x - log x < 2`, with the constant `√(1 + (2 - 1)) = √2`. -/
example : ∃ f' A T, IsSelfConcordantOn {x : ℝ | 0 < x ∧ -log x + x < 2} (√2)
    (fun x ↦ -log (2 - (-log x + x))) f' A T := by
  have h := selfConcordant_sub_log.neg_log_sub_of_le (β := 2) (fs := 1) (fun y (hy : 0 < y) ↦ by
    have := log_le_sub_one_of_pos hy
    simp
    linarith) (by norm_num)
  have e1 : √(1 + 1 ^ 2 * (2 - 1)) = √2 := by norm_num
  have e2 : ∀ x : ℝ, ⟪(1 : ℝ), x⟫_ℝ + 0 = x := fun x ↦ by simp
  simp only [e1, e2] at h
  exact ⟨_, _, _, h⟩

/-- **The path-following scheme** for the minimization of `x` over `[0, 1]` with the logarithmic
barrier `-log x - log (1 - x)`, a polyhedral barrier with the parameter `2`: all iterates are in
`(0, 1)`, and they tend to `0`. -/
example : ∃ x : ℕ → ℝ, (∀ N, x N ∈ Ioo (0 : ℝ) 1) ∧ ∀ ε > 0, ∀ᶠ N in atTop, x N ≤ ε := by
  have hF := isSelfConcordantBarrier_polyhedron ![(-1 : ℝ), 1] ![0, 1]
  have hD : {x : ℝ | ∀ i, ⟪![(-1 : ℝ), 1] i, x⟫_ℝ < ![(0 : ℝ), 1] i} = Ioo 0 1 := by
    ext x
    simp [Fin.forall_fin_two]
  rw [hD] at hF
  obtain ⟨t, x, p, q, -, -, hx, h⟩ := hF.exists_pathFollowing (c := (1 : ℝ)) (by simp)
    (Metric.isBounded_Ioo 0 1) one_ne_zero
  have aux : ∀ {P : ℕ → Prop} (B : ℝ), (∀ N : ℕ, 1 ≤ N → B ≤ N → P N) → ∀ᶠ N in atTop, P N :=
    fun B hB ↦ by
      filter_upwards [eventually_ge_atTop 1,
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B] with N h1 h2 using hB N h1 h2
  exact ⟨x, hx, fun ε hε ↦
    (aux _ (h ε hε)).mono fun N hN ↦ by simpa using hN 0 (by simp [closure_Ioo])⟩

end SelfConcordant

section NewtonCG

open scoped InnerProductSpace Topology
open InnerProductSpace (rankOne)

/-- **A Steihaug step with the residual test**, computed in exact arithmetic: for
`B = [[2, 1], [1, 2]]`, `g = (-1, 0)`, `Δ = 1`, `ε = 1/10` the conjugate gradient method makes the
two steps `(1/2, 0)`, `(2/3, -1/3)` and returns the Newton step. -/
example : IsSteihaugStep lcgA !₂[-1, 0] 1 (1 / 10) !₂[2 / 3, -1 / 3] := by
  have hg : -!₂[(-1 : ℝ), 0] = !₂[1, 0] := by ext i; fin_cases i <;> simp
  have hn : ∀ v : EuclideanSpace ℝ (Fin 2), ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 → a ≤ ‖v‖ :=
    fun v a _ h ↦ le_of_sq_le_sq (by rwa [norm_sq_euclidean_two]) (norm_nonneg _)
  have hn' : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ^ 2 + v 1 ^ 2 < 1 → ‖v‖ < 1 := fun v h ↦
    lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [norm_sq_euclidean_two, one_pow])
  refine .inr ⟨⟨fun h ↦ ?_, hn _ _ (by norm_num) (by norm_num)⟩, lcgX, lcgR, lcgP, 1, ?_, rfl,
    fun i hi ↦ ?_, .inr ⟨?_, hn' _ (by norm_num [lcgX]), .inl rfl, rfl⟩⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  · rw [hg]; exact isCGRun_lcg
  · obtain rfl : i = 0 := by omega
    refine ⟨?_, hn' _ (by norm_num [lcgX]), fun h ↦ ?_, hn _ _ (by norm_num) (by norm_num [lcgR])⟩
    · rw [inner_lcgA]; norm_num [lcgP]
    · simpa [lcgR] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  · rw [inner_lcgA]; norm_num [lcgP]

/-- **A Steihaug step with negative curvature**: for `B = -1`, `g = 1`, `Δ = 2` on `ℝ` the step goes
to the boundary point `-2`. -/
example : IsSteihaugStep (-ContinuousLinearMap.id ℝ ℝ) 1 2 (1 / 2) (-2) := by
  refine .inr ⟨⟨one_ne_zero, by norm_num⟩, _, _, _, 0,
    isCGRun_cgState (-ContinuousLinearMap.id ℝ ℝ) (-1) 0, rfl, fun i hi ↦ by omega,
    .inl ⟨.inl ?_, by norm_num, ⟨2, ?_⟩, fun σ hσ h ↦ ?_⟩⟩
  · simp [cgState]
  · simp [cgState]
  · have : σ = 2 := by simpa [cgState, abs_of_nonneg hσ] using h
    simp [cgState, this]

/-- The indefinite Hessian `diag (1, -1)`. -/
noncomputable def ncgB : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ _ - (2 : ℝ) • rankOne ℝ !₂[0, 1] !₂[0, 1]

theorem ncgB_apply (z : EuclideanSpace ℝ (Fin 2)) : ncgB z = !₂[z 0, -z 1] := by
  ext i
  fin_cases i <;> simp [ncgB, inner_euclidean_two]
  ring

/-- The conjugate gradient method for `B = diag (1, -1)`, `g = (2, 1)`: the first curvature is
positive, the second one is negative. -/
theorem ncgB_run : ∃ z r d : ℕ → EuclideanSpace ℝ (Fin 2), IsCGRun ncgB (-!₂[2, 1]) z r d ∧
    z 0 = 0 ∧ d 0 = !₂[-2, -1] ∧ z 1 = !₂[-10 / 3, -5 / 3] ∧ r 1 = !₂[-4 / 3, 8 / 3] ∧
    d 1 = !₂[-20 / 9, -40 / 9] := by
  have h := isCGRun_cgState ncgB (-!₂[2, 1]) 0
  set z := fun k ↦ (cgState ncgB (-!₂[2, 1]) 0 k).1
  set r := fun k ↦ (cgState ncgB (-!₂[2, 1]) 0 k).2.1
  set d := fun k ↦ (cgState ncgB (-!₂[2, 1]) 0 k).2.2
  have hz : z 0 = 0 := rfl
  have hr : r 0 = !₂[2, 1] := by rw [h.r_zero, hz, map_zero, zero_sub, neg_neg]
  have hd : d 0 = !₂[-2, -1] := by rw [h.p_zero, hr]; ext i; fin_cases i <;> simp
  have hα : ‖r 0‖ ^ 2 / ⟪ncgB (d 0), d 0⟫_ℝ = 5 / 3 := by
    rw [hr, hd, ncgB_apply, inner_euclidean_two, norm_sq_euclidean_two]; norm_num
  have hz1 : z 1 = !₂[-10 / 3, -5 / 3] := by
    rw [h.x_succ, hα, hz, hd]; ext i; fin_cases i <;> norm_num
  have hr1 : r 1 = !₂[-4 / 3, 8 / 3] := by
    rw [h.r_succ, hα, hr, hd, ncgB_apply]; ext i; fin_cases i <;> norm_num
  have hd1 : d 1 = !₂[-20 / 9, -40 / 9] := by
    rw [h.p_succ, hr1, hr, hd, norm_sq_euclidean_two, norm_sq_euclidean_two]
    ext i; fin_cases i <;> norm_num
  exact ⟨z, r, d, h, hz, hd, hz1, hr1, hd1⟩

/-- **A Newton–CG direction with negative curvature after one step**: the method returns the first
iterate. -/
example : IsNewtonCGDirection ncgB !₂[2, 1] (1 / 2) !₂[-10 / 3, -5 / 3] := by
  obtain ⟨z, r, d, h, hz, hd, hz1, hr1, hd1⟩ := ncgB_run
  refine ⟨z, r, d, 1, h, hz, fun i hi ↦ ?_, .inl ⟨?_, by simp [hz1]⟩⟩
  · obtain rfl : i = 0 := by omega
    refine ⟨?_, fun h0 ↦ ?_, ?_⟩
    · rw [hd, ncgB_apply, inner_euclidean_two]; norm_num
    · rw [zero_add, hr1] at h0
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    · rw [zero_add, hr1]
      exact le_of_sq_le_sq (by rw [norm_sq_euclidean_two]; norm_num) (norm_nonneg _)
  · rw [hd1, ncgB_apply, inner_euclidean_two]; norm_num

/-- **A Steihaug step with negative curvature after one step**: for the radius `√50` the step is the
boundary point `z₁ + 3/4 d₁ = (-5, -5)`. -/
example : IsSteihaugStep ncgB !₂[2, 1] √50 (1 / 2) !₂[-5, -5] := by
  obtain ⟨z, r, d, h, hz, hd, hz1, hr1, hd1⟩ := ncgB_run
  have hn : ∀ v : EuclideanSpace ℝ (Fin 2), 1 / 4 ≤ v 0 ^ 2 + v 1 ^ 2 → 1 / 2 ≤ ‖v‖ := fun v h ↦
    le_of_sq_le_sq (by rw [norm_sq_euclidean_two]; linarith) (norm_nonneg _)
  have hp : !₂[(-5 : ℝ), -5] = z 1 + (3 / 4 : ℝ) • d 1 := by
    rw [hz1, hd1]; ext i; fin_cases i <;> norm_num
  have hpn : ‖!₂[(-5 : ℝ), -5]‖ = √50 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euclidean_two]; norm_num
  refine .inr ⟨⟨fun h0 ↦ ?_, hn _ (by norm_num)⟩, z, r, d, 1, h, hz, fun i hi ↦ ?_,
    .inl ⟨.inl ?_, hpn, ⟨3 / 4, hp⟩, fun σ hσ hσn ↦ ?_⟩⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  · obtain rfl : i = 0 := by omega
    rw [zero_add, hr1, hz1]
    refine ⟨?_, ?_, fun h0 ↦ ?_, hn _ (by norm_num)⟩
    · rw [hd, ncgB_apply, inner_euclidean_two]; norm_num
    · refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
      rw [Real.sq_sqrt (by norm_num), norm_sq_euclidean_two]; norm_num
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  · rw [hd1, ncgB_apply, inner_euclidean_two]; norm_num
  · -- the only point with `σ ≥ 0` on the boundary
    have hd0 : d 1 ≠ 0 := fun h0 ↦ by
      rw [hd1] at h0
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    have hs := (strictMonoOn_norm_add_smul (z := z 1) hd0
      (by rw [hz1, hd1, inner_euclidean_two]; norm_num)).injOn hσ
      (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      (show ‖z 1 + σ • d 1‖ = ‖z 1 + (3 / 4 : ℝ) • d 1‖ by rw [hσn, ← hp, hpn])
    rw [hp, hs]

/-- **A Steihaug step that leaves the trust region with positive curvature**: for `B = 1`, `g = 1`,
`Δ = 1/2` on `ℝ` the first iterate is `-1`, and the step is `-1/2`. -/
example : IsSteihaugStep (ContinuousLinearMap.id ℝ ℝ) 1 (1 / 2) (1 / 2) (-1 / 2) := by
  refine .inr ⟨⟨one_ne_zero, by norm_num⟩, _, _, _, 0,
    isCGRun_cgState (ContinuousLinearMap.id ℝ ℝ) (-1) 0, rfl, fun i hi ↦ by omega,
    .inl ⟨.inr ?_, by norm_num [abs_of_neg], ⟨1 / 2, ?_⟩, fun σ hσ h ↦ ?_⟩⟩
  · norm_num [cgState]
  · norm_num [cgState]
  · have : σ = 1 / 2 := by simpa [cgState, abs_of_nonneg hσ] using h
    norm_num [cgState, this]

/-- The Hessian of `y² / 2 - cos y / 2`. -/
noncomputable def ncgH (y : ℝ) : ℝ →L[ℝ] ℝ := (1 + Real.cos y / 2) • ContinuousLinearMap.id ℝ ℝ

theorem ncgH_isSymmetric (y : ℝ) : (ncgH y : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun u v ↦ by
  simp [ncgH]; ring

theorem hasDerivAt_ncg (y : ℝ) :
    HasDerivAt (fun y ↦ y + Real.sin y / 2) (1 + Real.cos y / 2) y :=
  (hasDerivAt_id y).add ((Real.hasDerivAt_sin y).div_const 2)

theorem hasFDerivAt_ncg (y : ℝ) : HasFDerivAt (fun y ↦ y + Real.sin y / 2) (ncgH y) y := by
  have := (hasDerivAt_ncg y).hasFDerivAt
  convert this using 1
  ext; simp [ncgH]

theorem hasGradientAt_ncg (y : ℝ) :
    HasGradientAt (fun y ↦ y ^ 2 / 2 - Real.cos y / 2) (y + Real.sin y / 2) y := by
  have h : HasDerivAt (fun y ↦ y ^ 2 / 2 - Real.cos y / 2) (y + Real.sin y / 2) y := by
    have := ((hasDerivAt_pow 2 y).div_const 2).sub ((Real.hasDerivAt_cos y).div_const 2)
    convert this using 1
    simp; ring
  simpa using h.hasGradientAt'

theorem abs_ncg_ge (y : ℝ) : |y| ≤ 2 * |y + Real.sin y / 2| := by
  have h1 := Real.abs_sin_le_abs (x := y)
  have h2 : |y| ≤ |y + Real.sin y / 2| + |Real.sin y / 2| := by
    simpa using abs_sub (y + Real.sin y / 2) (Real.sin y / 2)
  rw [abs_div, abs_two] at h2
  linarith

/-- **The trust-region Newton–CG method** for the nonquadratic function `f y = y² / 2 - cos y / 2`
with the tolerances `ε = min 1 |f'| · |f'|`: from every starting point there is a run,
`f' (x k) → 0` by the global theorem, so `x k → 0`, and the convergence is quadratic by the local
theorem. -/
example (x₀ : ℝ) : ∃ (x p : ℕ → ℝ) (Δ : ℕ → ℝ), x 0 = x₀ ∧
    IsTrustRegionRun (fun y ↦ y ^ 2 / 2 - Real.cos y / 2) (fun y ↦ y + Real.sin y / 2)
      (fun k ↦ ncgH (x k)) 2 (1 / 8) x p Δ ∧ ConvergesQQuadratically x 0 := by
  set f' : ℝ → ℝ := fun y ↦ y + Real.sin y / 2 with hf'
  obtain ⟨x, p, Δ, h0, -, hrun, hp⟩ := exists_isTrustRegionRun_isSteihaugStep
    (fun y ↦ y ^ 2 / 2 - Real.cos y / 2) f' ncgH_isSymmetric (fun y ↦ min 1 ‖f' y‖ * ‖f' y‖)
    (1 / 8) x₀ (Δ₀ := 1) (Δmax := 2) one_pos one_lt_two
  have hHn : ∀ y, ‖ncgH y‖ ≤ 3 / 2 := fun y ↦ by
    rw [ncgH, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.cos_le_one y, Real.neg_one_le_cos y]
  have hL : ∀ y z, ‖f' y - f' z‖ ≤ 3 / 2 * ‖y - z‖ := fun y z ↦
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ ↦ (hasFDerivAt_ncg y).hasFDerivWithinAt) (fun y _ ↦ hHn y) (mem_univ z) (mem_univ y)
  have hglob : Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) :=
    hrun.tendsto_gradient_of_isSteihaugStep (by norm_num) (by norm_num) (β := 3 / 2)
      (fun k ↦ hHn _) (fun k ↦ ncgH_isSymmetric _)
      ⟨-1 / 2, by rintro _ ⟨y, -, rfl⟩; nlinarith [Real.cos_le_one y, sq_nonneg y]⟩ one_pos
      (fun y _ ↦ hasGradientAt_ncg y) (fun y _ z _ ↦ hL y z) hp
      fun k ↦ mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  have hlim : Tendsto x atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ abs_ncg_ge (x k)) ?_
    simpa using hglob.norm.const_mul 2
  refine ⟨x, p, Δ, h0, hrun, hrun.convergesQQuadratically_of_isSteihaugStep (H := ncgH) (ρ := 1)
    (L := 1 / 2) (C := 1) (μ := 1) (by norm_num) (.of_forall hasGradientAt_ncg) one_pos
    (fun y _ ↦ hasFDerivAt_ncg y) (fun y _ ↦ ?_) (by simp [hf']) one_pos (fun z ↦ ?_) hlim
    (.of_forall fun k ↦ rfl) (.of_forall hp) (.of_forall fun k ↦ ?_)⟩
  · have e : ncgH y - ncgH 0 = ((Real.cos y - 1) / 2) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [ncgH]; ring
    have h1 := Real.abs_cos_sub_cos_le y 0
    rw [Real.cos_zero] at h1
    rw [e, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_div, abs_two,
      Real.norm_eq_abs]
    linarith
  · simp [ncgH]; nlinarith [sq_nonneg z]
  · rw [one_mul, sq]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)

/-- **The line search Newton–CG method** for `f y = y² / 2` from `x 0 = 1` with the step length
`1/2`, which satisfies the Wolfe conditions for `c₁ = 1/4`, `c₂ = 3/4`: `x k = 2⁻ᵏ`. -/
example : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
  refine tendsto_gradient_of_isNewtonCGDirection_of_le (f := fun y ↦ y ^ 2 / 2)
    (f' := fun y : ℝ ↦ y) (B := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (x := fun k ↦ (1 / 2 : ℝ) ^ k)
    (p := fun k ↦ -(1 / 2 : ℝ) ^ k) (α := fun _ ↦ 1 / 2) (ε := fun _ ↦ 1 / 10) (c₁ := 1 / 4)
    (c₂ := 3 / 4) (L := 1) (m := 1) (M := 1) (fun k ↦ ?_) (fun _ ↦ by norm_num)
    (fun _ u v ↦ rfl) one_pos (fun k v ↦ ?_) (fun k v ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) (by norm_num)
    (by norm_num) (fun y z _ _ ↦ by simp) ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  · simp only [smul_eq_mul]; ring
  · simp [sq]
  · simp [sq]
  · have h0 : ((1 / 2 : ℝ) ^ k) ≠ 0 := by positivity
    refine ⟨_, _, _, 0, isCGRun_cgState _ _ 0, rfl, fun i hi ↦ by omega, .inr ⟨?_, .inl ?_, ?_⟩⟩
    · simp only [cgState]
      simp
    · simp only [cgState]
      simp
    · simp only [cgState]
      simp
  · have h0 : 0 < ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
    constructor
    · simp only [ArmijoCondition, smul_eq_mul, inner_real]
      nlinarith
    · simp only [smul_eq_mul, inner_real]
      nlinarith

end NewtonCG

section LimitedMemoryBFGS

open scoped InnerProductSpace Topology

/-- **The two-loop recursion**, computed in exact arithmetic for two pairs on `ℝ²` with
`⟪y, s⟫ > 0`: the newest pair is `s = (0, 1)`, `y = (1, 2)`, the older one `s = (1, 0)`,
`y = (2, 1)`, and `H₀ = 1`. The two pairs belong to the matrix `[[2, 1], [1, 2]]`. -/
example : lbfgsTwoLoop (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    [(!₂[0, 1], !₂[1, 2]), (!₂[1, 0], !₂[2, 1])] !₂[1, 0] = !₂[3 / 4, -3 / 8] := by
  ext i
  fin_cases i <;> simp only [lbfgsTwoLoop, inner_euclidean_two] <;> norm_num

/-- **The L-BFGS method** for `x²` on `ℝ` with memory `1`, the scaling (7.20) from `H₀ 0 = 1`, the
Wolfe steps `1/4, 1/2, 1/2, …` and the iterates `2⁻ᵏ`. -/
theorem isLBFGSRun_sq : IsLBFGSRun (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) (1 / 4) (1 / 2) 1
    (fun k ↦ if k = 0 then (1 : ℝ) • 1 else (1 / 2 : ℝ) • 1)
    (lbfgsPairs (fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ 2 * (1 / 2 : ℝ) ^ k) 1)
    (fun k ↦ (1 / 2 : ℝ) ^ k) bfgsα := by
  -- the directions are those of the BFGS run above
  have hd : ∀ k, -lbfgsInv (if k = 0 then (1 : ℝ) • (1 : ℝ →L[ℝ] ℝ) else (1 / 2 : ℝ) • 1)
      (lbfgsPairs (fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ 2 * (1 / 2 : ℝ) ^ k) 1 k)
      (2 * (1 / 2 : ℝ) ^ k) = bfgsP k := by
    intro k
    rcases k with _ | k
    · simp [lbfgsPairs, lbfgsInv, bfgsP]
    · have h0 : (1 / 2 : ℝ) ^ k ≠ 0 := by positivity
      have e : lbfgsPairs (fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ 2 * (1 / 2 : ℝ) ^ k) 1 (k + 1) =
          [(-(1 / 2 : ℝ) ^ (k + 1), 2 * -(1 / 2 : ℝ) ^ (k + 1))] := by
        simp [lbfgsPairs]
        constructor <;> ring
      have h1 : (1 / 2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      rw [e, lbfgsInv, bfgsInvUpdate_apply]
      simp only [lbfgsInv, inner_real, bfgsP, smul_eq_mul]
      set t := (1 / 2 : ℝ) ^ (k + 1)
      have e1 : 2 * t - -t * (2 * t) / (2 * -t * -t) * (2 * -t) = 0 := by field_simp; ring
      rw [e1, map_zero]
      field_simp
      ring
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ length_lbfgsPairs_le _ _ _ _,
    fun k q hq ↦ exists_of_mem_lbfgsPairs hq⟩
  · rw [hd k]; exact bfgsRun_x k
  · rcases k with _ | k <;> norm_num [bfgsα]
  · rw [hd k]; exact bfgsRun_wolfe k

/-- **R-linear convergence of L-BFGS** for this run, `m = M = 2`. -/
example := isLBFGSRun_sq.convergesRLinearly_of_scaling (m := 2) (M := 2) (γ₀ := 1)
    sq_hasGradientAt two_pos le_rfl
    ⟨by simpa only [mem_univ, true_and] using
        (even_two.convexOn_pow (𝕜 := ℝ)).convex_le (((1 / 2 : ℝ) ^ 0) ^ 2),
      fun a _ b _ s t hs ht hst ↦ sq_strongConvex.2 (mem_univ a) (mem_univ b) hs ht hst⟩
    (fun y z _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, inner_real]; nlinarith) one_pos (by simp)
    (fun k _ ↦ by
      have h1 : (1 / 2 : ℝ) ^ k ≠ 0 := by positivity
      simp only [inner_real, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      congr 1
      rw [pow_succ]
      field_simp) (by norm_num) (by norm_num)

/-- **R-linear convergence under Liu and Nocedal's hypotheses** for the same run, with the second
derivative `2` and the bounds `1 / 2 ≤ H₀ k ≤ 1`. -/
example := isLBFGSRun_sq.convergesRLinearly_of_hessian (G := fun _ ↦ (2 : ℝ) • 1) (m := 2) (M := 2)
    (a := 1 / 2) (b := 1) sq_hasGradientAt
    (by simpa only [mem_univ, true_and] using
        (even_two.convexOn_pow (𝕜 := ℝ)).convex_le (((1 / 2 : ℝ) ^ 0) ^ 2))
    (fun y _ ↦ (((1 : ℝ →L[ℝ] ℝ).hasFDerivAt (x := y)).const_smul (2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp))
    (fun y _ u v ↦ by simp [mul_comm, mul_left_comm])
    (fun y _ z ↦ by simp [sq_abs]; nlinarith)
    (fun y _ z ↦ by simp [sq_abs]; nlinarith)
    (by norm_num) one_pos two_pos le_rfl
    (fun k _ ↦ by
      rcases eq_or_ne k 0 with rfl | hk
      · refine ⟨fun u v ↦ by simp [mul_comm], fun z ↦ ?_⟩
        have e : ⟪((1 : ℝ) • 1 : ℝ →L[ℝ] ℝ) z, z⟫_ℝ = z ^ 2 := by simp [sq]
        simp only [ite_true, e, Real.norm_eq_abs, sq_abs]
        exact ⟨by nlinarith [sq_nonneg z], by linarith⟩
      · refine ⟨fun u v ↦ by simp [hk, mul_comm, mul_left_comm], fun z ↦ ?_⟩
        have e : ⟪((1 / 2 : ℝ) • 1 : ℝ →L[ℝ] ℝ) z, z⟫_ℝ = 1 / 2 * z ^ 2 := by
          simp; ring
        simp only [hk, ite_false, e, Real.norm_eq_abs, sq_abs]
        exact ⟨le_rfl, by nlinarith [sq_nonneg z]⟩)
    (by norm_num) (by norm_num)

/-- **An L-BFGS run on `ℝ²`** for `x₁² + 2 x₂²` with memory `2`, the scaling (7.20) and Wolfe steps
exists from every point and converges R-linearly to the minimizer (`m = 2`, `L = 4`). -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) : ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (r : ℝ),
    x 0 = x₀ ∧ ConvergesRLinearly r x 0 := by
  obtain ⟨H₀, x, α, h0, -, hH0, hH, h⟩ := exists_isLBFGSRun_scaling (c₁ := 1 / 4) (c₂ := 1 / 2)
    qf_hasGradientAt ⟨0, by rintro _ ⟨y, rfl⟩; simp only [qf]; positivity⟩ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 1 one_pos x₀
  obtain ⟨xs, h1, h2, -, h3⟩ := h.convergesRLinearly_of_lipschitz (m := 2) (L := 4)
    qf_hasGradientAt two_pos (by norm_num) qf_strongConvex qf'_lipschitz one_pos hH0
    (fun k _ ↦ hH k) (by norm_num) (by norm_num)
  have h4 : IsMinOn qf univ 0 := fun y _ ↦ by
    change qf 0 ≤ qf y
    simp only [qf, PiLp.zero_apply]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  exact ⟨x, _, h0, h2 0 h4 ▸ h3⟩

/-- The steps `(1, 0)`, `(0, 1)`, …. -/
noncomputable def lbS (k : ℕ) : EuclideanSpace ℝ (Fin 2) := if k = 0 then !₂[1, 0] else !₂[0, 1]

/-- The changes of gradients `(2, 1)`, `(1, 2)`, … for the matrix `[[2, 1], [1, 2]]`. -/
noncomputable def lbY (k : ℕ) : EuclideanSpace ℝ (Fin 2) := if k = 0 then !₂[2, 1] else !₂[1, 2]

/-- The BFGS matrices from `B 0 = 1` with these pairs. -/
noncomputable def lbB : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => bfgsUpdate (lbB k) (lbS k) (lbY k)

/-- **The compact representation** for two BFGS updates of the identity on `ℝ²`. -/
example (z : EuclideanSpace ℝ (Fin 2)) :=
  bfgs_apply_eq_compact (n := 2) (B := lbB) (s := lbS) (y := lbY) isSymmetric_id
    inner_id_self_pos (fun _ _ ↦ rfl) (fun k _ ↦ by
      rcases k with _ | k <;> norm_num [lbS, lbY, inner_euclidean_two]) z

end LimitedMemoryBFGS

section AcceleratedCubicNewton

open scoped InnerProductSpace Topology

/-- The uniform convexity of `‖·‖³ / 3`, for `x = 1`, `y = -1` on `ℝ`: `1 - 6 + 4 ≤ 1`. -/
example := norm_pow_three_add_le (1 : ℝ) (-1)

/-- `x |x|` has the derivative `2 |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x * |x|) (2 * |x|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hasDerivAt_iff_tendsto_slope]
    have h : Tendsto (fun x : ℝ ↦ |x|) (𝓝[≠] 0) (𝓝 (2 * |0|)) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine h.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    have hy' : y ≠ 0 := hy
    simp [slope_def_field, hy']
  · have h := (hasDerivAt_id x).mul (hasDerivAt_abs hx)
    refine h.congr_deriv ?_
    rcases lt_or_gt_of_ne hx with h | h <;> simp [h, abs_of_neg, abs_of_pos] <;> ring

/-- `|x|³ / 3 + x²`, written with `x |x| x`. -/
noncomputable def acnF (x : ℝ) : ℝ := x * |x| * x / 3 + x ^ 2

/-- Its derivative `x |x| + 2 x`. -/
noncomputable def acnG (x : ℝ) : ℝ := x * |x| + 2 * x

/-- Its second derivative `2 |x| + 2`. -/
noncomputable def acnA (x : ℝ) : ℝ →L[ℝ] ℝ := (2 * |x| + 2) • 1

/-- The gradient. -/
theorem acnF_hasGradientAt (x : ℝ) : HasGradientAt acnF (acnG x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (((hasDerivAt_mul_abs x).mul (hasDerivAt_id x)).div_const 3).add
    ((hasDerivAt_id x).pow 2)
  refine (h.congr_deriv (g' := acnG x) ?_).hasFDerivAt.congr_fderiv ?_
  · simp [acnG]; ring
  · ext; simp

/-- The Hessian. -/
theorem acnG_hasFDerivAt (x : ℝ) : HasFDerivAt acnG (acnA x) x := by
  have h := (hasDerivAt_mul_abs x).add ((hasDerivAt_id x).const_mul 2)
  refine h.hasFDerivAt.congr_fderiv ?_
  ext; simp [acnA]

/-- The Hessian is `2`-Lipschitz. -/
theorem acnA_lipschitz (y z : ℝ) : ‖acnA y - acnA z‖ ≤ 2 * ‖y - z‖ := by
  have : acnA y - acnA z = (2 * (|y| - |z|)) • 1 := by
    ext; simp [acnA]; ring
  rw [this, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_mul, abs_two, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y z) two_pos.le

/-- The function is strictly convex. -/
theorem acnF_convex : ConvexOn ℝ univ acnF :=
  (strictConvexOn_of_hessian convex_univ (fun x _ ↦ acnF_hasGradientAt x)
    (fun x _ ↦ acnG_hasFDerivAt x) fun x _ v hv ↦ by
      have : ⟪acnA x v, v⟫_ℝ = (2 * |x| + 2) * v ^ 2 := by simp [acnA]; ring
      rw [this]; positivity).convexOn

/-- **The accelerated cubic Newton method** for `|x|³ / 3 + x²` on `ℝ`, `L = 2`: from every point a
run exists, and `k (k + 1) (k + 2) f (x k) ≤ 28 |x 0|³`. -/
example (x₀ : ℝ) : ∃ x : ℕ → ℝ, x 0 = x₀ ∧
    ∀ k : ℕ, 1 ≤ k → k * (k + 1) * (k + 2) * acnF (x k) ≤ 28 * |x₀| ^ 3 := by
  obtain ⟨x, y, v, h0, h⟩ := exists_isAcceleratedCubicNewtonRun (C := 12 * 2) (M₀ := 2)
    (M := 2 * 2) (W := cubicWeight) acnF_hasGradientAt acnG_hasFDerivAt (by norm_num) (by norm_num)
    (by norm_num) (fun k hk ↦ cubicWeight_pos hk) x₀
  refine ⟨x, h0, fun k hk ↦ ?_⟩
  have h1 := h.mul_sub_le_fourteen acnF_convex acnF_hasGradientAt acnG_hasFDerivAt acnA_lipschitz
    two_pos hk 0
  rw [h0, zero_sub, norm_neg, Real.norm_eq_abs] at h1
  have h2 : acnF 0 = 0 := by simp [acnF]
  rw [h2, sub_zero] at h1
  linarith

/-- `|x|³ / 3 + x²` in the usual form. -/
theorem acnF_eq (x : ℝ) : acnF x = |x| ^ 3 / 3 + x ^ 2 := by
  have : x * |x| * x = |x| ^ 3 := by
    calc x * |x| * x = x ^ 2 * |x| := by ring
      _ = _ := by rw [← sq_abs]; ring
  rw [acnF, this]

/-- **The restarted method** for the same function, with cubic growth (`σ = 1`) and stages of `6`
steps (`84 e ≤ 6 · 7 · 8`): the values decrease by the factor `1 / e` per stage. -/
example (x₀ : ℝ) : ∃ u : ℕ → ℝ, u 0 = x₀ ∧
    ∀ k : ℕ, acnF (u k) - acnF 0 ≤ Real.exp (-k) * (acnF x₀ - acnF 0) := by
  obtain ⟨u, h0, hu⟩ := exists_acceleratedCubicNewton_restart (C := 12 * 2) (M₀ := 2)
    (M := 2 * 2) (W := cubicWeight) acnF_hasGradientAt acnG_hasFDerivAt (by norm_num) (by norm_num)
    (by norm_num) (fun k hk ↦ cubicWeight_pos hk) (fun _ ↦ 6) x₀
  refine ⟨u, h0, fun k ↦ ?_⟩
  rw [← h0]
  refine (acceleratedCubicNewton_restart_exp (σ := 1) (m := 6) (xs := 0) acnF_convex
    acnF_hasGradientAt acnG_hasFDerivAt acnA_lipschitz two_pos one_pos (fun y ↦ ?_) ?_ hu
    k).2
  · rw [acnF_eq, acnF_eq, sub_zero, Real.norm_eq_abs]
    simp only [abs_zero]
    nlinarith [sq_nonneg y]
  · have := Real.exp_one_lt_three
    push_cast
    linarith

/-- **The restarted method under quadratic growth** (`σ = 2`) from `1` with stages of `4` steps
(`224 ≤ 2 · 4 · 5 · 6`): the distance to the minimizer halves in every stage. -/
example : ∃ u : ℕ → ℝ, u 0 = 1 ∧ ∀ k : ℕ, ‖u k - 0‖ ≤ 1 / 2 ^ k := by
  obtain ⟨u, h0, hu⟩ := exists_acceleratedCubicNewton_restart (C := 12 * 2) (M₀ := 2)
    (M := 2 * 2) (W := cubicWeight) acnF_hasGradientAt acnG_hasFDerivAt (by norm_num) (by norm_num)
    (by norm_num) (fun k hk ↦ cubicWeight_pos hk) (fun _ ↦ 4) 1
  refine ⟨u, h0, fun k ↦ ?_⟩
  refine (acceleratedCubicNewton_restart_of_strongConvex (σ := 2) (m := fun _ ↦ 4) (xs := 0)
    acnF_convex acnF_hasGradientAt acnG_hasFDerivAt acnA_lipschitz two_pos two_pos (fun y ↦ ?_)
    (fun _ ↦ by norm_num) (by simp [h0]) (fun k ↦ ?_) hu k).1
  · rw [acnF_eq, acnF_eq, sub_zero, Real.norm_eq_abs, sq_abs]
    simp only [abs_zero]
    have := pow_nonneg (abs_nonneg y) 3
    linarith
  · have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    push_cast
    linarith

/-- **Quadratic convergence** for the same function: a cubic Newton step with `M = L = 2` from any
point satisfies `16 f (x + h) ≤ 16 f(x)²` (`σ = 2`), and one exists. -/
example (x : ℝ) : ∃ h : ℝ, 2 * 2 ^ 3 * (acnF (x + h) - acnF 0) ≤
    (2 + 2) ^ 2 * (acnF x - acnF 0) ^ 2 := by
  obtain ⟨h, hh⟩ := exists_isCubicNewtonStep (M := 2) acnF_hasGradientAt acnG_hasFDerivAt two_pos x
  refine ⟨h, hh.two_mul_pow_mul_sub_le acnF_hasGradientAt acnG_hasFDerivAt
    (fun z _ ↦ acnA_lipschitz z x) two_pos.le le_rfl two_pos (fun y v ↦ ?_) 0⟩
  have : ⟪acnA y v, v⟫_ℝ = (2 * |y| + 2) * v ^ 2 := by simp [acnA]; ring
  rw [this, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg y) (sq_nonneg v)]

/-- **The linear rate without acceleration** for the same function, which is uniformly convex of
degree `3` with `σ = 1/2`: cubic Newton steps with `M = L = 2` exist from every point, and the
factor per step is `1 / (1 + √(1/4) / 2) = 4/5`. -/
example (x₀ : ℝ) : ∃ x : ℕ → ℝ, x 0 = x₀ ∧ ∀ k : ℕ,
    (1 + √(1 / 2 / 2) / 2) ^ k * (acnF (x (k + 1)) - acnF 0) ≤ 2 / 3 * ‖x 0 - 0‖ ^ 3 := by
  choose s hs using exists_isCubicNewtonStep (M := 2) acnF_hasGradientAt acnG_hasFDerivAt two_pos
  let x : ℕ → ℝ := fun k ↦ k.rec x₀ fun _ z ↦ z + s z
  refine ⟨x, rfl, cubicNewton_linear_rate (h := fun k ↦ s (x k)) acnF_hasGradientAt
    acnG_hasFDerivAt acnA_lipschitz two_pos (by norm_num) (fun y z ↦ ?_) (fun y ↦ ?_)
    (fun _ ↦ rfl) fun k ↦ hs (x k)⟩
  · have h := norm_pow_three_add_le y z
    have e : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by simp [mul_comm]
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
    rw [e, acnF_eq, acnF_eq, acnG, Real.norm_eq_abs]
    linarith [sq_nonneg (z - y)]
  · rw [acnF_eq, acnF_eq, abs_zero]
    have := pow_nonneg (abs_nonneg y) 3
    nlinarith [sq_nonneg y]

end AcceleratedCubicNewton

/-! ### `FilterMethods`, `FilterGlobalConvergence`, `TrustRegionFilter` -/

section FilterMethods

open scoped InnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A filter with two pairs, to which `(1/2, 1/2)` is acceptable; the update adds it. -/
example : IsParetoFilter (filterInsert {((0 : ℝ), (1 : ℝ)), (1, 0)} (1 / 2, 1 / 2)) := by
  refine IsParetoFilter.filterInsert ?_ ?_
  · intro p hp q hq hpq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | exact absurd rfl hpq | norm_num [Prod.le_def]
  · intro q hq
    rcases hq with rfl | rfl <;> norm_num [Prod.le_def]

/-- **The filter rejects the Maratos step** on `ℝ²` at the feasible point `(3/5, 4/5)`. -/
example : ¬IsFilterAcceptable {(maratosObjective pdmE0 maratosX, |maratosConstraint () maratosX|)}
    (maratosObjective pdmE0 (maratosX + maratosStep pdmE0 maratosX),
      |maratosConstraint () (maratosX + maratosStep pdmE0 maratosX)|) :=
  not_isFilterAcceptable_maratos norm_pdmE0 norm_maratosX maratosX_ne.1 maratosX_ne.2 rfl

/-- **The key lemma** for a sequence that needs both alternatives of the envelope condition with
`β = 1/2`: `h (2 m) = h (2 m + 1) = 1 / 2ᵐ`, `f (2 m) = 1 / 2ᵐ` and `f (2 m + 1) = 0`. From `2 m` to
`2 m + 1` only `f` decreases, from `2 m + 1` to `2 m + 2` only `h`. -/
example : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k / 2)) atTop (𝓝 0) := by
  refine tendsto_zero_of_envelopeAcceptable
    (f := fun k ↦ if Even k then (1 / 2 : ℝ) ^ (k / 2) else 0) (β := 1 / 2)
    (by norm_num) (fun k ↦ by positivity)
    ⟨0, Set.forall_mem_range.2 fun k ↦ by positivity⟩ fun j k hjk ↦ ?_
  have h0 : (0 : ℝ) < (1 / 2) ^ (j / 2) := by positivity
  rcases (Nat.div_le_div_right (c := 2) hjk.le).eq_or_lt with h | h
  · have hj : Even j := by rw [Nat.even_iff]; omega
    have hk : ¬Even k := by rw [Nat.even_iff]; omega
    refine Or.inl ?_
    simp only [hj, hk, ite_true, ite_false]
    linarith
  · refine Or.inr ?_
    have h1 : (1 / 2 : ℝ) ^ (k / 2) ≤ (1 / 2) ^ (j / 2 + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    rw [pow_succ] at h1
    simp only
    linarith

/-- The objective `y₁² / 2` on `ℝ²`. -/
noncomputable def filtF (y : ℝ²) : ℝ := ⟪pdmE1, y⟫_ℝ ^ 2 / 2

/-- Its gradient `y₁ e₁`. -/
noncomputable def filtG (y : ℝ²) : ℝ² := ⟪pdmE1, y⟫_ℝ • pdmE1

/-- The normals `e₀`, `e₁` of the constraints. -/
noncomputable def filtN (i : Fin 2) : ℝ² := if i = 0 then pdmE0 else pdmE1

/-- The constraints `y₀ = 0` and `y₁ ≥ 0`; the second one is active at the solution `0`. -/
noncomputable def filtC (i : Fin 2) (y : ℝ²) : ℝ := ⟪filtN i, y⟫_ℝ

/-- The point `(a, b)`. -/
noncomputable def filtP (a b : ℝ) : ℝ² := a • pdmE0 + b • pdmE1

/-- The iterates `(4, 1/2)` and `(4 / 4ᵏ, 2 / 2ᵏ)`, `k ≥ 1`. -/
noncomputable def filtX (k : ℕ) : ℝ² :=
  filtP (4 * (1 / 4) ^ k) (if k = 0 then 1 / 2 else 2 * (1 / 2) ^ k)

/-- The points `(1 / 4ᵏ, 2 / 2ᵏ)` after the feasibility phase. -/
noncomputable def filtZ (k : ℕ) : ℝ² := filtP ((1 / 4) ^ k) (2 * (1 / 2) ^ k)

/-- The trial steps: `-b e₁` for the radius `4`, and `-(b / 2) e₁` for the radius `2`, at the
point `(a, b)`. -/
noncomputable def filtD (k : ℕ) (Δ : ℝ) : ℝ² :=
  if Δ = 4 then (-(2 * (1 / 2) ^ k) : ℝ) • pdmE1 else (-(1 / 2) ^ k : ℝ) • pdmE1

/-- The first coordinate of `(a, b)`. -/
theorem inner_filtP_zero (a b : ℝ) : ⟪pdmE0, filtP a b⟫_ℝ = a := by
  rw [filtP, inner_add_right, inner_smul_right, inner_smul_right, inner_pdmE0_pdmE0,
    inner_pdmE0_pdmE1]
  ring

/-- The second coordinate of `(a, b)`. -/
theorem inner_filtP_one (a b : ℝ) : ⟪pdmE1, filtP a b⟫_ℝ = b := by
  rw [filtP, inner_add_right, inner_smul_right, inner_smul_right, inner_pdmE1_pdmE0,
    inner_pdmE1_pdmE1]
  ring

/-- A step along `e₁`. -/
theorem filtP_add_smul (a b t : ℝ) : filtP a b + t • pdmE1 = filtP a (b + t) := by
  rw [filtP, filtP, add_assoc, ← add_smul]

/-- A bound of the norm of `(a, b)`. -/
theorem norm_filtP_le (a b : ℝ) : ‖filtP a b‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, norm_pdmE0, norm_pdmE1, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- The objective at `(a, b)`. -/
theorem filtF_filtP (a b : ℝ) : filtF (filtP a b) = b ^ 2 / 2 := by rw [filtF, inner_filtP_one]

/-- The infeasibility at `(a, b)`. -/
theorem infeasibility_filtP (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    l1Infeasibility {0} filtC (filtP a b) = |a| := by
  simp [l1Infeasibility, constraintViolation, filtC, filtN, Fin.sum_univ_two, inner_filtP_zero,
    inner_filtP_one, hb]

/-- `filtG` is the gradient of `filtF`. -/
theorem filtF_hasGradientAt (y : ℝ²) : HasGradientAt filtF (filtG y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : ℝ² ↦ ⟪pdmE1, y⟫_ℝ) (innerSL ℝ pdmE1) y :=
    (innerSL ℝ pdmE1).hasFDerivAt
  have h2 := (h1.pow 2).mul_const (1 / 2 : ℝ)
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  · ext w
    simp [filtG, InnerProductSpace.toDual_apply_apply]
    ring
  · simp only [filtF]
    ring

/-- The gradients of the constraints are their normals. -/
theorem filtC_hasGradientAt (i : Fin 2) (y : ℝ²) : HasGradientAt (filtC i) (filtN i) y :=
  hasGradientAt_of_forall_eq_inner_add (b := 0) (fun z ↦ by simp [filtC]) y

/-- A step `t e₁` from `(a, b)`, `b ≥ 0`, lies in the linearized set if `b + t ≥ 0`. -/
theorem filt_mem_linearizedSet (a : ℝ) {b t : ℝ} (hb : 0 ≤ b) (h : 0 ≤ b + t) :
    filtP a b + t • pdmE1 ∈ linearizedSet {0} filtC (fun i _ ↦ filtN i) (filtP a b) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain rfl : i = 0 := hi
    change ⟪pdmE0, filtP a b + t • pdmE1 - filtP a b⟫_ℝ = 0
    rw [add_sub_cancel_left, inner_smul_right, inner_pdmE0_pdmE1, mul_zero]
  · obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
    change min ⟪pdmE1, filtP a b⟫_ℝ 0 ≤
      ⟪pdmE1, filtP a b⟫_ℝ + ⟪pdmE1, filtP a b + t • pdmE1 - filtP a b⟫_ℝ
    rw [add_sub_cancel_left, inner_smul_right, inner_filtP_one, inner_pdmE1_pdmE1, mul_one,
      min_eq_right hb]
    exact h

/-- The projected gradient direction at `(a, b)`, `b ≥ 0`, is `-b e₁`. -/
theorem filt_projected (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : IsProjectedGradientStep
    (linearizedSet {0} filtC (fun i _ ↦ filtN i) (filtP a b)) (filtG (filtP a b)) (filtP a b)
      ((-b) • pdmE1) := by
  refine ⟨filt_mem_linearizedSet a hb (by linarith), fun y _ ↦ ?_⟩
  · have : filtP a b - filtG (filtP a b) - (filtP a b + (-b) • pdmE1) = 0 := by
      rw [filtG, inner_filtP_one, neg_smul]
      abel
    rw [this, norm_zero]
    exact norm_nonneg _

/-- **A run of the filter method** for `min y₁² / 2` subject to `y₀ = 0`, `y₁ ≥ 0`, with `α = 1/4`,
`η = 1/2`, `B k = 0` and any margin `θ`: from the infeasible point `(4, 1/2)`; in every iteration
the feasibility phase divides `y₀` by `4`, the trial step of radius `4` achieves only half of the
predicted reduction and is rejected, and the one of radius `2` is accepted. -/
theorem filt_isRun (θ : ℝ → ℝ) : IsTrustRegionFilterRun {0} filtF filtG filtC
    (fun i _ ↦ filtN i) (1 / 4) θ (1 / 2) 1 1 4 (fun _ ↦ 0) filtX filtZ
    (fun k ↦ (-(2 * (1 / 2) ^ k) : ℝ) • pdmE1) (fun _ ↦ 4) (fun _ ↦ 1) filtD := by
  have hb : ∀ k : ℕ, (0 : ℝ) ≤ if k = 0 then 1 / 2 else 2 * (1 / 2) ^ k := fun k ↦ by
    split_ifs <;> positivity
  have hhx : ∀ k, l1Infeasibility {0} filtC (filtX k) = 4 * (1 / 4) ^ k := fun k ↦ by
    rw [filtX, infeasibility_filtP _ (hb k), abs_of_pos (by positivity)]
  have hhz : ∀ k, l1Infeasibility {0} filtC (filtZ k) = (1 / 4) ^ k := fun k ↦ by
    rw [filtZ, infeasibility_filtP _ (by positivity), abs_of_pos (by positivity)]
  -- the infeasibility is always reduced enough
  have hacc : ∀ (k : ℕ) (u : ℝ), IsFilterAcceptable
      (insert (filterShift (1 / 4) (filtF (filtX k), l1Infeasibility {0} filtC (filtX k)))
        (runFilter filtF (l1Infeasibility {0} filtC) (1 / 4) θ filtX k))
      (u, (1 / 4) ^ k) := by
    intro k u q hq hle
    obtain ⟨i, hik, hi⟩ : ∃ i ≤ k, q = filterShift (1 / 4)
        (filtF (filtX i), l1Infeasibility {0} filtC (filtX i)) := by
      rcases hq with rfl | ⟨i, hi, -, rfl⟩
      · exact ⟨k, le_rfl, rfl⟩
      · exact ⟨i, hi.le, rfl⟩
    have h1 := (Prod.le_def.1 hle).2
    have h2 : (1 / 4 : ℝ) ^ k ≤ (1 / 4) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hik
    have h3 : (0 : ℝ) < (1 / 4) ^ i := by positivity
    rw [hi, filterShift, hhx] at h1
    simp only at h1
    linarith
  have hd1 : ∀ k, filtD k (4 / 2 ^ 1) = (-(1 / 2) ^ k : ℝ) • pdmE1 := fun k ↦ by
    norm_num [filtD]
  have hd0 : ∀ k, filtD k (4 / 2 ^ 0) = (-(2 * (1 / 2) ^ k) : ℝ) • pdmE1 := fun k ↦ by
    norm_num [filtD]
  have hsucc : ∀ k, filtX (k + 1) = filtZ k + filtD k (4 / 2 ^ 1) := fun k ↦ by
    rw [hd1, filtZ, filtP_add_smul, filtX, ite_eq_right (Nat.succ_ne_zero k), pow_succ, pow_succ]
    congr 1 <;> ring
  have hfx : ∀ k, filtF (filtX (k + 1)) = ((1 / 2) ^ k) ^ 2 / 2 := fun k ↦ by
    rw [hsucc, hd1, filtZ, filtP_add_smul, filtF_filtP]
    ring
  have hfz : ∀ k, filtF (filtZ k) = 2 * ((1 / 2) ^ k) ^ 2 := fun k ↦ by
    rw [filtZ, filtF_filtP]
    ring
  have hle1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k ↦ by positivity
  have hpred : ∀ k t, predictedReduction (filtG (filtZ k)) 0 (t • pdmE1) =
      -(2 * (1 / 2) ^ k * t) := fun k t ↦ by
    rw [predictedReduction_eq, filtG, filtZ, inner_filtP_one, inner_smul_left, inner_smul_right,
      inner_pdmE1_pdmE1]
    simp
  have hcases : ∀ i ≤ 1, i = 0 ∨ i = 1 := fun i hi ↦ by omega
  refine {
    feasibility_eq := fun k hk ↦ ?_
    feasibility_lt := fun k _ ↦ ?_
    feasibility_acceptable := fun k _ ↦ ?_
    optimality_le := fun k ↦ ?_
    optimality_acceptable := fun k ↦ ?_
    projected := fun k ↦ filt_projected _ (by positivity)
    radius_le := fun _ ↦ le_rfl
    norm_step_le := fun k i hi ↦ ?_
    step_mem := fun k i hi ↦ ?_
    step_decrease := fun k i hi ↦ ?_
    rejected := fun k i hi _ ↦ ?_
    succ_eq := hsucc
    accepted := fun k ↦ ?_ }
  · rw [hhx] at hk
    exact absurd hk (by positivity)
  · rw [hhx, hhz]
    have : (0 : ℝ) < (1 / 4) ^ k := by positivity
    linarith
  · rw [hhz]
    exact hacc k _
  · rw [hfx, hfz]
    nlinarith [h0 k]
  · rw [hhx (k + 1), show (4 : ℝ) * (1 / 4) ^ (k + 1) = (1 / 4) ^ k by rw [pow_succ]; ring]
    exact hacc k _
  · rcases hcases i hi with rfl | rfl
    · rw [hd0, norm_smul, norm_pdmE1, Real.norm_eq_abs, abs_of_nonpos (by linarith [h0 k])]
      linarith [hle1 k]
    · rw [hd1, norm_smul, norm_pdmE1, norm_neg, Real.norm_of_nonneg (h0 k).le]
      linarith [hle1 k]
  · rcases hcases i hi with rfl | rfl
    · rw [hd0]
      exact filt_mem_linearizedSet _ (by positivity) (by linarith)
    · rw [hd1]
      exact filt_mem_linearizedSet _ (by positivity) (by linarith [h0 k])
  · have hφ : projectedDescentRate (filtG (filtZ k)) ((-(2 * (1 / 2) ^ k) : ℝ) • pdmE1) =
        2 * (1 / 2) ^ k := by
      rw [projectedDescentRate, filtG, filtZ, inner_filtP_one, inner_smul_left, inner_smul_right,
        inner_pdmE1_pdmE1, norm_smul, norm_pdmE1, norm_neg,
        Real.norm_of_nonneg (by linarith [h0 k])]
      have := (h0 k).ne'
      simp only [RCLike.conj_to_real]
      field_simp
    have h1 : generalizedCauchyDecrease 1 1 (filtG (filtZ k)) ((-(2 * (1 / 2) ^ k) : ℝ) • pdmE1)
        (4 / 2 ^ i) ≤ 2 * ((1 / 2) ^ k) ^ 2 := by
      rw [generalizedCauchyDecrease, hφ]
      have h2 : min (min (2 * (1 / 2) ^ k / 1) ‖(-(2 * (1 / 2) ^ k) : ℝ) • pdmE1‖) (4 / 2 ^ i) ≤
          2 * (1 / 2 : ℝ) ^ k := by
        rw [div_one]
        exact (min_le_left _ _).trans (min_le_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left h2 (h0 k).le]
    refine h1.trans ?_
    rcases hcases i hi with rfl | rfl
    · rw [hd0, hpred]
      nlinarith [h0 k]
    · rw [hd1, hpred]
      nlinarith [h0 k]
  · obtain rfl : i = 0 := by omega
    rw [hfz, hd0, hpred, filtZ, filtP_add_smul, filtF_filtP]
    nlinarith [h0 k]
  · rw [hfz, hfx, hd1, hpred]
    nlinarith [h0 k]

/-- The first iteration is an `h`-iteration: the objective grows from `1/8` to `1/2`, and the filter
is not empty afterwards. -/
theorem filt_not_isFIteration {θ : ℝ → ℝ} (hθ : ∀ t, 0 ≤ t → 0 ≤ θ t) :
    ¬IsFIteration filtF (l1Infeasibility {0} filtC) θ filtX 0 := by
  have h1 := hθ _ (l1Infeasibility_nonneg (E := {0}) (c := filtC) (x := filtX 0))
  rw [IsFIteration, not_lt]
  have h2 : filtF (filtX 0) = 1 / 8 := by rw [filtX, filtF_filtP]; norm_num
  have h3 : filtF (filtX (0 + 1)) = 1 / 2 := by rw [filtX, filtF_filtP]; norm_num
  rw [h2, h3]
  linarith

/-- **Global convergence of the filter method** for this run, in both forms: with the margin `0`
some cluster point is a KKT point, and with the margin `min (t ^ 2) (1/4)` every cluster point is.
-/
example : (∃ a, MapClusterPt a atTop filtX ∧ ∃ lam, IsKKTPoint {0} filtF filtC a lam) ∧
    ∀ a, MapClusterPt a atTop filtX → ∃ lam, IsKKTPoint {0} filtF filtC a lam := by
  have hle : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k : ℕ, 0 ≤ t ^ k ∧ t ^ k ≤ 1 := fun t h0 h1 k ↦
    ⟨pow_nonneg h0 k, pow_le_one₀ h0 h1⟩
  have h4 := hle (1 / 4) (by norm_num) (by norm_num)
  have h2 := hle (1 / 2) (by norm_num) (by norm_num)
  have hx : ∀ k, filtX k ∈ Metric.closedBall (0 : ℝ²) 6 := fun k ↦ by
    rw [mem_closedBall_zero_iff]
    refine (norm_filtP_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith [(h4 k).1])]
    have : |if k = 0 then (1 / 2 : ℝ) else 2 * (1 / 2) ^ k| ≤ 2 := by
      split_ifs
      · norm_num
      · rw [abs_of_nonneg (by linarith [(h2 k).1])]
        linarith [(h2 k).2]
    linarith [(h4 k).2]
  have hz : ∀ k, filtZ k ∈ Metric.closedBall (0 : ℝ²) 6 := fun k ↦ by
    rw [mem_closedBall_zero_iff]
    refine (norm_filtP_le _ _).trans ?_
    rw [abs_of_nonneg (h4 k).1, abs_of_nonneg (by linarith [(h2 k).1])]
    linarith [(h4 k).2, (h2 k).2]
  have H5 : ∀ k, dist (filtZ k) (filtX k) ≤
      2 * l1Infeasibility {0} filtC (filtX k) := fun k ↦ by
    have h1 : filtZ k - filtX k = filtP ((1 / 4) ^ k - 4 * (1 / 4) ^ k)
        (2 * (1 / 2) ^ k - if k = 0 then 1 / 2 else 2 * (1 / 2) ^ k) := by
      simp only [filtZ, filtX, filtP, sub_smul]
      abel
    rw [dist_eq_norm, h1]
    refine (norm_filtP_le _ _).trans ?_
    rw [filtX, infeasibility_filtP _ (by split_ifs <;> positivity),
      abs_of_nonneg (a := 4 * (1 / 4) ^ k) (by linarith [(h4 k).1]),
      abs_of_nonpos (by linarith [(h4 k).1])]
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · rw [ite_eq_right hk, sub_self, abs_zero]
      linarith [(h4 k).1]
  have hfL : ∀ y ∈ (Set.univ : Set ℝ²), ∀ w ∈ (Set.univ : Set ℝ²),
      ‖filtG y - filtG w‖ ≤ 1 * ‖y - w‖ := fun y _ w _ ↦ by
    rw [filtG, filtG, ← sub_smul, ← inner_sub_right, norm_smul, norm_pdmE1, mul_one]
    simpa [norm_pdmE1] using norm_inner_le_norm (𝕜 := ℝ) pdmE1 (y - w)
  have hM : ∀ a : ℝ², MFCQAt {0} filtC a := fun a ↦ by
    have h1 : ∀ i, gradient (filtC i) a = filtN i := fun i ↦ (filtC_hasGradientAt i a).gradient
    simp only [MFCQAt, h1]
    refine ⟨(linearIndependent_subsingleton_index_iff _).2 fun i ↦ ?_, pdmE1, fun i hi ↦ ?_,
      fun i hi _ ↦ ?_⟩
    · rw [Set.mem_singleton_iff.1 i.2, filtN, ite_eq_left rfl, ← norm_ne_zero_iff, norm_pdmE0]
      exact one_ne_zero
    · rw [Set.mem_singleton_iff.1 hi, filtN, ite_eq_left rfl, inner_pdmE0_pdmE1]
    · have hi0 : i ≠ 0 := hi
      rw [filtN, ite_eq_right hi0, inner_pdmE1_pdmE1]
      exact one_pos
  constructor
  · obtain ⟨a, -, ha⟩ := (filt_isRun fun _ ↦ 0).exists_mapClusterPt_isKKTPoint (L := 1)
      (by norm_num) (by norm_num) (fun _ _ ↦ le_rfl)
      (fun ε hε ↦ ⟨1, one_pos, fun t _ _ ↦ by positivity⟩) (by norm_num) (by norm_num) one_pos
      one_pos (by norm_num) (fun _ ↦ by simp) (isCompact_closedBall _ _) isOpen_univ
      (Set.subset_univ _) (fun y _ ↦ filtF_hasGradientAt y) (fun i y _ ↦ filtC_hasGradientAt i y)
      hfL (fun _ _ _ _ _ ↦ by simp) hx hz H5 fun a _ _ _ ↦ hM a
    exact ⟨a, ha⟩
  · intro a ha
    obtain ⟨h5, h6, h7⟩ := min_sq_margin (ε := 1 / 4) (by norm_num)
    exact (filt_isRun fun t ↦ min (t ^ 2) (1 / 4)).exists_isKKTPoint_of_mapClusterPt (L := 1)
      (by norm_num) (by norm_num) h5 h6 (by norm_num) (by norm_num) one_pos
      one_pos (by norm_num) (fun _ ↦ by simp) (isCompact_closedBall _ _) isOpen_univ
      (Set.subset_univ _) (fun y _ ↦ filtF_hasGradientAt y) (fun i y _ ↦ filtC_hasGradientAt i y)
      hfL (fun _ _ _ _ _ ↦ by simp) hx hz H5 h7 ha fun _ ↦ hM a

/-- **The inner loop terminates** at the feasible point `(0, 1)` with the pair of the point itself
in the filter. -/
example := (filt_projected 0 zero_le_one).exists_forall_acceptable (f := filtF) (B := 0)
  (η := 1 / 2) (ξ := 1) (β := 1) (fun h ↦ by simpa [norm_smul, norm_pdmE1] using congrArg norm h)
  (Set.finite_singleton (filtF (filtP 0 1), (0 : ℝ)))
  (fun q hq ↦ Or.inl (by rw [Set.mem_singleton_iff.1 hq])) (by norm_num) (by norm_num) one_pos
  one_pos (filtF_hasGradientAt _) fun i ↦
    (hasGradientAt_iff_hasFDerivAt.1 (filtC_hasGradientAt i _)).continuousAt

/-- **One optimality phase** from the infeasible point `(4, 2)` with `z = (1, 2)`, for every
positive initial radius. -/
example {r : ℝ} (hr : 0 < r) := (filt_projected 1 zero_le_two).exists_optimalityPhase (f := filtF)
  (x := filtP 4 2) (α := 1 / 4) (B := 0) (F := ∅) (η := 1 / 2) (ξ := 1) (β := 1)
  (fun h ↦ by simpa [norm_smul, norm_pdmE1] using congrArg norm h) Set.finite_empty
  (Or.inr (by
    rintro q (rfl | hq) hle
    · rw [infeasibility_filtP _ zero_le_two, infeasibility_filtP _ zero_le_two] at hle
      have := hle.2
      norm_num [filterShift] at this
    · exact hq))
  (by norm_num) (by norm_num) one_pos le_rfl one_pos (by simp) hr (filtF_hasGradientAt _) fun i ↦
    (hasGradientAt_iff_hasFDerivAt.1 (filtC_hasGradientAt i _)).continuousAt

/-- **The inner loop does not terminate** for `p = 0` at the infeasible point `(1, 0)`. -/
example := not_mul_predictedReduction_lt_of_mem_linearizedSet norm_pdmE0 inner_pdmE1_pdmE0 (1 / 2)

end FilterMethods

/-! ### `ActiveSetIdentification`, `MultiplierMethodLocal` -/

section LocalTheory

open Topology Metric
open scoped InnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! `min x₁ + x₂` subject to `2 - ‖x‖² ≥ 0`, `3 + x₁ + x₂ ≥ 0` on `ℝ²` (the objective and the disk
of [NW, Example 12.2], with a second constraint): at the solution `(-1, -1)` the first constraint is
active with multiplier `1/2`, the second one inactive. -/

/-- The constraints `2 - ‖y‖² ≥ 0` and `3 + y₁ + y₂ ≥ 0`. -/
noncomputable def diskC : Fin 2 → ℝ² → ℝ := ![fun y ↦ 2 - ‖y‖ ^ 2, fun y ↦ 3 + ⟪nwOne, y⟫_ℝ]

/-- Their gradients `-2 y` and `(1, 1)`. -/
noncomputable def diskC' : Fin 2 → ℝ² → ℝ² := ![fun y ↦ (-2 : ℝ) • y, fun _ ↦ nwOne]

/-- Their Hessians `-2 I` and `0`. -/
noncomputable def diskHc : Fin 2 → ℝ² → ℝ² →L[ℝ] ℝ² :=
  ![fun _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ², fun _ ↦ 0]

/-- The multipliers `(1/2, 0)`. -/
noncomputable def diskLam : Fin 2 → ℝ := ![1 / 2, 0]

/-- The objective has the gradient `(1, 1)`. -/
theorem hasGradientAt_inner_nwOne (y : ℝ²) : HasGradientAt (fun y ↦ ⟪nwOne, y⟫_ℝ) nwOne y :=
  hasGradientAt_of_forall_eq_inner_add (b := 0) (fun _ ↦ (add_zero _).symm) y

/-- The gradients of the constraints. -/
theorem diskC_hasGradientAt (i : Fin 2) (y : ℝ²) : HasGradientAt (diskC i) (diskC' i y) y := by
  fin_cases i
  · have hdual : (InnerProductSpace.toDual ℝ ℝ² ((-2 : ℝ) • y) : ℝ² →L[ℝ] ℝ) =
        -((2 : ℕ) • innerSL ℝ y) := by
      ext z
      simp [InnerProductSpace.toDual_apply_apply]
    refine hasGradientAt_iff_hasFDerivAt.2 ?_
    change HasFDerivAt (fun y : ℝ² ↦ 2 - ‖y‖ ^ 2) (InnerProductSpace.toDual ℝ ℝ² ((-2 : ℝ) • y)) y
    rw [hdual]
    exact (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 2
  · exact hasGradientAt_of_forall_eq_inner_add (b := 3) (fun _ ↦ add_comm _ _) y

/-- The Hessians of the constraints. -/
theorem diskC'_hasFDerivAt (i : Fin 2) (y : ℝ²) : HasFDerivAt (diskC' i) (diskHc i y) y := by
  fin_cases i
  · exact (hasFDerivAt_id y).const_smul (-2 : ℝ)
  · exact hasFDerivAt_const nwOne y

/-- The Hessians are constant. -/
theorem diskHc_const (i : Fin 2) (y z : ℝ²) : diskHc i y = diskHc i z := by
  fin_cases i <;> rfl

/-- At `(-1, -1)` the first constraint is active and the second has the value `1`. -/
theorem diskC_neg_nwOne : diskC 0 (-nwOne) = 0 ∧ diskC 1 (-nwOne) = 1 := by
  constructor
  · simp [diskC, norm_nwOne_sq]
  · simp only [diskC, Matrix.cons_val_one, Matrix.cons_val_zero, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_nwOne_sq]
    norm_num

/-- The active set at `(-1, -1)`. -/
theorem disk_activeSet : activeSet ∅ diskC (-nwOne) = {0} := by
  ext i
  fin_cases i <;> simp [activeSet, diskC_neg_nwOne]

/-- `((-1, -1), (1/2, 0))` is a KKT point. -/
theorem disk_isKKTPoint : IsKKTPoint ∅ (fun y ↦ ⟪nwOne, y⟫_ℝ) diskC (-nwOne) diskLam where
  mem_feasibleSet := ⟨fun i hi ↦ absurd hi (Set.notMem_empty i), fun i _ ↦ by
    fin_cases i <;> simp [diskC_neg_nwOne]⟩
  gradient_eq := by
    rw [gradient_inner_nwOne]
    simp only [fun i ↦ (diskC_hasGradientAt i (-nwOne)).gradient, Fin.sum_univ_two, diskLam, diskC',
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero, smul_smul, smul_neg]
    norm_num
  nonneg i _ := by fin_cases i <;> simp [diskLam]
  complementary i := by fin_cases i <;> simp [diskLam, diskC_neg_nwOne]

/-- LICQ: the active gradient `(2, 2)` is nonzero. -/
theorem disk_licqAt : LICQAt ∅ diskC (-nwOne) := by
  have h0 : ∀ i : activeSet ∅ diskC (-nwOne), (i : Fin 2) = 0 := fun i ↦ disk_activeSet.subset i.2
  have : Subsingleton (activeSet ∅ diskC (-nwOne)) :=
    ⟨fun i j ↦ Subtype.ext ((h0 i).trans (h0 j).symm)⟩
  refine (linearIndependent_subsingleton_index_iff _).2 fun i h ↦ ?_
  rw [(diskC_hasGradientAt _ _).gradient, h0 i] at h
  have h1 : nwOne = 0 := by simpa [diskC'] using h
  have h2 := norm_nwOne_sq
  rw [h1, norm_zero] at h2
  norm_num at h2

/-- Strict complementarity. -/
theorem disk_strictComplementarity :
    ∀ i ∉ (∅ : Set (Fin 2)), diskC i (-nwOne) = 0 → 0 < diskLam i :=
  fun i _ hi ↦ by
    fin_cases i
    · simp [diskLam]
    · simp [diskC_neg_nwOne] at hi

/-- The Hessian of the Lagrangian at `λ⋆ = (1/2, 0)` is the identity. -/
theorem disk_hessian (y : ℝ²) :
    (0 : ℝ² →L[ℝ] ℝ²) - ∑ i, diskLam i • diskHc i y = ContinuousLinearMap.id ℝ ℝ² := by
  ext v
  simp [diskLam, diskHc, Fin.sum_univ_two]

/-- The second-order sufficient conditions. -/
theorem disk_sosc (w : ℝ²) (_ : w ∈ criticalCone ∅ diskC (-nwOne) diskLam) (hw : w ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (nlpLagrangian (fun y ↦ ⟪nwOne, y⟫_ℝ) diskC diskLam)) (-nwOne) w w := by
  rw [fderiv_fderiv_nlpLagrangian_apply_eq (f' := fun _ ↦ nwOne) (Hf := fun _ ↦ 0) (Hc := diskHc)
    (.of_forall hasGradientAt_inner_nwOne) (fun i ↦ .of_forall (diskC_hasGradientAt i))
    (hasFDerivAt_const _ _) fun i ↦ diskC'_hasFDerivAt i _, disk_hessian,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  positivity

/-- [NW, Theorem 18.1]: near `((-1, -1), (1/2, 0))` the subproblems have a strict local solution
near `0` at which exactly the first constraint is active. -/
example := disk_isKKTPoint.exists_forall_eventually_sqpSubproblem (f' := fun _ ↦ nwOne)
  (Hf := fun _ ↦ 0) (Hc := diskHc) disk_licqAt disk_strictComplementarity disk_sosc
  (.of_forall hasGradientAt_inner_nwOne) (.of_forall fun _ ↦ hasFDerivAt_const _ _)
  continuousAt_const (fun i ↦ .of_forall (diskC_hasGradientAt i))
  (fun i ↦ .of_forall (diskC'_hasFDerivAt i))
  fun i ↦ continuousAt_const.congr (.of_forall fun y ↦ diskHc_const i (-nwOne) y)

/-- **The SQP method on the disk**: from every starting point near the solution there is a run that
converges to `((-1, -1), (1/2, 0))`, by the theorem on local quadratic convergence. The theorem on
identification by convergence gives the active set `{0}` of its subproblems for large `k`. As the
Hessians `B k` converge to `∇²ₓₓL⋆`, the projected Dennis–Moré condition holds, and the theorem on
quasi-Newton methods gives superlinear convergence of the iterates `x k` alone. -/
example : ∃ ρ > 0, ∀ z₀ ∈ closedBall (-nwOne, diskLam) ρ, ∃ (x : ℕ → ℝ²) (lam : ℕ → Fin 2 → ℝ),
    (x 0, lam 0) = z₀ ∧ Tendsto (fun k ↦ (x k, lam k)) atTop (𝓝 (-nwOne, diskLam)) ∧
    (∀ᶠ k in atTop, activeSet ∅ (fun i q ↦ diskC i (x k) + ⟪diskC' i (x k), q⟫_ℝ)
      (x (k + 1) - x k) = {0}) ∧
    (fun k ↦ x (k + 1) - -nwOne) =o[atTop] fun k ↦ x k - -nwOne := by
  have hfd := hasGradientAt_inner_nwOne
  have hHc : ∀ i, ContinuousAt (diskHc i) (-nwOne) := fun i ↦
    continuousAt_const.congr (.of_forall fun y ↦ diskHc_const i (-nwOne) y)
  have hc : ∀ i, ContinuousAt (diskC i) (-nwOne) := fun i ↦
    (diskC_hasGradientAt i _).differentiableAt.continuousAt
  have hc' : ∀ i, ContinuousAt (diskC' i) (-nwOne) := fun i ↦
    (diskC'_hasFDerivAt i _).continuousAt
  obtain ⟨ρ, hρ, δ, -, C, hex, hrun⟩ := disk_isKKTPoint.sqp_quadratic_of_strictComplementarity
    (f' := fun _ ↦ nwOne) (Hf := fun _ ↦ 0) (Hc := diskHc) disk_licqAt disk_strictComplementarity
    disk_sosc (.of_forall hfd) (.of_forall fun _ ↦ hasFDerivAt_const _ _)
    (by simpa using Asymptotics.isBigO_zero _ _) (fun i ↦ .of_forall (diskC_hasGradientAt i))
    (fun i ↦ .of_forall (diskC'_hasFDerivAt i))
    fun i ↦ by
      simp only [fun y ↦ diskHc_const i y (-nwOne), sub_self]
      exact Asymptotics.isBigO_zero _ _
  refine ⟨ρ, hρ, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨x, lam, h0, hstep⟩ := hex z₀ hz₀
  obtain ⟨hlim, hq⟩ := hrun x lam (h0 ▸ hz₀) hstep
  have hx : Tendsto x atTop (𝓝 (-nwOne)) := (continuous_fst.tendsto _).comp hlim
  have hlam : Tendsto lam atTop (𝓝 diskLam) := (continuous_snd.tendsto _).comp hlim
  have hp : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    have h1 := (hx.comp (tendsto_add_atTop_nat 1)).sub hx
    rwa [sub_self] at h1
  have hB : Tendsto (fun k ↦ (0 : ℝ² →L[ℝ] ℝ²) - ∑ i, lam k i • diskHc i (x k)) atTop
      (𝓝 (0 - ∑ i, diskLam i • diskHc i (-nwOne))) :=
    tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_pi_nhds.1 hlam i).smul ((hHc i).tendsto.comp hx))
  refine ⟨x, lam, h0, hlim, ?_, ?_⟩
  · have h1 := eventually_activeSet_linearized_eq (f' := fun _ ↦ nwOne) hx hp
      (hlam.comp (tendsto_add_atTop_nat 1)) disk_isKKTPoint.mem_feasibleSet
      disk_strictComplementarity (fun i _ ↦ hc i) (fun i _ ↦ hc' i)
      (.of_forall fun k ↦ (hstep k).2)
    rwa [disk_activeSet] at h1
  · refine (disk_isKKTPoint.sqp_isLittleO_sub_iff_nullSpaceProj_activeSet (f' := fun _ ↦ nwOne)
      (HL := ContinuousLinearMap.id ℝ ℝ²) disk_licqAt disk_strictComplementarity
      (fun w _ hw ↦ ?_) (hfd _) (fun i _ ↦ diskC_hasGradientAt i _) ?_
      (fun i _ ↦ hc i) hc' hx ?_ (.of_forall fun k ↦ (hstep k).2)).2 ?_
    · rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
      positivity
    · rw [← disk_hessian (-nwOne)]
      exact (hasFDerivAt_const _ _).sub
        (HasFDerivAt.fun_sum fun i _ ↦ (diskC'_hasFDerivAt i _).fun_const_smul _)
    · have h1 := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ²) (F := ℝ²)).continuous.tendsto
        _).comp (hB.prodMk_nhds hp)
      simp only [map_zero] at h1
      exact h1
    · refine Asymptotics.isLittleO_iff.2 fun e he ↦ ?_
      rw [disk_hessian] at hB
      filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hB).eventually (ge_mem_nhds he)]
        with k hk
      exact (norm_nullSpaceProj_apply_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))

/-- The SQP method on the disk that takes the KKT point of the subproblem of smallest norm: such
runs exist from every starting point near the solution, and they converge quadratically. -/
example := disk_isKKTPoint.sqp_quadratic_of_forall_norm_le
  (f' := fun _ ↦ nwOne) (Hf := fun _ ↦ 0) (Hc := diskHc) disk_licqAt disk_strictComplementarity
  disk_sosc (.of_forall hasGradientAt_inner_nwOne) (.of_forall fun _ ↦ hasFDerivAt_const _ _)
  (by simpa using Asymptotics.isBigO_zero _ _) (fun i ↦ .of_forall (diskC_hasGradientAt i))
  (fun i ↦ .of_forall (diskC'_hasFDerivAt i))
  fun i ↦ by
    simp only [fun y ↦ diskHc_const i y (-nwOne), sub_self]
    exact Asymptotics.isBigO_zero _ _

/-! The method of multipliers for [NW, Example 12.1], `min x₁ + x₂` on the circle `‖x‖² = 2`, at
`(-1, -1)` with `λ⋆ = -1/2`. -/

/-- [NW, Theorem 17.6] with `μ̄ = 1`: `∇²ₓₓL_A((-1, -1), -1/2; 1) = I + ∇c ∇cᵀ` is positive
definite. -/
example := exists_forall_isMinOn_augmentedLagrangian (f := fun y ↦ ⟪nwOne, y⟫_ℝ)
  (f' := fun _ ↦ nwOne) (c := nwCircle) (c' := fun _ y ↦ (2 : ℝ) • y) (Hf := fun _ ↦ 0)
  (Hc := fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ²) (xs := -nwOne) (lams := fun _ ↦ -1 / 2)
  (μbar := 1)
  (by simp only [Finset.univ_unique, Finset.sum_singleton, smul_smul, smul_neg]; norm_num)
  (fun i ↦ nwCircle_mem.1 i (Set.mem_univ i))
  (by simpa only [gradient_nwCircle] using nwCircle_licqAt.linearIndependent_univ) one_pos
  (fun w hw ↦ by
    rw [inner_augmentedLagrangianHessian]
    have h1 : 0 < ‖w‖ ^ 2 := by positivity
    have h2 : 0 ≤ ∑ i : Fin 1, ⟪(2 : ℝ) • -nwOne, w⟫_ℝ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : multiplierUpdate nwCircle (fun _ ↦ -1 / 2) 1 (-nwOne) = fun _ ↦ -1 / 2 := by
      funext i
      simp [multiplierUpdate, nwCircle_mem.1 i (Set.mem_univ i)]
    rw [h3, one_mul]
    refine add_pos_of_pos_of_nonneg ?_ h2
    convert h1 using 1
    rw [← real_inner_self_eq_norm_sq]
    congr 1
    ext i
    simp
    ring)
  (.of_forall hasGradientAt_inner_nwOne) (.of_forall fun _ ↦ hasFDerivAt_const _ _)
  continuousAt_const (fun i ↦ .of_forall (nwCircle_hasGradientAt i))
  (fun _ ↦ .of_forall fun y ↦ (hasFDerivAt_id y).const_smul (2 : ℝ)) fun _ ↦ continuousAt_const

/-- `(-1, -1)` minimizes `L_A(·, -1/2; 1)`: `L_A(y, -1/2; 1) = -2 + ‖y + (1, 1)‖² / 2 + c(y)² / 2`.
-/
theorem nwCircle_isLocalMin_augmentedLagrangian : IsLocalMin
    (augmentedLagrangian (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle (fun _ ↦ -1 / 2) 1) (-nwOne) :=
  .of_forall fun y ↦ by
    have h1 := norm_add_sq_real nwOne y
    have h2 := norm_nwOne_sq
    simp only [augmentedLagrangian, nlpLagrangian, nwCircle, Finset.univ_unique,
      Finset.sum_singleton, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖nwOne + y‖, sq_nonneg (‖y‖ ^ 2 - 2)]

/-- [NW, Theorem 17.6] for every threshold `μ₁ > 1`, as `(-1, -1)` is a local minimizer of
`L_A(·, -1/2; 1)`. -/
example {μ₁ : ℝ} (hμ₁ : 1 < μ₁) :=
  nwCircle_isKKTPoint.exists_forall_isMinOn_augmentedLagrangian_of_isLocalMin
    (f' := fun _ ↦ nwOne) (c' := fun _ y ↦ (2 : ℝ) • y) (Hf := fun _ ↦ 0)
    (Hc := fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ²) nwCircle_licqAt
    (fun w _ hw ↦ by rw [nwCircle_hessian]; positivity)
    nwCircle_isLocalMin_augmentedLagrangian hμ₁ (one_pos.trans hμ₁)
    (.of_forall hasGradientAt_inner_nwOne) (.of_forall fun _ ↦ hasFDerivAt_const _ _)
    continuousAt_const (fun i ↦ .of_forall (nwCircle_hasGradientAt i))
    (fun _ ↦ .of_forall fun y ↦ (hasFDerivAt_id y).const_smul (2 : ℝ)) fun _ ↦ continuousAt_const

/-- **The method of multipliers with a constant penalty parameter** converges linearly for the
problem of [NW, Example 12.1], from every multiplier estimate and with every rate `q ∈ (0, 1)`, if
the parameter is large enough. -/
example {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (lam₀ : Fin 1 → ℝ) : ∃ μ > 0, ∃ ε > 0,
    ∃ (x : ℕ → ℝ²) (lam : ℕ → Fin 1 → ℝ), lam 0 = lam₀ ∧
      (∀ k, IsMinOn (augmentedLagrangian (fun y ↦ ⟪nwOne, y⟫_ℝ) nwCircle (lam k) μ)
        (closedBall (-nwOne) ε) (x k) ∧ lam (k + 1) = multiplierUpdate nwCircle (lam k) μ (x k)) ∧
      ConvergesQLinearly q lam (fun _ ↦ -1 / 2) ∧ ConvergesRLinearly q x (-nwOne) := by
  obtain ⟨δ, hδ, ε, hε, h⟩ := nwCircle_isKKTPoint.exists_forall_methodOfMultipliers
    (f' := fun _ ↦ nwOne) (c' := fun _ y ↦ (2 : ℝ) • y) (Hf := fun _ ↦ 0)
    (Hc := fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ²) nwCircle_licqAt
    (fun w _ hw ↦ by rw [nwCircle_hessian]; positivity)
    (.of_forall hasGradientAt_inner_nwOne) (.of_forall fun _ ↦ hasFDerivAt_const _ _)
    continuousAt_const (fun i ↦ .of_forall (nwCircle_hasGradientAt i))
    (fun _ ↦ .of_forall fun y ↦ (hasFDerivAt_id y).const_smul (2 : ℝ)) fun _ ↦ continuousAt_const
  obtain ⟨μ, hμ, h⟩ := h q hq
  obtain ⟨⟨x, lam, h0, hrun⟩, hall⟩ := h (fun _ ↦ max μ (‖lam₀ - fun _ ↦ -1 / 2‖ / δ))
    (fun _ ↦ le_max_left _ _) lam₀ fun _ ↦ (div_le_iff₀ hδ).1 (le_max_right _ _)
  obtain ⟨h1, h2, -⟩ := hall x lam h0 hrun
  exact ⟨_, lt_max_of_lt_left hμ, ε, hε, x, lam, h0, fun k ↦ (hrun k).2, h1, h2⟩

end LocalTheory

/-! ### `CuttingPlaneSchemes`, `EllipsoidMethod`, `NonsmoothLowerBound`,
`FeasibilityLowerBound` -/

section NonsmoothComplexity

open MeasureTheory Metric
open scoped InnerProductSpace

/-- Two cuts through the midpoints (bisection, the centers of gravity in dimension one) for
`|x - 1/3|` on `[-1, 1]` from `0`, with `θ = 1/2`: one of the points `0`, `1/2` is within `1/3` of
the minimum. -/
example : ∃ i < 2, |(![0, 1 / 2] : Fin 2 → ℝ) (Fin.ofNat 2 i) - 1 / 3| - |(1 / 3 : ℝ) - 1 / 3| ≤
    4 / 3 * (1 / 2 : ℝ) ^ (((2 : ℕ) : ℝ) / Module.finrank ℝ ℝ) := by
  have e1 : localizationSet (Icc (-1 : ℝ) 1) (fun i ↦ (![0, 1 / 2] : Fin 2 → ℝ) (Fin.ofNat 2 i))
      (fun i ↦ (![-1, 1] : Fin 2 → ℝ) (Fin.ofNat 2 i)) (Finset.range 1) = Icc 0 1 := by
    ext z
    simp [localizationSet]
    constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> grind
  have e2 : localizationSet (Icc (-1 : ℝ) 1) (fun i ↦ (![0, 1 / 2] : Fin 2 → ℝ) (Fin.ofNat 2 i))
      (fun i ↦ (![-1, 1] : Fin 2 → ℝ) (Fin.ofNat 2 i)) (Finset.range 2) = Icc 0 (1 / 2) := by
    ext z
    simp [localizationSet, Finset.range_add_one]
    constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> grind
  refine exists_sub_le_mul_rpow_of_measure_le (f := fun x : ℝ ↦ |x - 1 / 3|) (V := 4 / 3)
    (c := 1 / 3) (G := fun i ↦ (![-1, 1] : Fin 2 → ℝ) (Fin.ofNat 2 i)) volume (by norm_num)
    (convex_Icc (-1 : ℝ) 1) (by constructor <;> norm_num) (by simp) (by simp) ?_ (fun x hx ↦ ?_)
    two_pos (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · simpa [Real.dist_eq] using convexOn_dist (1 / 3 : ℝ) (convex_Icc (-1) 1)
  · simp only [sub_self, abs_zero, sub_zero]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  · interval_cases i <;> constructor <;> norm_num
  · rw [hasSubgradientAt_coe_iff]
    intro y
    interval_cases i
    · have := neg_abs_le (y - 1 / 3)
      simp [abs_of_neg]
      norm_num [abs_of_neg]
      linarith
    · have := le_abs_self (y - 1 / 3)
      norm_num [abs_of_pos]
      linarith
  · interval_cases i
    · rw [zero_add, e1]
      norm_num
    · rw [show 1 + 1 = 2 from rfl, e1, e2]
      norm_num

/-- **The ellipsoid method** for a linear function on the unit disk around a point `a` with
`‖a‖ = 1`, from the disk of radius `2` around `0`: a run exists, and it finds an `ε`-optimal point
for every `ε > 0`. -/
example {e a : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (ha : ‖a‖ = 1) :
    ∃ y g H, IsEllipsoidRun (fun x ↦ ⟪e, x⟫_ℝ) (closedBall a 1) y g H ∧ y 0 = 0 ∧
      ∀ ε > 0, ∃ j, y j ∈ closedBall a 1 ∧ ⟪e, y j⟫_ℝ ≤ ⟪e, a - e⟫_ℝ + ε := by
  have hf : ConvexOn ℝ univ fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪e, x⟫_ℝ :=
    (innerSL ℝ e).toLinearMap.convexOn convex_univ
  obtain ⟨y, g, H, hrun, hyH, -⟩ := exists_isEllipsoidRun (K := 0)
    (y' := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (g' := fun _ ↦ 0)
    (H' := fun _ ↦ (2 : ℝ) ^ 2 • 1) hf (convex_closedBall a 1) isClosed_closedBall
    ⟨a, mem_closedBall_self zero_le_one⟩ (by simp) (by simp) (by simp) (by simp) (by simp)
  refine ⟨y, g, H, hrun, (hyH 0 le_rfl).1, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max
    (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 1) ^ 2 * Real.log (2 / 1))
    (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 1) ^ 2 *
      Real.log (2 * 1 * 2 ^ 2 / (1 * ε))))
  obtain ⟨j, -, hjQ, hj⟩ := hrun.exists_le_add (c := a - e) (xb := a) (by simp) two_pos
    (hyH 0 le_rfl).2 (fun x hx ↦ by
      rw [(hyH 0 le_rfl).1, mem_closedBall_zero_iff]
      linarith [mem_closedBall_iff_norm.1 hx, norm_le_norm_sub_add x a])
    (convex_closedBall a 1) (hf.subset (subset_univ _) (convex_closedBall a 1)) (by simp [he])
    one_pos subset_rfl one_pos
    (fun x _ ↦ by
      rw [← inner_sub_right]
      simpa [he] using real_inner_le_norm e (x - (a - e))) hε
    ((le_max_left _ _).trans_lt hk) ((le_max_right _ _).trans hk.le)
  exact ⟨j, hjQ, hj⟩

/-- For runs on the unit disk from the unit disk itself, the bound of [Nesterov, Theorem 3.2.11]
holds as printed for `k ≥ 10`, and with twice its constant for `k ≥ 12`, with the Lipschitz
condition on `B(x*, 1)` only. (`k ≥ 12` makes twice the volume term at most `1`.) -/
example {f : EuclideanSpace ℝ (Fin 2) → ℝ} {y g H} (h : IsEllipsoidRun f (closedBall 0 1) y g H)
    (hy : y 0 = 0) (hH : H 0 = (1 : ℝ) ^ 2 • 1) {xs : EuclideanSpace ℝ (Fin 2)}
    (hxs : xs ∈ closedBall 0 1) (hf : LipschitzOnWith 1 f (closedBall xs 1)) {k : ℕ}
    (hk : 10 ≤ k) : ∃ j < k, y j ∈ closedBall 0 1 ∧ f (y j) - f xs ≤ (8 / 9 : ℝ) ^ ((k : ℝ) / 2) ∧
      (12 ≤ k → ∃ j < k, y j ∈ closedBall 0 1 ∧
        f (y j) - f xs ≤ 2 * (8 / 9 : ℝ) ^ ((k : ℝ) / 2)) := by
  have hv : (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) /
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 1 := div_self
    (ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne).ne'
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hq : (1 - 1 / (((2 : ℕ) : ℝ) + 1) ^ 2) = 8 / 9 := by norm_num
  have hL : ∀ x ∈ closedBall xs 1, f x - f xs ≤ 1 * ‖x - xs‖ := fun x hx ↦
    (le_abs_self _).trans (by
      simpa [Real.dist_eq, dist_eq_norm] using
        hf.dist_le_mul x hx xs (mem_closedBall_self zero_le_one))
  have hμ := (measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
  have h0 : ∃ j < k, y j ∈ closedBall 0 1 := ⟨0, by omega, by rw [hy]; simp⟩
  obtain ⟨j, hj, hjQ, hle⟩ := h.exists_sub_le_of_two_pow_mul_le_of_le_one volume (by simp) one_pos
    hH (by rw [hy]) (convex_closedBall _ _) hxs hμ zero_le_one hL
    (by rw [hd]; exact two_sq_mul_ellipsoidRatio_two_pow_le hk)
    (by
      rw [hd, hy, hv, hq, Real.one_rpow, mul_one]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)) h0
  rw [hd, hy, hv, hq] at hle
  simp only [Real.one_rpow, mul_one, one_mul] at hle
  refine ⟨j, hj, hjQ, hle, fun hk' ↦ ?_⟩
  obtain ⟨i, hi, hiQ, hle⟩ := h.exists_sub_le_of_two_mul_le_one (k := k) volume (by simp) one_pos hH
    (by rw [hy]) (convex_closedBall _ _) hxs hμ zero_le_one hL
    (by
      rw [hd, hy, hv, hq, Real.one_rpow, mul_one]
      have h6 : (6 : ℝ) ≤ k / 2 := by
        have : (12 : ℝ) ≤ k := by exact_mod_cast hk'
        linarith
      have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 8 / 9) (by norm_num) h6
      norm_num at this ⊢
      linarith) h0
  rw [hd, hy, hv, hq] at hle
  simp only [Real.one_rpow, mul_one, one_mul] at hle
  exact ⟨i, hi, hiQ, hle⟩

/-- The lower bound for nonsmooth convex functions in `ℝ⁴` with `k = 3`, `M = R = 1`: on the bad
function, the best of the first four points of the subgradient method with steps of length `1/2` has
an error between `1/8` and `1/2`. -/
example (x0 : EuclideanSpace ℝ (Fin 4)) :
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 4))
      (xs : EuclideanSpace ℝ (Fin 4)), x 0 = x0 ∧ IsMinOn f univ xs ∧
      (∀ i ≤ 3, 1 / 8 ≤ f (x i) - f xs) ∧ ∃ i ≤ 3, f (x i) - f xs ≤ 1 / 2 := by
  obtain ⟨f, g, xs, -, -, h, -, hall⟩ :=
    NonsmoothLowerBound.exists_forall_le_sub_and_exists_sub_le (k := 3)
    (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal (M := 1) one_pos (R := 1) one_pos x0
  have h4 : √(((3 : ℕ) : ℝ) + 1) = 2 := by
    rw [show ((3 : ℕ) : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [h4] at hall
  let step := fun x ↦ x - ((1 / 2) / ‖g x‖) • g x
  obtain ⟨h1, i, hi, h2⟩ := hall (fun i ↦ step^[i] x0) (fun i ↦ (1 / 2) / ‖g (step^[i] x0)‖) rfl
    (fun i ↦ Function.iterate_succ_apply' _ _ _)
    fun i hi ↦ div_mul_cancel₀ _ (norm_ne_zero_iff.2 hi)
  refine ⟨f, fun i ↦ step^[i] x0, xs, rfl, h, fun i hi ↦ ?_, i, hi, ?_⟩
  · have := h1 i hi
    norm_num at this ⊢
    exact this
  · norm_num at h2 ⊢
    exact h2

/-- The lower bound for strongly convex functions on `ℓ²` with `k = 8`. -/
example (x0 : lp (fun _ : ℕ ↦ ℝ) 2) :=
  NonsmoothLowerBound.exists_forall_le_sub_of_strongConvexOn (k := 8) (M := 1) (μ := 1)
    ((default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal.comp
      (fun i : Fin 9 ↦ (i : ℕ)) Fin.val_injective) one_pos one_pos x0

/-- No method finds a point of every disk of radius `1/8` in the square `[-1, 1]²` with four calls
of a separation oracle. -/
example (A : List (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)) :=
  FeasibilityProblem.exists_forall_query_notMem two_pos A (R := 1) (ε := 1 / 8) (by norm_num)
    (N := 4) (by norm_num)

/-- The constant of [Nesterov, Theorem 3.2.11] is too small in the plane for the best of the first
`k` test points, `k = 1`. -/
example := EllipsoidMethodCounterexample.exists_lt_sub (E := EuclideanSpace ℝ (Fin 2)) volume
  (by simp) (M := 1) one_pos (R := 1) one_pos

/-! ### `CuttingPlaneModel`, `KelleyLowerBound`, `LevelMethod` -/

/-- An oracle for `|y|`: `1` for `y ≥ 0`, `-1` for `y < 0`. -/
noncomputable def absOracle (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

theorem hasSubgradientAt_absOracle {Q : Set ℝ} {y : ℝ} (hy : y ∈ Q) :
    HasSubgradientAt ((fun y : ℝ ↦ ((|y| : ℝ) : EReal)) + convexIndicator Q) (absOracle y) y := by
  refine HasSubgradientAt.coe_add_convexIndicator (hasSubgradientAt_coe_iff.2 fun z ↦ ?_) hy
  have hi : ⟪z - y, absOracle y⟫_ℝ = absOracle y * (z - y) := by simp [mul_comm]
  rw [hi, absOracle]
  split_ifs with h
  · rw [abs_of_nonneg h]
    linarith [le_abs_self z]
  · rw [abs_of_neg (not_le.1 h)]
    linarith [neg_le_abs z]

theorem norm_absOracle (y : ℝ) : ‖absOracle y‖ = 1 := by
  rw [absOracle]
  split_ifs <;> simp

/-- Kelley's method for `|y|` on `[-1, 1]` from `1`: a run exists, its gap tends to `0`, and since
the oracle returns only the cuts `y` and `-y`, one of the first three test points is `0`. -/
example : ∃ x : ℕ → ℝ, x 0 = 1 ∧ IsKelleyRun (|·|) (Icc (-1) 1) x (absOracle ∘ x) ∧
    Tendsto (CuttingPlaneModel.gap (|·|) x (absOracle ∘ x) (Icc (-1) 1)) atTop (nhds 0) ∧
    ∃ j ≤ 2, x j = 0 := by
  obtain ⟨x, h0, hx⟩ := exists_isKelleyRun (f := (|·|)) isCompact_Icc
    (fun y hy ↦ hasSubgradientAt_absOracle hy) (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  refine ⟨x, h0, hx, hx.tendsto_gap isCompact_Icc.totallyBounded
    fun i ↦ (norm_absOracle _).le, ?_⟩
  classical
  have hS : ∀ i, linearizationCut (|·|) ((absOracle ∘ x) i) (x i) ∈
      ({fun y ↦ y, fun y ↦ -y} : Finset (ℝ → ℝ)) := fun i ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases le_or_gt 0 (x i) with h | h
    · left
      funext y
      simp [linearizationCut, absOracle, h, abs_of_nonneg h]
    · right
      funext y
      simp only [linearizationCut, absOracle, Function.comp_apply, not_le.2 h, ite_false,
        abs_of_neg h, RCLike.inner_apply, conj_trivial]
      ring
  obtain ⟨j, hj, hmin⟩ := hx.exists_isMinOn_of_finite fun i _ ↦ hS i
  refine ⟨j, hj.trans Finset.card_le_two, abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))⟩
  simpa using hmin (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)

/-- The level method for `|y|` on `[-1, 1]` from `1` with the best parameter: the gap is `2` at the
start and at most `1 / 10` after `1600` test points. -/
example : ∃ x : ℕ → ℝ, x 0 = 1 ∧ IsLevelRun (|·|) (Icc (-1) 1) (1 / (2 + √2)) x (absOracle ∘ x) ∧
    CuttingPlaneModel.gap (|·|) x (absOracle ∘ x) (Icc (-1) 1) 0 = 2 ∧
    CuttingPlaneModel.gap (|·|) x (absOracle ∘ x) (Icc (-1) 1) 1599 ≤ 1 / 10 ∧
    ∃ i ≤ 1599, |x i| ≤ 1 / 10 := by
  have hb : Bornology.IsBounded (Icc (-1 : ℝ) 1) := isBounded_Icc _ _
  obtain ⟨x, h0, hx⟩ := exists_isLevelRun (f := (|·|)) (α := 1 / (2 + √2)) hb
    isClosed_Icc.isComplete (convex_Icc _ _) (by positivity)
    (fun y hy ↦ hasSubgradientAt_absOracle hy) (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  have hD : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ‖y - z‖ ≤ 2 := fun y hy z hz ↦ by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
  have hgap := hx.gap_le_two_mul_div_sqrt (k := 1599) (convex_Icc _ _)
    (fun i _ ↦ (norm_absOracle _).le) hD
  rw [show ((1599 : ℕ) : ℝ) + 1 = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hgap
  have hgap' : CuttingPlaneModel.gap (|·|) x (absOracle ∘ x) (Icc (-1) 1) 1599 ≤ 1 / 10 :=
    hgap.trans (by norm_num)
  refine ⟨x, h0, hx, ?_, hgap', ?_⟩
  · have hm : ∀ z, CuttingPlaneModel.model (|·|) x (absOracle ∘ x) 0 z = z := fun z ↦ by
      simp [CuttingPlaneModel.model, linearizationCut, absOracle, h0]
    rw [CuttingPlaneModel.gap, CuttingPlaneModel.minValue_eq (z := -1) (by norm_num)
      fun z hz ↦ by simpa [hm] using hz.1, hm]
    norm_num [bestValue, h0]
  · obtain ⟨i, hi, hrec⟩ := exists_le_and_apply_eq_bestValue (|·|) x 1599
    have h := CuttingPlaneModel.bestValue_sub_le_gap (z := 0)
      (CuttingPlaneModel.bddBelow_model_image hb (|·|) x (absOracle ∘ x) 1599)
      (fun i _ ↦ hx.hasSubgradientAt i) (by norm_num)
    rw [← hrec, abs_zero, sub_zero] at h
    exact ⟨i, hi, h.trans hgap'⟩

/-- The slow run of Kelley's method on the unit ball of `ℝ × ℝ³`. -/
example := KelleyLowerBound.exists_isKelleyRun_rpow_le (E := EuclideanSpace ℝ (Fin 3)) (by simp)

/-- A run of Kelley's method on the unit ball of `ℝ × ℓ²` with constant record value. -/
example := KelleyLowerBound.exists_isKelleyRun_bestValue_eq_one
  (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal

/-- The level method on the bad function in `ℝ⁴`, `M = R = 1`: after four test points the record
value is between `1 / 8` and `2` above the minimum. -/
example (x0 : EuclideanSpace ℝ (Fin 4)) :
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 4))
      (xs : EuclideanSpace ℝ (Fin 4)), IsLevelRun f (closedBall x0 1) (1 / (2 + √2)) x g ∧
      IsMinOn f univ xs ∧ 1 / 8 ≤ bestValue f x 3 - f xs ∧
      bestValue f x 3 - f xs ≤ 2 := by
  obtain ⟨f, G, xs, hG, -, hmin, hxs, hall⟩ :=
    NonsmoothLowerBound.exists_forall_isLevelRun (k := 3)
      (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal (M := 1) one_pos (R := 1) one_pos x0
  obtain ⟨x, h0, hx⟩ := exists_isLevelRun (f := f) (α := 1 / (2 + √2)) isBounded_closedBall
    isClosed_closedBall.isComplete (convex_closedBall x0 1) (by positivity)
    (fun y hy ↦ (hG y).coe_add_convexIndicator hy) (mem_closedBall_self zero_le_one)
  obtain ⟨h1, h2⟩ := hall _ x (by positivity) h0 hx
  have h2 := (h2 rfl).1
  have h4 : √(((3 : ℕ) : ℝ) + 1) = 2 := by
    rw [show ((3 : ℕ) : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [h4] at h1 h2
  refine ⟨f, x, _, xs, hx, hmin, by norm_num at h1 ⊢; exact h1, ?_⟩
  refine (CuttingPlaneModel.bestValue_sub_le_gap (CuttingPlaneModel.bddBelow_model_image
    isBounded_closedBall f x (G ∘ x) 3) (fun i _ ↦ hx.hasSubgradientAt i) hxs).trans (h2.trans ?_)
  norm_num

end NonsmoothComplexity

/-! ### `BregmanDistance`, `BregmanProx`, `MirrorDescent`, `EntropicMirrorDescent` -/

section MirrorDescent

open Topology
open scoped InnerProductSpace

/-- The loss `(sign (y 0 - 1/4), 0)`, a subgradient of `y ↦ |y 0 - 1/4|` on `ℝ²`. -/
noncomputable def quarterLoss (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![if 1 / 4 ≤ y 0 then 1 else -1, 0]

theorem quarterLoss_le (x y : Fin 2 → ℝ) :
    |x 0 - 1 / 4| + ∑ i, quarterLoss x i * (y i - x i) ≤ |y 0 - 1 / 4| := by
  simp only [quarterLoss, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    add_zero]
  split_ifs with h
  · rw [abs_of_nonneg (by linarith)]
    linarith [le_abs_self (y 0 - 1 / 4)]
  · rw [abs_of_neg (by linarith)]
    linarith [neg_abs_le (y 0 - 1 / 4)]

theorem abs_quarterLoss_le (y : Fin 2 → ℝ) (i : Fin 2) : |quarterLoss y i| ≤ 1 := by
  fin_cases i
  · simp only [quarterLoss]
    split_ifs <;> simp
  · simp [quarterLoss]

/-- The run of entropic mirror descent on the simplex of `ℝ²` from `(1/2, 1/2)` with the losses
`A k (x k)` and the steps `τ k`. -/
noncomputable def entropicRun (A : ℕ → (Fin 2 → ℝ) → Fin 2 → ℝ) (τ : ℕ → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => fun _ ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹
  | k + 1 => entropicStep (entropicRun A τ k) (τ k • A k (entropicRun A τ k))

theorem quarter_mem : ![1 / 4, 3 / 4] ∈ probabilitySimplex (Fin 2) := by
  refine ⟨fun i ↦ ?_, by norm_num [Fin.sum_univ_two]⟩
  fin_cases i <;> norm_num

/-- `log 2 < 1` in the form in which the rates below use it. -/
theorem sqrt_two_mul_log_two_le : √(2 * Real.log ((Fintype.card (Fin 2) : ℕ) : ℝ)) ≤ 6 / 5 := by
  rw [Fintype.card_fin, Real.sqrt_le_left (by norm_num)]
  have := Real.log_two_lt_d9
  push_cast
  linarith

/-- One multiplicative update: from `(1/2, 1/2)` with the exponents `(-log 3, 0)` to
`(1/4, 3/4)`. -/
example : entropicStep (fun _ : Fin 2 ↦ 1 / 2) ![Real.log 3, 0] = ![1 / 4, 3 / 4] := by
  have h : Real.exp (-Real.log 3) = 1 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  funext i
  fin_cases i <;> simp [entropicStep, Fin.sum_univ_two, h] <;> norm_num

/-- Pinsker's inequality for `(1, 0)` and `(1/2, 1/2)`: `1 / 2 ≤ log 2`. -/
example : 1 / 2 ≤ relativeEntropy ![1, 0] (fun _ : Fin 2 ↦ 1 / 2) := by
  have h := half_sum_abs_sub_sq_le_relativeEntropy (x := ![1, 0]) (y := fun _ : Fin 2 ↦ 1 / 2)
    ⟨fun i ↦ by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩ (fun _ h ↦ by norm_num at h)
  norm_num [Fin.sum_univ_two, abs_of_pos] at h ⊢
  linarith

/-- Entropic mirror descent for `|y 0 - 1/4|` on the simplex of `ℝ²` with the constant steps for
the horizon `400`: some iterate, and the mean of the iterates, are within `6 / 100` of the
minimum. -/
example : ∃ x : ℕ → Fin 2 → ℝ, (∀ i, x 0 i = 1 / 2) ∧ x 1 ≠ x 0 ∧
    (∃ i ≤ 399, |x i 0 - 1 / 4| ≤ 6 / 100) ∧
    |((399 + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (399 + 1), x k) 0 - 1 / 4| ≤ 6 / 100 := by
  set τ : ℝ := √(2 * Real.log ((Fintype.card (Fin 2) : ℕ) : ℝ)) / (1 * √(((399 : ℕ) : ℝ) + 1))
  set x := entropicRun (fun _ ↦ quarterLoss) fun _ ↦ τ
  have hτ : 0 < τ := div_pos (Real.sqrt_pos.2 (mul_pos two_pos (Real.log_pos (by simp))))
    (by positivity)
  have h20 : √(((399 : ℕ) : ℝ) + 1) = 20 := by
    rw [show ((399 : ℕ) : ℝ) + 1 = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbd : √(2 * Real.log ((Fintype.card (Fin 2) : ℕ) : ℝ)) * 1 / √(((399 : ℕ) : ℝ) + 1) ≤
      6 / 100 := by
    rw [h20]
    linarith [sqrt_two_mul_log_two_le]
  have h1 := entropicDescent_bestValue_sub_le_of_const (N := 399) (L := 1)
    (f := fun y ↦ |y 0 - 1 / 4|) (x := x) (a := fun k ↦ quarterLoss (x k)) rfl (fun _ _ ↦ rfl)
    (fun k _ y _ ↦ quarterLoss_le (x k) y) (fun k _ ↦ abs_quarterLoss_le (x k)) quarter_mem
  have hf : ConvexOn ℝ (probabilitySimplex (Fin 2)) fun y ↦ |y 0 - 1 / 4| := by
    refine ⟨convex_probabilitySimplex, fun y _ z _ b c hb hc hbc ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show b * y 0 + c * z 0 - 1 / 4 = b * (y 0 - 1 / 4) + c * (z 0 - 1 / 4) by
      linear_combination (1 / 4 : ℝ) * hbc]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hc]
  have h2 := entropicDescent_average_sub_le_of_const (N := 399) (L := 1) hf (x := x)
    (a := fun k ↦ quarterLoss (x k)) rfl (fun _ _ ↦ rfl)
    (fun k _ y _ ↦ quarterLoss_le (x k) y) (fun k _ ↦ abs_quarterLoss_le (x k)) quarter_mem
  refine ⟨x, fun i ↦ ?_, fun h ↦ ?_, ?_, ?_⟩
  · change ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ = 1 / 2
    norm_num
  · have h3 : x 1 0 = x 0 0 := congrFun h 0
    have hx0 : x 0 = fun _ ↦ (1 / 2 : ℝ) := by
      funext i
      change ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ = 1 / 2
      norm_num
    have hx1 : x 1 = entropicStep (x 0) (τ • quarterLoss (x 0)) := rfl
    rw [hx1, hx0] at h3
    have hexp : Real.exp (-τ) < 1 := by
      simpa using hτ
    have hpos := Real.exp_pos (-τ)
    norm_num [entropicStep, quarterLoss, Fin.sum_univ_two] at h3
    rw [div_eq_iff (by positivity)] at h3
    linarith
  · obtain ⟨i, hi, he⟩ := exists_le_and_apply_eq_bestValue
      (fun y : Fin 2 → ℝ ↦ |y 0 - 1 / 4|) x 399
    refine ⟨i, hi, ?_⟩
    have h3 := h1.trans hbd
    rw [← he] at h3
    simpa using h3
  · have h3 := h2.trans hbd
    simpa using h3

/-- The same with steps that do not depend on the horizon. -/
example : ∃ i ≤ 2499, |entropicRun (fun _ ↦ quarterLoss) (fun k ↦ √2 / (1 * √((k : ℝ) + 1))) i 0 -
    1 / 4| ≤ (17 / 10 + Real.log 2500) / 50 := by
  set x := entropicRun (fun _ ↦ quarterLoss) fun k ↦ √2 / (1 * √((k : ℝ) + 1))
  have h1 := entropicDescent_bestValue_sub_le_of_dynamic (N := 2499) (L := 1)
    (f := fun y ↦ |y 0 - 1 / 4|) (x := x) (a := fun k ↦ quarterLoss (x k)) rfl (fun _ _ ↦ rfl)
    (fun k _ y _ ↦ quarterLoss_le (x k) y) one_pos (fun k _ ↦ abs_quarterLoss_le (x k)) quarter_mem
  obtain ⟨i, hi, he⟩ := exists_le_and_apply_eq_bestValue
    (fun y : Fin 2 → ℝ ↦ |y 0 - 1 / 4|) x 2499
  refine ⟨i, hi, ?_⟩
  rw [← he] at h1
  have h50 : √(((2499 : ℕ) : ℝ) + 1) = 50 := by
    rw [show ((2499 : ℕ) : ℝ) + 1 = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h50, show ((2499 : ℕ) : ℝ) + 1 = 2500 by norm_num, Fintype.card_fin] at h1
  have hl := Real.log_two_lt_d9
  have hl' : 0 < Real.log 2500 := Real.log_pos (by norm_num)
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h3 : |x i 0 - 1 / 4| ≤ 1 * (Real.log 2 + 1 + Real.log 2500) / (√2 * 50) := by simpa using h1
  refine h3.trans ?_
  generalize Real.log 2500 = l at hl' ⊢
  have h4 : (17 / 10 + l) * 1 ≤ (17 / 10 + l) * √2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Multiplicative weights for the alternating losses `(1, 0), (0, 1), (1, 0), …`: the regret
after `200` rounds is at most `24`. -/
example : ∃ x : ℕ → Fin 2 → ℝ, (∀ i, x 0 i = 1 / 2) ∧ ∀ u ∈ probabilitySimplex (Fin 2),
    ∑ k ∈ Finset.range 200, ∑ i, (if Even k then ![1, 0] else ![0, 1] : Fin 2 → ℝ) i *
      (x k i - u i) ≤ 24 := by
  set A : ℕ → Fin 2 → ℝ := fun k ↦ if Even k then ![1, 0] else ![0, 1]
  refine ⟨entropicRun (fun k _ ↦ A k)
    fun _ ↦ √(2 * Real.log ((Fintype.card (Fin 2) : ℕ) : ℝ) / (200 : ℕ)) / 1, fun i ↦ ?_,
    fun u hu ↦ ?_⟩
  · change ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ = 1 / 2
    norm_num
  have h1 := multiplicativeWeights_regret_le_sqrt (N := 200) (L := 1) (a := A)
    (x := entropicRun (fun k _ ↦ A k)
      fun _ ↦ √(2 * Real.log ((Fintype.card (Fin 2) : ℕ) : ℝ) / (200 : ℕ)) / 1) rfl
    (fun _ _ ↦ rfl) (fun k _ i ↦ by
      simp only [A]
      split_ifs <;> fin_cases i <;> simp) hu
  refine h1.trans ?_
  rw [one_mul, Real.sqrt_le_left (by norm_num), Fintype.card_fin]
  have := Real.log_two_lt_d9
  push_cast
  linarith

/-- The projected subgradient method for `|y 0 - 1/4|` on the simplex of `ℝ²`, from
`(1/2, 1/2)`. -/
example : ∃ x : ℕ → EuclideanSpace ℝ (Fin 2), (∀ i, x 0 i = 1 / 2) ∧
    ∃ i ≤ 99, |x i 0 - 1 / 4| ≤ 1 / 10 := by
  set C : Set (EuclideanSpace ℝ (Fin 2)) := {y | y.ofLp ∈ probabilitySimplex (Fin 2)}
  set τ : ℝ := √(1 - ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹) / (1 * √(((99 : ℕ) : ℝ) + 1))
  set a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    WithLp.toLp 2 (quarterLoss y.ofLp)
  have hC : Convex ℝ C := fun y hy z hz b c hb hc hbc ↦ convex_probabilitySimplex hy hz hb hc hbc
  have hCc : IsClosed C := isCompact_probabilitySimplex.isClosed.preimage (PiLp.continuous_ofLp 2 _)
  have hne : C.Nonempty := ⟨WithLp.toLp 2 ![1 / 4, 3 / 4], quarter_mem⟩
  have hex : ∀ y, ∃ z, IsProxAt (convexIndicator C) z (y - τ • a y) := fun y ↦
    exists_isProxAt_convexIndicator hne hCc.isComplete hC _
  choose S hS using hex
  set x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    S^[k] (WithLp.toLp 2 fun _ ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹)
  have h1 := projectedSubgradient_simplex_bestValue_sub_le (N := 99) (L := 1)
    (f := fun y ↦ |y 0 - 1 / 4|) (x := x) (a := fun k ↦ a (x k))
    (u := WithLp.toLp 2 ![1 / 4, 3 / 4]) (fun _ ↦ rfl)
    (fun k _ ↦ by
      change IsProxAt _ (S^[k + 1] _) _
      rw [Function.iterate_succ_apply']
      exact hS _)
    (fun k _ y _ ↦ by
      have := quarterLoss_le (x k).ofLp y.ofLp
      simpa [PiLp.inner_apply, mul_comm] using this)
    (fun k _ ↦ by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_one]
      simp only [a, quarterLoss, Fin.sum_univ_two]
      split_ifs <;> simp)
    quarter_mem
  obtain ⟨i, hi, he⟩ := exists_le_and_apply_eq_bestValue
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 0 - 1 / 4|) x 99
  refine ⟨x, fun i ↦ ?_, i, hi, ?_⟩
  · change ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ = 1 / 2
    norm_num
  rw [← he, show ((99 : ℕ) : ℝ) + 1 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have h2 : √(1 - ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    norm_num
  have h3 : |x i 0 - 1 / 4| ≤ √(1 - ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹) * 1 / 10 := by
    simpa using h1
  linarith

theorem abs_add_absOracle_le (x y : ℝ) : |x| + innerSL ℝ (absOracle x) (y - x) ≤ |y| := by
  have hi : ⟪absOracle x, y - x⟫_ℝ = absOracle x * (y - x) := by simp [mul_comm]
  rw [innerSL_apply_apply, hi, absOracle]
  split_ifs with h
  · rw [abs_of_nonneg h]
    linarith [le_abs_self y]
  · rw [abs_of_neg (not_le.1 h)]
    linarith [neg_le_abs y]

/-- `y² / 2` on `[-1, 1]` as the distance generating function on `ℝ`. -/
theorem strongConvexOn_half_sq_Icc :
    StrongConvexOn (Icc (-1 : ℝ) 1) 1 fun y : ℝ ↦ ‖y‖ ^ 2 / 2 :=
  strongConvexOn_half_norm_sq (convex_Icc _ _)

/-- A run of mirror descent (`mirror-C`) for `|y| + |y|` on `[-1, 1]` from `1`, where the second
`|y|` is kept in the step, with the dynamic steps: existence and the rate. -/
example : ∃ x : ℕ → ℝ, x 0 = 1 ∧ (∀ k, x k ∈ Icc (-1 : ℝ) 1) ∧
    bestValue (fun y ↦ |y| + |y|) x 99 ≤
      (1 / 2 + √2 + 1 + Real.log 100) / (√2 * 10) := by
  have hco : ConvexOn ℝ (Icc (-1 : ℝ) 1) fun y : ℝ ↦ |y| :=
    (convexOn_norm (convex_Icc (-1 : ℝ) 1)).congr fun _ _ ↦ rfl
  obtain ⟨x, h0, hx⟩ := exists_forall_isMirrorStep isClosed_Icc strongConvexOn_half_sq_Icc one_pos
    (fun y _ ↦ (hasFDerivAt_half_norm_sq y).hasFDerivWithinAt) hco
    continuous_abs.continuousOn.lowerSemicontinuousOn (fun _ y ↦ innerSL ℝ (absOracle y))
    (T := fun k _ ↦ √(2 * 1) / (1 * √((k : ℝ) + 1))) (fun _ _ _ ↦ by positivity)
    (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  have h1 := mirrorDescent_bestValue_add_sub_le_of_dynamic (N := 99) (L := 1) (m := 0) (u := 0)
    (f := fun y ↦ |y|) strongConvexOn_half_sq_Icc one_pos (by norm_num [h0]) (fun k _ ↦ hx k)
    (fun k _ ↦ (hasFDerivAt_half_norm_sq (x k)).hasFDerivWithinAt)
    (fun k _ y _ ↦ abs_add_absOracle_le (x k) y) (by norm_num) one_pos
    (fun k _ ↦ by rw [innerSL_apply_norm, norm_absOracle]) (fun k _ ↦ abs_nonneg (x k))
  refine ⟨x, h0, fun k ↦ ?_, ?_⟩
  · exact mem_of_forall_isMirrorStep (N := k) (by norm_num [h0]) (fun j _ ↦ hx j) k le_rfl
  · rw [bregmanDist_half_norm_sq, h0, show ((99 : ℕ) : ℝ) + 1 = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at h1
    norm_num at h1 ⊢
    exact h1

/-- Convergence of the best value of mirror descent for `|y|` on `[-1, 1]` with the steps
`1 / (k + 1)`. -/
example : ∃ x : ℕ → ℝ, x 0 = 1 ∧ Tendsto (bestValue (fun y ↦ |y|) x) atTop (𝓝 0) := by
  obtain ⟨x, h0, hx⟩ := exists_forall_isMirrorStep isClosed_Icc strongConvexOn_half_sq_Icc one_pos
    (fun y _ ↦ (hasFDerivAt_half_norm_sq y).hasFDerivWithinAt)
    (convexOn_const (0 : ℝ) (convex_Icc (-1 : ℝ) 1)) lowerSemicontinuousOn_const
    (fun _ y ↦ innerSL ℝ (absOracle y)) (T := fun k _ ↦ 1 / ((k : ℝ) + 1))
    (fun _ _ _ ↦ by positivity) (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num)
  refine ⟨x, h0, mirrorDescent_tendsto_bestValue (L := 1) (t := fun k ↦ 1 / ((k : ℝ) + 1))
    strongConvexOn_half_sq_Icc one_pos (by norm_num [h0]) hx
    (fun k ↦ (hasFDerivAt_half_norm_sq (x k)).hasFDerivWithinAt) (fun _ ↦ by positivity)
    (fun k y _ ↦ abs_add_absOracle_le (x k) y)
    (fun k ↦ by rw [innerSL_apply_norm, norm_absOracle]) ?_ ⟨0, by norm_num⟩ ?_⟩
  · refine IsLeast.isGLB ⟨⟨0, by norm_num, abs_zero⟩, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    exact abs_nonneg y
  · have hs : Summable fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      refine this.congr fun k ↦ ?_
      push_cast
      rw [div_pow, one_pow]
    exact hs.hasSum.tendsto_sum_nat.div_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- The minimizer `e⁻¹` of `x log x + ι_[0,1]` is a point where `x log x` (as an extended valued
function with domain `[0, ∞)`) has a subgradient: here `1` lies in the interior of the domain. -/
example : (subdifferential ((fun x : ℝ ↦ ((x * Real.log x : ℝ) : EReal)) + convexIndicator (Ici 0))
      (Real.exp (-1))).Nonempty := by
  have hz : IsMinOn (((fun x : ℝ ↦ ((x * Real.log x : ℝ) : EReal)) +
      convexIndicator (Ici 0)) + convexIndicator (Icc (0 : ℝ) 1)) univ (Real.exp (-1)) := by
    have he := Real.exp_pos (-1)
    have he1 : Real.exp (-1) ≤ 1 := by simp
    refine isMinOn_univ_iff.2 fun y ↦ ?_
    rw [Pi.add_apply, Pi.add_apply, convexIndicator_of_mem (mem_Ici.2 he.le),
      convexIndicator_of_mem (show Real.exp (-1) ∈ Icc (0 : ℝ) 1 from ⟨he.le, he1⟩), add_zero,
      add_zero, Real.log_exp]
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [Pi.add_apply, Pi.add_apply, convexIndicator_of_mem hy, add_zero,
        convexIndicator_of_mem (mem_Ici.2 hy.1), add_zero, EReal.coe_le_coe_iff]
      rcases hy.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simp [he.le]
      · have h1 := Real.add_one_le_exp (-1 - Real.log y)
        rw [Real.exp_sub, Real.exp_log h0, le_div_iff₀ h0] at h1
        linarith
    · rw [Pi.add_apply _ (convexIndicator (Icc (0 : ℝ) 1)), convexIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot]
      · exact le_top
      · rw [Pi.add_apply]
        by_cases h0 : y ∈ Ici (0 : ℝ)
        · simp [convexIndicator_of_mem h0, -EReal.coe_mul]
        · simp [convexIndicator_of_notMem h0, -EReal.coe_mul]
  have hdom : ∀ x : ℝ, 0 ≤ x → x ∈ effectiveDomain
      ((fun x : ℝ ↦ ((x * Real.log x : ℝ) : EReal)) + convexIndicator (Ici 0)) := fun x hx ↦ by
    rw [mem_effectiveDomain, Pi.add_apply, convexIndicator_of_mem (mem_Ici.2 hx), add_zero]
    exact EReal.coe_lt_top _
  refine nonempty_subdifferential_of_isMinOn_add_of_mem_interior (y₀ := 1)
    (convexFun_coe_add_convexIndicator_iff.2 Real.convexOn_mul_log)
    ⟨fun x ↦ ?_, 1, hdom 1 zero_le_one⟩
    (convexFun_convexIndicator_iff.2 (convex_Icc _ _))
    (isProper_convexIndicator_iff.2 ⟨0, by norm_num⟩) ?_ ?_ hz
  · rcases lt_or_ge x 0 with hx | hx
    · rw [Pi.add_apply, convexIndicator_of_notMem (show x ∉ Ici (0 : ℝ) from not_le.2 hx),
        EReal.coe_add_top]
      exact bot_lt_top
    · rw [Pi.add_apply, convexIndicator_of_mem (mem_Ici.2 hx), add_zero]
      exact EReal.bot_lt_coe _
  · exact mem_interior.2 ⟨Ioi 0, fun x hx ↦ hdom x (le_of_lt hx), isOpen_Ioi, mem_Ioi.2 one_pos⟩
  · rw [effectiveDomain_convexIndicator]
    norm_num

/-- A mirror step for `g = -log`, whose domain `(0, ∞)` is not closed, with `ω = y² / 2`: from every
`x` there is exactly one step with the functional `0` and step size `1`, and it is positive. -/
example (x : ℝ) :
    ∃! x', 0 < x' ∧ IsMirrorStep (Ioi 0) (fun y ↦ -Real.log y) (innerSL ℝ) 1 0 x x' := by
  set g : ℝ → EReal := (fun y ↦ ((-Real.log y : ℝ) : EReal)) + convexIndicator (Ioi 0) with hg
  have hgs : ∀ {y : ℝ}, 0 < y → g y = ((-Real.log y : ℝ) : EReal) := fun hy ↦ by
    simp [hg, convexIndicator_of_mem (mem_Ioi.2 hy)]
  have hgn : ∀ {y : ℝ}, y ≤ 0 → g y = ⊤ := fun {y} hy ↦ by
    rw [hg, Pi.add_apply, convexIndicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.2 hy),
      EReal.coe_add_top]
  have hdom : effectiveDomain g = Ioi 0 := by
    ext y
    rw [mem_effectiveDomain, mem_Ioi]
    rcases lt_or_ge 0 y with hy | hy
    · simp [hgs hy, hy, -EReal.coe_neg]
    · simp [hgn hy, not_lt.2 hy]
  have hgl : LowerSemicontinuous g := by
    intro y c hc
    change c < g y at hc
    rcases lt_or_ge 0 y with hy | hy
    · rw [hgs hy] at hc
      have h1 : ContinuousAt (fun z : ℝ ↦ ((-Real.log z : ℝ) : EReal)) y :=
        continuous_coe_real_ereal.continuousAt.comp (Real.continuousAt_log hy.ne').neg
      filter_upwards [h1.eventually (lt_mem_nhds hc), lt_mem_nhds hy] with z hz hz0
      change c < g z
      rwa [hgs hz0]
    · rw [hgn hy] at hc
      obtain ⟨r, hcr, -⟩ := EReal.lt_iff_exists_real_btwn.1 hc
      filter_upwards [gt_mem_nhds (hy.trans_lt (Real.exp_pos (-r)))] with z hz
      change c < g z
      rcases lt_or_ge 0 z with hz0 | hz0
      · rw [hgs hz0]
        refine hcr.trans (EReal.coe_lt_coe_iff.2 ?_)
        have := (Real.log_lt_iff_lt_exp hz0).2 hz
        linarith
      · rw [hgn hz0]
        exact hc
  have hgp : IsProper g := by
    refine ⟨fun y ↦ ?_, 1, by rw [hdom]; exact mem_Ioi.2 one_pos⟩
    rcases lt_or_ge 0 y with hy | hy
    · rw [hgs hy]
      exact EReal.bot_lt_coe _
    · simp [hgn hy]
  have hωd : effectiveDomain (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) = univ :=
    eq_univ_of_forall fun y ↦ EReal.coe_lt_top _
  have h := existsUnique_isMirrorStep_mem_interior (g := g) (σ := 1) (t := 1)
    (ω := fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) (w' := innerSL ℝ)
    (convexFun_coe_add_convexIndicator_iff.2 strictConcaveOn_log_Ioi.concaveOn.neg) hgp hgl
    (convexFun_coe_iff.2 ((strongConvexOn_half_norm_sq convex_univ).strictConvexOn
      one_pos).convexOn)
    (isProper_coe _)
    (Continuous.lowerSemicontinuous_coe (by fun_prop))
    (by rw [hωd]; exact subset_univ _)
    (by simpa only [EReal.toReal_coe] using strongConvexOn_half_norm_sq (hdom ▸ convex_Ioi 0))
    one_pos (fun b _ _ ↦ ⟨by rw [hωd, interior_univ]; exact mem_univ b, by
      simpa only [EReal.toReal_coe] using hasFDerivAt_half_norm_sq b⟩)
    ⟨1, by rw [hdom]; exact mem_Ioi.2 one_pos, by rw [hωd, interior_univ]; exact mem_univ _⟩ one_pos
    0 x
  rw [hdom, hωd, interior_univ, inter_univ] at h
  refine (existsUnique_congr fun x' ↦ and_congr_right fun hx' ↦ ?_).1 h
  refine and_congr_right fun _ ↦ forall₂_congr fun y hy ↦ ?_
  beta_reduce
  rw [hgs hx', hgs hy, EReal.toReal_coe, EReal.toReal_coe]

/-- Entropic mirror descent on the part `y 0 ≤ 1/3` of the simplex of `ℝ²`, from `(1/4, 3/4)`: a run
with positive iterates exists, for the losses `(1, 0)` and the steps `1`. -/
example : ∃ x : ℕ → PiLp 1 fun _ : Fin 2 ↦ ℝ, x 0 = WithLp.toLp 1 ![1 / 4, 3 / 4] ∧
    ∀ k, (∀ i, 0 < x k i) ∧ IsMirrorStep (l1Simplex (Fin 2) ∩ {y | y 0 ≤ 1 / 3}) 0 negEntropyDeriv 1
      (l1Dual ![1, 0]) (x k) (x (k + 1)) := by
  have hcont : ∀ i, Continuous fun y : PiLp 1 fun _ : Fin 2 ↦ ℝ ↦ y i := fun i ↦
    (PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 2 ↦ ℝ) i).continuous
  refine exists_forall_isMirrorStep_negEntropy (T := fun _ _ ↦ 1)
    ((isCompact_probabilitySimplex.isClosed.preimage (PiLp.continuous_ofLp 1 _)).inter
      (isClosed_le (hcont 0) continuous_const))
    (strongConvexOn_negEntropy.1.inter fun y hy z hz b c hb hc hbc ↦ ?_) inter_subset_left
    (fun _ _ ↦ l1Dual ![1, 0]) (fun _ _ ↦ one_pos) ⟨quarter_mem, by norm_num⟩ fun i ↦ ?_
  · change b * y 0 + c * z 0 ≤ 1 / 3
    have h1 : y 0 ≤ 1 / 3 := hy
    have h2 : z 0 ≤ 1 / 3 := hz
    nlinarith
  · fin_cases i <;> norm_num

end MirrorDescent

/-! ### `EssentiallySmooth`, `LegendreFunction`, `LegendreExamples` -/

section LegendreFunctions

open Topology Gradient Bornology
open scoped InnerProductSpace

/-- `ConvexFun.tendsto_norm_fderiv_atTop_iff` for the Burg entropy at the boundary point `0`: the
slopes of `-log` at `t`, in the direction of `1`, tend to `-∞`. -/
example : Tendsto (fun t : ℝ ↦ fderiv ℝ (fun z ↦ (burgReal z).toReal) (0 + t • (1 - 0)) (1 - 0))
    (𝓝[>] 0) atBot := by
  have h := isLegendre_burgReal
  have hi : interior (effectiveDomain burgReal) = Ioi 0 := by
    rw [effectiveDomain_burgReal, interior_Ioi]
  exact (h.convexFun.tendsto_norm_fderiv_atTop_iff h.isProper h.differentiableAt
    (by rw [hi]; exact mem_Ioi.2 one_pos) (by rw [hi, closure_Ioi]; exact self_mem_Ici)).1
    (h.tendsto_norm_fderiv 0 (by rw [hi, frontier_Ioi]; rfl))

/-- `ConvexFun.isEssentiallySmooth_iff_forall_subsingleton`: the entropy has at most one subgradient
at each point, and none at `0`. -/
example : (∀ x, (subdifferential entropyReal x).Subsingleton) ∧ subdifferential entropyReal 0 = ∅ :=
  ⟨(isLegendre_entropyReal.convexFun.isEssentiallySmooth_iff_forall_subsingleton
      isLegendre_entropyReal.lowerSemicontinuous isLegendre_entropyReal.isProper).1
      isLegendre_entropyReal.toIsEssentiallySmooth,
    isLegendre_entropyReal.subdifferential_eq_empty
      (by rw [effectiveDomain_entropyReal, interior_Ici]; exact self_notMem_Ioi)⟩

/-- `ConvexFun.hasGradientAt_of_subdifferential_eq_singleton` for the entropy at `1`. -/
example : HasGradientAt (fun y ↦ (entropyReal y).toReal) (Real.log 1 + 1) 1 :=
  (isLegendre_entropyReal.convexFun.hasGradientAt_of_subdifferential_eq_singleton (by
    rw [isLegendre_entropyReal.subdifferential_eq_singleton (by
      rw [effectiveDomain_entropyReal, interior_Ici]; exact mem_Ioi.2 one_pos),
      gradient_entropyReal one_pos])).2

/-- `IsLegendre.bijOn_gradient` for the entropy: `log x + 1` maps `(0, ∞)` bijectively onto `ℝ`. -/
example : BijOn (fun x ↦ Real.log x + 1) (Ioi 0) univ := by
  have h := isLegendre_entropyReal.bijOn_gradient
  rw [effectiveDomain_entropyReal, interior_Ici, fenchelConjugate_entropyReal,
    show effectiveDomain (fun u ↦ ((Real.exp (u - 1) : ℝ) : EReal)) = univ from
      eq_univ_of_forall fun u ↦ EReal.coe_lt_top _, interior_univ] at h
  exact h.congr fun x hx ↦ gradient_entropyReal hx

/-- `IsLegendre.bregmanDist_eq_bregmanDist_fenchelConjugate` for the entropy at `1` and `2`. -/
example :
    bregmanDist (fun z ↦ (entropyReal z).toReal) (fderiv ℝ fun z ↦ (entropyReal z).toReal) 1 2 =
    bregmanDist (fun u ↦ Real.exp (u - 1)) (fderiv ℝ fun u ↦ Real.exp (u - 1))
      (Real.log 2 + 1) (Real.log 1 + 1) := by
  have hi : interior (effectiveDomain entropyReal) = Ioi 0 := by
    rw [effectiveDomain_entropyReal, interior_Ici]
  have h := isLegendre_entropyReal.bregmanDist_eq_bregmanDist_fenchelConjugate (x := 1) (y := 2)
    (by rw [hi]; exact mem_Ioi.2 one_pos) (by rw [hi]; exact mem_Ioi.2 two_pos)
  rwa [gradient_entropyReal one_pos, gradient_entropyReal two_pos,
    fenchelConjugate_entropyReal] at h

/-- `IsEssentiallyStrictlyConvex.bregmanDist_eq_zero_iff` for the entropy with the boundary point
`0` as first argument. -/
example : bregmanDist (fun z ↦ (entropyReal z).toReal) (fderiv ℝ fun z ↦ (entropyReal z).toReal) 0 1
    ≠ 0 := by
  have hi : (1 : ℝ) ∈ interior (effectiveDomain entropyReal) := by
    rw [effectiveDomain_entropyReal, interior_Ici]; exact mem_Ioi.2 one_pos
  exact fun h ↦ zero_ne_one ((isLegendre_entropyReal.bregmanDist_eq_zero_iff
    (by rw [effectiveDomain_entropyReal]; exact self_mem_Ici) hi
    (isLegendre_entropyReal.differentiableAt 1 hi)).1 h)

/-- `IsEssentiallySmooth.existsUnique_isMirrorStep` with the entropy on the simplex of `ℝ²` with the
`ℓ₁` norm, from any point. -/
example (a : StrongDual ℝ (PiLp 1 fun _ : Fin 2 ↦ ℝ)) (x : PiLp 1 fun _ : Fin 2 ↦ ℝ) :
    ∃ x' ∈ l1Simplex (Fin 2), (∀ i, 0 < x' i) ∧
      IsMirrorStep (effectiveDomain (convexIndicator (l1Simplex (Fin 2))))
        (fun y ↦ (convexIndicator (l1Simplex (Fin 2)) y).toReal)
        (fderiv ℝ fun y ↦ (orthantEntropy y).toReal) 1 a x x' := by
  have hdom := effectiveDomain_convexIndicator (C := l1Simplex (Fin 2))
  have hcv : Convex ℝ (l1Simplex (Fin 2)) := strongConvexOn_negEntropy.1
  have hmem : (WithLp.toLp 1 ![1 / 4, 3 / 4] : PiLp 1 fun _ : Fin 2 ↦ ℝ) ∈ l1Simplex (Fin 2) :=
    quarter_mem
  obtain ⟨x', ⟨⟨h1, h2⟩, h3⟩, -⟩ :=
    isEssentiallySmooth_orthantEntropy.existsUnique_isMirrorStep (σ := 1)
      (g := convexIndicator (l1Simplex (Fin 2))) lowerSemicontinuous_orthantEntropy
      (convexFun_convexIndicator_iff.2 hcv) (isProper_convexIndicator_iff.2 ⟨_, hmem⟩)
      (lowerSemicontinuous_convexIndicator_iff.2
        (isCompact_probabilitySimplex.isClosed.preimage (PiLp.continuous_ofLp 1 _)))
      (by rw [hdom, effectiveDomain_orthantEntropy]; exact fun y hy ↦ hy.1)
      (by
        have he : ∀ y ∈ l1Simplex (Fin 2), (orthantEntropy y).toReal = negEntropy y.ofLp :=
          fun y hy ↦ by rw [orthantEntropy_of_nonneg hy.1, EReal.toReal_coe]
        rw [hdom]
        refine ⟨hcv, fun y hy z hz b c hb hc hbc ↦ ?_⟩
        simp only [he y hy, he z hz, he _ (hcv hy hz hb hc hbc)]
        exact strongConvexOn_negEntropy.2 hy hz hb hc hbc)
      one_pos ⟨_, by rw [hdom]; exact hmem, mem_interior_effectiveDomain_orthantEntropy fun i ↦ by
        fin_cases i <;> norm_num⟩ one_pos a x
  exact ⟨x', by rwa [hdom] at h1, mem_interior_effectiveDomain_orthantEntropy_iff.1 h2, h3⟩

/-- `bijective_gradient_iff` and `isCofinite_iff_tendsto_norm_gradient` for `‖x‖² / 2` on the plane,
whose gradient is the identity; so `IsCofinite` is satisfied. -/
example : IsCofinite (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) ∧
    Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ (fun y ↦ ‖y‖ ^ 2 / 2) x‖)
      (cobounded _) atTop := by
  have hc := (strongConvexOn_half_norm_sq (H := EuclideanSpace ℝ (Fin 2))
    convex_univ).strictConvexOn one_pos
  have hd : Differentiable ℝ fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2 := fun x ↦
    (hasFDerivAt_half_norm_sq x).differentiableAt
  have hg : ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) = id := funext fun x ↦
    HasGradientAt.gradient (hasFDerivAt_half_norm_sq x)
  have h := ((bijective_gradient_iff hc.convexOn hd).1 (hg ▸ Function.bijective_id)).2
  exact ⟨h, (isCofinite_iff_tendsto_norm_gradient hc.convexOn hd).1 h⟩

/-- `IsEssentiallySmooth.infimalConvolution` for the Burg entropy and the indicator of `[0, 1]`,
whose conjugate `max (u, 0)` is finite everywhere. -/
example : IsEssentiallySmooth (infimalConvolution burgReal (convexIndicator (Icc 0 1))) := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  refine isLegendre_burgReal.toIsEssentiallySmooth.infimalConvolution
    lowerSemicontinuous_burgReal (convexFun_convexIndicator_iff.2 (convex_Icc 0 1))
    (lowerSemicontinuous_convexIndicator_iff.2 isClosed_Icc) (isProper_convexIndicator_iff.2 hne)
    ⟨-1, interior_subset_intrinsicInterior ?_, interior_subset_intrinsicInterior ?_⟩
  · rw [effectiveDomain_fenchelConjugate_burgReal, interior_Iio]
    exact mem_Iio.2 (by norm_num)
  · rw [show effectiveDomain (fenchelConjugate (convexIndicator (Icc (0 : ℝ) 1))) = univ from
      eq_univ_of_forall fun u ↦ ?_, interior_univ]
    · exact mem_univ _
    · refine lt_of_le_of_lt (iSup_le fun x ↦ ?_) (EReal.coe_lt_top |u|)
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [convexIndicator_of_mem hx, sub_zero, EReal.coe_le_coe_iff]
        refine (real_inner_le_norm x u).trans ?_
        rw [Real.norm_of_nonneg hx.1, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg u) hx.2
      · rw [convexIndicator_of_notMem hx, EReal.sub_top]
        exact bot_le

/-- `IsLegendre.existsUnique_isMirrorStep` for the Burg entropy, which is not strongly convex, and
the indicator of any closed convex set `S` that contains a positive number (`S = ℝ` is the step
without constraint): from `x > 0` the step exists if `-1 / x - t a < 0`. -/
example {S : Set ℝ} (hS : IsClosed S) (hSc : Convex ℝ S) (hne : (S ∩ Ioi 0).Nonempty) {x a t : ℝ}
    (hx : 0 < x) (ht : 0 < t) (ha : -x⁻¹ - t * a < 0) :
    ∃! x', x' ∈ S ∩ Ioi 0 ∧ IsMirrorStep (S ∩ Ioi 0) (fun y ↦ (convexIndicator S y).toReal)
      (fderiv ℝ fun y ↦ (burgReal y).toReal) t (innerSL ℝ a) x x' := by
  have h0 : (0 : ℝ) ∈ effectiveDomain (fenchelConjugate (convexIndicator S)) := by
    refine lt_of_le_of_lt (iSup_le fun y ↦ ?_) EReal.zero_lt_top
    by_cases hy : y ∈ S
    · simp [convexIndicator_of_mem hy]
    · simp [convexIndicator_of_notMem hy]
  have h := isLegendre_burgReal.existsUnique_isMirrorStep (g := convexIndicator S) (x := x) (a := a)
    (convexFun_convexIndicator_iff.2 hSc)
    (isProper_convexIndicator_iff.2 (hne.mono inter_subset_left))
    (lowerSemicontinuous_convexIndicator_iff.2 hS)
    (by rwa [effectiveDomain_convexIndicator, effectiveDomain_burgReal, interior_Ioi]) ht h0
    (by
      rw [effectiveDomain_fenchelConjugate_burgReal, interior_Iio, gradient_burgReal hx, add_zero]
      exact ha)
  rwa [effectiveDomain_convexIndicator, effectiveDomain_burgReal, interior_Ioi] at h

/-- `IsLegendre.existsUnique_isMirrorStep_of_isCofinite` for the entropy on the orthant of the plane
and `g = 0`, from any point. -/
example (a x : EuclideanSpace ℝ (Fin 2)) :
    ∃! x', x' ∈ effectiveDomain (0 : EuclideanSpace ℝ (Fin 2) → EReal) ∩
        interior (effectiveDomain fun y : EuclideanSpace ℝ (Fin 2) ↦ ∑ i, entropyReal (y i)) ∧
      IsMirrorStep (effectiveDomain (0 : EuclideanSpace ℝ (Fin 2) → EReal) ∩
          effectiveDomain fun y : EuclideanSpace ℝ (Fin 2) ↦ ∑ i, entropyReal (y i))
        (fun y ↦ ((0 : EuclideanSpace ℝ (Fin 2) → EReal) y).toReal)
        (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 2) ↦ (∑ i, entropyReal (y i)).toReal) 1
        (innerSL ℝ a) x x' := by
  have hd : effectiveDomain (0 : EuclideanSpace ℝ (Fin 2) → EReal) = univ :=
    eq_univ_of_forall fun y ↦ EReal.zero_lt_top
  refine isLegendre_sum_entropyReal.existsUnique_isMirrorStep_of_isCofinite
    isCofinite_sum_entropyReal (convexFun_coe_iff.2 (convexOn_const 0 convex_univ))
    (isProper_coe _) (Continuous.lowerSemicontinuous_coe continuous_const) ?_ one_pos a x
  have := isLegendre_sum_entropyReal (ι := Fin 2) |>.nonempty_interior
  exact this.mono fun y hy ↦ ⟨EReal.coe_lt_top _, hy⟩

/-- `isHomeomorph_gradient_iff` for `x² / 2` on `ℝ`. -/
example : StrictConvexOn ℝ univ (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) ∧
    IsHomeomorph (∇ fun x : ℝ ↦ ‖x‖ ^ 2 / 2) := by
  have hc := (strongConvexOn_half_norm_sq (H := ℝ) convex_univ).strictConvexOn one_pos
  have hd : Differentiable ℝ fun x : ℝ ↦ ‖x‖ ^ 2 / 2 := fun x ↦
    (hasFDerivAt_half_norm_sq x).differentiableAt
  have hg : ∇ (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) = id := funext fun x ↦
    HasGradientAt.gradient (hasFDerivAt_half_norm_sq x)
  exact ⟨hc, (isHomeomorph_gradient_iff hc.convexOn hd).2
    ⟨hc, ((bijective_gradient_iff hc.convexOn hd).1 (hg ▸ Function.bijective_id)).2⟩⟩

/-- `IsEssentiallySmooth.iInf_fiber` for `‖x‖² / 2` on the plane and the first coordinate. -/
example : IsEssentiallySmooth fun y : ℝ ↦ ⨅ (x : EuclideanSpace ℝ (Fin 2))
    (_ : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x = y), ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine (isLegendre_half_norm_sq (H := EuclideanSpace ℝ (Fin 2))).toIsEssentiallySmooth.iInf_fiber
    isLegendre_half_norm_sq.lowerSemicontinuous
    (A := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (fun y ↦ ⟨EuclideanSpace.single 0 y, by simp⟩) (w := 0) (interior_subset_intrinsicInterior ?_)
  rw [fenchelConjugate_half_norm_sq, show effectiveDomain (fun u : EuclideanSpace ℝ (Fin 2) ↦
    ((‖u‖ ^ 2 / 2 : ℝ) : EReal)) = univ from eq_univ_of_forall fun u ↦ EReal.coe_lt_top _,
    interior_univ]
  exact mem_univ _

end LegendreFunctions

/-! ### `NonEuclideanGradient`, `BregmanProxGradient`, `BregmanProxGradientExamples`,
`StronglyConvexFista` -/

section RelativeSmoothness

open Matrix Topology

/-- The matrix `[2 1; 1 2]` of the quadratic form `2 (a² + a c + c²)`. -/
def gcdA : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

theorem gcdA_posSemidef : gcdA.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gcdA]
  · simp [gcdA, mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 0), sq_nonneg (z 1)]

/-- Greedy coordinate descent for `a² + a c + c²` from `(1, 0)`, in the `ℓ₁` norm with the constant
`2` (the constant for the Euclidean norm is `3`). The radius `2` comes from the lower bound
`a² + c²` of the form `2 (a² + a c + c²)`. -/
example : ∃ (x : ℕ → Fin 2 → ℝ) (i : ℕ → Fin 2), x 0 = ![1, 0] ∧
    (∀ k, x (k + 1) = x k - Pi.single (i k) ((gcdA *ᵥ x k + 0) (i k) / 2)) ∧
      ∀ k : ℕ, x (k + 1) ⬝ᵥ gcdA *ᵥ x (k + 1) / 2 ≤ 16 / (k + 4) := by
  obtain ⟨x, i, h0, hi, hx⟩ := exists_greedyCoordinateDescent (fun z ↦ gcdA *ᵥ z + 0) 2 ![1, 0]
  refine ⟨x, i, h0, hx, fun k ↦ ?_⟩
  have h := greedyCoordinateDescent_quadratic_sub_le gcdA_posSemidef (b := 0) (c := 2) (R := 2)
    (m := 0) two_pos (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [gcdA]) hi hx
    (fun z hz ↦ ⟨0, by simp, ?_⟩) k
  · norm_num at h ⊢
    exact h
  · have hs : gcdA.IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gcdA]
    refine (sum_abs_sub_le_sqrt_of_le_dotProduct_mulVec hs (b := 0) (u := 0) (by simp) one_pos
      (fun v ↦ ?_) z).trans ?_
    · simp [gcdA, mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0 + v 1)]
    · have h1 : x 0 ⬝ᵥ gcdA *ᵥ x 0 / 2 + 0 ⬝ᵥ x 0 = 1 := by
        simp [h0, gcdA, mulVec, dotProduct, Fin.sum_univ_two]
      rw [h1] at hz
      refine Real.sqrt_le_iff.2 ⟨two_pos.le, ?_⟩
      simp only [Fintype.card_fin, mulVec_zero, dotProduct_zero, zero_div, add_zero, sub_zero,
        div_one] at hz ⊢
      push_cast
      linarith

/-- Greedy coordinate descent for the **singular** matrix `[1 1; 1 1]`, that is for `(a + c)² / 2`,
from `(1, 0)`: the sublevel sets are unbounded strips, and the comparison point
`z - (z 0 + z 1, 0)` depends on `z`, with the radius `1`. -/
example : ∃ (x : ℕ → Fin 2 → ℝ) (i : ℕ → Fin 2), x 0 = ![1, 0] ∧
    (∀ k, x (k + 1) = x k - Pi.single (i k)
      (((!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x k + 0) (i k) / 1)) ∧
      ∀ k : ℕ, x (k + 1) ⬝ᵥ (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x (k + 1) / 2 ≤
        2 / (k + 4) := by
  have hA : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (z 0 + z 1)]
  obtain ⟨x, i, h0, hi, hx⟩ := exists_greedyCoordinateDescent
    (fun z ↦ (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z + 0) 1 ![1, 0]
  refine ⟨x, i, h0, hx, fun k ↦ ?_⟩
  have h := greedyCoordinateDescent_quadratic_sub_le hA (b := 0) (c := 1) (R := 1) (m := 0) one_pos
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num) hi hx
    (fun z hz ↦ ⟨![-z 1, z 1], ?_, ?_⟩) k
  · norm_num at h ⊢
    exact h
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [h0, mulVec, dotProduct, Fin.sum_univ_two] at hz
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, sub_neg_eq_add, sub_self, abs_zero,
      add_zero]
    exact abs_le_of_sq_le_sq' (by nlinarith) one_pos.le |> abs_le.2

/-- The non-Euclidean gradient method for `z²` on `ℝ` with the precision `1/2` and the step `1/4`:
the derivatives tend to `0`, and the values have the rate of `IsNonEuclideanGradientRun.sub_le`. -/
example : ∃ x v : ℕ → ℝ, x 0 = 1 ∧ IsNonEuclideanGradientRun
    (fun z : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * z)) (1 / 2) (fun _ ↦ 1 / 2 / 2) x v ∧
      Tendsto (fun k ↦ ‖ContinuousLinearMap.toSpanSingleton ℝ (2 * x k)‖) atTop (𝓝 0) ∧
        ∀ k : ℕ, x (k + 1) ^ 2 ≤ 16 / (k + 4) := by
  obtain ⟨x, v, h0, hx⟩ := exists_isNonEuclideanGradientRun
    (f' := fun z : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * z)) (ρ := 1 / 2)
    (fun y ↦ exists_isPrimalCounterpart_of_lt_one (by norm_num) _) (fun _ ↦ 1 / 2 / 2) 1
  have hd : ∀ z : ℝ, HasFDerivAt (fun z : ℝ ↦ z ^ 2)
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * z)) z := fun z ↦ by
    simpa using (hasDerivAt_pow 2 z).hasFDerivAt
  have hL : ∀ y z : ℝ, ‖ContinuousLinearMap.toSpanSingleton ℝ (2 * y) -
      ContinuousLinearMap.toSpanSingleton ℝ (2 * z)‖ ≤ 2 * ‖y - z‖ := fun y z ↦ by
    rw [← ContinuousLinearMap.toSpanSingleton_sub, ContinuousLinearMap.norm_toSpanSingleton]
    exact two_mul_lipschitz y z
  refine ⟨x, v, h0, hx, ?_, fun k ↦ ?_⟩
  · exact tendsto_norm_zero_of_descent (f := fun z : ℝ ↦ z ^ 2)
      (f' := fun z ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * z))
      (M := 1 / 2 / 2 * (1 / 2 - 2 * (1 / 2 / 2) / 2)) (by norm_num)
      (fun k ↦ hx.mul_norm_sq_le_sub_of_const (f := fun z : ℝ ↦ z ^ 2) hd two_pos.le hL
        (by norm_num) k) ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  · have h := hx.sub_le (f := fun z : ℝ ↦ z ^ 2) (R := 1) (m := 0) (by norm_num) sq_convex hd
      two_pos hL (fun z hz ↦ ⟨0, by simp, by
        rw [h0] at hz
        rw [sub_zero, Real.norm_eq_abs]
        exact abs_le_of_sq_le_sq' (by simpa using hz) one_pos.le |> abs_le.2⟩) k
    rw [sub_zero] at h
    refine h.trans_eq ?_
    field_simp
    norm_num

/-- The separable quadratic `½ ∑ c i (y i)²`, as a quadratic form with a diagonal matrix. -/
noncomputable def sepF (c : Fin 2 → ℝ) (y : Fin 2 → ℝ) : ℝ :=
  y ⬝ᵥ diagonal c *ᵥ y / 2 + 0 ⬝ᵥ y

theorem sepF_convex {c : Fin 2 → ℝ} (hc : ∀ i, 0 ≤ c i) {C : Set (Fin 2 → ℝ)} (hC : Convex ℝ C) :
    ConvexOn ℝ C (sepF c) :=
  (convexOn_half_dotProduct_mulVec_add (posSemidef_diagonal_iff.2 hc) 0).subset (subset_univ _) hC

theorem sepF_hasFDerivWithinAt (c y : Fin 2 → ℝ) (C : Set (Fin 2 → ℝ)) :
    HasFDerivWithinAt (sepF c)
      (∑ i, (diagonal c *ᵥ y + 0) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) C y :=
  (hasFDerivAt_half_dotProduct_mulVec_add (isSymm_diagonal c) 0 y).hasFDerivWithinAt

theorem sepF_lipschitz {c : Fin 2 → ℝ} (hc : ∀ i, |c i| ≤ 1) (y z : Fin 2 → ℝ) (i : Fin 2) :
    |(diagonal c *ᵥ y + 0) i - (diagonal c *ᵥ z + 0) i| ≤ 1 * ∑ j, |y j - z j| :=
  abs_mulVec_add_sub_le (fun i j ↦ by
    rcases eq_or_ne i j with rfl | h
    · simpa using hc i
    · simp [h]) 0 y z i

/-- The exponentiated gradient method for `½ (a² + c²)` on the simplex of `ℝ²` from `(1/4, 3/4)`:
the values are within `1 / (6 N)` of the minimum `1/4`, and the iterates converge to a minimizer. -/
example : ∃ x : ℕ → Fin 2 → ℝ, x 0 = ![1 / 4, 3 / 4] ∧
    (∀ N : ℕ, 0 < N → sepF 1 (x N) - 1 / 4 ≤ 1 / (6 * N)) ∧
      ∃ z ∈ probabilitySimplex (Fin 2), IsMinOn (sepF 1) (probabilitySimplex (Fin 2)) z ∧
        Tendsto x atTop (𝓝 z) := by
  let G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z ↦ diagonal 1 *ᵥ z + 0
  let x : ℕ → Fin 2 → ℝ := fun k ↦
    Nat.rec ![1 / 4, 3 / 4] (fun _ z ↦ entropicStep z ((1 : ℝ)⁻¹ • G z)) k
  have h0 : ∀ i, 0 < x 0 i := fun i ↦ by
    change 0 < (![1 / 4, 3 / 4] : Fin 2 → ℝ) i
    fin_cases i <;> norm_num
  have hhalf : (fun _ ↦ 1 / 2 : Fin 2 → ℝ) ∈ probabilitySimplex (Fin 2) :=
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  refine ⟨x, rfl, fun N hN ↦ ?_, exponentiatedGradient_exists_tendsto (G := G) (L := 1)
    (sepF_convex (fun _ ↦ zero_le_one) convex_probabilitySimplex)
    (fun y _ ↦ sepF_hasFDerivWithinAt 1 y _) one_pos
    (fun y _ z _ ↦ sepF_lipschitz (by simp) y z) h0 quarter_mem fun _ ↦ rfl⟩
  have h := exponentiatedGradient_sub_le (G := G) (L := 1) (x := x)
    (sepF_convex (fun _ ↦ zero_le_one) convex_probabilitySimplex)
    (fun y _ ↦ sepF_hasFDerivWithinAt 1 y _) one_pos
    (fun y _ z _ ↦ sepF_lipschitz (by simp) y z) h0 quarter_mem (fun _ _ ↦ rfl) hhalf hN
  have h1 : sepF 1 (fun _ ↦ 1 / 2) = 1 / 4 := by norm_num [sepF, dotProduct, Fin.sum_univ_two]
  have h2 : relativeEntropy (fun _ ↦ 1 / 2) (x 0) ≤ 1 / 6 := by
    change relativeEntropy (fun _ ↦ 1 / 2) ![1 / 4, 3 / 4] ≤ 1 / 6
    have h3 : Real.log 2 + Real.log (2 / 3) = Real.log (4 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num [relativeEntropy, Fin.sum_univ_two]
    linarith
  change sepF 1 (x N) - sepF 1 (fun _ ↦ 1 / 2) ≤ _ at h
  rw [h1] at h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine h.trans ?_
  rw [div_le_div_iff₀ hN' (by positivity)]
  nlinarith

/-- The same method for `½ a²` from the uniform vector, against `(0, 1)`. -/
example : ∃ x : ℕ → Fin 2 → ℝ, ∀ N : ℕ, 0 < N →
    sepF ![1, 0] (x N) - sepF ![1, 0] ![0, 1] ≤ 1 * Real.log (Fintype.card (Fin 2)) / N := by
  let G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z ↦ diagonal ![1, 0] *ᵥ z + 0
  let x : ℕ → Fin 2 → ℝ := fun k ↦
    Nat.rec (fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) (fun _ z ↦ entropicStep z ((1 : ℝ)⁻¹ • G z)) k
  refine ⟨x, fun N hN ↦ exponentiatedGradient_sub_le_of_uniform (G := G)
    (sepF_convex (fun i ↦ by fin_cases i <;> simp) convex_probabilitySimplex)
    (fun y _ ↦ sepF_hasFDerivWithinAt _ y _) one_pos
    (fun y _ z _ ↦ sepF_lipschitz (fun i ↦ by fin_cases i <;> simp) y z) rfl (fun _ _ ↦ rfl)
    ⟨fun i ↦ by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩ hN⟩

/-- The entropic proximal gradient method for `½ (a² + c²)` on the part `a ≥ 1/2` of the simplex of
`ℝ²`, where the step has no multiplicative form, from `(3/4, 1/4)`: a run exists, it has the rate
against the minimizer `(1/2, 1/2)`, and it converges to a minimizer. -/
example : ∃ x : ℕ → Fin 2 → ℝ, x 0 = ![3 / 4, 1 / 4] ∧ (∀ k, 1 / 2 ≤ x k 0) ∧
    (∀ N : ℕ, 0 < N → sepF 1 (x N) - sepF 1 (fun _ ↦ 1 / 2) ≤
      relativeEntropy (fun _ ↦ 1 / 2) ![3 / 4, 1 / 4] / N) ∧
      ∃ z ∈ probabilitySimplex (Fin 2) ∩ {y | 1 / 2 ≤ y 0},
        IsMinOn (sepF 1) (probabilitySimplex (Fin 2) ∩ {y | 1 / 2 ≤ y 0}) z ∧
          Tendsto x atTop (𝓝 z) := by
  set C : Set (Fin 2 → ℝ) := probabilitySimplex (Fin 2) ∩ {y | 1 / 2 ≤ y 0} with hCdef
  have hC : IsClosed C := isCompact_probabilitySimplex.isClosed.inter
    (isClosed_le continuous_const (continuous_apply 0))
  have hCc : Convex ℝ C := convex_probabilitySimplex.inter
    (convex_halfSpace_ge (LinearMap.isLinear (LinearMap.proj 0)) _)
  let e := PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)
  have h0 : ![3 / 4, 1 / 4] ∈ C := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩, ?_⟩
    · norm_num [Fin.sum_univ_two]
    · change (1 / 2 : ℝ) ≤ 3 / 4
      norm_num
  obtain ⟨x, hx0, hx⟩ := exists_forall_isMirrorStep_negEntropy
    (C := {y : PiLp 1 fun _ : Fin 2 ↦ ℝ | y.ofLp ∈ C}) (hC.preimage e.continuous)
    (hCc.linear_preimage e.toLinearEquiv.toLinearMap) (fun y hy ↦ hy.1)
    (fun _ y ↦ l1Dual (diagonal 1 *ᵥ y.ofLp + 0)) (T := fun _ _ ↦ (1 : ℝ)⁻¹)
    (fun _ _ ↦ by norm_num) (x₀ := WithLp.toLp 1 ![3 / 4, 1 / 4]) h0
    (fun i ↦ by fin_cases i <;> norm_num)
  have hf := sepF_convex (c := 1) (fun _ ↦ zero_le_one) hCc
  have hstart : (x 0).ofLp = ![3 / 4, 1 / 4] := by rw [hx0]
  have hmem : ∀ k, (x k).ofLp ∈ C := fun k ↦ by
    cases k with
    | zero => rw [hstart]; exact h0
    | succ k => exact (hx k).2.1
  refine ⟨fun k ↦ (x k).ofLp, hstart, fun k ↦ (hmem k).2, fun N hN ↦ ?_, ?_⟩
  · have h := negEntropyProxGrad_sub_le (g := 0) (x := fun k ↦ (x k).ofLp) (L := 1)
      (G := fun z ↦ diagonal 1 *ᵥ z + 0) (u := fun _ ↦ 1 / 2) inter_subset_left hf
      (fun y _ ↦ sepF_hasFDerivWithinAt 1 y _) one_pos
      (fun y _ z _ ↦ sepF_lipschitz (by simp) y z) (hmem 0) (fun k _ ↦ (hx k).1)
      (fun k _ ↦ (hx k).2)
      ⟨⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩, le_refl (1 / 2 : ℝ)⟩ hN
    simpa [hstart] using h
  · simpa using negEntropyProxGrad_exists_tendsto (g := 0) (x := fun k ↦ (x k).ofLp) (L := 1)
      (G := fun z ↦ diagonal 1 *ᵥ z + 0) hC inter_subset_left hf
      (continuousOn_const (c := (0 : ℝ))).lowerSemicontinuousOn
      (fun y _ ↦ sepF_hasFDerivWithinAt 1 y _) one_pos
      (fun y _ z _ ↦ sepF_lipschitz (by simp) y z) (hmem 0) (fun k ↦ (hx k).1) fun k ↦ (hx k).2

/-- The Bregman proximal gradient method with the Burg entropy for the Poisson loss
`a + c - log (a + c)` on the positive quadrant from `(1, 1)`, against the minimizer `(1/2, 1/2)`. -/
example : ∃ x : ℕ → Fin 2 → ℝ, x 0 = 1 ∧ (∀ k j, 0 < x k j) ∧ ∀ N : ℕ, 0 < N →
    poissonLoss !![1, 1] (1 : Fin 1 → ℝ) (x N) - 1 ≤ (2 * Real.log 2 - 1) / N := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  let x : ℕ → Fin 2 → ℝ := fun k ↦
    Nat.rec 1 (fun _ z j ↦ z j / (1 + z j * poissonGradient A 1 z j / 1)) k
  have h := poissonBurg_sub_le (A := A) (b := 1) (L := 1) (x := x)
    (fun i j ↦ by fin_cases i; fin_cases j <;> simp [A])
    (fun i ↦ ⟨0, by fin_cases i; simp [A]⟩) (fun _ ↦ zero_le_one) one_pos (by simp)
    (fun _ ↦ one_pos) fun _ _ ↦ rfl
  refine ⟨x, rfl, h.1, fun N hN ↦ ?_⟩
  have h1 := h.2 N hN (fun _ ↦ 1 / 2) fun _ ↦ by norm_num
  have h2 : poissonLoss A 1 (fun _ ↦ 1 / 2) = 1 := by
    norm_num [poissonLoss, A, mulVec, dotProduct, Fin.sum_univ_two]
  have h3 : x 0 = 1 := rfl
  have h4 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h2, h3] at h1
  simp only [Fin.sum_univ_two, Pi.one_apply, div_one, h4] at h1
  refine h1.trans_eq ?_
  ring

/-- Data for relative strong convexity: `y² / 4` is `1/2`-smooth and `1/2`-strongly convex relative
to `y² / 2`. -/
theorem bregmanDist_quarter_sq (y z : ℝ) :
    bregmanDist (fun y : ℝ ↦ y ^ 2 / 4)
        (fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (y / 2)) y z =
      1 / 2 * bregmanDist (fun y : ℝ ↦ y ^ 2 / 2) (ContinuousLinearMap.toSpanSingleton ℝ) y z := by
  simp [bregmanDist]
  ring

theorem hasFDerivWithinAt_quarter_sq (z : ℝ) : HasFDerivWithinAt (fun y : ℝ ↦ y ^ 2 / 4)
    (ContinuousLinearMap.toSpanSingleton ℝ (z / 2)) univ z := by
  have h := ((hasDerivAt_pow 2 z).div_const 4).hasFDerivAt.hasFDerivWithinAt (s := univ)
  refine h.congr_fderiv ?_
  ext
  simp
  ring

theorem hasFDerivWithinAt_half_sq (z : ℝ) : HasFDerivWithinAt (fun y : ℝ ↦ y ^ 2 / 2)
    (ContinuousLinearMap.toSpanSingleton ℝ z) univ z := by
  have h := ((hasDerivAt_pow 2 z).div_const 2).hasFDerivAt.hasFDerivWithinAt (s := univ)
  refine h.congr_fderiv ?_
  ext
  simp

theorem isMirrorStep_quarter_sq (τ y : ℝ) : IsMirrorStep univ 0
    (ContinuousLinearMap.toSpanSingleton ℝ) τ (ContinuousLinearMap.toSpanSingleton ℝ (y / 2)) y
      (y - τ * (y / 2)) := by
  refine ⟨mem_univ _, fun z _ ↦ le_of_eq ?_⟩
  simp
  ring

/-- The linear rates and the `O(1 / N)` rate under relative strong convexity (`L = 1`, `μ = 1/2`),
for `y² / 4` and the steps `x ↦ x / 2`. -/
example (N : ℕ) (hN : 0 < N) : ∃ x : ℕ → ℝ, x 0 = 1 ∧
    ((1 + 1 / 2 / (1 - 1 / 2 : ℝ)) ^ N - 1) * (x N ^ 2 / 4) ≤ 1 / 4 ∧
      x N ^ 2 / 4 ≤ (1 - 1 / 2 / 1) ^ N * (1 / 2) ∧ x N ^ 2 / 4 ≤ 1 / 4 / N ∧
        x N ^ 2 / 2 ≤ (1 - 1 / 2 / 1) ^ N * (1 / 2) ∧
          x N ^ 2 / 4 ≤ 1 / 4 / ((1 + 1 / 2 / (1 - 1 / 2 : ℝ)) ^ N - 1) := by
  let x : ℕ → ℝ := fun k ↦ Nat.rec 1 (fun _ y ↦ y - (1 : ℝ)⁻¹ * (y / 2)) k
  let f' : ℝ → StrongDual ℝ ℝ := fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (y / 2)
  have hw : ConvexOn ℝ univ fun y : ℝ ↦ y ^ 2 / 2 :=
    (convexOn_iff_forall_bregmanDist_nonneg convex_univ fun y _ ↦ hasFDerivWithinAt_half_sq y).2
      fun y _ z _ ↦ by simp [bregmanDist]; nlinarith [sq_nonneg (y - z)]
  have hB : ∀ y z : ℝ, 0 ≤ bregmanDist (fun y : ℝ ↦ y ^ 2 / 2)
      (ContinuousLinearMap.toSpanSingleton ℝ) y z := fun y z ↦
    ConvexOn.bregmanDist_nonneg hw (mem_univ y) (mem_univ z) (hasFDerivWithinAt_half_sq z)
  have hx : ∀ k < N, IsMirrorStep univ 0 (ContinuousLinearMap.toSpanSingleton ℝ) (1 : ℝ)⁻¹
      (f' (x k)) (x k) (x (k + 1)) := fun k _ ↦ isMirrorStep_quarter_sq _ _
  have hL : ∀ k < N, bregmanDist (fun y : ℝ ↦ y ^ 2 / 4) f' (x (k + 1)) (x k) ≤
      1 * bregmanDist (fun y : ℝ ↦ y ^ 2 / 2) (ContinuousLinearMap.toSpanSingleton ℝ) (x (k + 1))
        (x k) := fun k _ ↦ by
    rw [bregmanDist_quarter_sq]
    linarith [hB (x (k + 1)) (x k)]
  have hμ : ∀ k < N, 1 / 2 * bregmanDist (fun y : ℝ ↦ y ^ 2 / 2)
      (ContinuousLinearMap.toSpanSingleton ℝ) 0 (x k) ≤
        bregmanDist (fun y : ℝ ↦ y ^ 2 / 4) f' 0 (x k) := fun k _ ↦ (bregmanDist_quarter_sq _ _).ge
  have hw' : ∀ k ≤ N, HasFDerivWithinAt (fun y : ℝ ↦ y ^ 2 / 2)
      (ContinuousLinearMap.toSpanSingleton ℝ (x k)) univ (x k) := fun k _ ↦
    hasFDerivWithinAt_half_sq _
  have h0 : ∀ y : ℝ, bregmanDist (fun y : ℝ ↦ y ^ 2 / 2)
      (ContinuousLinearMap.toSpanSingleton ℝ) 0 y = y ^ 2 / 2 := fun y ↦ by
    simp [bregmanDist]
    ring
  have hx0 : x 0 = 1 := rfl
  have h1 := bregmanProxGrad_pow_sub_one_mul_le hw (mem_univ _) hx hw' (by norm_num) (by norm_num)
    hL (mem_univ 0) hμ
  have h2 := bregmanProxGrad_sub_le_pow hw (mem_univ _) hx hw' one_pos (by norm_num) hL
    (mem_univ 0) hμ hN
  have h3 := bregmanProxGrad_sub_le_sub_mul_div hw (mem_univ _) hx hw' one_pos (by norm_num)
    (by norm_num) hL (mem_univ 0) hμ hN
  have h5 := bregmanProxGrad_sub_le_div_pow_sub_one hw (mem_univ _) hx hw' (by norm_num)
    (by norm_num) hL (mem_univ 0) hμ hN
  have h4 := bregmanProxGrad_bregmanDist_le_pow (f := fun y : ℝ ↦ y ^ 2 / 4)
    (w := fun y : ℝ ↦ y ^ 2 / 2) hx one_pos (by norm_num) hL (mem_univ 0) hμ
    fun k _ ↦ by simp; positivity
  simp only [h0, hx0, Pi.zero_apply, add_zero] at h1 h2 h3 h4 h5
  refine ⟨x, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine (le_of_eq ?_).trans (h1.trans_eq ?_) <;> norm_num
  · refine (le_of_eq ?_).trans (h2.trans_eq ?_) <;> norm_num
  · refine (le_of_eq ?_).trans (h3.trans_eq ?_) <;> norm_num
  · simpa using h4
  · refine (le_of_eq ?_).trans (h5.trans_eq ?_) <;> norm_num

/-- `bregmanProxGrad_exists_tendsto` for `y² / 4` relative to `y² / 2` and the steps `x ↦ x / 2`:
the hypothesis on the Bregman distance holds since the derivative of `y² / 2` is continuous. -/
example : ∃ z : ℝ, IsMinOn (fun y : ℝ ↦ y ^ 2 / 4 + (0 : ℝ → ℝ) y) univ z ∧
    Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 z) := by
  have hf : ConvexOn ℝ univ fun y : ℝ ↦ y ^ 2 / 4 :=
    (convexOn_iff_forall_bregmanDist_nonneg convex_univ fun y _ ↦ hasFDerivWithinAt_quarter_sq y).2
      fun y _ z _ ↦ by simp [bregmanDist]; nlinarith [sq_nonneg (y - z)]
  have hw : StrongConvexOn univ 1 fun y : ℝ ↦ y ^ 2 / 2 := by
    simpa using strongConvexOn_half_norm_sq (H := ℝ) convex_univ
  obtain ⟨z, -, hz, h⟩ := bregmanProxGrad_exists_tendsto (x := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
    (g := 0) (f' := fun y : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (y / 2))
    (w' := ContinuousLinearMap.toSpanSingleton ℝ) (t := fun _ ↦ 1) (s := 1) (u := 0) hf hw one_pos
    isClosed_univ (by
      simp only [Pi.zero_apply, add_zero]
      exact ContinuousOn.lowerSemicontinuousOn (by fun_prop))
    (mem_univ _) (fun k ↦ by
      have h := isMirrorStep_quarter_sq 1 ((1 / 2 : ℝ) ^ k)
      rwa [show (1 / 2 : ℝ) ^ k - 1 * ((1 / 2 : ℝ) ^ k / 2) = (1 / 2 : ℝ) ^ (k + 1) by ring] at h)
    (fun k ↦ hasFDerivWithinAt_quarter_sq _) (fun k ↦ hasFDerivWithinAt_half_sq _) one_pos
    (fun _ ↦ le_rfl) (fun k ↦ by
      rw [bregmanDist_quarter_sq, one_mul]
      have := ConvexOn.bregmanDist_nonneg (hw.strictConvexOn one_pos).convexOn
        (mem_univ ((1 / 2 : ℝ) ^ (k + 1))) (mem_univ ((1 / 2 : ℝ) ^ k))
        (hasFDerivWithinAt_half_sq _)
      linarith) (mem_univ 0) (isMinOn_iff.2 fun y _ ↦ by simp; positivity)
    fun z _ _ φ _ hφ ↦ tendsto_bregmanDist_of_continuousWithinAt (C := univ)
      (Continuous.continuousWithinAt (by fun_prop))
      (Continuous.continuousWithinAt
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous)
      (by rw [nhdsWithin_univ]; exact hφ)
  exact ⟨z, hz, h⟩

/-- Backtracking from the trial step `8` with the factor `1/2`, for `y² / 4` relative to `y² / 2`:
both tests, with `L = 1/2`. -/
example : (∃ x : ℕ → ℝ, x 0 = 1 ∧ ∀ N : ℕ, 0 < N →
      x N ^ 2 / 4 + 0 - (0 ^ 2 / 4 + 0) ≤ bregmanDist (fun y : ℝ ↦ y ^ 2 / 2)
        (ContinuousLinearMap.toSpanSingleton ℝ) 0 1 / (min 8 (1 / 2 / (1 / 2)) * N)) ∧
    ∃ x : ℕ → ℝ, x 0 = 1 ∧ ∀ N : ℕ, 0 < N →
      x N ^ 2 / 4 + 0 - (0 ^ 2 / 4 + 0) ≤ bregmanDist (fun y : ℝ ↦ y ^ 2 / 2)
        (ContinuousLinearMap.toSpanSingleton ℝ) 0 1 / (min 8 (1 / 2 * 1 / (1 / 2)) * N) := by
  let f' : ℝ → StrongDual ℝ ℝ := fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (y / 2)
  let V : ℝ → ℝ → ℝ := fun τ y ↦ y - τ * (y / 2)
  have hf : ConvexOn ℝ univ fun y : ℝ ↦ y ^ 2 / 4 :=
    (convexOn_iff_forall_bregmanDist_nonneg convex_univ fun y _ ↦ hasFDerivWithinAt_quarter_sq y).2
      fun y _ z _ ↦ by simp [bregmanDist]; nlinarith [sq_nonneg (y - z)]
  have hw : StrongConvexOn univ 1 fun y : ℝ ↦ y ^ 2 / 2 := by
    simpa using strongConvexOn_half_norm_sq (H := ℝ) convex_univ
  -- a run for any test `P`
  have hrun : ∀ P : ℝ → ℝ → Prop, ∃ (x t : ℕ → ℝ), x 0 = 1 ∧ (∀ k, x (k + 1) = V (t k) (x k)) ∧
      t 0 = backtrack (fun τ ↦ P τ (x 0)) 8 (1 / 2) ∧
        ∀ k, t (k + 1) = backtrack (fun τ ↦ P τ (x (k + 1))) (t k) (1 / 2) := fun P ↦ by
    let s : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (1, backtrack (fun τ ↦ P τ 1) 8 (1 / 2))
      (fun _ q ↦ (V q.2 q.1, backtrack (fun τ ↦ P τ (V q.2 q.1)) q.2 (1 / 2))) k
    exact ⟨fun k ↦ (s k).1, fun k ↦ (s k).2, rfl, fun _ ↦ rfl, rfl, fun _ ↦ rfl⟩
  constructor
  · obtain ⟨x, t, h0, hx, ht0, ht⟩ := hrun fun τ y ↦ τ * bregmanDist (fun y : ℝ ↦ y ^ 2 / 4) f'
      (V τ y) y ≤ bregmanDist (fun y : ℝ ↦ y ^ 2 / 2) (ContinuousLinearMap.toSpanSingleton ℝ)
        (V τ y) y
    refine ⟨x, h0, fun N hN ↦ ?_⟩
    have h := bregmanProxGrad_sub_le_of_backtrack (D := univ) (g := 0) (V := V) hf
      (hw.strictConvexOn one_pos).convexOn subset_rfl
      (fun τ _ _ y _ ↦ ⟨mem_univ _, isMirrorStep_quarter_sq τ y⟩)
      (fun y _ ↦ hasFDerivWithinAt_quarter_sq y) (fun y _ ↦ hasFDerivWithinAt_half_sq y)
      (by norm_num : (0 : ℝ) < 1 / 2) (fun y _ z _ ↦ (bregmanDist_quarter_sq y z).le)
      (by norm_num) (by norm_num) (by norm_num) (mem_univ _) hx ht0 ht (mem_univ 0) hN
    rwa [h0] at h
  · obtain ⟨x, t, h0, hx, ht0, ht⟩ := hrun fun τ y ↦ bregmanDist (fun y : ℝ ↦ y ^ 2 / 4) f'
      (V τ y) y ≤ 1 / (2 * τ) * ‖V τ y - y‖ ^ 2
    refine ⟨x, h0, fun N hN ↦ ?_⟩
    have h := bregmanProxGrad_sub_le_of_backtrack_norm (D := univ) (g := 0) (V := V) hf hw one_pos
      subset_rfl (fun τ _ _ y _ ↦ ⟨mem_univ _, isMirrorStep_quarter_sq τ y⟩)
      (fun y _ ↦ hasFDerivWithinAt_quarter_sq y) (fun y _ ↦ hasFDerivWithinAt_half_sq y)
      (by norm_num : (0 : ℝ) < 1 / 2) (fun y _ z _ ↦ by
        rw [← ContinuousLinearMap.toSpanSingleton_sub, ContinuousLinearMap.norm_toSpanSingleton,
          ← sub_div, norm_div]
        norm_num
        linarith)
      (by norm_num) (by norm_num) (by norm_num) (mem_univ _) hx ht0 ht (mem_univ 0) hN
    rwa [h0] at h

/-- Runs of the Bregman proximal gradient method with the entropy on the orthant of the plane,
without constraints, for any gradient map and the step size `1`. -/
example (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2), ∀ k,
      IsMirrorStep (effectiveDomain (0 : EuclideanSpace ℝ (Fin 2) → EReal) ∩
          effectiveDomain fun y : EuclideanSpace ℝ (Fin 2) ↦ ∑ i, entropyReal (y i))
        (fun y ↦ ((0 : EuclideanSpace ℝ (Fin 2) → EReal) y).toReal)
        (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 2) ↦ (∑ i, entropyReal (y i)).toReal) 1
        (innerSL ℝ (G (x k))) (x k) (x (k + 1)) := by
  obtain ⟨x₀, hx₀⟩ := (isLegendre_sum_entropyReal (ι := Fin 2)).nonempty_interior
  obtain ⟨x, -, hx⟩ := isLegendre_sum_entropyReal.exists_forall_isMirrorStep_of_isCofinite
    isCofinite_sum_entropyReal (g := (0 : EuclideanSpace ℝ (Fin 2) → EReal))
    (convexFun_coe_iff.2 (convexOn_const 0 convex_univ)) (isProper_coe _)
    (Continuous.lowerSemicontinuous_coe continuous_const) (fun _ ↦ G) (T := fun _ _ ↦ 1)
    (fun _ _ _ ↦ one_pos) ⟨EReal.coe_lt_top _, hx₀⟩
  exact ⟨x, fun k ↦ (hx k).2⟩

/-- `IsEssentiallySmooth.exists_forall_isMirrorStep_of_isBounded` for `y² / 2` on `ℝ`, without
constraints, for any functionals and the step size `1`: the functions that the steps minimize have
bounded sublevel sets. -/
example (G : ℕ → ℝ → StrongDual ℝ ℝ) : ∃ x : ℕ → ℝ, x 0 = 1 ∧ ∀ k,
    IsMirrorStep (effectiveDomain (0 : ℝ → EReal) ∩ effectiveDomain fun y : ℝ ↦
        ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
      (fun y ↦ ((0 : ℝ → EReal) y).toReal) (fderiv ℝ fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal).toReal)
      1 (G k (x k)) (x k) (x (k + 1)) := by
  have hL := isLegendre_half_norm_sq (H := ℝ)
  have hd : effectiveDomain (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) = univ :=
    eq_univ_of_forall fun y ↦ EReal.coe_lt_top _
  have hfd : ∀ y : ℝ, fderiv ℝ (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal).toReal) y = innerSL ℝ y :=
    fun y ↦ (hasFDerivAt_half_norm_sq y).fderiv
  have hb : ∀ (k : ℕ) (y c : ℝ), Bornology.IsBounded {z ∈ effectiveDomain (0 : ℝ → EReal) ∩
      effectiveDomain fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) |
      1 * (G k y z + ((0 : ℝ → EReal) z).toReal) +
        bregmanDist (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal).toReal)
          (fderiv ℝ fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal).toReal) z y ≤ c} := fun k y c ↦ by
    refine (Metric.isBounded_closedBall (x := y - G k y 1)
      (r := √(2 * (c - G k y y) + G k y 1 ^ 2))).subset fun z hz ↦ ?_
    have h1 := hz.2
    have h2 : ∀ z : ℝ, G k y z = z * G k y 1 := fun z ↦ by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [bregmanDist, hfd, innerSL_apply_apply, inner_real, h2 z] at h1
    simp only [EReal.toReal_coe, Pi.zero_apply, EReal.toReal_zero, Real.norm_eq_abs, sq_abs] at h1
    rw [mem_closedBall_iff_norm, Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [h2 y]
    nlinarith
  obtain ⟨x, h0, hx⟩ := hL.toIsEssentiallySmooth.exists_forall_isMirrorStep_of_isBounded
    (g := (0 : ℝ → EReal)) hL.lowerSemicontinuous
    (by
      rw [hd, interior_univ]
      exact (strongConvexOn_half_norm_sq (H := ℝ) convex_univ).strictConvexOn one_pos)
    (convexFun_coe_iff.2 (convexOn_const 0 convex_univ)) (isProper_coe _)
    (Continuous.lowerSemicontinuous_coe continuous_const) G (T := fun _ _ ↦ 1)
    (fun _ _ _ ↦ one_pos) (fun k y _ c ↦ hb k y c) (x₀ := 1)
    ⟨EReal.coe_lt_top _, by rw [hd, interior_univ]; exact mem_univ _⟩
  exact ⟨x, h0, fun k ↦ (hx k).2⟩

/-- V-FISTA for `x² + x²`, where both functions are `2`-strongly convex, from `1` with `L = 14`, so
with `q = (2 + 2) / (14 + 2)` and the factor `1/2`. -/
example : ∃ x : ℕ → ℝ, x 0 = 1 ∧ ∀ k, x k ^ 2 + x k ^ 2 ≤ (1 / 2) ^ k * 4 := by
  have h2 : √((2 + 2) / (14 + 2) : ℝ) = 1 / 2 := by
    rw [show ((2 + 2) / (14 + 2) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let P : ℝ → ℝ := proxGradStep (fun x ↦ 2 * x) (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (14 : ℝ)⁻¹
  let s : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (1, 1)
    (fun _ q ↦ (P q.2, P q.2 + ((1 - √((2 + 2) / (14 + 2))) / (1 + √((2 + 2) / (14 + 2)))) •
      (P q.2 - q.1))) k
  refine ⟨fun k ↦ (s k).1, rfl, fun k ↦ ?_⟩
  obtain ⟨r, hr, h⟩ := vfista_sub_le_of_strongConvexFun (x := fun k ↦ (s k).1)
    (y := fun k ↦ (s k).2) (f := fun x : ℝ ↦ x ^ 2) (L := 14) sq_strongConvex sq_hasGradientAt
    (fun x y ↦ (two_mul_lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)))
    sq_strongConvexFun two_pos.le sq_lsc (isProper_coe _) (by norm_num) (by norm_num) (by norm_num)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (r₀ := (s 0).1 ^ 2) rfl (z := 0) (s := 0 ^ 2) rfl k
  rw [← EReal.coe_eq_coe_iff.1 hr] at h
  have h3 : (s 0).1 = 1 := rfl
  rw [h2, h3] at h
  norm_num at h ⊢
  linarith

/-- V-FISTA for the LASSO `min (x - 1)² / 2 + |x| / 2` on `ℝ¹`, with `A` the identity, `m = 1` and
`L = 4`, so with the factor `1/2`. -/
example : ∃ x : ℕ → EuclideanSpace ℝ (Fin 1), ∀ z k,
    ‖x k - WithLp.toLp 2 1‖ ^ 2 / 2 + 1 / 2 * ∑ i, |x k i| -
        (‖z - WithLp.toLp 2 1‖ ^ 2 / 2 + 1 / 2 * ∑ i, |z i|) ≤
      (1 - √(1 / 4)) ^ k * (‖x 0 - WithLp.toLp 2 1‖ ^ 2 / 2 + 1 / 2 * ∑ i, |x 0 i| -
        (‖z - WithLp.toLp 2 1‖ ^ 2 / 2 + 1 / 2 * ∑ i, |z i|) + 1 / 2 * ‖x 0 - z‖ ^ 2) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let P : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 fun i ↦
    softThreshold ((4 : ℝ)⁻¹ * (1 / 2)) ((y - (4 : ℝ)⁻¹ • A.adjoint (A y - WithLp.toLp 2 1)) i)
  let s : ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun k ↦ Nat.rec (0, 0)
    (fun _ q ↦ (P q.2, P q.2 + ((1 - √(1 / 4)) / (1 + √(1 / 4))) • (P q.2 - q.1))) k
  have hA : ‖A‖ ^ 2 ≤ 4 := by
    have h := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1))
    nlinarith [norm_nonneg A]
  exact ⟨fun k ↦ (s k).1, fun z k ↦ vfista_rate_lasso A (WithLp.toLp 2 1) (by norm_num) one_pos
    (by norm_num) hA (fun v ↦ by simp [A]) (x := fun k ↦ (s k).1) (y := fun k ↦ (s k).2) rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) z k⟩

/-- V-FISTA for `x² + ι_[0,1]` from `1` with `L = 8` and `μ = 2`, so with the factor `1/2` and the
momentum `1/3`: the values and the iterates. -/
example : ∃ x : ℕ → ℝ, x 0 = 1 ∧ ∀ k,
    (∃ r : ℝ, ι01 (x k) = r ∧ x k ^ 2 + r ≤ (1 / 2) ^ k * 2) ∧ x k ^ 2 ≤ (1 / 2) ^ k * 2 := by
  have h2 : √(2 / 8 : ℝ) = 1 / 2 := by
    rw [show (2 / 8 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let P : ℝ → ℝ := proxGradStep (fun x ↦ 2 * x) ι01 (8 : ℝ)⁻¹
  let s : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (1, 1)
    (fun _ q ↦ (P q.2, P q.2 + ((1 - √(2 / 8)) / (1 + √(2 / 8))) • (P q.2 - q.1))) k
  have h1 : ι01 (s 0).1 = ((0 : ℝ) : EReal) := by
    change ι01 1 = _
    simp
  have hL : ∀ x y : ℝ, ‖2 * x - 2 * y‖ ≤ 8 * ‖x - y‖ := fun x y ↦
    (two_mul_lipschitz x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  refine ⟨fun k ↦ (s k).1, rfl, fun k ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, h⟩ := vfista_sub_le (x := fun k ↦ (s k).1) (y := fun k ↦ (s k).2)
      (f := fun x : ℝ ↦ x ^ 2) (L := 8) sq_strongConvex sq_hasGradientAt hL ι01_convex ι01_lsc
      ι01_proper two_pos (by norm_num) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) h1 ι01_zero k
    refine ⟨r, hr, ?_⟩
    have h3 : (s 0).1 = 1 := rfl
    rw [h2, h3] at h
    norm_num at h ⊢
    linarith
  · have h := vfista_norm_sq_le (x := fun k ↦ (s k).1) (y := fun k ↦ (s k).2)
      (f := fun x : ℝ ↦ x ^ 2) (L := 8) sq_strongConvex sq_hasGradientAt hL ι01_convex ι01_lsc
      ι01_proper two_pos (by norm_num) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) h1 ι01_zero isMinOn_sq_ι01 k
    have h3 : (s 0).1 = 1 := rfl
    rw [h2, h3] at h
    norm_num at h ⊢
    linarith

end RelativeSmoothness

/-! ### `PositiveSpanning`, `PatternSearch`, `SimplexGradient`, `ImplicitFiltering`,
`ConjugateDirectionSearch` -/

section DerivativeFree

open Topology
open scoped InnerProductSpace

/-- `y²` has the gradient `2 y` on `ℝ`. -/
theorem hasGradientAt_sq_real (y : ℝ) : HasGradientAt (fun y : ℝ ↦ y ^ 2) (2 * y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasDerivAt_pow 2 y).hasFDerivAt.congr_fderiv ?_
  ext
  simp

/-- The decrease function `t² / 4` satisfies the conditions of the convergence theorems. -/
theorem decreaseFunction_sq : MonotoneOn (fun t : ℝ ↦ t ^ 2 / 4) (Ioi 0) ∧
    (∀ t > (0 : ℝ), 0 < t ^ 2 / 4) ∧ Tendsto (fun t : ℝ ↦ t ^ 2 / 4 / t) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun s hs t _ hst ↦ ?_, fun t ht ↦ by positivity, ?_⟩
  · have : 0 < s := hs
    dsimp only
    gcongr
  · have h : Continuous fun t : ℝ ↦ t / 4 := by fun_prop
    refine ((h.tendsto' 0 0 (zero_div _)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ 0 := ne_of_gt ht
    field_simp

/-- Pattern search for `y²` on `ℝ` from `1` with the directions `±1`, `ρ t = t² / 4` and the step
sizes `1, …` halved after a failure: a run exists, its gradients come arbitrarily close to `0`, and
the function values converge to the minimum `0`. -/
example : ∃ x γ : ℕ → ℝ, x 0 = 1 ∧ γ 0 = 1 ∧
    IsPatternSearchRun (fun y : ℝ ↦ y ^ 2) (fun t ↦ t ^ 2 / 4) (fun _ ↦ {1, -1}) (1 / 2) x γ ∧
    (∀ ε > 0, ∃ᶠ k in atTop, ‖2 * x k‖ < ε) ∧ Tendsto (fun k ↦ x k ^ 2) atTop (𝓝 0) := by
  obtain ⟨x, γ, hx0, hγ0, h, hrule⟩ := exists_isPatternSearchRun (fun y : ℝ ↦ y ^ 2)
    (fun t ↦ t ^ 2 / 4) (fun _ ↦ {1, -1}) 1 one_pos (θ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hmono, hpos, hlim⟩ := decreaseFunction_sq
  have hD : CosineMeasureGe {p ∈ ({1, -1} : Set ℝ) | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 1} 1 :=
    exists_isPatternSearchRun_quarter_le.1.mono
      (by rintro p (rfl | rfl) <;> simp) le_rfl
  refine ⟨x, γ, hx0, hγ0, h, fun ε hε ↦ ?_, ?_⟩
  · exact h.frequently_norm_gradient_lt (by norm_num) hmono hpos hlim
      ⟨0, forall_mem_range.2 fun k ↦ sq_nonneg (x k)⟩
      (.inr ⟨1 / 2, by norm_num, fun k ↦ (hrule k).2⟩)
      hasGradientAt_sq_real (uniformContinuous_const_smul (2 : ℝ)) one_pos one_pos
      (βmax := 1) (fun _ ↦ hD) hε
  · obtain ⟨z, hz, hlim⟩ := h.exists_isMinOn_tendsto (by norm_num) hmono hpos hlim
      (.inl ⟨1, fun k ↦ by rw [one_mul]; exact (hrule k).1⟩) (Even.convexOn_pow (by norm_num))
      hasGradientAt_sq_real (by fun_prop) (by
        refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
          (isClosed_le (by fun_prop) continuous_const) fun y hy ↦ ?_
        have hy' : y ^ 2 ≤ 1 := by simpa [hx0] using hy
        exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)))
      one_pos one_pos (βmax := 1) (fun _ ↦ hD)
    have h0 : z ^ 2 = 0 := le_antisymm (by simpa using hz (mem_univ 0)) (sq_nonneg z)
    simpa [h0] using hlim

/-- Coordinate search for `‖y‖²` on `ℝ²` from any point: every run from
`exists_isPatternSearchRun` has the accumulation point `0`. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) : ∃ x γ, x 0 = x₀ ∧
    IsPatternSearchRun (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (fun t ↦ t ^ 2 / 4)
      (fun _ ↦ coordinateDirections (EuclideanSpace.basisFun (Fin 2) ℝ)) (1 / 2) x γ ∧
    MapClusterPt 0 atTop x := by
  obtain ⟨x, γ, hx0, -, h, hrule⟩ := exists_isPatternSearchRun
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (fun t ↦ t ^ 2 / 4)
    (fun _ ↦ coordinateDirections (EuclideanSpace.basisFun (Fin 2) ℝ)) x₀ one_pos (θ := 1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨hmono, hpos, hlim⟩ := decreaseFunction_sq
  obtain ⟨z, hz, hz0⟩ := h.exists_mapClusterPt_of_coordinateDirections _ (fun _ ↦ subset_rfl)
    (by norm_num) hmono hpos hlim (.inr ⟨1 / 2, by norm_num, fun k ↦ (hrule k).2⟩)
    (f' := fun y ↦ (2 : ℝ) • y) (fun y ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, two_mul]) (by fun_prop) (by
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖x 0‖).of_isClosed_subset
        (isClosed_le (by fun_prop) continuous_const) fun y hy ↦ ?_
      rw [mem_closedBall_zero_iff]
      exact le_of_sq_le_sq hy (norm_nonneg _))
  obtain rfl : z = 0 := by simpa using hz0
  exact ⟨x, γ, hx0, h, hz⟩

/-- The three simplex directions of the plane satisfy the conditions on the directions. -/
example : ∃ δ βmin βmax : ℝ, 0 < δ ∧ 0 < βmin ∧ βmin ≤ βmax ∧
    CosineMeasureGe {p ∈ simplexDirections (EuclideanSpace.basisFun (Fin 2) ℝ) |
      βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ ∧
    ∀ p ∈ simplexDirections (EuclideanSpace.basisFun (Fin 2) ℝ), p ≠ 0 →
      βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax :=
  exists_cosineMeasureGe_of_finite ((finite_range _).insert _) (hull_simplexDirections _)

/-- The forward difference gradient of `y²` at `x` with `h = 1/2` has an error of at most `1/2`. -/
example (x : ℝ) : ‖forwardDiffGradient (OrthonormalBasis.singleton (Fin 1) ℝ) (fun y ↦ y ^ 2)
    (1 / 2) x - 2 * x‖ ≤ 1 / 2 := by
  have h := norm_forwardDiffGradient_sub_le (f := fun y : ℝ ↦ y ^ 2) (f' := fun y ↦ 2 * y) (L := 2)
    (x := x) (OrthonormalBasis.singleton (Fin 1) ℝ) (h := 1 / 2) (by norm_num)
    (fun _ y _ ↦ hasGradientWithinAt_iff_hasFDerivWithinAt.2
      (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_sq_real y)).hasFDerivWithinAt)
    (fun _ y _ ↦ by rw [← mul_sub, norm_mul]; simp)
  refine h.trans ?_
  norm_num [abs_of_pos]

/-- The simplex gradient of `y²` for the basis `s = 1` of `ℝ` and `Δ = 1`. -/
example (x : ℝ) : ‖simplexGradient (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis (fun y ↦ y ^ 2) x
    - 2 * x‖ ≤ √(Fintype.card (Fin 1)) / 2 *
      (1 * ‖interpolationInverse (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis‖) * (2 * 1) :=
  norm_simplexGradient_sub_le (f := fun y : ℝ ↦ y ^ 2) (f' := fun y ↦ 2 * y) (L := 2) _
    (fun i ↦ by simp)
    (fun _ y _ ↦ hasGradientWithinAt_iff_hasFDerivWithinAt.2
      (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_sq_real y)).hasFDerivWithinAt)
    (fun _ y _ ↦ by rw [← mul_sub, norm_mul]; simp)

/-- Implicit filtering for `f = y² / 2 + φ` with the noise `φ y = y²` for `y > 0` and `φ y = 0`
otherwise, `ε k = 1 / (k + 1)` and `x k = ε k / 8`: the noise at `x k ± ε k` is at most `2 (ε k)²`,
the central differences are at most `ε k`, and `x k → 0`. -/
example : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) / 8) atTop (𝓝 0) := by
  have hε : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  have hε0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) / 8 + 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  have hn : ∀ k : ℕ, ¬ 0 < 1 / ((k : ℝ) + 1) / 8 - 1 / ((k : ℝ) + 1) := fun k ↦ by
    linarith [hε k]
  refine implicitFiltering_tendsto_gradient (H := ℝ) (h := fun y ↦ y ^ 2 / 2)
    (φ := fun y ↦ if 0 < y then y ^ 2 else 0) (g := fun y ↦ y)
    (A := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (L := 0) (OrthonormalBasis.singleton (Fin 1) ℝ)
    (f := fun y ↦ y ^ 2 / 2 + if 0 < y then y ^ 2 else 0) (fun _ ↦ rfl) (s := univ)
    (fun y _ ↦ ?_) (fun y _ ↦ hasFDerivAt_id y) (fun y _ z _ ↦ by simp)
    (ε := fun k ↦ 1 / ((k : ℝ) + 1))
    (η := fun k ↦ 2 * (1 / ((k : ℝ) + 1)) ^ 2) (.of_forall fun _ _ ↦ subset_univ _)
    (.of_forall hε) hε0 (.of_forall fun k i ↦ ?_) ?_
    (.of_forall fun k ↦ ?_)
  · rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasDerivAt_pow 2 y).div_const 2).hasFDerivAt.congr_fderiv ?_
    ext
    simp
  · have := hε k
    simp only [OrthonormalBasis.singleton_apply, smul_eq_mul, mul_one, hp k, hn k, ite_true,
      ite_false, abs_zero]
    refine ⟨?_, by positivity⟩
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · have : (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1)) ^ 2 / (1 / ((k : ℝ) + 1))) =
        fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1)) := by
      funext k
      have := (hε k).ne'
      field_simp
    rw [this]
    simpa using hε0.const_mul 2
  · have := hε k
    simp only [centralDiffGradient, Finset.univ_unique, Finset.sum_singleton,
      OrthonormalBasis.singleton_apply, smul_eq_mul, mul_one, hp k, hn k, ite_true, ite_false]
    set e := 1 / ((k : ℝ) + 1)
    have h1 : ((e / 8 + e) ^ 2 / 2 + (e / 8 + e) ^ 2 - ((e / 8 - e) ^ 2 / 2 + 0)) / (2 * e) =
        97 / 128 * e := by
      field_simp
      ring
    rw [h1, Real.norm_of_nonneg (by positivity)]
    linarith

/-- The quadratic `a² + a c + c²` of `lcgA`. -/
noncomputable def cdsF (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2

/-- The directions of the run below: `e₁, e₂`, then `e₂, (-3, 3/2)`, then `(-3, 3/2), 0`, then
`0, 0`. -/
noncomputable def cdsP : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)
  | 0, 0 => !₂[1, 0]
  | 0, 1 => !₂[0, 1]
  | 1, 0 => !₂[0, 1]
  | 1, 1 => !₂[-3, 3 / 2]
  | 2, 0 => !₂[-3, 3 / 2]
  | _, _ => 0

/-- The points of the inner iterations of the run below. -/
noncomputable def cdsZ : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)
  | 0, 0 => !₂[4, -2]
  | 0, 1 => !₂[1, -2]
  | 0, 2 => !₂[1, -1 / 2]
  | _, _ => 0

/-- A line search from the minimizer `0` of `cdsF` stays there. -/
theorem isLineMin_cdsF_zero (p : EuclideanSpace ℝ (Fin 2)) : IsLineMin cdsF 0 p 0 := by
  refine ⟨0, by simp, fun t ↦ ?_⟩
  have h0 : cdsF 0 = 0 := by simp [cdsF]
  rw [h0, cdsF]
  nlinarith [sq_nonneg ((0 + t • p) 0 + (0 + t • p) 1), sq_nonneg ((0 + t • p) 0),
    sq_nonneg ((0 + t • p) 1)]

/-- The conjugate direction method for `a² + a c + c²` from `(4, -2)`: one outer iteration, that is
four line searches in dimension `2`, gives the minimizer. -/
theorem isConjugateDirectionSearch_cdsF :
    IsConjugateDirectionSearch cdsF 2 (fun k ↦ cdsZ k 0) cdsP cdsZ := by
  refine ⟨fun t ↦ ?_, fun _ ↦ rfl, fun k j hj ↦ ?_, fun k j hj ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [cdsF, cdsZ, cdsP, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    nlinarith [sq_nonneg t]
  · rcases k with _ | k
    · interval_cases j
      · refine ⟨-3, by ext i; fin_cases i <;> simp [cdsZ, cdsP]; norm_num, fun t ↦ ?_⟩
        simp [cdsF, cdsZ, cdsP]
        nlinarith [sq_nonneg (t + 3)]
      · refine ⟨3 / 2, by ext i; fin_cases i <;> simp [cdsZ, cdsP]; norm_num, fun t ↦ ?_⟩
        simp [cdsF, cdsZ, cdsP]
        nlinarith [sq_nonneg (t - 3 / 2)]
    · simpa only [cdsZ] using isLineMin_cdsF_zero _
  · obtain rfl : j = 0 := by omega
    rcases k with _ | _ | _ | k <;> rfl
  · rcases k with _ | _ | k
    · ext i
      fin_cases i <;> simp [cdsZ, cdsP] <;> norm_num
    · simp [cdsZ, cdsP]
    · simp [cdsZ, cdsP]
  · rcases k with _ | k
    · refine ⟨1 / 3, by ext i; fin_cases i <;> simp [cdsZ, cdsP]; norm_num, fun t ↦ ?_⟩
      simp [cdsF, cdsZ, cdsP]
      nlinarith [sq_nonneg (t - 1 / 3)]
    · simpa only [cdsZ] using isLineMin_cdsF_zero _

/-- Finite termination for this run: `A (x 1) = 0`. -/
example : lcgA (cdsZ 1 0) = 0 :=
  isConjugateDirectionSearch_cdsF.map_eq_of_forall_ne_zero lcgA_isSymmetric lcgA_pos
    (fun z ↦ by rw [inner_lcgA, inner_zero_left, cdsF]; ring) two_pos (by simp) fun j hj h0 ↦ by
    interval_cases j
    · simpa [cdsP] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    · simpa [cdsP] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0

/-- The initial directions `e₁, e₂` are linearly independent and the first step of the run is not
`0`, so `IsConjugateDirectionSearch.map_eq_of_linearIndependent` applies as well. -/
example : lcgA (cdsZ 1 0) = 0 :=
  isConjugateDirectionSearch_cdsF.map_eq_of_linearIndependent lcgA_isSymmetric lcgA_pos
    (fun z ↦ by rw [inner_lcgA, inner_zero_left, cdsF]; ring) two_pos (by simp) (by
      convert (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.linearIndependent using 1
      ext j i
      fin_cases j <;> fin_cases i <;> simp [cdsP]) fun k hk h0 ↦ by
    obtain rfl : k = 0 := by omega
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [cdsZ] at h1

/-- The second outer iteration of the run starts at the minimizer and stands still. -/
example : lcgA (cdsZ 1 0) = 0 :=
  isConjugateDirectionSearch_cdsF.map_eq_of_eq lcgA_isSymmetric lcgA_pos
    (fun z ↦ by rw [inner_lcgA, inner_zero_left, cdsF]; ring) (k := 1) (by
      have hli := isConjugateDirectionSearch_cdsF.linearIndependent (k := 1) (by
        convert (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.linearIndependent using 1
        ext j i
        fin_cases j <;> fin_cases i <;> simp [cdsP]) fun k hk h0 ↦ by
          obtain rfl : k = 0 := by omega
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
          norm_num [cdsZ] at h1
      exact hli.span_eq_top_of_card_eq_finrank' (by simp)) rfl

end DerivativeFree

section LinearProgramsWithInequalities

open Matrix

/-- `exists_lp_le_strong_duality` for `max x` subject to `x ≤ 1`, `x ≥ 0`: feasible at `0`, and
bounded by weak duality with `y = 1` (`lp_le_weak_duality`). -/
example : ∃ x y : Fin 1 → ℝ, 0 ≤ x ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x ≤ 1 ∧ 0 ≤ y ∧
    1 ≤ y ᵥ* (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧ 1 ⬝ᵥ x = 1 ⬝ᵥ y :=
  exists_lp_le_strong_duality 1 1 1 ⟨0, le_rfl, by simp⟩
    ⟨1 ⬝ᵥ 1, forall_mem_image.2 fun _ hx ↦
      lp_le_weak_duality 1 1 1 hx.1 hx.2 zero_le_one (by simp)⟩

/-- `lp_ge_isMinOn_and_isMaxOn_of_eq` for `min x` subject to `x ≥ 1`, `x ≥ 0`: the solution `1` and
the dual solution `1`. -/
example : IsMinOn (fun x : Fin 1 → ℝ ↦ 1 ⬝ᵥ x)
    {x | 0 ≤ x ∧ 1 ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x} 1 :=
  (lp_ge_isMinOn_and_isMaxOn_of_eq 1 1 1 (y := 1) zero_le_one (by simp) zero_le_one (by simp)
    rfl).1

end LinearProgramsWithInequalities

/-- `isMinOn_of_kkt_of_hasGradientAt` for `min x² / 2` subject to `1 - x ≤ 0` on `ℝ`: the solution
`1` with the multiplier `1`. -/
example : IsMinOn (fun x : ℝ ↦ x ^ 2 / 2) {x | ∀ _ : Fin 1, 1 - x ≤ 0} 1 := by
  have h1 : ConvexOn ℝ univ fun x : ℝ ↦ x ^ 2 / 2 := by
    simpa [div_eq_inv_mul, smul_eq_mul] using
      (even_two.convexOn_pow (𝕜 := ℝ)).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  refine isMinOn_of_kkt_of_hasGradientAt (g := fun _ x ↦ 1 - x) (d₀ := 1) (d := fun _ ↦ -1) h1
    (fun _ ↦ (convexOn_const 1 convex_univ).sub (concaveOn_id convex_univ))
    (HasDerivAt.hasGradientAt' ?_) (fun _ ↦ HasDerivAt.hasGradientAt' ?_) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (by simp) (by simp)
  · simpa using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
  · exact (hasDerivAt_id' (1 : ℝ)).const_sub 1

section IncrementalAndDualSubgradient

/-! ### Incremental and dual subgradient methods -/

/-- The components `|y - 1|` and `|y + 1|`. -/
private def incF (i : Fin 2) (y : ℝ) : ℝ := |y - ![1, -1] i|

private theorem lipschitzWith_incF (i : Fin 2) : LipschitzWith 1 (incF i) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

private theorem nonempty_subdifferential_incF (i : Fin 2) (y : ℝ) :
    (subdifferential ((fun w ↦ (incF i w : EReal)) + convexIndicator univ) y).Nonempty := by
  rw [convexIndicator_univ, add_zero]
  rcases le_total (![1, -1] i) y with h | h
  · refine ⟨1, hasSubgradientAt_coe_iff.2 fun w ↦ ?_⟩
    rw [incF, incF, abs_of_nonneg (sub_nonneg.2 h), RCLike.inner_apply, conj_trivial]
    linarith [le_abs_self (w - ![1, -1] i)]
  · refine ⟨-1, hasSubgradientAt_coe_iff.2 fun w ↦ ?_⟩
    rw [incF, incF, abs_of_nonpos (sub_nonpos.2 h), RCLike.inner_apply, conj_trivial]
    linarith [neg_abs_le (w - ![1, -1] i)]

/-- Runs of the incremental method for `|y - 1| + |y + 1|` on `[-2, 2]` from `2`, with an order of
the components that alternates between the cycles: `exists_isIncrementalSubgradientRun`,
`IsIncrementalSubgradientRun.norm_le_of_lipschitzWith` and the rate
`IsIncrementalSubgradientRun.bestValue_sub_le_of_bounded` with `Θ = 2` (for the midpoint `y = 0`)
and `Λ = 2`. -/
example : ∃ x : ℕ → ℝ, x 0 = 2 ∧ ∀ k : ℕ, 1 ≤ k →
    bestValue (fun w ↦ ∑ i, incF i w) x k - 2 ≤ 2 * √2 * (2 + Real.log 3) / √((k : ℝ) + 1) := by
  obtain ⟨x, z, u, h, hx0, hu⟩ := exists_isIncrementalSubgradientRun (f := incF)
    (C := Icc (-2 : ℝ) 2) (convex_Icc _ _) isClosed_Icc
    (D := fun _ ↦ univ) (fun _ ↦ subset_univ _) (fun i y _ ↦ nonempty_subdifferential_incF i y)
    (x₀ := 2) (by norm_num) (fun k ↦ if Even k then Equiv.refl _ else Equiv.swap 0 1)
    fun n ↦ √2 / (2 * √((n : ℝ) + 1))
  obtain ⟨h1, h2⟩ := h.norm_le_of_lipschitzWith (K := fun _ ↦ 1) lipschitzWith_incF fun k i ↦
    hasSubgradientAt_coe_add_convexIndicator_univ_iff.1 (hu k i)
  refine ⟨x, hx0, fun k hk ↦ ?_⟩
  have h3 := h.bestValue_sub_le_of_bounded (L := fun _ ↦ ((1 : NNReal) : ℝ)) (convex_Icc _ _) h1 h2
    (Θ := 2) (y := 0)
    (fun a ha ↦ by
      rw [sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [ha.1, ha.2]) (by simp) (fun n ↦ by simp) (by norm_num) hk
  simpa [incF, one_add_one_eq_two] using h3

/-- The best value of the same method converges for the steps `1 / (n + 1)`
(`IsIncrementalSubgradientRun.tendsto_bestValue`). -/
example : ∃ x : ℕ → ℝ, x 0 = 2 ∧
    Tendsto (bestValue (fun w ↦ ∑ i, incF i w) x) atTop (nhds 2) := by
  obtain ⟨x, z, u, h, hx0, hu⟩ := exists_isIncrementalSubgradientRun (f := incF)
    (C := univ) convex_univ isClosed_univ
    (D := fun _ ↦ univ) (fun _ ↦ subset_univ _) (fun i y _ ↦ nonempty_subdifferential_incF i y)
    (x₀ := 2) trivial (fun _ ↦ Equiv.refl _) fun n ↦ 1 / ((n : ℝ) + 1)
  obtain ⟨h1, h2⟩ := h.norm_le_of_lipschitzWith (K := fun _ ↦ 1) lipschitzWith_incF fun k i ↦
    hasSubgradientAt_coe_add_convexIndicator_univ_iff.1 (hu k i)
  have ht : ∀ n : ℕ, (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  refine ⟨x, hx0, h.tendsto_bestValue (L := fun _ ↦ ((1 : NNReal) : ℝ)) convex_univ h1 h2
    ht ?_ ⟨0, by norm_num⟩
    (tendsto_sum_sq_div_sum_of_tendsto_zero ht tendsto_one_div_add_atTop_nhds_zero_nat
      Real.tendsto_sum_range_one_div_nat_succ_atTop)⟩
  refine IsLeast.isGLB ⟨⟨0, trivial, by simp [incF, one_add_one_eq_two]⟩, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  have h3 := abs_sub_abs_le_abs_sub (y + 1) (y - 1)
  simp only [incF, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add]
  linarith [neg_abs_le (y - 1), le_abs_self (y + 1)]

/-- `|w|` on `(-2, 2)`, extended by `0`: a function with domain `(-2, 2)` in the sense of the
incremental method, without a subgradient on the whole space at `1`. -/
private noncomputable def domF (_ : Fin 1) (w : ℝ) : ℝ := if w ∈ Ioo (-2 : ℝ) 2 then |w| else 0

private theorem domF_of_mem {i : Fin 1} {w : ℝ} (hw : w ∈ Ioo (-2 : ℝ) 2) : domF i w = |w| :=
  ite_eq_left hw

example : ¬(subdifferential (fun w ↦ (domF 0 w : EReal)) 1).Nonempty := by
  rintro ⟨v, hv⟩
  have h1 := hasSubgradientAt_coe_iff.1 hv 3
  have h2 := hasSubgradientAt_coe_iff.1 hv (-3)
  rw [domF_of_mem (by norm_num), domF, ite_eq_right (by norm_num)] at h1 h2
  simp only [RCLike.inner_apply, conj_trivial, abs_one] at h1 h2
  linarith

/-- An incremental run for this function on `[-1, 1]`: the subgradients are those of `f + ι_D` for
the domain `D = (-2, 2)`, and both bounds come from
`IsIncrementalSubgradientRun.norm_le_of_forall_norm_le`, Beck's Assumption 8.38. -/
example : ∃ x : ℕ → ℝ, x 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → bestValue (fun w ↦ ∑ i, domF i w) x k - 0 ≤
    1 * √(1 / 2) * (2 + Real.log 3) / √((k : ℝ) + 1) := by
  have hCD : Icc (-1 : ℝ) 1 ⊆ Ioo (-2) 2 := fun w hw ↦
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hne : ∀ i : Fin 1, ∀ y ∈ Icc (-1 : ℝ) 1, (subdifferential
      ((fun w ↦ (domF i w : EReal)) + convexIndicator (Ioo (-2) 2)) y).Nonempty := fun i y hy ↦ by
    rcases le_total 0 y with h | h
    · refine ⟨1, hasSubgradientAt_coe_add_convexIndicator_iff_forall.2 ⟨hCD hy, fun w hw ↦ ?_⟩⟩
      rw [domF_of_mem (hCD hy), domF_of_mem hw, abs_of_nonneg h, RCLike.inner_apply, conj_trivial]
      linarith [le_abs_self w]
    · refine ⟨-1, hasSubgradientAt_coe_add_convexIndicator_iff_forall.2 ⟨hCD hy, fun w hw ↦ ?_⟩⟩
      rw [domF_of_mem (hCD hy), domF_of_mem hw, abs_of_nonpos h, RCLike.inner_apply, conj_trivial]
      linarith [neg_abs_le w]
  have hK : ∀ i, LipschitzOnWith 1 (domF i) (Ioo (-2) 2) := fun i ↦
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [domF_of_mem ha, domF_of_mem hb, NNReal.coe_one, one_mul]
      exact abs_abs_sub_abs_le_abs_sub a b
  obtain ⟨x, z, u, h, hx0, hu⟩ := exists_isIncrementalSubgradientRun (convex_Icc (-1 : ℝ) 1)
    isClosed_Icc (fun _ ↦ hCD) hne (x₀ := 1) (by norm_num) (fun _ ↦ Equiv.refl _)
    fun n ↦ √(1 / 2) / (1 * √((n : ℝ) + 1))
  obtain ⟨h1, h2⟩ := h.norm_le_of_forall_norm_le (L := fun _ ↦ 1) (fun _ ↦ hCD) hne
    (fun i y hy v hv ↦ LipschitzOnWith.norm_le_of_hasSubgradientAt_add_convexIndicator
      (isOpen_Ioo.mem_nhds (hCD hy)) (hK i) hv) hu
  refine ⟨x, hx0, fun k hk ↦ ?_⟩
  have h3 := h.bestValue_sub_le_of_bounded (L := fun _ ↦ 1) (convex_Icc _ _) h1 h2
    (Θ := 1 / 2) (y := 0)
    (fun a ha ↦ by
      rw [sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [ha.1, ha.2]) (by simp) (fun n ↦ by simp) (by norm_num) hk
  simpa [domF] using h3

/-- The rate of the projected subgradient method on a bounded set
(`projectedSubgradient_bestValue_sub_le_of_bounded`, with `Θ = 2` and `G = 1`) for `|y - 1|` on
`[-1, 1]` from `-1`. -/
example : ∃ x : ℕ → ℝ, x 0 = -1 ∧ ∀ k : ℕ, 1 ≤ k →
    bestValue (incF 0) x k ≤ 1 * √(2 * 2) * (1 + Real.log 3) / √((k : ℝ) + 1) := by
  let t : ℕ → ℝ := fun k ↦ √(2 * 2) / √((k : ℝ) + 1)
  let x : ℕ → ℝ := Nat.rec (-1) fun k a ↦ prox (convexIndicator (Icc (-1) 1)) (a - t k • (-1))
  have hprox : ∀ w, IsProxAt (convexIndicator (Icc (-1 : ℝ) 1))
      (prox (convexIndicator (Icc (-1) 1)) w) w := fun w ↦
    Convex.isProxAt_prox_convexIndicator (convex_Icc _ _) isClosed_Icc w
  have hxC : ∀ k, x k ∈ Icc (-1 : ℝ) 1 := fun k ↦ by
    cases k with
    | zero => exact ⟨le_rfl, by norm_num [x]⟩
    | succ k => exact ((isProxAt_convexIndicator_iff ⟨0, by norm_num⟩).1 (hprox _)).1
  refine ⟨x, rfl, fun k hk ↦ ?_⟩
  have h := projectedSubgradient_bestValue_sub_le_of_bounded (f := incF 0) (x := x)
    (u := fun _ ↦ -1) (t := t) (G := 1) (Θ := 2) (y := 1) (convex_Icc (-1 : ℝ) 1)
    (fun k ↦ hasSubgradientAt_coe_add_convexIndicator_iff_forall.2 ⟨hxC k, fun w hw ↦ ?_⟩)
    (fun k ↦ hprox _) (fun k ↦ by positivity) zero_le_one (fun a ha ↦ ?_) hk
    (fun n _ ↦ by simp [t]) (fun n _ ↦ by simp [t]) (by norm_num)
  · simpa [incF] using h
  · have h1 := (hxC k).2
    simp only [incF, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hw.2])]
    linarith
  · rw [Real.norm_eq_abs, sq_abs]
    nlinarith [ha.1, ha.2]

/-- `abs_sub_le_and_mul_infeasibility_le` for `min y` subject to `-y ≤ 0`, with the multiplier `1`
and the weight `ρ₁ = 2`, at the infeasible point `-1`: the first two bounds are equalities. -/
example : |(-1 : ℝ) - 0| ≤ 1 ∧ 2 * infeasibility (fun (_ : Fin 1) (y : ℝ) ↦ -y) (-1) ≤ 2 * 1 ∧
    (0 : ℝ) * ‖(0 : ℝ)‖ ≤ 2 * 1 := by
  have h1 : infeasibility (fun (_ : Fin 1) (y : ℝ) ↦ -y) (-1) = 1 :=
    (sq_eq_sq₀ (infeasibility_nonneg _ _) zero_le_one).1 (by rw [infeasibility_sq]; norm_num)
  refine abs_sub_le_and_mul_infeasibility_le (f := fun y : ℝ ↦ y) (p := 0) (y := -1)
    (μ := WithLp.toLp 2 fun _ ↦ 1) (r := (0 : ℝ)) (ν := 0) (fun _ ↦ zero_le_one) (by simp) ?_
    (by simp) (by rw [h1]; norm_num)
  simp [EuclideanSpace.norm_eq]

open Matrix

/-- The matrix of the linear program (8.90) of Beck, `min y₀ + 3 y₁ + 2 y₂` subject to
`3 y₀ + 2 y₁ - y₂ ≤ 1`, `-2 y₂ ≤ 2` on the simplex. -/
private def dsA : Matrix (Fin 2) (Fin 3) ℝ := !![3, 2, -1; 0, 0, -2]

/-- The constraints of this program. -/
private def dsG (i : Fin 2) (y : Fin 3 → ℝ) : ℝ := (dsA *ᵥ y) i - ![1, 2] i

private theorem dsG_zero (y : Fin 3 → ℝ) : dsG 0 y = 3 * y 0 + 2 * y 1 - y 2 - 1 := by
  simp [dsG, dsA, mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem dsG_one (y : Fin 3 → ℝ) : dsG 1 y = -2 * y 2 - 2 := by
  simp [dsG, dsA, mulVec, dotProduct, Fin.sum_univ_three]

private theorem ds_isGLB : IsGLB ((fun y ↦ ![1, 3, 2] ⬝ᵥ y) ''
    {y ∈ probabilitySimplex (Fin 3) | ∀ i, dsG i y ≤ 0}) (3 / 2) := by
  refine IsLeast.isGLB ⟨⟨![1 / 2, 0, 1 / 2], ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · fin_cases i
    · show dsG 0 _ ≤ 0
      rw [dsG_zero]
      norm_num
    · show dsG 1 _ ≤ 0
      rw [dsG_one]
      norm_num
  · norm_num [dotProduct, Fin.sum_univ_three]
  · rintro _ ⟨y, ⟨⟨hy0, hy1⟩, hy2⟩, rfl⟩
    have h1 := hy2 0
    rw [dsG_zero] at h1
    rw [Fin.sum_univ_three] at hy1
    simp only [dotProduct, Fin.sum_univ_three]
    norm_num
    linarith [hy0 0, hy0 1, hy0 2]

private theorem ds_norm_le (j : Fin 3) : ‖constraintVec dsG (Pi.single j (1 : ℝ))‖ ≤ 5 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, constraintVec_apply, constraintVec_apply,
    dsG_zero, dsG_one]
  fin_cases j <;> norm_num [Pi.single_apply]

private theorem ds_slater (i : Fin 2) : dsG i (Pi.single 2 1) ≤ -2 := by
  fin_cases i
  · show dsG 0 _ ≤ _
    rw [dsG_zero]
    norm_num [Pi.single_apply]
  · show dsG 1 _ ≤ _
    rw [dsG_one]
    norm_num [Pi.single_apply]

/-- **The dual subgradient method for the linear program (8.90) of Beck**, with optimal value
`3 / 2`, from `λ = 0`: with the Slater point `e₂` (`β = 2`, `c = 1 / 4`) and `L = 5`, the averages
over the last half of the iterates satisfy the bounds of
`IsDualSubgradientRun.partialAverage_le_of_slater` with `M = 3`, and those over all iterates the
bounds of `IsDualSubgradientRun.average_le_of_slater`. The run comes from
`exists_isDualSubgradientRun_simplexLP` with normalized steps. -/
example : ∃ (j : ℕ → Fin 3) (t : ℕ → ℝ), ∀ k : ℕ, 1 ≤ k →
    (let y := (Finset.Ico ((k + 1) / 2) (k + 1)).centerMass t fun n ↦ Pi.single (j n) (1 : ℝ);
      |![1, 3, 2] ⬝ᵥ y - 3 / 2| ≤ 5 * (3 ^ 2 + (2 * (1 / 4)) ^ 2 + Real.log 3) / √((k : ℝ) + 1) ∧
      1 / 4 * infeasibility dsG y ≤
        5 * (3 ^ 2 + (2 * (1 / 4)) ^ 2 + Real.log 3) / √((k : ℝ) + 1)) ∧
    (let y := (Finset.range k).centerMass t fun n ↦ Pi.single (j n) (1 : ℝ);
      |![1, 3, 2] ⬝ᵥ y - 3 / 2| ≤ 5 * ((2 * (1 / 4)) ^ 2 + 1 + Real.log k) / (2 * √k)) := by
  obtain ⟨j, l, hl0, h⟩ := exists_isDualSubgradientRun_simplexLP ![1, 3, 2] dsA ![1, 2]
    (l₀ := 0) (fun _ ↦ le_rfl) fun k j ↦
      normalizedDualStep 5 (1 / √((k : ℝ) + 1)) ‖constraintVec dsG (Pi.single j (1 : ℝ))‖
  change IsDualSubgradientRun _ dsG _ _ _ _ at h
  have hst := fun k : ℕ ↦ normalizedDualStep_mul_le_and_le (L := 5) (a := 1 / √((k : ℝ) + 1))
    (by norm_num) (by positivity) (norm_nonneg _) (ds_norm_le (j k))
  have hf := convexOn_dotProduct (convex_probabilitySimplex (ι := Fin 3)) ![1, 3, 2]
  have hg := convexOn_mulVec_sub (convex_probabilitySimplex (ι := Fin 3)) dsA ![1, 2]
  have hc : (![1, 3, 2] ⬝ᵥ (Pi.single 2 1 : Fin 3 → ℝ) - 3 / 2) / 2 ≤ 1 / 4 := by
    rw [dotProduct_single]
    norm_num
  refine ⟨j, fun k ↦ normalizedDualStep 5 (1 / √((k : ℝ) + 1))
    ‖constraintVec dsG (Pi.single (j k) (1 : ℝ))‖, fun k hk ↦ ⟨?_, ?_⟩⟩
  · exact h.partialAverage_le_of_slater hf hg (fun k ↦ (hst k).1) (fun k ↦ (hst k).2.1)
      (fun k ↦ (hst k).2.2) ds_isGLB (single_mem_probabilitySimplex 2) two_pos ds_slater hc
      (by rw [hl0, norm_zero]; norm_num) hk
  · have h1 := (h.average_le_of_slater hf hg (fun k ↦ (hst k).1) (fun k ↦ (hst k).2.1)
      (fun k ↦ (hst k).2.2) ds_isGLB (single_mem_probabilitySimplex 2) two_pos ds_slater hc hk).1
    rwa [hl0, norm_zero, zero_pow two_ne_zero, zero_add] at h1

/-- The same program with the constant steps `1 / 10`
(`IsDualSubgradientRun.average_le_of_slater_of_const`). -/
example : ∃ j : ℕ → Fin 3, ∀ N : ℕ, 0 < N →
    let y := (Finset.range N).centerMass (fun _ ↦ (1 / 10 : ℝ)) fun n ↦ Pi.single (j n) (1 : ℝ);
      |![1, 3, 2] ⬝ᵥ y - 3 / 2| ≤
        (2 * (1 / 4)) ^ 2 / (2 * (1 / 10) * (N : ℝ)) + 5 ^ 2 * (1 / 10) / 2 := by
  obtain ⟨j, l, hl0, h⟩ := exists_isDualSubgradientRun_simplexLP ![1, 3, 2] dsA ![1, 2]
    (l₀ := 0) (fun _ ↦ le_rfl) fun _ _ ↦ 1 / 10
  refine ⟨j, fun N hN ↦ ?_⟩
  have h1 := (h.average_le_of_slater_of_const (convexOn_dotProduct convex_probabilitySimplex _)
    (convexOn_mulVec_sub convex_probabilitySimplex _ _) (by norm_num) (fun _ ↦ rfl) ds_isGLB
    (single_mem_probabilitySimplex 2) two_pos ds_slater (c := 1 / 4)
    (by rw [dotProduct_single]; norm_num) hN fun n _ ↦ ds_norm_le (j n)).1
  rwa [hl0, norm_zero, zero_pow two_ne_zero, zero_add] at h1

/-- Prices of one link of capacity `1 / 2`, for one source with the utility `ξ` and the rates
`[0, 1]`, with steps `1`. -/
private noncomputable def nuL : ℕ → ℝ :=
  Nat.rec 0 fun _ a ↦ max (a + 1 * ((if a ≤ 1 then 1 else 0) - 1 / 2)) 0

private theorem nuL_succ (k : ℕ) :
    nuL (k + 1) = max (nuL k + 1 * ((if nuL k ≤ 1 then 1 else 0) - 1 / 2)) 0 := rfl

/-- `isDualSubgradientRun_network` for this network: the source sends at the rate `1` while the
price is at most `1`, and else not at all; the average rate violates the capacity by at most
`‖λ N‖ / N` (`IsDualSubgradientRun.infeasibility_centerMass_le`). -/
example {N : ℕ} (hN : 0 < N) : infeasibility
    (fun (i : Fin 1) (y : Fin 1 → ℝ) ↦ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y) i - 1 / 2)
      ((Finset.Ico 0 N).centerMass (fun _ ↦ (1 : ℝ)) fun k _ ↦ if nuL k ≤ 1 then 1 else 0) ≤
        ‖(WithLp.toLp 2 fun _ ↦ nuL N : EuclideanSpace ℝ (Fin 1))‖ /
          ∑ _n ∈ Finset.Ico 0 N, (1 : ℝ) := by
  have h : IsDualSubgradientRun (fun y : Fin 1 → ℝ ↦ -∑ s, y s)
      (fun i y ↦ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y) i - 1 / 2) (univ.pi fun _ ↦ Icc 0 1)
      (fun _ ↦ 1) (fun k _ ↦ if nuL k ≤ 1 then 1 else 0)
      fun k ↦ WithLp.toLp 2 fun _ ↦ nuL k := by
    refine isDualSubgradientRun_network (u := fun _ ξ ↦ ξ) (fun _ ↦ le_rfl) (fun k _ ↦ ?_)
      (fun k s ↦ ?_) fun k i ↦ ?_
    · split_ifs <;> norm_num
    · rintro ξ ⟨h0, h1⟩
      obtain rfl := Subsingleton.elim s 0
      simp only [Fin.sum_univ_one, one_apply_eq, mul_one, mem_ofPred_eq]
      split_ifs with h2 <;> nlinarith
    · rw [one_mulVec]
      exact nuL_succ k
  refine h.infeasibility_centerMass_le (fun i ↦ ?_) (fun _ ↦ zero_le_one) ?_
  · exact convexOn_mulVec_sub (convex_pi fun _ _ ↦ convex_Icc 0 1) 1 (fun _ ↦ 1 / 2) i
  · simpa using hN

end IncrementalAndDualSubgradient

section DualProximalGradient

open scoped InnerProductSpace InnerProduct Topology

/-- The noisy signal `d = (3, 0, 0)`. -/
private noncomputable def tvD : EuclideanSpace ℝ (Fin 3) := !₂[3, 0, 0]

/-- With `τ = 1` the denoised signal is `(2, 1/2, 1/2)`. -/
private theorem tvD_isMinOn : IsMinOn (fun z : EuclideanSpace ℝ (Fin (2 + 1)) ↦
    ‖z - tvD‖ ^ 2 / 2 + 1 * ∑ e : Fin 2, |z e.castSucc - z e.succ|) univ !₂[2, 1 / 2, 1 / 2] := by
  intro z _
  have e : ∀ v : EuclideanSpace ℝ (Fin (2 + 1)),
      ‖v - tvD‖ ^ 2 = (v 0 - 3) ^ 2 + v 1 ^ 2 + v 2 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Fin.sum_univ_three _).trans ?_
    simp [tvD]
  simp only [mem_ofPred_eq, e, Fin.sum_univ_two]
  have h1 := le_abs_self (z 0 - z 1)
  have h2 := le_abs_self (z 1 - z 2)
  have h3 := abs_nonneg (z 1 - z 2)
  change ((2 - 3) ^ 2 + (1 / 2) ^ 2 + (1 / 2) ^ 2 : ℝ) / 2 +
    1 * (|(2 : ℝ) - 1 / 2| + |(1 / 2 : ℝ) - 1 / 2|) ≤
      ((z 0 - 3) ^ 2 + z 1 ^ 2 + z 2 ^ 2) / 2 + 1 * (|z 0 - z 1| + |z 1 - z 2|)
  rw [sub_self, abs_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2 - 1 / 2)]
  nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 1 - 1 / 2), sq_nonneg (z 2 - 1 / 2)]

/-- The primal point `d + D† y` of a dual vector `y`. -/
private noncomputable def tvX (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  WithLp.toLp 2 fun i ↦ tvD i + ((Fin.snoc y.ofLp 0 : Fin (2 + 1) → ℝ) i -
    (Fin.cons 0 y.ofLp : Fin (2 + 1) → ℝ) i)

/-- The dual step of Beck's Algorithms 6 and 7 with `τ = 1`. -/
private noncomputable def tvStep (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun e ↦ y e - 4⁻¹ * (tvX y e.castSucc - tvX y e.succ) +
    4⁻¹ * softThreshold (4 * 1) (tvX y e.castSucc - tvX y e.succ - 4 * y e)

/-- **Total variation denoising of `(3, 0, 0)` by the dual proximal gradient method**
(`tv_denoising_path_rate`), as a recursion from `y 0 = 0`. -/
example : ∃ y : ℕ → EuclideanSpace ℝ (Fin 2), y 0 = 0 ∧ (∀ n, y (n + 1) = tvStep (y n)) ∧
    ∀ n : ℕ, ‖tvX (y (n + 1)) - !₂[2, 1 / 2, 1 / 2]‖ ^ 2 ≤ 8 / (n + 1) := by
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec 0 fun _ v ↦ tvStep v
  refine ⟨y, rfl, fun n ↦ rfl, fun n ↦ ?_⟩
  have h := tv_denoising_path_rate zero_le_one (x := fun n ↦ tvX (y n)) (y := y) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) tvD_isMinOn n
  norm_num at h ⊢
  exact h

/-- The first step for this signal: `y 1 = (-3/4, 0)`. -/
example : tvStep 0 = !₂[-(3 / 4), 0] := by
  ext e
  fin_cases e
  · change (0 : ℝ) - 4⁻¹ * (3 + (0 - 0) - (0 + (0 - 0))) +
      4⁻¹ * softThreshold (4 * 1) (3 + (0 - 0) - (0 + (0 - 0)) - 4 * 0) = -(3 / 4)
    norm_num [softThreshold]
  · change (0 : ℝ) - 4⁻¹ * (0 + (0 - 0) - (0 + (0 - 0))) +
      4⁻¹ * softThreshold (4 * 1) (0 + (0 - 0) - (0 + (0 - 0)) - 4 * 0) = 0
    norm_num [softThreshold]

/-- The Beck–Teboulle weights. -/
private noncomputable def tvT : ℕ → ℝ := Nat.rec 1 fun _ s ↦ (1 + √(1 + 4 * s ^ 2)) / 2

/-- The accelerated method for the same signal (`tv_denoising_path_rate_fast`): the pairs
`(y k, w k)` are defined by recursion. -/
example : ∃ s : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), s 0 = 0 ∧
    (∀ n, (s (n + 1)).1 = tvStep (s n).2) ∧
      ∀ n : ℕ, ‖tvX (s (n + 1)).1 - !₂[2, 1 / 2, 1 / 2]‖ ^ 2 ≤ 32 / ((n : ℝ) + 2) ^ 2 := by
  let s : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := Nat.rec 0 fun k p ↦
    (tvStep p.2, tvStep p.2 + ((tvT k - 1) / tvT (k + 1)) • (tvStep p.2 - p.1))
  refine ⟨s, rfl, fun n ↦ rfl, fun n ↦ ?_⟩
  have h := tv_denoising_path_rate_fast zero_le_one (t := tvT) (u := fun n ↦ tvX (s n).2)
    (x := fun n ↦ tvX (s n).1) (y := fun n ↦ (s n).1) (w := fun n ↦ (s n).2) rfl (fun _ ↦ rfl)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) tvD_isMinOn n
  norm_num at h ⊢
  exact h

/-- The accelerated method for the two terms `|x 0 - x 1|` and `|x 1 - x 2|`
(`tv_denoising_path_rate_two`). -/
example : ∃ y : ℕ → EuclideanSpace ℝ (Fin (2 + 1)), y 0 = 0 ∧
    ∀ n : ℕ, ‖prox (fun z : EuclideanSpace ℝ (Fin (2 + 1)) ↦
        ((1 * ∑ e : {e : Fin 2 // e.val % 2 = 0}, |z e.1.castSucc - z e.1.succ| : ℝ) : EReal))
      (tvD + y (n + 1)) - !₂[2, 1 / 2, 1 / 2]‖ ^ 2 ≤ 8 / ((n : ℝ) + 2) ^ 2 := by
  let g : ℕ → EuclideanSpace ℝ (Fin (2 + 1)) → EReal := fun r z ↦
    ((1 * ∑ e : {e : Fin 2 // e.val % 2 = r}, |z e.1.castSucc - z e.1.succ| : ℝ) : EReal)
  let D : EuclideanSpace ℝ (Fin (2 + 1)) → EuclideanSpace ℝ (Fin (2 + 1)) := fun w ↦
    w - prox (g 0) (tvD + w) + prox (g 1) (prox (g 0) (tvD + w) - w)
  let s : ℕ → EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1)) :=
    Nat.rec 0 fun k p ↦ (D p.2, D p.2 + ((tvT k - 1) / tvT (k + 1)) • (D p.2 - p.1))
  refine ⟨fun n ↦ (s n).1, rfl, fun n ↦ ?_⟩
  have h := tv_denoising_path_rate_two (N := 2) (τ := 1) zero_le_one (g₁ := g 0) (g₂ := g 1)
    rfl rfl (t := tvT) (u := fun n ↦ prox (g 0) (tvD + (s n).2))
    (x := fun n ↦ prox (g 0) (tvD + (s n).1))
    (y := fun n ↦ (s n).1) (w := fun n ↦ (s n).2) rfl (fun _ ↦ rfl) rfl rfl (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) tvD_isMinOn n
  norm_num at h
  simpa only [g, one_mul] using h

/-- **Projection of `(2, 2)` onto `{x | x 0 ≤ 1, x 0 + x 1 ≤ 1}`** (`projection_polyhedron_rate`,
with `exists_dual_projection_polyhedron` for the dual solution), with `L = ∑ k, ‖a k‖²`. -/
example : let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[1, 1]]
    ∃ (y : ℕ → EuclideanSpace ℝ (Fin 2)) (C : ℝ), ∀ n : ℕ,
      ‖∑ k, y (n + 1) k • a k + !₂[2, 2] -
        prox (convexIndicator {x | ∀ k, ⟪a k, x⟫_ℝ ≤ (fun _ ↦ 1) k}) !₂[2, 2]‖ ^ 2 ≤
          C / (n + 1) := by
  intro a
  obtain ⟨ys, xs, hxs, h1, h2, h3, h4⟩ := exists_dual_projection_polyhedron a (fun _ ↦ 1)
    !₂[2, 2] ⟨0, fun k ↦ by simp⟩
  let X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦ ∑ k, v k • a k + !₂[2, 2]
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec 0 fun _ v ↦ WithLp.toLp 2 fun k ↦
    v k - (∑ k, ‖a k‖ ^ 2)⁻¹ * ⟪a k, X v⟫_ℝ +
      (∑ k, ‖a k‖ ^ 2)⁻¹ * min (⟪a k, X v⟫_ℝ - (∑ k, ‖a k‖ ^ 2) * v k) 1
  have hL : 0 < ∑ k, ‖a k‖ ^ 2 := by
    simp [a, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq]
    norm_num
  refine ⟨y, (∑ k, ‖a k‖ ^ 2) * ‖y 0 - ys‖ ^ 2, fun n ↦ ?_⟩
  rw [← hxs]
  exact (projection_polyhedron_rate hL (sum_inner_sq_le a) (x := fun n ↦ X (y n)) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) h1 h2 h3 h4).2 n

/-- The same projection by projections onto the two half-planes, with the accelerated method and
`L = 2` (`projection_iInter_rate_fast` with `exists_dual_projection_iInter_halfSpace`). -/
example : let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[1, 1]]
    ∃ (y : ℕ → PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) (C : ℝ), ∀ n : ℕ,
      ‖∑ i, y (n + 1) i + !₂[2, 2] -
        prox (convexIndicator (⋂ i, {x | ⟪a i, x⟫_ℝ ≤ (fun _ ↦ 1) i})) !₂[2, 2]‖ ^ 2 ≤
          C / ((n : ℝ) + 2) ^ 2 := by
  intro a
  obtain ⟨ys, h1, h2⟩ := exists_dual_projection_iInter_halfSpace a (fun _ ↦ 1) !₂[2, 2]
    ⟨0, mem_iInter.2 fun k ↦ by simp⟩
  let X : (PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ ∑ i, v i + !₂[2, 2]
  let D : (PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) →
      PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2) := fun v ↦ WithLp.toLp 2 fun i ↦
    v i - (2 : ℝ)⁻¹ • X v + (2 : ℝ)⁻¹ •
      prox (convexIndicator {x | ⟪a i, x⟫_ℝ ≤ (fun _ ↦ 1) i}) (X v - (2 : ℝ) • v i)
  let s : ℕ → (PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ×
      PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2) :=
    Nat.rec 0 fun k p ↦ (D p.2, D p.2 + ((tvT k - 1) / tvT (k + 1)) • (D p.2 - p.1))
  refine ⟨fun n ↦ (s n).1, 4 * 2 * ∑ i, ‖(s 0).1 i - ys i‖ ^ 2, fun n ↦ ?_⟩
  exact (projection_iInter_rate_fast (L := 2)
    (fun i ↦ convex_halfSpace_le (innerSL ℝ (a i)).toLinearMap.isLinear _)
    (fun i ↦ isClosed_le (by fun_prop) continuous_const) two_pos (by simp) (t := tvT)
    (u := fun n ↦ X (s n).2) (x := fun n ↦ X (s n).1) (y := fun n ↦ (s n).1)
    (w := fun n ↦ (s n).2) rfl (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) h1 h2).2 n

/-- **A quadratic with an `ℓ₁` term** (`l1_comp_rate` with `strongConvexFun_quadratic` and
`hasSubgradientAt_quadratic_iff`): `z² - 3 z + |z|` has the minimizer `1`, and `σ = 2`, `L = 1`. -/
example : ∃ y : ℕ → EuclideanSpace ℝ (Fin 1), y 0 = 0 ∧
    ∀ n : ℕ, ‖(y (n + 1) 0 + 3) / 2 - 1‖ ^ 2 ≤ 1 / (2 * ((n : ℝ) + 1)) := by
  let Q : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hQ : (Q : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun x y ↦ by
    simp [Q]
    ring
  have hQσ : ∀ z, (2 : ℝ) * ‖z‖ ^ 2 ≤ ⟪Q z, z⟫_ℝ := fun z ↦ by
    simp [Q]
    nlinarith
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := rowCLM fun _ ↦ 1
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := Nat.rec 0 fun _ v ↦ WithLp.toLp 2 fun e ↦
    v e - (1 : ℝ)⁻¹ * D ((v 0 + 3) / 2) e +
      (1 : ℝ)⁻¹ * softThreshold (1 * 1) (D ((v 0 + 3) / 2) e - 1 * v e)
  refine ⟨y, rfl, fun n ↦ ?_⟩
  have h := l1_comp_rate (D := D) (L := 1) (τ := 1) (xs := 1) (x := fun n ↦ (y n 0 + 3) / 2)
    (y := y) (strongConvexFun_quadratic hQ hQσ 3) two_pos
    ((by fun_prop : Continuous fun x : ℝ ↦
      ⟪Q x, x⟫_ℝ / 2 - ⟪(3 : ℝ), x⟫_ℝ).lowerSemicontinuous_coe) zero_le_one one_pos ?_ rfl
    (fun n ↦ (hasSubgradientAt_quadratic_iff hQ
      fun z ↦ (mul_nonneg two_pos.le (sq_nonneg _)).trans (hQσ z)).2 ?_) (fun _ _ ↦ rfl)
    (fun z _ ↦ ?_) n
  · simpa using h
  · have h1 : ‖D‖ ^ 2 ≤ 1 := opNorm_sq_le_of_forall_norm_sq_le zero_le_one fun x ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [D]
    linarith
  · simp [Q, D]
    ring
  · simp only [mem_ofPred_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp [Q, D]
    nlinarith [le_abs_self z, sq_nonneg (z - 1)]

/-- **Convergence without a qualification condition** (`projection_iInter_tendsto`): two closed
balls that touch at `0` have no common relative interior point, but the method converges to the
projection onto their intersection `{0}`. -/
example (d : EuclideanSpace ℝ (Fin 2)) :
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[-1, 0]]
    ∃ y : ℕ → PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2),
      Tendsto (fun n ↦ ∑ i, y n i + d) atTop
        (𝓝 (prox (convexIndicator (⋂ i, Metric.closedBall (c i) 1)) d)) ∧
      ⋂ i, Metric.closedBall (c i) 1 = {0} := by
  intro c
  have hc : ⋂ i, Metric.closedBall (c i) 1 = {0} := by
    ext z
    simp only [mem_iInter, Metric.mem_closedBall, dist_eq_norm, Fin.forall_fin_two,
      mem_singleton_iff]
    have e : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 ↔ v 0 ^ 2 + v 1 ^ 2 ≤ 1 := fun v ↦ by
      rw [← Fin.sum_univ_two (f := fun i ↦ v i ^ 2), ← EuclideanSpace.real_norm_sq_eq,
        sq_le_one_iff₀ (norm_nonneg v)]
    rw [e, e]
    simp only [c, PiLp.sub_apply]
    norm_num
    constructor
    · rintro ⟨h1, h2⟩
      ext i
      fin_cases i
      · change z 0 = 0
        nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
      · change z 1 = 0
        nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    · rintro rfl
      simp
  let y : ℕ → PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2) := Nat.rec 0 fun _ v ↦
    WithLp.toLp 2 fun i ↦ v i - (2 : ℝ)⁻¹ • (∑ i, v i + d) +
      (2 : ℝ)⁻¹ • prox (convexIndicator (Metric.closedBall (c i) 1))
        (∑ i, v i + d - (2 : ℝ) • v i)
  exact ⟨y, projection_iInter_tendsto (L := 2) (fun i ↦ convex_closedBall _ _)
    (fun i ↦ Metric.isClosed_closedBall) (hc ▸ singleton_nonempty 0) two_pos (by simp)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl), hc⟩

/-- **Three terms on `ℝ`** (`IsFastDualProxGradRun.norm_sub_sq_le_sum`):
`(x - 3)² / 2 + |x| + |x - 1|` has the minimizer `1` with the dual blocks `(-1, -1)`; a run exists
by `StrongConvexFun.exists_isFastDualProxGradRun`. -/
example : ∃ (y : ℕ → PiLp 2 fun _ : Fin 2 ↦ ℝ) (x : ℕ → ℝ), (∀ k, x k = ∑ i, y k i + 3) ∧
    ∀ k : ℕ, ‖x (k + 1) - 1‖ ^ 2 ≤ 16 / ((k : ℝ) + 2) ^ 2 := by
  let G : Fin 2 → ℝ → EReal := fun i z ↦ ((|z - (![0, 1] i : ℝ)| : ℝ) : EReal)
  have hf := strongConvexFun_norm_sub_sq_div_two (3 : ℝ)
  have hflsc := lowerSemicontinuous_norm_sub_sq_div_two (3 : ℝ)
  obtain ⟨u, y, w, x, hy0, hrun, hx⟩ := hf.exists_isFastDualProxGradRun one_pos hflsc
    (isProper_coe _) (fun z : PiLp 2 fun _ : Fin 2 ↦ ℝ ↦ ∑ i, G i (z i)) (diagCLM (Fin 2) ℝ)
    (Fintype.card (Fin 2) / 1) tvT 0
  simp only [adjoint_diagCLM_apply] at hx
  refine ⟨y, x, fun k ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.1 (hx k), fun k ↦ ?_⟩
  have h := hrun.norm_sub_sq_le_sum hx rfl (fun _ ↦ rfl) hf one_pos hflsc (fun i ↦ ?_) (fun i ↦ ?_)
    (by norm_num) le_rfl
    (xs := 1) (ys := WithLp.toLp 2 fun _ ↦ -1)
    (hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by norm_num [Fin.sum_univ_two])) (fun i ↦ ?_) k
  · rw [hy0] at h
    norm_num at h ⊢
    exact h
  · refine convexFun_coe_iff.2 ?_
    have h1 := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).translate_left (-(![0, 1] i : ℝ))
    simpa [Function.comp_def, sub_eq_add_neg] using h1
  · exact (by fun_prop : Continuous fun z : ℝ ↦ |z - (![0, 1] i : ℝ)|).lowerSemicontinuous_coe
  · rw [hasSubgradientAt_coe_iff]
    intro z
    rw [Real.inner_apply]
    have h1 := le_abs_self (z - (![0, 1] i : ℝ))
    fin_cases i <;> norm_num at h1 ⊢ <;> linarith

end DualProximalGradient

section AlternatingMinimization

open WithLp
open scoped Topology

/-- The quadratic function `½ (a - b)² + ½ b²` of two blocks. -/
private noncomputable def altF (y : PiLp 2 fun _ : Fin 2 ↦ ℝ) : ℝ :=
  (y 0 - y 1) ^ 2 / 2 + y 1 ^ 2 / 2

/-- The constraint `a ≥ 0`, so that `g 0` is the indicator of `[0, ∞)` and `g 1 = 0`. -/
private def altC : Fin 2 → Set ℝ := ![Ici 0, univ]

/-- The iterates `(2 · 2⁻ᵏ, 2⁻ᵏ)`. -/
private noncomputable def altX (k : ℕ) : PiLp 2 fun _ : Fin 2 ↦ ℝ :=
  toLp 2 ![2 * (1 / 2) ^ k, (1 / 2) ^ k]

private noncomputable def altF' (y : PiLp 2 fun _ : Fin 2 ↦ ℝ) : PiLp 2 fun _ : Fin 2 ↦ ℝ :=
  toLp 2 ![y 0 - y 1, 2 * y 1 - y 0]

private theorem altF_hasGradientAt (y : PiLp 2 fun _ : Fin 2 ↦ ℝ) :
    HasGradientAt altF (altF' y) y := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)
  have h := (((h0.sub h1).pow 2).mul_const (1 / 2 : ℝ)).add ((h1.pow 2).mul_const (1 / 2 : ℝ))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  · ext z
    simp [altF', PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · simp [altF]
    ring

private theorem altF_convexOn : ConvexOn ℝ univ altF := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [altF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x 0 - x 1) - (y 0 - y 1))),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]

private theorem altF'_lipschitz (y z : PiLp 2 fun _ : Fin 2 ↦ ℝ) :
    ‖altF' y - altF' z‖ ≤ 3 * ‖y - z‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [altF', PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg ((y 0 - z 0) + (y 1 - z 1)), sq_nonneg (y 0 - z 0), sq_nonneg (y 1 - z 1)]

private theorem altC_run : IsAltMinRun (fun y : Fin 2 → ℝ ↦
    (altF (toLp 2 y) : EReal) + ∑ j, convexIndicator (altC j) (y j)) fun k ↦ ofLp (altX k) := by
  intro k i
  rw [isMinOn_univ_iff]
  intro r
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have h2 : ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → (altF (toLp 2 y) : EReal) +
      ∑ j, convexIndicator (altC j) (y j) = altF (toLp 2 y) := by
    intro y hy
    rw [Fin.sum_univ_two, convexIndicator_of_mem (by simpa [altC] using hy),
      convexIndicator_of_mem (by simp [altC]), add_zero, add_zero]
  have h3 : ∀ y : Fin 2 → ℝ, (altF (toLp 2 y) : EReal) ≤
      (altF (toLp 2 y) : EReal) + ∑ j, convexIndicator (altC j) (y j) := fun y ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ convexIndicator_nonneg _ _)
  refine ((h2 _ ?_).le.trans ?_).trans (h3 _)
  swap
  · rw [EReal.coe_le_coe_iff]
    fin_cases i
    · simp [altF, altX, pow_succ]
      nlinarith [sq_nonneg (r - (2 ^ k)⁻¹)]
    · simp [altF, altX, altMinIter, pow_succ]
      nlinarith [sq_nonneg (r - (2 ^ k)⁻¹ * 2⁻¹)]
  · fin_cases i <;> simp [altX, altMinIter]

private theorem altX_norm_le (k : ℕ) : ‖altX k‖ ≤ 3 := by
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [altX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith

private theorem altC_convexFun (j : Fin 2) : ConvexFun (convexIndicator (altC j)) := by
  rw [convexFun_convexIndicator_iff]
  fin_cases j
  exacts [convex_Ici 0, convex_univ]

private theorem altX_mem (k : ℕ) (j : Fin 2) :
    altX k j ∈ effectiveDomain (convexIndicator (altC j)) := by
  rw [effectiveDomain_convexIndicator]
  fin_cases j <;> simp [altX, altC]

/-- **The rate for `p` blocks** (`IsAltMinRun.apply_succ_le_add`): `½ (a - b)² + ½ b²` with `a ≥ 0`,
`L = 3`, from `(2, 1)`, with the run `(2 · 2⁻ᵏ, 2⁻ᵏ)`. -/
example (k : ℕ) : (altF (altX (k + 1)) : EReal) +
    ∑ j, convexIndicator (altC j) (altX (k + 1) j) ≤ ((108 / (k + 2) : ℝ) : EReal) := by
  have h := altC_run.apply_succ_le_add altF_convexOn altF_hasGradientAt three_pos altF'_lipschitz
    altC_convexFun (fun _ _ ↦ (convexIndicator_ne_bot _ _).bot_lt) (altX_mem 0) (z := 0) (R := 3)
    (fun k ↦ by simpa using altX_norm_le k) k
  refine h.trans (le_of_eq ?_)
  have h0 : ∑ j, convexIndicator (altC j) ((0 : PiLp 2 fun _ : Fin 2 ↦ ℝ) j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ convexIndicator_of_mem (by fin_cases j <;> simp [altC])
  rw [h0, add_zero, ← EReal.coe_add]
  norm_num [altF]

/-- **The rate with the distance to the set of minimizers** (`IsAltMinRun.apply_le_add_max`). -/
example (k : ℕ) : (altF (altX k) : EReal) + ∑ j, convexIndicator (altC j) (altX k j) ≤
    ((0 + max ((1 / 2 : ℝ) ^ ((k : ℝ) / 2) * (((altF (altX 0) : EReal) +
      ∑ j, convexIndicator (altC j) (altX 0 j)).toReal - 0))
      (4 * 3 * (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) * 3 ^ 2 / (k + 2)) : ℝ) : EReal) := by
  refine altC_run.apply_le_add_max altF_convexOn altF_hasGradientAt three_pos altF'_lipschitz
    altC_convexFun (fun _ _ ↦ (convexIndicator_ne_bot _ _).bot_lt) (altX_mem 0)
    (fun k ↦ ⟨0, ?_, by simpa using altX_norm_le (k + 1)⟩) k
  have h0 : ∑ j, convexIndicator (altC j) ((0 : PiLp 2 fun _ : Fin 2 ↦ ℝ) j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ convexIndicator_of_mem (by fin_cases j <;> simp [altC])
  rw [h0, add_zero]
  norm_num [altF]

/-- **Cluster points are minimizers** for convex `f` (`IsAltMinRun.isMinOn_of_mapClusterPt`): the
limit `0` of the run minimizes `½ (a - b)² + ½ b²` on `a ≥ 0`. -/
example : IsMinOn (fun y : Fin 2 → ℝ ↦
    (altF (toLp 2 y) : EReal) + ∑ j, convexIndicator (altC j) (y j)) univ 0 := by
  have hd : Differentiable ℝ altF := fun y ↦ (altF_hasGradientAt y).differentiableAt
  have hd' : Differentiable ℝ fun y : Fin 2 → ℝ ↦ altF (toLp 2 y) :=
    hd.comp fun y ↦ (PiLp.hasFDerivAt_toLp 2 y).differentiableAt
  have hl : ∀ j, LowerSemicontinuous (convexIndicator (altC j)) := fun j ↦ by
    rw [lowerSemicontinuous_convexIndicator_iff]
    fin_cases j
    exacts [isClosed_Ici, isClosed_univ]
  have ht : Tendsto (fun k ↦ ofLp (altX k)) atTop (𝓝 (0 : Fin 2 → ℝ)) := by
    have h : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [tendsto_pi_nhds, Fin.forall_fin_two]
    exact ⟨by simpa [altX] using h.const_mul 2, h⟩
  refine altC_run.isMinOn_of_mapClusterPt ?_ hd'.differentiableOn altC_convexFun hl
    (fun _ _ ↦ (convexIndicator_ne_bot _ _).bot_lt)
    (lowerSemicontinuous_coe_add_sum hd'.continuous hl)
    (altX_mem 0) (Metric.isBounded_range_of_tendsto _ ht) ht.mapClusterPt
  refine (altF_convexOn.comp_linearMap
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.toLinearMap).subset (subset_univ _) ?_
  exact convex_pi fun j _ ↦ (altC_convexFun j).convex_effectiveDomain

/-- **The rate for two blocks** (`IsAltMinPairRun.apply_succ_le_add`): the same function and run,
with `L₁ = 1`, `L₂ = 2`, `R₁ = 2` and `R₂ = 1`. -/
example (k : ℕ) : ((((2 * (1 / 2) ^ (k + 1) - (1 / 2) ^ (k + 1)) ^ 2 / 2 +
    ((1 / 2) ^ (k + 1)) ^ 2 / 2 : ℝ) : EReal) + (convexIndicator (Ici 0) (2 * (1 / 2 : ℝ) ^ (k + 1))
      + convexIndicator univ ((1 / 2 : ℝ) ^ (k + 1)))) ≤ ((4 / (k + 4) : ℝ) : EReal) := by
  let f : ℝ × ℝ → ℝ := fun q ↦ (q.1 - q.2) ^ 2 / 2 + q.2 ^ 2 / 2
  let f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun q ↦
    (q.1 - q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * q.2 - q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf' : ∀ q, HasFDerivAt f (f' q) q := fun q ↦ by
    have h0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)
    have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)
    have h := (((h0.sub h1).pow 2).mul_const (1 / 2 : ℝ)).add ((h1.pow 2).mul_const (1 / 2 : ℝ))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · ext <;> simp [f']
      ring
    · simp [f]
      ring
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x.1 - x.2) - (y.1 - y.2))),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2 - y.2))]
  have hp : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k ↦ by positivity
  have hp1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hle : ∀ q : ℝ × ℝ, (f q : EReal) ≤
      (f q : EReal) + (convexIndicator (Ici 0) q.1 + convexIndicator univ q.2) := fun q ↦
    le_add_of_nonneg_right (add_nonneg (convexIndicator_nonneg _ _) (convexIndicator_nonneg _ _))
  have heq : ∀ q : ℝ × ℝ, 0 ≤ q.1 → (f q : EReal) +
      (convexIndicator (Ici 0) q.1 + convexIndicator univ q.2) = f q := fun q hq ↦ by
    rw [convexIndicator_of_mem (mem_Ici.2 hq), convexIndicator_of_mem (mem_univ _), add_zero,
      add_zero]
  have hrun : IsAltMinPairRun
      (fun q ↦ (f q : EReal) + (convexIndicator (Ici 0) q.1 + convexIndicator univ q.2))
      (fun k ↦ 2 * (1 / 2) ^ k) (fun k ↦ (1 / 2) ^ k) := by
    refine fun k ↦ ⟨isMinOn_univ_iff.2 fun r ↦ ?_, isMinOn_univ_iff.2 fun r ↦ ?_⟩
    · refine ((heq _ (mul_nonneg zero_le_two (hp (k + 1)).le)).le.trans ?_).trans (hle _)
      rw [EReal.coe_le_coe_iff]
      simp only [f, pow_succ]
      nlinarith [sq_nonneg (r - (1 / 2) ^ k)]
    · refine ((heq _ (mul_nonneg zero_le_two (hp (k + 1)).le)).le.trans ?_).trans (hle _)
      rw [EReal.coe_le_coe_iff]
      simp only [f]
      nlinarith [sq_nonneg (r - (1 / 2) ^ (k + 1))]
  have h := hrun.apply_succ_le_add (L₁ := 1) (L₂ := 2) (R₁ := 2) (R₂ := 1) (m := 0)
    (hf.subset (subset_univ _) (by
      rw [effectiveDomain_convexIndicator, effectiveDomain_convexIndicator]
      exact (convex_Ici 0).prod convex_univ))
    (fun q _ ↦ (hf' q).hasFDerivWithinAt) (convexFun_convexIndicator_iff.2 (convex_Ici 0))
    (convexFun_convexIndicator_iff.2 convex_univ) (fun _ ↦ (convexIndicator_ne_bot _ _).bot_lt)
    (fun _ ↦ (convexIndicator_ne_bot _ _).bot_lt) zero_le_one ?_ zero_le_two ?_ ?_ ?_ ?_ k
  · refine h.trans (le_of_eq ?_)
    norm_num
  · intro a _ a' _ b _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ le_of_eq ?_
    simp [f', ← sub_mul]
  · intro a _ b _ b' _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ le_of_eq ?_
    simp [f', ← sub_mul, ← mul_sub]
  · rw [effectiveDomain_convexIndicator, effectiveDomain_convexIndicator]
    norm_num
  · refine isMinOn_univ_iff.2 fun r ↦ ?_
    refine ((heq _ (by norm_num)).le.trans ?_).trans (hle (_, r))
    rw [EReal.coe_le_coe_iff]
    norm_num [f]
    nlinarith [sq_nonneg (r - 1)]
  · refine fun k ↦ ⟨(0, 0), ?_, ?_, ?_⟩
    · rw [heq _ le_rfl]
      norm_num [f]
    · rw [sub_zero, Real.norm_of_nonneg (by have := hp k; linarith)]
      linarith [hp1 k]
    · rw [sub_zero, Real.norm_of_nonneg (hp k).le]
      exact hp1 k

/-- **Runs exist and their cluster points are coordinate-wise minima** (`exists_isMinOn_update`,
`exists_isAltMinRun`, `IsAltMinRun.isCoordMin_of_mapClusterPt_of_eq_pi`), with three blocks, of
which the third needs a unique minimizer: `a² + b² + c² + (a + b + c)²`. -/
example (x₀ : Fin 3 → ℝ) : ∃ x : ℕ → Fin 3 → ℝ, x 0 = x₀ ∧
    IsAltMinRun (fun y ↦ ((∑ i, y i ^ 2 + (∑ i, y i) ^ 2 : ℝ) : EReal)) x ∧
    ∃ z, MapClusterPt z atTop x ∧
      IsCoordMin (fun y ↦ ((∑ i, y i ^ 2 + (∑ i, y i) ^ 2 : ℝ) : EReal)) z := by
  set F : (Fin 3 → ℝ) → EReal := fun y ↦ ((∑ i, y i ^ 2 + (∑ i, y i) ^ 2 : ℝ) : EReal) with hF
  have hc : Continuous F := continuous_coe_real_ereal.comp (by fun_prop)
  have hdom : effectiveDomain F = univ := eq_univ_of_forall fun y ↦ EReal.coe_lt_top _
  have hb : ∀ y, Bornology.IsBounded {z | F z ≤ F y} := by
    intro y
    set c := ∑ i, y i ^ 2 + (∑ i, y i) ^ 2
    have hc0 : 0 ≤ c := by positivity
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := √c)).subset fun z hz ↦ ?_
    have hz' : ∑ i, z i ^ 2 + (∑ i, z i) ^ 2 ≤ c := EReal.coe_le_coe_iff.1 hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    refine Real.abs_le_sqrt ?_
    have h1 := Finset.single_le_sum (f := fun i ↦ z i ^ 2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
    linarith [sq_nonneg (∑ i, z i)]
  obtain ⟨x, h0, hx⟩ := exists_isAltMinRun (F := F) (x₀ := x₀) (fun z _ i ↦
    exists_isMinOn_update hc.lowerSemicontinuous
      (Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const) (hb z)) i)
    (by rw [hdom]; trivial)
  have hbr := hx.isBounded_range (hb _)
  obtain ⟨z, -, φ, hφ, hz⟩ := tendsto_subseq_of_bounded hbr (fun n ↦ mem_range_self n)
  have hz' : MapClusterPt z atTop x := MapClusterPt.of_comp hφ.tendsto_atTop hz.mapClusterPt
  refine ⟨x, h0, hx, z, hz', hx.isCoordMin_of_mapClusterPt_of_eq_pi hc.lowerSemicontinuous
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ hc.continuousWithinAt) (C := fun _ ↦ univ)
    (by rw [hdom, pi_univ]) (by rw [hdom]; trivial) hbr 0 hz' ?_⟩
  intro i hi0 hi1 hw y hy
  obtain rfl : i = 2 := by omega
  have h1 := hw ((y + z 2) / 2)
  simp only [hF, EReal.coe_le_coe_iff, Fin.sum_univ_three, Function.update_apply] at h1 hy
  simp at h1 hy
  nlinarith [sq_nonneg (y - z 2)]

/-- **Limit points are stationary** (`IsAltMinRun.hasSubgradientAt_of_mapClusterPt`): the limit `0`
of the run is a stationary point, `0 ∈ ∂(g 0 + g 1) 0`. -/
example : HasSubgradientAt (fun y : PiLp 2 fun _ : Fin 2 ↦ ℝ ↦ ∑ j, convexIndicator (altC j) (y j))
    (-altF' 0) 0 := by
  have hd : Differentiable ℝ altF := fun y ↦ (altF_hasGradientAt y).differentiableAt
  have hl : ∀ j, LowerSemicontinuous (convexIndicator (altC j)) := fun j ↦ by
    rw [lowerSemicontinuous_convexIndicator_iff]
    fin_cases j
    exacts [isClosed_Ici, isClosed_univ]
  have ht : Tendsto altX atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Tendsto (fun k : ℕ ↦ ![2 * (1 / 2 : ℝ) ^ k, (1 / 2) ^ k]) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds, Fin.forall_fin_two]
      exact ⟨by simpa using h.const_mul 2, h⟩
    exact ((PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).tendsto 0).comp h1
  exact altC_run.hasSubgradientAt_of_mapClusterPt hd.continuous.continuousOn altC_convexFun hl
    (fun _ _ ↦ (convexIndicator_ne_bot _ _).bot_lt)
    ((lowerSemicontinuous_coe_add_sum (f := fun y : Fin 2 → ℝ ↦ altF (toLp 2 y))
      (hd.continuous.comp (PiLp.continuous_toLp 2 _)) hl).comp (PiLp.continuous_ofLp 2 _))
    (altX_mem 0) (Metric.isBounded_range_of_tendsto _ ht) 0 (altF_hasGradientAt 0) ht.mapClusterPt
    (fun i h0 h1 ↦ by omega)

/-- **Two-block least squares** (`altMin_half_norm_sq_le`): `½ ((a + b)² + b²)` on `ℝ × ℝ`, from
`(2, -1)`, with the run `(2 · 2⁻ᵏ, -2⁻ᵏ)`. -/
example (k : ℕ) :
    let A := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
    let B := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))
    ‖A (2 * (1 / 2) ^ (k + 1)) + B (-(1 / 2) ^ (k + 1)) - 0‖ ^ 2 / 2 ≤
      0 + 2 * min (‖A‖ ^ 2 * 2 ^ 2) (‖B‖ ^ 2 * 1 ^ 2) / (k + 4) := by
  intro A B
  have hn : ∀ a b : ℝ, ‖A a + B b - 0‖ ^ 2 = (a + b) ^ 2 + b ^ 2 := fun a b ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [A, B]
  have hle : ∀ a b a' b' : ℝ, (a + b) ^ 2 + b ^ 2 ≤ (a' + b') ^ 2 + b' ^ 2 →
      ‖A a + B b - 0‖ ≤ ‖A a' + B b' - 0‖ := fun a b a' b' h ↦
    le_of_sq_le_sq (by rwa [hn, hn]) (norm_nonneg _)
  have hp : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k ↦ by positivity
  have hp1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k ↦ pow_le_one₀ (by norm_num) (by norm_num)
  refine altMin_half_norm_sq_le A B 0 convex_univ convex_univ (u := fun k ↦ 2 * (1 / 2) ^ k)
    (v := fun k ↦ -(1 / 2) ^ k) (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _)
    (fun k a _ ↦ hle _ _ _ _ ?_) (fun k b _ ↦ hle _ _ _ _ ?_)
    (fun k ↦ ⟨0, mem_univ _, 0, mem_univ _, by simp, ?_, ?_⟩) k
  · rw [show 2 * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k by ring]
    nlinarith [sq_nonneg (a + -(1 / 2) ^ k)]
  · nlinarith [sq_nonneg (b + (1 / 2) ^ k)]
  · rw [sub_zero, Real.norm_of_nonneg (by have := hp k; linarith)]
    linarith [hp1 k]
  · rw [sub_zero, norm_neg, Real.norm_of_nonneg (hp k).le]
    exact hp1 k

/-- **Alternating projections** (`alternatingProjections_half_norm_sq_le`) between the half-lines
`[1, ∞)` and `(-∞, 0]`, at distance `1`, from `u 0 = 2`. -/
example (k : ℕ) : ‖(if k + 1 = 0 then 2 else 1 : ℝ) - 0‖ ^ 2 / 2 ≤
    1 / 2 + 2 * min ((1 : ℝ) ^ 2) (0 ^ 2) / (k + 4) := by
  refine alternatingProjections_half_norm_sq_le (convex_Ici 1) (convex_Iic 0)
    (u := fun k ↦ if k = 0 then (2 : ℝ) else 1) (v := fun _ ↦ (0 : ℝ)) (fun k ↦ ?_)
    (fun _ ↦ mem_Iic.2 le_rfl) (fun k a ha ↦ ?_) (fun k b hb ↦ ?_)
    (fun k ↦ ⟨1, mem_Ici.2 le_rfl, 0, mem_Iic.2 le_rfl, by norm_num, ?_, by simp⟩) k
  · rw [mem_Ici]
    split_ifs <;> norm_num
  · have ha' : (1 : ℝ) ≤ a := ha
    simpa using ha'.trans (le_abs_self a)
  · have hb' : b ≤ 0 := hb
    simp only [Real.norm_eq_abs]
    split_ifs <;> rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)] <;> linarith
  · split_ifs <;> norm_num

/-- **The rate from an arbitrary start** (`IsAltMinPairRun.shift`): after one step the second block
is minimal for the first one. -/
example {F : ℝ × ℝ → EReal} {u v : ℕ → ℝ} (h : IsAltMinPairRun F u v) :
    IsAltMinPairRun F (fun k ↦ u (k + 1)) (fun k ↦ v (k + 1)) ∧
      IsMinOn (fun b ↦ F (u (0 + 1), b)) univ (v (0 + 1)) := ⟨h.shift 1, (h 0).2⟩

/-- **The recursions** behind the rates: `a k = 1 / (k + 1)` satisfies
`a (k + 1)² ≤ a k - a (k + 1)`. -/
example (k : ℕ) : (1 : ℝ) / (k + 1) ≤ 2 * 1 / (k + 2) := by
  refine le_div_of_sq_succ_le_mul_sub (a := fun k : ℕ ↦ (1 : ℝ) / (k + 1)) zero_le_one (by simp)
    (fun k _ ↦ ?_) k
  have : (1 : ℝ) * (1 / (k + 1) - 1 / ((k + 1 : ℕ) + 1)) - (1 / ((k + 1 : ℕ) + 1)) ^ 2
      = 1 / ((k + 1) * (k + 2) ^ 2) := by
    push_cast
    field_simp
    ring
  have h2 : (0 : ℝ) ≤ 1 / ((k + 1) * (k + 2) ^ 2) := by positivity
  linarith

end AlternatingMinimization

/-! ### Spectral functions of symmetric matrices -/

section SpectralFunctions

open Matrix WithLp
open scoped Matrix.Norms.Frobenius

/-- An orthogonal matrix that is not diagonal: a reflection with rational entries. -/
def reflU : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, 4 / 5; 4 / 5, -3 / 5]

/-- `reflU` is orthogonal. -/
theorem reflU_mem : reflU ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [reflU, Matrix.mul_apply, Fin.sum_univ_two]

/-- The symmetric matrix with entries `a`, `b`, `c`. -/
def symm2 (a b c : ℝ) : symmetricMatrices (Fin 2) :=
  ⟨!![a, b; b, c], by
    change star _ = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [star_apply]⟩

/-- Diagonalizations by `reflU`. -/
theorem symm2_eq {a b c x y : ℝ} (ha : a = (9 * x + 16 * y) / 25) (hb : b = 12 * (x - y) / 25)
    (hc : c = (16 * x + 9 * y) / 25) :
    (symm2 a b c : Matrix (Fin 2) (Fin 2) ℝ) = reflU * diagonal ![x, y] * reflUᵀ := by
  subst ha hb hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symm2, reflU, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> ring

/-- Two symmetric matrices are equal if they have the same diagonalization. -/
theorem eq_symm2 {P : symmetricMatrices (Fin 2)} {a b c x y : ℝ} {w : Fin 2 → ℝ}
    (hP : (P : Matrix (Fin 2) (Fin 2) ℝ) = reflU * diagonal w * reflUᵀ) (h0 : w 0 = x)
    (h1 : w 1 = y) (ha : a = (9 * x + 16 * y) / 25) (hb : b = 12 * (x - y) / 25)
    (hc : c = (16 * x + 9 * y) / 25) : P = symm2 a b c := by
  refine Subtype.ext (hP.trans ?_)
  rw [symm2_eq ha hb hc]
  congr 3
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- **The projection onto the positive semidefinite matrices** (`prox_convexIndicator_posSemidef`,
which applies `prox_comp_eigenvalueVector`) of a matrix with the eigenvalues `25` and `-25` that is
not diagonal. -/
example : prox (convexIndicator {Z : symmetricMatrices (Fin 2) |
    (Z : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef}) (symm2 (-7) 24 7) = symm2 9 12 16 :=
  eq_symm2 (prox_convexIndicator_posSemidef reflU_mem
    (symm2_eq (x := 25) (y := -25) (by norm_num) (by norm_num) (by norm_num)))
    (x := 25) (y := 0) (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)

/-- **The projection onto the positive semidefinite matrices without a diagonalization**
(`prox_convexIndicator_posSemidef_eq_iff`), for a matrix with the eigenvalues `4` and `-1`. -/
example : prox (convexIndicator {Z : symmetricMatrices (Fin 2) |
    (Z : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef}) (symm2 0 2 3) = symm2 (4 / 5) (8 / 5) (16 / 5) := by
  refine prox_convexIndicator_posSemidef_eq_iff.2 ⟨?_, ?_, ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (symm2 _ _ _).2 fun x ↦ ?_
    have e : star x ⬝ᵥ (symm2 (4 / 5) (8 / 5) (16 / 5) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x =
        4 / 5 * (x 0 + 2 * x 1) ^ 2 := by
      simp [symm2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [e]
    positivity
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (symm2 (4 / 5) (8 / 5) (16 / 5) - symm2 0 2 3).2 fun x ↦ ?_
    have e : star x ⬝ᵥ ((symm2 (4 / 5) (8 / 5) (16 / 5) : Matrix (Fin 2) (Fin 2) ℝ) -
        (symm2 0 2 3 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x = 1 / 5 * (2 * x 0 - x 1) ^ 2 := by
      simp [symm2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [e]
    positivity
  · norm_num [symm2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The projection onto the spectahedron** (`prox_convexIndicator_spectahedron`), with the level
`μ = 24`. -/
example : prox (convexIndicator (spectahedron (Fin 2))) (symm2 (-7) 24 7) =
    symm2 (9 / 25) (12 / 25) (16 / 25) :=
  eq_symm2 (prox_convexIndicator_spectahedron reflU_mem
    (symm2_eq (x := 25) (y := -25) (by norm_num) (by norm_num) (by norm_num)) (μ := 24)
      (by norm_num [Fin.sum_univ_two]))
    (x := 1) (y := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The proximal operator of `-4 log det`** (`prox_const_mul_logDetBarrier`) at a singular matrix:
the eigenvalues `3`, `0` become `4`, `2`. -/
example : prox (fun Z : symmetricMatrices (Fin 2) ↦ ((4 : ℝ) : EReal) * logDetBarrier Z)
    (symm2 (27 / 25) (36 / 25) (48 / 25)) = symm2 (68 / 25) (24 / 25) (82 / 25) := by
  refine eq_symm2 (prox_const_mul_logDetBarrier (by norm_num) reflU_mem
    (symm2_eq (x := 3) (y := 0) (by norm_num) (by norm_num) (by norm_num)))
    (x := 4) (y := 2) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · have : √((3 : ℝ) ^ 2 + 4 * 4) = 5 := by
      rw [show (3 : ℝ) ^ 2 + 4 * 4 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change (3 + √((3 : ℝ) ^ 2 + 4 * 4)) / 2 = 4
    rw [this]
    norm_num
  · have : √((0 : ℝ) ^ 2 + 4 * 4) = 4 := by
      rw [show (0 : ℝ) ^ 2 + 4 * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change (0 + √((0 : ℝ) ^ 2 + 4 * 4)) / 2 = 2
    rw [this]
    norm_num

/-- **The proximal operator of 25 times the largest eigenvalue**
(`prox_const_mul_iSup_eigenvalueVector`), with the level `μ = 0`. -/
example : prox (fun Z : symmetricMatrices (Fin 2) ↦
    ((25 * ⨆ i, eigenvalueVector Z i : ℝ) : EReal)) (symm2 (-7) 24 7) =
      symm2 (-16) 12 (-9) :=
  eq_symm2 (prox_const_mul_iSup_eigenvalueVector (μ := 0) reflU_mem
    (symm2_eq (x := 25) (y := -25) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Fin.sum_univ_two]))
    (x := 0) (y := -25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The proximal operator of the trace norm** (`prox_const_mul_sum_abs_eigenvalueVector`) with
`τ = 5`. -/
example : prox (fun Z : symmetricMatrices (Fin 2) ↦
    ((5 * ∑ i, |eigenvalueVector Z i| : ℝ) : EReal)) (symm2 (-7) 24 7) =
      symm2 (-28 / 5) (96 / 5) (28 / 5) :=
  eq_symm2 (prox_const_mul_sum_abs_eigenvalueVector (by norm_num) reflU_mem
    (symm2_eq (x := 25) (y := -25) (by norm_num) (by norm_num) (by norm_num)))
    (x := 20) (y := -20) (by norm_num [softThreshold]) (by norm_num [softThreshold])
    (by norm_num) (by norm_num) (by norm_num)

/-- **The conjugate formula** (`fenchelConjugate_comp_eigenvalueVector` through
`fenchelConjugate_logDetBarrier_of_posDef`) at a matrix with the eigenvalues `-1`, `-3`. -/
example : fenchelConjugate logDetBarrier (symm2 (-2) 1 (-2)) = ((-2 - Real.log 3 : ℝ) : EReal) := by
  have hpos : (-(symm2 (-2) 1 (-2) : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (-symm2 (-2) 1 (-2)).2 fun x hx ↦ ?_
    have e : star x ⬝ᵥ (-(symm2 (-2) 1 (-2) : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x =
        x 0 ^ 2 + x 1 ^ 2 + (x 0 - x 1) ^ 2 := by
      simp [symm2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [e]
    by_contra! h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
    refine hx (funext fun i ↦ ?_)
    fin_cases i
    · exact h0
    · exact h1
  rw [fenchelConjugate_logDetBarrier_of_posDef hpos, det_neg]
  norm_num [symm2, det_fin_two]

/-- The indicator function of the two axes of the plane is permutation symmetric. -/
theorem isPermSymmetric_axes : IsPermSymmetric
    (convexIndicator {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0}) := by
  refine isPermSymmetric_convexIndicator fun σ x hx ↦ ?_
  change x (σ 0) = 0 ∨ x (σ 1) = 0
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hx' : x 0 = 0 ∨ x 1 = 0 := hx
  generalize σ 0 = i at *
  generalize σ 1 = j at *
  fin_cases i <;> fin_cases j <;> simp_all [or_comm]

/-- The point `(a, 0)` is a nearest point of the axes to `(a, b)`, for `0 ≤ b ≤ a`. -/
theorem isProxAt_axes {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    IsProxAt (convexIndicator {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0})
      (toLp 2 ![a, 0]) (toLp 2 ![a, b]) := by
  rw [isProxAt_convexIndicator_iff ⟨0, Or.inl rfl⟩]
  refine ⟨Or.inr (by simp), fun y hy ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have hy' : y 0 = 0 ∨ y 1 = 0 := hy
  simp only [PiLp.sub_apply, cons_val_zero, cons_val_one]
  rcases hy' with h | h
  · rw [h]
    nlinarith [sq_nonneg (y 1 - b)]
  · rw [h]
    nlinarith [sq_nonneg (y 0 - a)]

/-- **Proximal points of a nonconvex spectral function** (`isProxAt_comp_eigenvalueVector_iff`): the
nearest singular matrix to the matrix with the eigenvalues `50`, `25`. -/
example : IsProxAt (fun Z : symmetricMatrices (Fin 2) ↦
    convexIndicator {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} (eigenvalueVector Z))
      (symm2 18 24 32) (symm2 34 12 41) :=
  (isPermSymmetric_axes.isProxAt_comp_eigenvalueVector_iff reflU_mem
    (symm2_eq (x := 50) (y := 25) (by norm_num) (by norm_num) (by norm_num))
    (symm2_eq (x := 50) (y := 0) (by norm_num) (by norm_num) (by norm_num))).2
      (isProxAt_axes (by norm_num) (by norm_num))

/-- **All proximal points** (`isProxAt_comp_eigenvalueVector_iff_exists`): a nearest singular matrix
to `25 • 1` that is not diagonal. So for repeated eigenvalues the diagonalization depends on the
proximal point: `U = 1` diagonalizes `25 • 1`, but not this point. -/
example : IsProxAt (fun Z : symmetricMatrices (Fin 2) ↦
    convexIndicator {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} (eigenvalueVector Z))
      (symm2 9 12 16) (symm2 25 0 25) :=
  (isPermSymmetric_axes.isProxAt_comp_eigenvalueVector_iff_exists
    (isProper_convexIndicator_iff.2 ⟨0, Or.inl rfl⟩)).2 ⟨reflU, reflU_mem, toLp 2 ![25, 0],
      toLp 2 ![25, 25], symm2_eq (by norm_num) (by norm_num) (by norm_num),
      symm2_eq (by norm_num) (by norm_num) (by norm_num), isProxAt_axes (by norm_num) le_rfl⟩

/-- Two orthonormal columns in `ℝ³`. -/
def orthV : Matrix (Fin 3) (Fin 2) ℝ := !![1 / 3, 2 / 3; 2 / 3, 1 / 3; 2 / 3, -2 / 3]

/-- The columns of `orthV` are orthonormal. -/
theorem orthV_mul : orthVᵀ * orthV = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [orthV, Matrix.mul_apply, Fin.sum_univ_three]

/-- The columns of `reflU` are orthonormal. -/
theorem reflU_mul : reflUᵀ * reflU = 1 := (mem_orthogonalGroup_iff' _ _).1 reflU_mem

/-- A `2 × 3` matrix with the singular values `30` and `15`. -/
theorem singular_eq : (!![14, 16, 4; 2, 13, 22] : Matrix (Fin 2) (Fin 3) ℝ) =
    reflU * diagonal ![30, 15] * orthVᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflU, orthV, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> norm_num

/-- **Singular value thresholding** (`prox_const_mul_nuclearNorm`, which applies
`IsAbsPermSymmetric.prox_comp_singularValueVector`) of a `2 × 3` matrix with `τ = 15`: the singular
values `30`, `15` become `15`, `0`. -/
example : prox (fun Z : Matrix (Fin 2) (Fin 3) ℝ ↦ ((15 * nuclearNorm Z : ℝ) : EReal))
    !![14, 16, 4; 2, 13, 22] = !![3, 6, 6; 4, 8, 8] := by
  rw [prox_const_mul_nuclearNorm (by norm_num) reflU_mul orthV_mul singular_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflU, orthV, softThreshold, Matrix.mul_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_two] <;> norm_num

/-- **One step of matrix completion** (`proxGradStep_mul_nuclearNorm`) with `γ = 1`, `μ = 15`, where
the entry at `(0, 2)` is not known: the gradient step inserts the known entries, and the entry `99`
of the data has no influence. -/
example : proxGradStep (fun Z ↦ entryRestriction {p | p ≠ ((0 : Fin 2), (2 : Fin 3))}
      (Z - !![14, 16, 99; 2, 13, 22])) (fun Z ↦ ((15 * nuclearNorm Z : ℝ) : EReal)) 1
      !![0, 0, 4; 0, 0, 0] = !![3, 6, 6; 4, 8, 8] := by
  rw [proxGradStep_mul_nuclearNorm zero_le_one (by norm_num) _ reflU_mul orthV_mul
    (v := ![30, 15])]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflU, orthV, softThreshold, Matrix.mul_apply, Matrix.vecMul_diagonal,
        Fin.sum_univ_two] <;> norm_num
  · rw [← singular_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [entryRestriction_apply]

/-- The iterates of a map from a point. -/
theorem exists_iterates {α : Type*} (T : α → α) (a : α) :
    ∃ x : ℕ → α, x 0 = a ∧ ∀ k, x (k + 1) = T (x k) :=
  ⟨fun k ↦ T^[k] a, rfl, fun k ↦ Function.iterate_succ_apply' T k a⟩

/-- **The rate for matrix completion** (`ista_rate_matrixCompletion`) for the iterates from `0`. -/
example (Ω : Set (Fin 2 × Fin 3)) (B : Matrix (Fin 2) (Fin 3) ℝ) :
    ∃ x : ℕ → Matrix (Fin 2) (Fin 3) ℝ, x 0 = 0 ∧ ∀ Y N,
      ‖entryRestriction Ω (x (N + 1) - B)‖ ^ 2 / 2 + 15 * nuclearNorm (x (N + 1)) -
        (‖entryRestriction Ω (Y - B)‖ ^ 2 / 2 + 15 * nuclearNorm Y) ≤
          ‖x 0 - Y‖ ^ 2 / (2 * 1 * (N + 1)) := by
  obtain ⟨x, h0, hx⟩ := exists_iterates (proxGradStep (fun Z ↦ entryRestriction Ω (Z - B))
    (fun Z ↦ ((15 * nuclearNorm Z : ℝ) : EReal)) 1) 0
  exact ⟨x, h0, ista_rate_matrixCompletion Ω B (by norm_num) one_pos le_rfl hx⟩

/-- **The operator norm of a linear map on matrices** in the hypothesis `γ ‖A‖² ≤ 1` of
`ista_rate_nuclearNorm`: for every `A` there is such a step size. -/
example (A : Matrix (Fin 2) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : EuclideanSpace ℝ (Fin 4)) :
    ∃ γ > 0, ∃ x : ℕ → Matrix (Fin 2) (Fin 3) ℝ, x 0 = 0 ∧ ∀ Y N,
      ‖A (x (N + 1)) - b‖ ^ 2 / 2 + 1 * nuclearNorm (x (N + 1)) -
        (‖A Y - b‖ ^ 2 / 2 + 1 * nuclearNorm Y) ≤ ‖x 0 - Y‖ ^ 2 / (2 * γ * (N + 1)) := by
  have h : 0 < ‖A‖ ^ 2 + 1 := by positivity
  obtain ⟨x, h0, hx⟩ := exists_iterates (proxGradStep (fun Z ↦ A.adjoint (A Z - b))
    (fun Z ↦ ((1 * nuclearNorm Z : ℝ) : EReal)) (‖A‖ ^ 2 + 1)⁻¹) 0
  refine ⟨_, inv_pos.2 h, x, h0, ista_rate_nuclearNorm A b zero_le_one (inv_pos.2 h) ?_ hx⟩
  rw [inv_mul_le_iff₀ h]
  linarith

/-- **The singular values from a factorization with columns indexed by `Fin 2`**
(`exists_equiv_singularValueVector_eq`). -/
example : ∃ σ : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 3))) ≃ Fin 2,
    ∀ i, singularValueVector (!![14, 16, 4; 2, 13, 22] : Matrix (Fin 2) (Fin 3) ℝ) i =
      |![30, 15] (σ i)| :=
  exists_equiv_singularValueVector_eq (finCongr (by simp)) reflU_mul orthV_mul singular_eq

/-- The nuclear norm of the same matrix (`nuclearNorm_eq_sum_abs`). -/
example : nuclearNorm (!![14, 16, 4; 2, 13, 22] : Matrix (Fin 2) (Fin 3) ℝ) = 45 := by
  rw [nuclearNorm_eq_sum_abs reflU_mul orthV_mul singular_eq]
  norm_num [Fin.sum_univ_two]

/-- Singular value thresholding of the zero matrix, with a decomposition without columns. -/
example : prox (fun Z : Matrix (Fin 2) (Fin 3) ℝ ↦ ((15 * nuclearNorm Z : ℝ) : EReal)) 0 = 0 := by
  rw [prox_const_mul_nuclearNorm (κ := Fin 0) (U := of fun _ j ↦ j.elim0)
    (V := of fun _ j ↦ j.elim0) (v := fun j ↦ j.elim0) (by norm_num) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)]
  all_goals
    ext i j
    simp [Matrix.mul_apply]

/-- A matrix without columns: there are no singular values, and the decomposition exists. -/
example (X : Matrix (Fin 2) (Fin 0) ℝ) : nuclearNorm X = 0 :=
  nuclearNorm_eq_zero_iff.2 (Subsingleton.elim _ _)

/-- **The projection onto a ball of the spectral norm**
(`prox_convexIndicator_singularValueVector_le`): the singular values `30`, `15` become `15`, `15`.
-/
example : prox (convexIndicator {Z : Matrix (Fin 2) (Fin 3) ℝ | ∀ i, singularValueVector Z i ≤ 15})
    !![14, 16, 4; 2, 13, 22] = !![11, 10, -2; -2, 5, 14] := by
  rw [prox_convexIndicator_singularValueVector_le (by norm_num) reflU_mul orthV_mul singular_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflU, orthV, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> norm_num

/-- **The proximal operator of 15 times the spectral norm**
(`prox_const_mul_iSup_singularValueVector`), with the level `μ = 15`. -/
example : prox (fun Z : Matrix (Fin 2) (Fin 3) ℝ ↦
    ((15 * ⨆ i, singularValueVector Z i : ℝ) : EReal)) !![14, 16, 4; 2, 13, 22] =
      !![11, 10, -2; -2, 5, 14] := by
  rw [prox_const_mul_iSup_singularValueVector (μ := 15) (by norm_num) reflU_mul
    orthV_mul singular_eq (Or.inl (by norm_num [Fin.sum_univ_two]))]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflU, orthV, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> norm_num

/-- **The conjugate of the nuclear norm** (`fenchelConjugate_nuclearNorm`) is `0` at `0`. -/
example : fenchelConjugate (fun X : Matrix (Fin 2) (Fin 3) ℝ ↦ ((nuclearNorm X : ℝ) : EReal)) 0 =
    0 := by
  rw [fenchelConjugate_nuclearNorm]
  refine convexIndicator_of_mem ((singularValueVector_le_iff zero_le_one).2 fun x ↦ ?_)
  simp

/-- **The Eckart–Young theorem** (`norm_sub_mul_diagonal_mul_transpose_le_of_rank_le`): every
matrix has a nearest matrix among those of rank at most `1`. -/
example (X : Matrix (Fin 2) (Fin 3) ℝ) :
    ∃ Z : Matrix (Fin 2) (Fin 3) ℝ, Z.rank ≤ 1 ∧ ∀ Y, Y.rank ≤ 1 → ‖X - Z‖ ≤ ‖X - Y‖ := by
  obtain ⟨U, V, hU, hV, hX⟩ := exists_eq_mul_diagonal_singularValueVector X
  exact ⟨_, rank_mul_diagonal_mul_transpose_le U V (singularValueVector X) 1, fun Y hY ↦
    norm_sub_mul_diagonal_mul_transpose_le_of_rank_le hY hU hV hX⟩

/-- **The rate for the low-rank plus sparse decomposition** (`nuclearNorm_add_l1_average_sub_le`) of
a `2 × 3` matrix, for the iterates from `0` with `ρ = τ = 1`. -/
example : ∃ X Z Y : ℕ → Matrix (Fin 2) (Fin 3) ℝ, Z 0 = 0 ∧ Y 0 = 0 ∧
    let M : Matrix (Fin 2) (Fin 3) ℝ := !![14, 16, 4; 2, 13, 22]
    let F : Matrix (Fin 2) (Fin 3) ℝ → ℝ := fun V ↦
      nuclearNorm V + 1 * ∑ p : Fin 2 × Fin 3, |V p.1 p.2 - M p.1 p.2|
    ∀ (U : Matrix (Fin 2) (Fin 3) ℝ) (N : ℕ),
      F ((N + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (N + 1), X (k + 1)) - F U ≤
        (1 * ‖U - M - Z 0‖ ^ 2 + (1 : ℝ)⁻¹ * (1 * √(Fintype.card (Fin 2 × Fin 3)) + ‖Y 0‖) ^ 2) /
          (2 * (N + 1)) := by
  obtain ⟨X, Z, Y, -, hZ0, hY0, hX, hZ, hY⟩ := exists_alternating_iterates
    (fun (_ Z Y : Matrix (Fin 2) (Fin 3) ℝ) ↦ prox (fun U : Matrix (Fin 2) (Fin 3) ℝ ↦
      (((1 : ℝ)⁻¹ * nuclearNorm U : ℝ) : EReal))
        (Z + !![14, 16, 4; 2, 13, 22] - (1 : ℝ)⁻¹ • Y))
    (fun X Y ↦ (X - !![14, 16, 4; 2, 13, 22] + (1 : ℝ)⁻¹ • Y).map (softThreshold (1 / 1)))
    (fun X Z Y ↦ Y + (1 : ℝ) • (X - Z - !![14, 16, 4; 2, 13, 22])) 0 0 0
  exact ⟨X, Z, Y, hZ0, hY0, nuclearNorm_add_l1_average_sub_le zero_le_one one_pos hX hZ hY⟩

end SpectralFunctions

end NonVacuity
