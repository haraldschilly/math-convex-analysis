# Package M18-F: interval branch and bound, and Neumaier's Sections 4.3, 4.4, 4.5 (end)

Read `research/m18/common-brief.md` first; its rules apply. Two parts, one file each, independent of
each other: **F1** the convergence theory of interval branch and bound beyond what the library has, **F2** the
interval Gauss–Seidel method, the fixed point inverse and the end of Section 4.5 of Neumaier. Do F1 first. If the
package runs long, finish F1 and F2 items 1–3 cleanly and record the rest in ROADMAP as left for later.

Sources. Neumaier 1990 (PDF in `<local copies of the reference books>/`; PDF page = printed page + 16 in Chapter 4; the OCR text loses
bars, brackets and the letter H, so read the page images for every statement you formalize). Moore–Kearfott–Cloud
2009 (local PDF): Algorithm 6.1 (Skelboe–Moore, best-first, Section 6.4) and Algorithm 11.1 (breadth-first list
with the midpoint test, Section 11.2.1, pp. 159–161). Ratschek–Rokne 1988 (`RatschekRokne1988`, in the
bibliography) has sections on the convergence of the Moore–Skelboe algorithm, the Ichida–Fujii algorithm and
Hansen's algorithm, but no copy is available here: state the results from first principles and cite the book and
K. Ichida, Y. Fujii, *An interval arithmetic method for global optimization*, Computing 23 (1979), 85–97
(DOI 10.1007/BF02252616, checked at Crossref; add as `IchidaFujii1979`) for the ideas only, without theorem
numbers. The order of an inclusion function is from Ratschek–Rokne 1984 (`RatschekRokne1984`).

## What the library already has (do not redo)
`BranchAndBound.lean` and `IntervalArithmetic.lean` already contain the Moore–Skelboe convergence for the natural
interval extension and the mean value form: `isLowerBound_and_isConsistent_of_mem_Icc` (an inclusion function whose
width tends to `0` with the diameter gives consistent lower bounds), `isLowerBound_intervalBound`,
`intervalBound_le_cons`, `isConsistent_intervalBound`, `intervalNode`, `intervalPoint`, `isRun_interval`,
`monotone_intervalBound_intervalNode`, `exists_isMinOn_and_tendsto_interval`,
`exists_incumbent_sub_intervalBound_le`, `meanValueBound`, `isConsistent_meanValueBound`,
`exists_isMinOn_and_tendsto_meanValue` (and `_of_length_le`), `exists_isMinOn_and_tendsto_meanValue_pderiv`
(`IntervalDerivative.lean`). F1 must add what these do not say: rates in the order of the inclusion function,
convergence of the boxes (not only of the values), the breadth-first list of Moore–Kearfott–Cloud's Algorithm 11.1,
and deletion of boxes without a global minimizer.

## Existing API (reuse)
- `BranchAndBound.lean`: `IsRun` (fields `part_zero`, `sel_mem`, `le_of_mem`, `point_mem`, `part_succ_subset`,
  `lt_of_notMem`), `IsRun.injective_sel`, `tendsto_length_sel`, `monotone_bound`, `bound_le`, `bound_le_incumbent`,
  `tendsto_ediam`, `tendsto_diam`, `tendsto_bound`, `tendsto_incumbent`, `exists_isMinOn_and_tendsto`,
  `isMinOn_of_mapClusterPt`, `isMinOn_of_mapClusterPt_of_le_incumbent`, `exists_incumbent_sub_bound_le`,
  `IsSubdivision`, `IsExhaustive`, `IsConsistent` (gap `→ 0` along every node sequence with `ediam → 0`),
  `IsLowerBound.isConsistent`, `IsConsistent.of_le`, `isRun_bestFirst`, `isRun_bestFirstPruned`, `incumbent`,
  `Box.bisectionTree`, `bisectionSet`, `bisectionSet_subset`, `diam_bisectionSet`, `diam_bisectionSet_le`
  (depth `n m` ⇒ diameter `≤ ‖b - a‖ / 2 ^ m`), `isSubdivision_bisectionSet`, `isExhaustive_bisectionSet`,
  `IsBoxRelaxation`, `relaxationBoxBound`, `isRun_relaxationBoxBound`, the Lipschitz iteration bounds
  `exists_lt_two_pow_incumbent_sub_lipschitzBound_le`, `exists_lt_incumbent_sub_lipschitzBound_le`, and the
  **private** `exists_lt_two_pow_le_length` (among `2 ^ d` distinct nodes of the binary tree one has depth `≥ d`;
  make it public, it is the counting step of every rate below).
- `IntervalArithmetic.lean`: `ofCorners`, `box`, `width`, `intervalBox`, `bisectionCenter`, `intervalBound`,
  `intervalUpperBound`, `eval_mem_Icc_intervalBound`, `exists_intervalEval_intervalBox`,
  `ArithExpr.exists_length_intervalEval_le` (`F.length ≤ C * width X` under `SqrtArgPos`),
  `exists_length_intervalEval_le_modulus`, `continuousOn_eval`, `meanValueForm`, `mem_meanValueForm`,
  `exists_le_fst_meanValueForm`, `exists_snd_meanValueForm_le` (both endpoints within `n L width²` of values of
  `f`: order 2), `IntervalArith.mag`, `mig`, `mul`, `div`, `inv`, `sum_mono`.
- `IntervalNewton.lean`: `not_isLocalMin_of_intervalNewton_inter_eq_empty`, `matrixIcc`;
  `HansenSengupta.lean`: `gaussSeidelSweep`, `hansenSenguptaStep`, `hansenSengupta` (rows in the order of a list,
  `0 ∈ Gᵢᵢ` skips the row, intersections in Mathlib's `Interval ℝ`, `none` if empty),
  `exists_hansenSengupta_eq_some_of_mulVec_eq` (Neumaier (4.3.16)), `isUnit_of_hansenSengupta`,
  `ne_zero_of_hansenSengupta_eq_none`.
- Interval matrices (`IntervalLinearSystems.lean`, `MMatrices.lean`, `IntervalPreconditioning.lean`,
  `IntervalGaussElimination.lean`): `Matrix n n (NonemptyInterval ℝ)`, `mid`, `rad`, `matrixBox`, `mulVec`, `matMul`,
  `solutionSet`, `IntervalArith.IsRegular` (protected), `hull M b h`, `hull_le_iff`, `comparison` (`⟨A⟩`),
  `IsHMatrix`, `IsHMatrix.isRegular`, `IsHMatrix.abs_inv_le`, `abs_le_inv_mulVec`, `IsMMatrix` (real and interval),
  `IsZMatrix`, `IsMMatrix.sub_iff`, `IsZMatrix.isMMatrix_iff_inv_nonneg`, `isMMatrix_one_sub_iff`,
  `scaledNorm`, `matrixScaledNorm`, `IsStronglyRegular`, `isStronglyRegular_iff_isHMatrix`, `krawczykStep`,
  `krawczykIter`, `krawczykLimit`, `inter`, `le_inter`, `coe_inter`, `schur`, `schurRhs`, `HasTriangularDecomp`,
  `gaussInv`, `gaussInv_succ_tail`, `gaussInv_succ_zero`, `HasTriangularDecomp.mono`, `HasTriangularDecomp.hull_le`,
  `IsHMatrix.hasTriangularDecomp`, `IsHMatrix.mag_gaussInv_le`, `comparison_schur_eq_iff`,
  `IsHMatrix.comparison_schur_eq`, `IsMMatrix.hull_eq_gaussInv_of_nonneg` etc. Spectral-radius conditions are
  stated as `P u < u` for some `u > 0` throughout the library; keep that.
- Mathlib: `Metric.infDist`, `Metric.hausdorffDist`, `Metric.hausdorffDist_le_of_mem_dist`,
  `EMetric.hausdorffEdist`, `IsCompact.exists_isMinOn`, `LowerSemicontinuousOn`, `Interval ℝ`
  (`WithBot (NonemptyInterval ℝ)`), `Interval.coe_inf`.

## F1. Interval branch and bound (`IntervalGlobalOptimization.lean`, generic lemmas in `BranchAndBound.lean`)

Boxes are pairs `B : (ι → ℝ) × (ι → ℝ)` as in `IsBoxRelaxation`, with the sup norm, so `diam (Icc B.1 B.2) =
‖B.2 - B.1‖`. Priority order:

1. **Iteration bound and rate for any bound on the bisection tree** (generic, `BranchAndBound.lean`). For a run on
   `bisectionSet a b` with `f (x k) - β (sel k) ≤ ω (diam (S (sel k)))` for a monotone `ω`: if
   `ω (‖b - a‖ / 2 ^ m) ≤ ε`, the stopping test `incumbent - β (sel k) ≤ ε` holds at some `k < 2 ^ (n m)` (proof of
   `exists_lt_two_pow_incumbent_sub_lipschitzBound_le`, generalized); the explicit form for `ω t = C t ^ α`,
   `0 < α ≤ 1`, with a bound `max 1 (const · (C ‖b - a‖ ^ α / ε) ^ (n / α))` (work out the constant). Re-derive the
   two Lipschitz theorems from it if that shortens the file, without weakening them. **Rate of the lower bounds**: if
   the bounds do not decrease from a node to its children (`IsRun.monotone_bound`) and `m - β p ≤ C · diam (S p) ^ α`
   for the infimum `m` of `f` on the feasible part of every node (excess form, any `α > 0`), then
   `m* - β (sel k) ≤ C (‖b - a‖ / 2 ^ (⌊log₂ (k + 1)⌋ / n)) ^ α`, i.e. `O(k ^ (-α / n))`: among `sel 0, …, sel k` one
   node has depth `≥ ⌊log₂ (k + 1)⌋`, and the bounds increase along the run. Not in HT; Ratschek–Rokne treat the
   convergence speed of the Moore–Skelboe algorithm, so cite them for the topic and say the form here is proved from
   first principles.
2. **Inclusion functions of order `α`** (`IntervalGlobalOptimization.lean`). Definitions:
   `IsInclusionFunction f a b F` for `F : (ι → ℝ) × (ι → ℝ) → NonemptyInterval ℝ`: `f y ∈ F B` for every subbox
   `Icc B.1 B.2 ⊆ Icc a b` and `y` in it; `IsInclusionFunction.Isotone` (or a separate field): `F B' ≤ F B` for
   subboxes. Order in the endpoint form used by the library's mean value form: `HasInclusionOrder f a b F C α`: on
   every subbox there are `y, y'` with `f y ≤ (F B).fst + C ‖B.2 - B.1‖ ^ α` and `(F B).snd - C ‖B.2 - B.1‖ ^ α ≤
   f y'`; say in the docstring that it implies Ratschek–Rokne's excess width `≤ 2 C w ^ α` and follows from excess
   width `≤ C w ^ α`. Width form `(F B).length ≤ C ‖B.2 - B.1‖ ^ α` as a second predicate (only `α ≤ 1` is possible
   for nonconstant `f`). Instances: the natural interval extension (width form, `α = 1`, from
   `exists_length_intervalEval_le`), the mean value form (order `2`, from `exists_le_fst_meanValueForm`,
   `exists_snd_meanValueForm_le`). Bridges: the lower endpoint is an `IsBoxRelaxation` with the constant relaxation
   `R B y = (F B).fst` and gap `ω_f t + C t ^ α` for `f` uniformly continuous on the box (`ω_f` a modulus), so the
   convergence theorems of `relaxationBoxBound` apply in one line; `relaxationBoxBound` of a constant is that
   constant on boxes with a feasible point.
3. **The Moore–Skelboe algorithm with an abstract inclusion function** (best-first on `bisectionSet a b`,
   `D ⊆ Icc a b` closed, `f` continuous on the box): the lower endpoints of the leading boxes increase to `f*`,
   **the upper endpoints of the leading boxes tend to `f*` as well** (the whole enclosure `F (sel k) → f*`; the
   width tends to `0` because the depth does), so `[β (sel k), U k]` with `U k = min_{j ≤ k} (F (sel j)).snd` (or the
   incumbent) encloses `f*` with width `→ 0`; the rate of item 1 for order `α`. **The leading boxes converge to the
   set of global minimizers**: for every `ε > 0`, eventually every feasible point of `S (sel k)` has
   `infDist y M < ε`, `M = {z ∈ D | IsMinOn f D z}`. State this generically in `BranchAndBound.lean` for any run on
   an exhaustive subdivision with consistent bounds, compact `D` and lower semicontinuous `f`
   (`IsRun.eventually_forall_infDist_lt` or similar), from a level-set lemma ("points with `f y ≤ f* + δ` are
   within `ε` of `M` for small `δ`", compactness and lower semicontinuity; check Mathlib for it first). **The other
   boxes need not converge**: a counterexample `exists_isRun_not_tendsto_hausdorffDist` (or a name of that kind):
   `f x = x₀` on `[0, 1]` (`Fin 1 → ℝ`) with the isotone inclusion function `F B = [min_B f - w(B), max_B f]` (order
   `1`): every box `[0, 2⁻ᵏ]` has bound `-2⁻ᵏ < 0 = f*`, the box `[1/2, 1]` has bound `0`; in the run
   `bestFirstPrunedPartition` (deletion by bound, `β q ≤ incumbent` keeps `q`, the cut-off rule of
   Moore–Kearfott–Cloud's test 2 (a)) it is never selected and never deleted (the centers have positive values, so
   the incumbent stays `> 0`), while `M = {0}`. (Runs that delete less, such as `isRun_bestFirst`, keep it
   trivially; the point is that the cut-off test does not remove it.) Check the example in Lean before relying on
   it; it shows why item 4 exists.
4. **The breadth-first list with the cut-off test** (Moore–Kearfott–Cloud, Algorithm 11.1; the cut-off idea of
   Ichida–Fujii; Hansen's algorithm in Ratschek–Rokne): all boxes of a generation are bisected, and a box is deleted
   when its lower bound exceeds the current upper bound `U`. Define the generations directly,
   `cutoffList β U : ℕ → Finset (List Bool)`, `L 0 = {[]}`, `L (k + 1) = {c :: p | p ∈ L k, β (c :: p) ≤ U (k + 1)}`
   (filter on the children; FIFO processing in MKC gives exactly these generations, since all boxes of one depth
   have the same edge lengths). Hypotheses: `β` lower bounds, `f* ≤ U k`, `U k → f*`, consistency. Theorems:
   **no global minimizer is lost** (`M ⊆ ⋃ p ∈ L k, S p` for all `k`; MKC state this after Algorithm 11.1, p. 161);
   **the list converges to the set of global minimizers**: for every `ε > 0`, eventually every feasible point of
   every listed box is within `ε` of `M`; hence `hausdorffDist (⋃ p ∈ L k, S p ∩ D) M → 0` for `M` nonempty
   (`Metric.hausdorffDist_le_of_mem_dist`); all listed boxes have diameter `≤ ‖b - a‖ / 2 ^ ⌊k / n⌋`. Instances:
   `U k = min_{p ∈ L k} hi p` (upper endpoints, `≥ f*` because each listed box has a feasible point) and
   `U k` = least value at the centers evaluated so far; the natural interval extension of an `ArithExpr` on the box
   as a corollary.
5. Optional: **deletion of boxes that contain no global minimizer**. The library's `IsRun` deletes only boxes whose
   points are all worse than the incumbent, which is why the implementation note "Interval Newton" in
   `BranchAndBound.lean` says the Newton exclusion test is not used. Add a run predicate whose deletion rule also
   allows nodes with no global minimizer in their feasible part (or prove that `IsRun`'s theorems survive this
   rule when `f` attains its minimum; decide which is shorter), and two deletion tests: the **monotonicity test**
   (if `∂ᵢ f > 0` on a box `B ⊆ Icc a b` with `B.1 i > a i`, then `B` contains no minimizer of `f` on `Icc a b`;
   from an interval enclosure of the gradient with positive lower endpoint) and the **Newton test on interior
   boxes** (`B ⊆ interior (Icc a b)` and the interval Newton exclusion of the gradient, through
   `not_isLocalMin_of_intervalNewton_inter_eq_empty`). Update the implementation note when done.

## F2. Gauss–Seidel, fixed point inverse, end of Section 4.5 (`IntervalGaussSeidel.lean`)

All numbers below were checked on the page images (PDF pages 147–182).

1. **Neumaier's Gauss–Seidel operator Γ** ([Neumaier, Section 4.3]). Scalar `Γ(a, b, x)`, defined by (4) as the
   interval hull of `{ξ ∈ x | a' ξ = b' for some a' ∈ a, b' ∈ b}` with values in Mathlib's `Interval ℝ` (`⊥` for
   the empty set); [Neumaier, Proposition 4.3.1] (the formula (5) with the cases `0 ∉ a`, `0 ∈ a` with `b > 0` or
   `b < 0`, `0 ∈ a, b`; check the bars on p. 133); [Neumaier, Proposition 4.3.2] (7)–(14). Vector operator (15),
   rows in the order of a list `l` as `hansenSengupta` does (`foldlM`, `Option (ι → NonemptyInterval ℝ)`; Neumaier's
   natural order is a duplicate-free list of all indices), and [Neumaier, Proposition 4.3.4] (16)–(20). Bridge to
   `HansenSengupta.lean`: when no `Aᵢᵢ` contains `0` the two operators agree (after the shift by `x₀`), and in
   general Γ's result lies in the Hansen–Sengupta result (Γ uses the extended division instead of skipping the row).
   Witnesses: [Neumaier, Examples 4.3.3] (i) (singular `A`, result `([0.9, 1], [0.95, 1])`, optimal), (ii) (empty
   result although `A x ∩ b ≠ ∅`), (iii) (no improvement).
2. **Gauss–Seidel iteration versus splittings** ([Neumaier, Theorem 4.3.5]): the iterates (24) of the
   preconditioned Gauss–Seidel iteration lie in those of (27) for every splitting `C A = A₀ + E`, in particular in
   the Krawczyk iterates (26) (`krawczykIter` of `IntervalPreconditioning.lean`; check that (26) and `krawczykStep`
   agree). [Neumaier, Example 4.3.6] as a witness (`A = [1/2, 3/2]`, `b = 1`: Gauss–Seidel gives `[2/3, 2]` in one
   step; Krawczyk with `C = 1` is stuck at `[0, 2]`).
3. **H-matrices and Gauss–Seidel** ([Neumaier, Proposition 4.3.7, Lemma 4.3.8, Theorem 4.3.9, Corollary 4.3.10]):
   if `A` is not an H-matrix, boxes of arbitrary size are fixed by `Γ(A, 0, ·)`; if some iterate `xʲ`, `j ≥ 1`, is
   nonempty and lies in the interior of `x`, then `A` is an H-matrix. This strengthens
   `isUnit_of_hansenSengupta` (every member invertible) to the H-matrix property, which the Hansen–Sengupta
   docstring already credits to Neumaier: update that docstring. [Neumaier, Proposition 4.3.11, Corollary 4.3.12]
   (`Γ(A, b, x) = x ⇒ ⟨A⟩ |x| ≤ |b|`, so `|x| ≤ ⟨A⟩⁻¹ |b|` for H-matrices), [Neumaier, Proposition 4.3.13] with the
   matrix `r*(A)` of (34), [Neumaier, Corollaries 4.3.14, 4.3.15] (with `matrixScaledNorm`).
4. **The fixed point inverse** ([Neumaier, Section 4.4]). Leave out the abstract sublinear mappings and Schröder's
   theorem (4.4.1–4.4.3; Sections 3.3, 3.5 are not in the library, as U1 decided); prove the concrete statements.
   [Neumaier, Theorem 4.4.4]: for an H-matrix `A` and every `b` the Jacobi equations (12)
   `zᵢ = (bᵢ - ∑_{k≠i} Aᵢₖ zₖ) / Aᵢᵢ` have a unique interval solution `A^F b` (define `fixedPointInv A b` from the
   existence and uniqueness theorem, as `hull M b h` is defined; existence by the nested iteration from
   `⟨A⟩⁻¹ |b| [-1, 1]` as U2 did for `krawczykLimit`, uniqueness from the endpoint estimate with `⟨A⟩` an M-matrix in
   `u`-form); (13) as `|A^F b| ≤ ⟨A⟩⁻¹ |b|` with equality on symmetric `b`; (iii) monotonicity and
   `A^H b ⊆ A^F b`; (iv) thin `A`. [Neumaier, Theorem 4.4.5] (18)–(20) and (ii); [Neumaier, Corollaries 4.4.6,
   4.4.7]; **Barth–Nuding, [Neumaier, Theorem 4.4.8]**: `A^F b = A^H b` for interval M-matrices and every `b` (the
   library has the Gauss-inverse form only for `b ≥ 0`, `0 ∈ b`, `b ≤ 0`); [Neumaier, Theorem 4.4.9] (the
   **quadratic approximation property** of the preconditioned fixed point inverse, (21), (22)); [Neumaier,
   Theorem 4.4.10] (diagonal midpoint: `|A^F b| = ⟨A⟩⁻¹ |b|` and the explicit form (25)); [Neumaier,
   Theorem 4.4.11]; **Thiel, [Neumaier, Theorem 4.4.12]** and [Neumaier, Corollary 4.4.13].
5. **Gauss inverse versus fixed point inverse** ([Neumaier, Section 4.5]): [Neumaier, Lemma 4.5.10],
   [Neumaier, Theorem 4.5.11] (`A^G b ⊆ A^F b` and `|A^G b| = |A^F b| = ⟨A⟩⁻¹ |b|` for an H-matrix with diagonal
   midpoint; `gaussInv` on `Fin n`), [Neumaier, Theorem 4.5.12] **in corrected form** (see the doubts: add the
   hypothesis that the midpoint of `C A` is diagonal, which covers Neumaier's case (24), `C = Ǎ⁻¹`), with the
   counterexample, and [Neumaier, Theorem 4.5.13] (its proof goes through `B^F` directly and is fine).
6. Optional: [Neumaier, Lemma 4.5.14, Theorem 4.5.15] (perturbation of the triangular decomposition). They need the
   triangular factors `L`, `R` (left out of U2), the distance `q(A, B)` (entrywise `max (|A̲ - B̲|, |Ā - B̄|)`) and
   `|A^G| = ⟨R⟩⁻¹ ⟨L⟩⁻¹` ([Neumaier, Theorem 4.5.1 (iii)], not formalized). State them in `u`-form only if items
   1–5 are done; otherwise list them as left out again.

## Non-vacuity
`verify/NonVacuity.lean`. F1: the rate and the iteration bound for a concrete `ArithExpr` (for example
`x * x - x` on `[0, 2]`) with explicit `C`; the inclusion function of the counterexample of item 3 (`IsInclusionFunction`
and its order hold); the breadth-first list theorem applied to a concrete function with two global minimizers
(for example `(x² - 1)²` on `[-2, 2]`, `M = {-1, 1}`). F2: Examples 4.3.3 (i)–(iii) and 4.3.6; an H-matrix that is
not an M-matrix for Theorem 4.4.4 and Thiel's theorem (check that `⟨A⟩*` is an M-matrix); an M-matrix for
Barth–Nuding with a `b` that contains `0` and is not symmetric; a strictly diagonally dominant preconditioned matrix
for Theorem 4.4.9; the counterexample to Theorem 4.5.12 below and a matrix with diagonal midpoint where the
corrected statement applies.

## Check in the book (possible findings; verify, then decide)
- **[Neumaier, Theorem 4.5.12] (p. 162) is false as stated.** Counterexample (checked in exact rational arithmetic
  here; check it in Lean): `A = ([2, 3], 1; 1, 2)`, `b = (1, 2)` (thin), `C = I`. `C A = A` is strictly diagonally
  dominant with `β = max(1/2, 1/2) = 1/2`, so (22) holds. Every `A' ∈ A` maps `(0, 1)` to `b`, so `A^H b = (0, 1)`
  is thin, and (23) claims `rad (C A)^G (C b) = 0`; but `A^G b = ([-1/18, 1/20], [9/10, 10/9])` (Schur complement
  `2 - [1/3, 1/2] = [3/2, 5/3]`, reduced right-hand side `[3/2, 5/3]`, quotient `[9/10, 10/9]`). The proof applies
  Theorem 4.4.9 to `B ⊇ C A`, which is not of the form `C' A`, and Theorem 4.5.11 needs a diagonal midpoint, which
  `C A` need not have. Here `A^F b = (0, 1)`, so `A^G b ⊄ A^F b` (Theorem 4.5.11 needs its diagonal midpoint). The
  statement holds when the midpoint of `C A` is diagonal (then 4.5.11 applies to `C A` itself and 4.4.9 finishes),
  in particular in the case (24) with `C = Ǎ⁻¹` in exact arithmetic; random tests with `C = Ǎ⁻¹` found no
  violation, random tests with perturbed `C` found violations of 1–13 %. Search the literature first (later
  papers of Neumaier, Mayer's *Interval Analysis* 2017, errata), then record it in `FINDINGS.md`.
- [Neumaier, Theorem 4.4.12] (p. 151): `A^F` is defined for H-matrices only; the hypothesis that `⟨A⟩*` is an
  M-matrix implies that `⟨A⟩ ≥ ⟨A⟩*` is one (both Z-matrices), so this is implicit, not an error. Say so in the
  docstring. In [Neumaier, Corollary 4.4.13] the matrix `A̲` is `inf A`, which equals `⟨A⟩*` for an M-matrix; check.
- [Neumaier, Proposition 4.3.1] (5): the OCR drops the bars; read the cases on the page image (p. 133).
- [Neumaier, Theorem 4.3.9]: the hypothesis is "`∅ ≠ xʲ ⊆ int(x)` for some `j ≥ 1`" for the unpreconditioned
  iteration (23) in the natural row order; the strict inclusion is componentwise in both endpoints. If your proof
  works for any duplicate-free complete row order, say so.
- [Neumaier, Theorem 4.4.9] (21) uses `|C A|` with the diagonal, (22) the off-diagonal sums; numerical tests of
  (22) with random preconditioners found no violation.
- Moore–Kearfott–Cloud, Algorithm 11.1 (pp. 160–161): test 2 defines `UF*` from enclosures `F(m(X))` of point
  values, while the algorithm updates `UF*` with the box enclosure `UF X₁` when `m(X₁)` is feasible; both are valid
  upper bounds of `f*`. Not a finding; mention it if you formalize the update rule.
- The existing docstring of `IntervalBranchAndBound.lean` cites "[Moore–Kearfott–Cloud, Section 11.2], Algorithm
  11.1" for best-first selection; Algorithm 11.1 is breadth-first (a FIFO list), the best-first method is
  Algorithm 6.1 (Skelboe–Moore, Section 6.4). Correct the citation when you touch the file.

## Leave out (record in ROADMAP)
Sublinear mappings and Schröder's fixed point theorem ([Neumaier, Theorems 4.4.1–4.4.3]; concrete forms only), the
algorithm after Theorem 4.4.10 (no theorem), the remark after Theorem 4.4.8 (an open problem), Lemma 4.5.14 and
Theorem 4.5.15 unless item F2.6 is done, computable (dyadic) versions of the new operators, constrained problems
beyond a closed feasible subset of the box (feasibility tests with interval constraints), the Ichida–Fujii
selection details that are not verified against the paper.

## Mathlib, optlib, ReasBook (searched 2026-12-15)
Mathlib (master `07be4be`) has `Metric.hausdorffDist`, `NonemptyInterval`, `Interval`, the `inclusion` tactic and
nothing on inclusion functions, interval branch and bound, Gauss–Seidel or fixed point inverses. Open PRs: nothing
for interval arithmetic, interval branch and bound, Moore–Skelboe, interval Newton, Krawczyk, inclusion function,
inclusion isotone, interval matrix, Gauss–Seidel, Gauss-Seidel interval, fixed point inverse, Jacobi iteration,
monotonicity test, Hausdorff distance; #43691 (Gaussian elimination to lower triangular form, an existence
statement, already judged not reusable in U2); Perron–Frobenius PRs #39914, #39919, #39920, #39923 (not needed,
`u`-form). optlib and ReasBook (code search on the default branches: interval, Gauss Seidel, branch and bound):
nothing. Repeat the searches before committing.

Files: `IntervalGlobalOptimization.lean` (F1, with generic lemmas added to `BranchAndBound.lean`) and
`IntervalGaussSeidel.lean` (F2). Mathlib search terms: inclusion function, interval branch and bound, Moore Skelboe,
Gauss-Seidel interval, fixed point inverse, H-matrix, Hausdorff distance. Finish as in the common brief; tick item
M18-F in ROADMAP (or F1/F2 if the author splits the item).
