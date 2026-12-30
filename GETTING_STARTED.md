# Getting started

This page is for readers who know the basics of Lean and Mathlib, and some optimization. It shows how to use the
library in your own project, how its statements are set up, and how to find a theorem.

If you prefer to read code first, open the worked examples. Each is one small problem, read from top to bottom:

| Example | What it shows |
|---|---|
| [`ConvexFunctions.lean`](Examples/ConvexFunctions.lean) | `ConvexOn` and `ConvexFun`, constraints, a subgradient, a conjugate, a proximal point |
| [`LinearProgram.lean`](Examples/LinearProgram.lean) | an optimal plan certified by dual prices; the optimal value; a bound for changed supplies; the standard form; the optimal value as a function of the supplies, and the exact worth of one more hour |
| [`ConvexProgram.lean`](Examples/ConvexProgram.lean) | a convex program with constraints, certified by multipliers; an error bound for gradient descent |
| [`AffineConstraints.lean`](Examples/AffineConstraints.lean) | multipliers for affine constraints without an interior point; the sum rule for a function and a polyhedron |
| [`ExistenceOfSolutions.lean`](Examples/ExistenceOfSolutions.lean) | whether a minimizer exists on an unbounded feasible set: least squares and sums of exponentials with linear constraints |
| [`Lasso.lean`](Examples/Lasso.lean) | the optimality condition with subgradients, soft thresholding, error bounds for ISTA and FISTA |
| [`NonlinearProgram.lean`](Examples/NonlinearProgram.lean) | a KKT point, LICQ, the second-order condition, a strict local solution, convergence of SQP |
| [`GlobalOptimization.lean`](Examples/GlobalOptimization.lean) | a nonconvex function: bounds for the minimum, the unique minimizer, the Piyavskii–Shubert method |
| [`SparseLeastSquares.lean`](Examples/SparseLeastSquares.lean) | iterative hard thresholding: linear convergence, the two possible limits, a run that stops at a point that is not a solution |
| [`ElasticNet.lean`](Examples/ElasticNet.lean) | a strongly convex elastic net problem: the hypotheses one by one, linear rates of the proximal gradient method with and without momentum |
| [`MatrixFactorization.lean`](Examples/MatrixFactorization.lean) | nonnegative matrix factorization with a sparse factor: semialgebraic terms with the tactic fun_prop, convergence of PALM to a critical point |

## Add the library to a project

You need [elan](https://github.com/leanprover/elan), which installs the right version of Lean. This `lakefile.toml` is
enough:

```toml
name = "myproject"
defaultTargets = ["MyProject"]

[[require]]
name = "ConvexAnalysis"
git = "https://github.com/haraldschilly/math-convex-analysis.git"
rev = "main"

[[lean_lib]]
name = "MyProject"
```

Then run, in the directory of the project:

```sh
lake update            # fetches the library and Mathlib, sets `lean-toolchain`
lake exe cache get     # downloads the compiled Mathlib
lake build
```

There is no download of compiled files for this library, only for Mathlib. If `MyProject.lean` imports the whole
library, the first `lake build` compiles all of it. This took 14 minutes with two threads. Later builds reuse the result.

**Do not list Mathlib in your `lakefile.toml`.** The library follows the `master` branch of Mathlib and is tested with one
commit, recorded in [`lake-manifest.json`](lake-manifest.json); [`lean-toolchain`](lean-toolchain) has the matching
version of Lean. With the file above, `lake update` takes over both. You can still import every Mathlib file.

**If your project already uses Mathlib,** your own entry wins over ours, and Lake gives no error. The library is then
compiled with a Mathlib it was not tested with, and may fail to build. The Lean version can mismatch as well: Lake may
warn about "multiple toolchain candidates" and keep your `lean-toolchain`, or, if your Mathlib does not fix its Lean
version, raise it to the one of this library. So either remove your entry, or set its `rev` to the Mathlib commit in our
`lake-manifest.json`. Your project then has to work with that Mathlib. If it needs an older one, look for a commit of
this library that used it: `git log -p -- lean-toolchain lake-manifest.json`. There are no branches for older versions.
Commit your `lean-toolchain` and `lake-manifest.json` before you run `lake update`, so that you can go back.

To keep your project from changing with the library, replace `rev = "main"` by the hash of a commit.

## Imports

`import ConvexAnalysis` gives you everything:

```lean
import ConvexAnalysis
```

A single file, such as `import ConvexAnalysis.Prox`, loads faster, and `lake build` then compiles only what that file needs.

All names are in the namespace `ConvexAnalysis`. These two lines open it and give you the notation `⟪x, y⟫_ℝ`:

```lean
open Set ConvexAnalysis
open scoped InnerProductSpace
```

## The setting

**The space** is a real Hilbert space `H`. Subgradients and gradients are vectors of `H`, not functionals.
- For `ℝⁿ` use `EuclideanSpace ℝ (Fin n)`, and write its points as `!₂[1, 2]`. The type `Fin n → ℝ` has the maximum
  norm in Mathlib, so it is not a Hilbert space.
- For `n = 1` use `ℝ` itself. There `⟪x, y⟫_ℝ` is `x * y` (`Real.inner_apply`).
- Linear programs and the boxes of global optimization do use `Fin n → ℝ`, with matrices and `*ᵥ`, `⬝ᵥ`.

**The values** of the functions of convex analysis lie in `EReal`, the real numbers with `⊤ = +∞` and `⊥ = -∞`. The value
`⊤` encodes a constraint: `convexIndicator C` is `0` on `C` and `⊤` outside. Three properties appear in many hypotheses:
- `ConvexFun f`: the epigraph of `f` is convex.
- `IsProper f`: `f` never takes the value `⊥`, and is less than `⊤` somewhere.
- `LowerSemicontinuous f`, from Mathlib.

**Real-valued functions** `f : H → ℝ` are used where the values are finite anyway: the smooth part of an objective,
nonlinear programs, line searches and trust regions, and global optimization. Convexity is then Mathlib's `ConvexOn`.
In a problem "smooth plus nonsmooth", such as the proximal gradient method, `f : H → ℝ` is the smooth part and
`g : H → EReal` the other one.

**Gradients** are separate functions `f' : H → H` with the hypothesis `HasGradientAt f (f' x) x`, and Hessians are maps
`H →L[ℝ] H`. `hasGradientAt_of_hasFDerivAt` turns a derivative computed in coordinates into a gradient; see
[`NonlinearProgram.lean`](Examples/NonlinearProgram.lean). The definitions for nonlinear programs, `IsKKTPoint`,
`LICQAt` and `criticalCone`, use Mathlib's `gradient f x` instead. If `h : HasGradientAt f (f' x) x`, then
`h.gradient` is the equation `gradient f x = f' x` (`HasGradientAt.gradient`), and you can rewrite with it.

**Constraints** have two conventions. Nonlinear programs use `c i x ≥ 0`, and `c i x = 0` for the indices `i` in a set
`E` (`IsKKTPoint`, SQP, penalty methods). The theorems on convex programs use `g i x ≤ 0` and `A x = b`
(`isMinOn_of_kkt`), those on Lipschitz data `g i x ≤ 0`, `h j x = 0` and `x ∈ C` (`IsLocalMinOn.exists_kkt_of_forall_nonneg`).

**Solutions.** `IsMinOn f S x`, from Mathlib, says `f x ≤ f y` for all `y ∈ S`. It does not say `x ∈ S`; that `x` is
feasible is a separate statement.

[`DESIGN.md`](DESIGN.md) gives the reasons for these choices, and the conventions topic by topic.

## Between `ConvexOn` and `ConvexFun`

| You have | You want | Use |
|---|---|---|
| `ConvexOn ℝ univ f` | `ConvexFun fun x ↦ (f x : EReal)` | `convexFun_coe_iff.2` |
| `ConvexOn ℝ s f` | `ConvexFun ((fun x ↦ (f x : EReal)) + convexIndicator s)` | `convexFun_coe_add_convexIndicator_iff.2` |
| `Convex ℝ C` | `ConvexFun (convexIndicator C)` | `convexFun_convexIndicator_iff.2` |
| `f : H → ℝ` | `IsProper fun x ↦ (f x : EReal)` | `isProper_coe f` |
| `Continuous f` | `LowerSemicontinuous fun x ↦ (f x : EReal)` | `Continuous.lowerSemicontinuous_coe` |

The first three are equivalences, so `.1` goes back. For example:

```lean
theorem convexFun_sq : ConvexFun fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal) :=
  convexFun_coe_iff.2 even_two.convexOn_pow
```

Write the coercion around the whole real expression, `((x ^ 2 : ℝ) : EReal)`. Then the lemmas on real-valued functions
apply. The term `(x : EReal) ^ 2` is a different one.

To prove that a real-valued function has a subgradient, `hasSubgradientAt_coe_iff` leads back to real numbers:

```lean
example : HasSubgradientAt (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) (1 / 2) 0 := by
  rw [hasSubgradientAt_coe_iff]
  intro y
  -- the inner product of `ℝ` is multiplication
  rw [Real.inner_apply, abs_zero]
  linarith [le_abs_self y, abs_nonneg y]
```

## I want to prove …

| Goal | Use | Hypotheses that matter |
|---|---|---|
| a point solves a linear program `A x ≤ b`, `x ≥ 0` | `lp_le_isMaxOn_and_isMinOn_of_eq` | a feasible dual point with the same value; for `A x ≥ b` use `lp_ge_isMinOn_and_isMaxOn_of_eq`, for `A x = b` `lp_isMinOn_and_isMaxOn_of_eq` |
| a linear program has a solution and a dual solution | `exists_lp_le_strong_duality`, `exists_lp_strong_duality` | feasible, and the objective is bounded |
| a minimizer exists on an unbounded set | `ConvexOn.exists_isMinOn_of_isPolyhedralSet`, `ConvexOn.exists_isMinOn_of_isClosed` | finite dimension, and a condition on the directions of recession of the set; with a bounded sublevel set use `LowerSemicontinuousOn.exists_isMinOn_of_isBounded`, for `φ (L x)` with a linear `L` see `Examples/ExistenceOfSolutions.lean` |
| a continuous linear functional on a compact convex set has its minimum at an extreme point | `exists_mem_extremePoints_isMinOn_of_isCompact`, for a box with `extremePoints_Icc_pi` | nonempty set in a Hausdorff locally convex space of any dimension; for the maximum take `-ℓ` |
| a concave function has its minimum or infimum at extreme points | `ConcaveOn.exists_mem_extremePoints_isMinOn_of_isMinOn`, `ConcaveOn.isGLB_image_extremePoints_iff` | finite dimension; the first: a closed convex set without lines and an attained minimum, the second: a compact convex set; no semicontinuity |
| a set given by linear constraints is polyhedral | `isPolyhedralSet_setOf_mulVec_le`, `isPolyhedralSet_setOf_mulVec_eq_and_nonneg`, `isPolyhedralSet_pi_Icc`, `IsPolyhedralSet.inter` | none; equal to `conv V + cone U` with finite `V`, `U` by `isPolyhedralSet_iff_exists_finset` (finite dimension) |
| a linear image or a sum of sets is closed | `IsPolyhedralSet.image`, `IsPolyhedralSet.add`, then `IsPolyhedralSet.isClosed`; `Convex.isClosed_image`, `IsPolyhedralSet.isClosed_add` | for polyhedral sets only the image needs one: a finite-dimensional Hausdorff target space; closed convex sets need finite dimension and a condition on their directions of recession |
| a linear functional has a minimum on a polyhedron | `IsPolyhedralSet.exists_isMinOn` | nonempty, bounded below on the set |
| a convex quadratic program has a solution | `IsPolyhedralFun.exists_isMinOn_quadratic_add` | finite dimension, a positive semidefinite `Q`, feasible and bounded below; the constraints and the linear term form the polyhedral function |
| a point solves a lasso problem | `isMinOn_lasso_iff` | the weight is `≥ 0`; an equivalence |
| a point minimizes a convex function without constraints | `IsProper.zero_mem_subdifferential_iff`, `ConvexOn.isMinOn_of_hasGradientAt_eq_zero` | the first needs no convexity |
| … on a convex set `C` | `ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientAt` | convex on `C`, a gradient at `x`; with a subgradient use `isMinOn_of_mem_subdifferential_neg_mem_normalCone` |
| … under constraints `g i x ≤ 0`, with multipliers | `isMinOn_of_kkt_of_hasGradientAt` | convex `f` and `g i`, gradients at `x`; with subgradients use `isMinOn_of_kkt_of_forall_le`, with `A x = b` in addition `isMinOn_of_kkt` |
| … under constraints `c i x ≥ 0`, from a KKT point | `IsKKTPoint.isMinOn_of_convex` | convex `f`, concave inequality constraints, affine equality constraints |
| a KKT point solves a convex quadratic program | `IsQPKKTPoint.isMinOn` | the matrix is symmetric and positive semidefinite |
| multipliers exist at a solution of a convex program | `exists_kkt_of_isMinOn_of_hasGradientAt` | a Slater point |
| … if all constraints are affine | `isMinOn_setOf_inner_le_iff_exists_multipliers`; for real-valued functions with further constraints `exists_kkt_of_isMinOn_of_affine` | a feasible point in the relative interior of the domain, no Slater point for the affine constraints |
| … at a local solution with Lipschitz data and a set constraint | `IsLocalMinOn.exists_fritzJohn`; with the multiplier `1` of the objective `IsLocalMinOn.exists_kkt_of_forall_nonneg` | `C` complete near the point, for example closed in a complete space (`IsClosed.exists_isComplete_inter`); for the latter no abnormal multiplier, for example by `noAbnormalMultiplierAt_of_mfcq`; for one Lipschitz equality by `noAbnormalMultiplierAt_of_zero_notMem`; without equalities `IsLocalMinOn.exists_kkt_of_slater` for convex `C` and convex active `g i`; `ConvexOn.exists_lipschitzOnWith` gives the Lipschitz hypothesis for convex functions |
| … if there may be abnormal multipliers | `IsCalmProblemAt.exists_isClarkeMultiplier_one` | Lipschitz data on a complete space; the problem is calm at the point: small perturbations of the constraints lower the value at most linearly |
| the sum rule `∂(f + g) x = ∂f x + ∂g x` | `subdifferential_add_of_isPolyhedralFun`, `subdifferential_add_of_isPolyhedralFun_of_isPolyhedralFun`, `subdifferential_add_of_intrinsicInterior` | a common point of the domains, in the relative interior of the domain of each function that is not polyhedral; the last one needs finite dimension |
| Clarke's generalized gradient of a sum, a maximum or a composition | `clarkeSubdifferentialDual_sum_subset`, `clarkeSubdifferentialDual_iSup_subset`, `clarkeSubdifferentialDual_comp_subset_of_hasStrictFDerivAt`; the same names with `clarkeSubdifferential` in Hilbert spaces | Lipschitz near the point, for the composition with a strictly differentiable inner map; these are inclusions, equality holds for example under `ClarkeRegularAt`, as in `clarkeSubdifferentialDual_sum_eq_of_clarkeRegularAt` and `clarkeSubdifferentialDual_iSup` |
| … of a composition of Lipschitz maps | `clarkeSubdifferentialDual_comp_subset_convexHull`, for maps `clarkeJacobian_comp_subset` | finite dimension; the convex hull is part of the statement |
| normal vectors of a set given by constraints | `clarkeNormalConeDual_sublevelSet_subset`, `clarkeNormalConeDual_levelSet`, `clarkeNormalConeDual_constraintSet_of_mfcq` | in this order: `0` is not in the generalized gradient; a surjective strict derivative, in Banach spaces; smooth constraints with the Mangasarian–Fromovitz condition |
| constraints stay solvable under small perturbations, with an error bound | `NoAbnormalMultiplierAt.exists_dist_le_mul_norm` | Lipschitz constraints, no abnormal multiplier, `C` complete near the point |
| the optimal value is Lipschitz in the perturbation of the constraints | `HasCompactSolutions.exists_lipschitzOnWith_perturbedValue`, its generalized gradient with `HasCompactSolutions.clarkeSubdifferential_perturbedValue_subset` | a Banach space, solutions in a compact set, no abnormal multiplier at any solution |
| a Lipschitz map has a local inverse, or a Lipschitz equation an implicit function | `exists_openPartialHomeomorph_of_bijective`, `exists_implicitFunction_eq_of_bijective` | finite dimension; all elements of the generalized Jacobian are bijective, for the implicit function in the variable to solve for |
| a KKT point is a strict local solution | `IsKKTPoint.eventually_lt_of_hasGradientAt` | the second-order condition on the critical cone |
| an error bound for gradient descent | `gradientDescent_rate`, `acceleratedGradient_rate` | convex, the gradient is `L`-Lipschitz on the whole space, the step size is at most `1 / L` |
| … for the proximal gradient method | `ista_rate`, `fista_rate` | in addition the nonsmooth part is convex, lower semicontinuous and proper |
| a function is strongly convex | `strongConvexOn_of_hessian`, for least squares `strongConvexOn_norm_sub_sq_div_two`; Mathlib's `strongConvexOn_iff_convex` | the first: a convex set, a gradient and its derivative on it with `m ‖v‖² ≤ ⟪A x v, v⟫`; the second: `m ‖v‖² ≤ ‖A v‖²`; the third: `f - m / 2 ‖·‖²` is convex, in an inner product space |
| a strongly convex function has exactly one minimizer | `StrongConvexOn.existsUnique_isMinOn` | modulus `> 0`, a nonempty closed set in a complete space, `f` lower semicontinuous on it |
| the minimum of `f + g` is sharp: `F x⋆ + μ / 2 ‖z - x⋆‖² ≤ F z` | `add_norm_sq_le_of_isMinOn` | `f` is `μ`-strongly convex, `g` convex, `x⋆` a minimizer, `g` finite at `x⋆` and `z` |
| a linear rate of the proximal gradient method | `ista_norm_sub_sq_le_of_strongConvexOn` for the iterates, `ista_sub_le_pow_of_strongConvexOn` for the values; factor `1 - γ μ` | `f` `μ`-strongly convex with an `L`-Lipschitz gradient, `g` convex, lower semicontinuous and proper, step `0 < γ ≤ 1 / L`, a minimizer; the statement on the values needs `μ ≥ 0` |
| … with momentum (V-FISTA), factor `1 - √(μ / L)` | `vfista_sub_le`, `vfista_norm_sq_le`; without `g`, `constantStep_sub_le` | `0 < μ ≤ L`, step `1 / L`, momentum `(1 - √(μ / L)) / (1 + √(μ / L))`, `g (x 0)` finite, for the iterates a minimizer |
| a linear rate for a lasso problem without strong convexity | `ista_exists_forall_le_pow` | weight `≥ 0`, step `γ > 0` with `γ ‖A‖² < 2`; the constant and the factor are not explicit and may depend on the start |

## Find a theorem

- **Guess the name.** Names follow Mathlib's conventions: the conclusion comes first, then `of` and the hypotheses.
  `ConvexFun.lipschitzWith_prox` says that the proximal map of a convex function is Lipschitz. Theorems on a method
  start with the name of the method instead, as in `gradientDescent_rate`.
- **Use dot notation.** A theorem named `ConvexFun.foo` can be used as `hf.foo` for `hf : ConvexFun f`; an example is
  `hf.lipschitzWith_prox`. This needs `ConvexFun` in the name of the theorem, not only as a hypothesis. Lemmas on Mathlib's predicates, such as
  `ConvexAnalysis.Convex.prox_convexIndicator_mem`, also work with this dot notation once `ConvexAnalysis` is open.
- **Ask Lean.** `exact?` searches the library together with Mathlib. It finds, for example, Fermat's rule
  (`IsProper.zero_mem_subdifferential_iff`) from its statement.
- **Search the [API documentation](https://formalconvexity.dev/docs/)** by name. The page of
  each file starts with a summary of its main results.
- **Browse by topic.** [`CONTENTS.md`](CONTENTS.md) lists the files with their content.
- **Start from a book.** The [index of cited results](https://formalconvexity.dev/book-index.html)
  leads from a theorem number in a book or paper to the declarations whose docstrings cite it. In a copy of the
  repository, `grep -rn "BC, Theorem 5.5" ConvexAnalysis` finds the places as well. The keys, such as `BC` for Bauschke and
  Combettes, are in [`docs/references.bib`](docs/references.bib).
- **Follow the connections.** The [declaration map](https://formalconvexity.dev/leanviz/) shows for
  each declaration what it uses and what uses it. The second list often leads to an application. The table of topics in
  the [README](README.md#what-it-covers) links main theorems in the map; the address of a declaration is
  `leanviz/#/d/` followed by its full name.
- **Look for a use.** [`verify/NonVacuity.lean`](verify/NonVacuity.lean) applies the main theorems of each file to concrete
  data. It is written as a check and not as an introduction, but it shows how hypotheses can be met.

Some statements differ from the book they cite, because the printed one is false or needs less.
[`FINDINGS.md`](FINDINGS.md) lists these.

## Cite the library

Please cite the technical report, and give the commit you used:

> H. Schilly, Claude (Opus 5.5 and 5.6), *Convex analysis and optimization in Lean 4*,
> [aiXiv:2611.03751](https://aixiv.online/abs/2611.03751).

For a single theorem, also cite the source named in its docstring. The library is available under the
[Apache 2.0 license](LICENSE).
