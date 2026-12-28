# Design decisions

The choices that shape the statements of the library, and why. They describe the library as it is; when a choice
changes, this file changes with it. Details of single files are in their module docstrings.

## 1. Setting: real Hilbert spaces

Most results are stated for a real inner product space `H`
(`[NormedAddCommGroup H] [InnerProductSpace ℝ H]`), with `[CompleteSpace H]` where it is needed, for example for
proximal points and projections. Subgradients and dual variables are vectors of `H`, paired by the inner product
`⟪x, y⟫_ℝ`, as in most of Mathlib. This is the setting of the reference text, it covers `ℝⁿ` as
`EuclideanSpace ℝ (Fin n)`, and it spares every statement a separate dual space and pairing. Results that need no
inner product, such as convexity of the epigraph, are stated for real vector spaces.

Linear maps are bounded linear maps `A : H →L[ℝ] K`, with Mathlib's adjoint `A†`. In rules for `f + g ∘ A`, `f` lives
on `H`, and `g` on `K` carries the continuity condition, as in [BC].

Exceptions:
- linear programming uses matrices on `m → ℝ` with Mathlib's `⬝ᵥ` and `*ᵥ`, the form in which LP duality is read;
- the Clarke calculus is proved on real normed spaces, with subgradients in the dual, and the Hilbert-space results
  are derived from it through the Riesz map, so each result has one proof;
- Bregman distances and mirror descent are on real normed spaces, with functionals in the dual (section 5).

## 2. Reference text

H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer
2017, cited as [BC]. Finite-dimensional results also cite Rockafellar's *Convex Analysis* [R], Rockafellar–Wets
[RW] and Boyd–Vandenberghe [BV]; other topics cite the standard texts for them (Beck, Nesterov, Nocedal–Wright,
Clarke, Horst–Tuy, Neumaier, Moore–Kearfott–Cloud, …). Citations name a result, `[BC, Theorem 5.5][BC]`, or a
chapter where no single result fits; every cited work has an entry in `docs/references.bib`.

## 3. Extended real values: `EReal`

Functions of convex analysis take values in `EReal = [-∞, +∞]`. Conjugates and infimal convolutions are suprema and
infima, which always exist in `EReal`, and `+∞` encodes constraints: the indicator function `ι_C` is `0` on `C` and
`⊤` outside. Real valued functions `f : H → ℝ` enter through the coercion `ℝ → EReal`.

Mathlib's `EReal` has `⊥ + ⊤ = ⊥` and `0 * ⊤ = 0 * ⊥ = 0`. Most results assume that `f` is proper (never `⊥`,
somewhere finite), and then these conventions do not matter. Where they do:
- **Sums.** The sum of two convex functions need not be convex if both take the value `⊥` (take `f = ⊥` at `0` and
  `g = ⊥` at `1`, both `⊤` elsewhere), so `ConvexFun.add` assumes that one of them never takes the value `⊥`.
- **Fenchel–Young** is stated as `⟪x, u⟫ - f x ≤ f* u`, which holds for every `f`; the form
  `⟪x, u⟫ ≤ f x + f* u` fails exactly when `f x = ⊥` or `f ≡ ⊤`.
- **Multiples.** The multiple `c f` is written `fun x ↦ (c : EReal) * f x`. For `c = 0` it is the zero function
  (the convention `0 · ∞ = 0` of [R]), so `∂(c f) x = c • ∂f x` holds for `c > 0`; for `c ≥ 0` only the
  inclusion `c • ∂f x ⊆ ∂(c f) x` holds, which is enough for Lagrange multipliers `λᵢ = 0`.
- **Lower semicontinuity of sums.** Addition on `EReal` is not continuous at `(⊥, ⊤)`; Mathlib's
  `LowerSemicontinuous.add'` with `EReal.continuousAt_add` handles this.

## 4. Convexity via the epigraph

`ConvexAnalysis.ConvexFun f` means that the epigraph `{(x, t) ∈ E × ℝ | f x ≤ t}` is a convex set, as in
[BC, Definition 8.1] and [R, Section 4]. The heights `t` are real: a point where `f = ⊤` contributes nothing to the
epigraph, a point where `f = ⊥` the whole vertical line.

The usual inequality `f (a x + b y) ≤ a f x + b f y` is not taken as the definition, because on `EReal` it needs
products of reals with `±∞` and sums like `⊥ + ⊤`, and its meaning then depends on the conventions of section 3. The
epigraph needs no arithmetic in `EReal`. For the same reason Mathlib's `ConvexOn 𝕜 s f`, which is the inequality form,
does not apply: it needs a scalar multiplication `SMul ℝ EReal`, which Mathlib does not have.

The inequality is a consequence with real bounds in place of the values: if `f x ≤ t` and `f y ≤ s`, then
`f (a x + b y) ≤ a t + b s` (`ConvexFun.apply_smul_add_smul_le`). For real valued functions both notions agree:
`convexFun_coe_iff` relates `ConvexFun` to `ConvexOn ℝ univ f`, and `convexFun_coe_add_convexIndicator_iff` to
`ConvexOn ℝ s f`, so Mathlib's results on real convex functions stay usable.

## 5. Names and conventions

- All declarations live in the namespace `ConvexAnalysis`, so that a later Mathlib declaration of the same name does
  not break the build; a lemma named like a Mathlib root lemma is `protected`.
- Names follow Mathlib's naming convention. Where an open Mathlib PR proposes a name or statement (section 7), we use
  the same, so that a later move to Mathlib needs few changes.
- Suffixes: `_of_linear` for linear functionals on a real vector space, `_of_affine` for affine inequality
  constraints `⟪a k, x⟫ ≤ β k`, `_of_eq_of_affine` when equality constraints `A x = b` are added, `_of_descent` for
  the descent inequality as hypothesis, `_real` for the form on `ℝ` instead of `ι → ℝ`, `_deriv` for the scalar form
  `f : 𝕜 → 𝕜` with `HasDerivWithinAt`. Exception: in `fista_rate_of_linear`, `fista_rate_of_linear_two` and
  `fista_momentum_of_linear`, `_of_linear` means the linear momentum weights `t k = (k + a) / a`; newer names use
  `_two_div` for the weights `θ k = 2 / (k + 2)` and `_of_weights` for general weights `θ k ∈ (0, 1]`.
- A theorem that later work proves under weaker hypotheses keeps its name and moves to the file that can prove it.
- Lemmas on Mathlib's predicates, such as `Convex.foo` or `LowerSemicontinuous.foo`, are declared in the namespace
  `ConvexAnalysis` (as `ConvexAnalysis.Convex.foo`). Inside `namespace ConvexAnalysis` dot notation `hC.foo` does
  not resolve them, so the library calls them as `Convex.foo hC …`; after `open ConvexAnalysis`, `hC.foo` works.
- Finite dimension is `[ProperSpace E]` where the proof works with it (directly, or through Mathlib's
  `FiniteDimensional.of_locallyCompactSpace`): `[FiniteDimensional ℝ E]` gives `ProperSpace E` by instance, and for
  real normed spaces the two are equivalent. Older files still state `[FiniteDimensional ℝ E]`.
- Weak convergence `x ⇀ z` is written with Mathlib's weak topology,
  `Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z))`.
- Minimizers of `f + g` are written `IsMinOn (fun w ↦ (f w : EReal) + g w) univ z`.
- Smoothness and cocoercivity of functions are explicit inequalities with a separate gradient `f'` and `L : ℝ`,
  because Mathlib has not settled their form (section 7: the predicate `LipschitzSmoothWith` was withdrawn); averaged,
  firmly nonexpansive and firmly quasinonexpansive maps are predicates whose definitions are the inequalities;
  quasinonexpansiveness is the explicit inequality `‖T x - y‖ ≤ ‖x - y‖` for fixed points `y` (it is only a
  hypothesis of the lemmas on fixed point sets, on `H` or on a domain `D`, where nonexpansive maps enter as
  `LipschitzWith 1 T` or `LipschitzOnWith 1 T D`); demiclosedness of `id - T` is a hypothesis in sequential form,
  not a definition.
- Monotonicity notions of operators are predicates: `IsMonotoneOp T`, `IsMaximalMonotone T`, `IsStronglyMonotone β T`,
  `IsUniformlyMonotoneOn C φ T`, `IsUniformlyMonotoneOnBounded T`, `IsParamonotone T`, `IsNCyclicallyMonotone n T`
  (cycles `x : Fin n → H`, closed by Mathlib's `finRotate n`), `IsCyclicallyMonotone T`,
  `IsMaximalCyclicallyMonotone T`. Constants and sets come before the operator, as in Mathlib's `LipschitzWith K f`,
  `StrongConvexOn s m f` and `UniformConvexOn s φ f`. A single-valued `B : H → H` enters as `fun x ↦ {B x}`, and the
  `_singleton_iff` lemmas unfold the predicates to the inequalities. A modulus `φ` (`IsModulus φ`: increasing on
  `[0, ∞)`, `φ 0 = 0`, positive on `(0, ∞)`) is a separate hypothesis, as Mathlib's `UniformConvexOn` puts no
  condition on `φ`.
- Variational inequalities of a single-valued `F : H → H` on a set `K` are predicates on the point:
  `IsVISolution K F x` (`x ∈ K`, `⟪F x, y - x⟫ ≥ 0` on `K`) and Minty's `IsMintySolution K F x`.
  Hemicontinuity is the predicate `IsHemicontinuousOn K F` (continuity of
  `t ↦ ⟪F (x + t (y - x)), y - x⟫` at `0` within `[0, 1]`; Mathlib's hemicontinuity is a notion for
  correspondences). Monotonicity on a set `K` is the explicit hypothesis `0 ≤ ⟪x - y, F x - F y⟫`
  for `x, y ∈ K`, in the order of `isMonotoneOp_singleton_iff`; on all of `H` it is
  `IsMonotoneOp fun x ↦ {F x}`.
- Projections onto a set `C` are `prox (convexIndicator C)`. The projected subgradient method takes its step as the
  hypothesis `IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)` (a nearest point, which needs no completeness,
  as in `PALM.lean`; the one-step inequality uses the convexity of `C`) with subgradients `u k` of `f + ι_C`, so that
  the unconstrained method is its case `C = univ`. Polar cones are `ProperCone`s, like Mathlib's `ProperCone.innerDual`;
  results on cones take a `ProperCone` (closed convex cone), a `PointedCone`, or for nonconvex cones the hypothesis `∀ c
  > 0, ∀ y ∈ K, c • y ∈ K`.
- Recession cones are sets, `recessionCone C = {d | ∀ x ∈ C, x + d ∈ C}` as in [BC], equal to Mathlib's
  `asymptoticCone` for nonempty closed convex sets; recession functions use [BC]'s formula
  `⨆ x ∈ dom f, f (x + d) - f x`.
- Generalized interiors are sets as in [BC, Definition 6.9], built on `conicalHull D = ⋃ t > 0, t • D`: `core`,
  `strongRelativeInterior`, `algebraicRelativeInterior` (BC's `ri`; the name keeps it apart from Rockafellar's
  topological relative interior, which is Mathlib's `intrinsicInterior` and agrees with it in finite dimension) and
  `quasiRelativeInterior`. Qualification conditions are written `0 ∈ strongRelativeInterior (D - L '' C)`, in
  finite dimension with `intrinsicInterior`; proofs reduce them to the core within `cl span D`
  (`zero_mem_strongRelativeInterior_iff_zero_mem_core`) or to a closed subspace
  (`zero_mem_strongRelativeInterior_iff_exists_submodule`).
- Uniform and strong convexity of `f : E → EReal` are stated like `ConvexFun`, with real upper bounds in place of
  values (`UniformConvexFun φ f`, `StrongConvexFun m f` with Mathlib's modulus `m / 2 * r ^ 2`); quasiconvexity is
  Mathlib's `QuasiconvexOn ℝ univ f`, which works for `EReal` values.
- Operators are `T : H → Set H`, with domain `{x | (T x).Nonempty}`, range `⋃ x, T x` and sum
  `fun x ↦ A x + B x`. Pairs of primal and dual variables live in Mathlib's Hilbert product `WithLp 2 (H × K)`.
- Methods whose steps are minimizations without a closed form (ADMM) take the iterates as hypotheses
  `IsMinOn … univ (x (k + 1))`; the solvability of the subproblems for other data is not assumed
  unless a result needs it. With proximal terms the same steps are the predicate
  `IsProxADMMRun f g A B c ρ P Q x z y`. A run of the conditional gradient method is the predicate
  `IsCondGradSeq f' g C x p t` (steps `p k ∈ C` minimizing `⟪f' (x k), ·⟫ + g` on `C`), with
  `g : H → ℝ` convex on `C` in place of an extended-valued `G` with domain `C` (which enters as
  `fun x ↦ (G x).toReal`); its step size rules are hypotheses on `t k`.
- Properness is not assumed where another hypothesis implies it: a subgradient
  (`HasSubgradientAt.isProper`), so a Kuhn–Tucker point or `0 ∈ ∂f x + ∂g x`, makes the functions
  involved proper. The splitting and primal–dual methods follow this; some older results still
  assume properness as well.
- Subgradients of nonconvex functions: `HasFrechetSubgradientAt f u x` in the `ε`-form
  `f x + ⟪y - x, u⟫ - ε ‖y - x‖ ≤ f y` near `x`, and `limitingSubdifferential f x` by sequences with
  `f (x k) → f x`; both record that `f x` is finite, like `HasSubgradientAt`. Critical points are
  `IsCriticalPoint f x` (`0 ∈ ∂_L f x`), the distance from `0` to `∂_L f x` is `infEDist 0 (∂_L f x)` (`⊤` for
  the empty set), and the proximal points of a nonconvex `f` are the set `{p | IsProxAt (γ f) p x}`.
  `dom ∂_L f` is `{x | (∂_L f x).Nonempty}`. The Kurdyka–Łojasiewicz property `HasKLPropertyAt f x₀` has a
  desingularizing function `IsDesingularizing η φ` with `η` real and the inequality `1 ≤ φ' (f x - f x₀) ‖u‖` for all
  `u ∈ ∂_L f x` (equivalent to the form with `infEDist`). The exponent is `HasKLExponentAtWith c f z θ`, with the
  constant in `(f x - f z) ^ θ ≤ c ‖u‖` for rates with explicit constants, and `HasKLExponentAt f z θ` without it;
  both require the inequality only where `f z < f x` and put no condition on `θ`. Polyhedral functions are
  `IsPolyhedralFun P`: the epigraph is the solution set of finitely many continuous linear inequalities, and `P` never takes the
  value `⊥`. Polyhedral sets are `IsPolyhedralSet C`: the solution set of finitely many continuous linear inequalities, indexed by
  `Fin n`; new statements about polyhedra use it unless they need the inequalities themselves (multipliers). A set given by
  generators is `convexHull ℝ V + (PointedCone.hull ℝ U : Set E)`, without a definition of its own. Farkas' lemma for linear functionals
  (`exists_nonneg_sum_smul_eq_of_forall_le`) and the theorem of Minkowski and Weyl are proved over ordered fields in `MinkowskiWeyl.lean`; linear
  programming, multipliers for affine constraints and separation from polyhedra are derived from them. A face of `C` is a set `F` with
  `Convex ℝ F ∧ IsExtreme ℝ C F` (`IsExtreme` does not include convexity), without a structure; `extremeDirections C` are the directions of
  the half-lines that are faces, and "`C` contains no line" is written `∀ x d, (∀ t : ℝ, x + t • d ∈ C) → d = 0`. The image of `P` under
  a linear map is written `fun y ↦ ⨅ (x) (_ : A x = y), P x`; since images may be `⊥`, results on them come for the epigraph without
  a condition, and for `IsPolyhedralFun` with one finite value. The value function of a linear program in standard form is `lpValue A c`. Descent methods under KL take the
  conditions of Attouch–Bolte–Svaiter (sufficient decrease, relative error, continuity) as hypotheses on the
  sequence; for the rates they are bundled with their constants in `IsDescentSeqTo f a b x z`. PALM
  iterates are the predicate `IsPALMSeq f g Φ' s t z` on `z : ℕ → WithLp 2 (H × K)`, with step sizes (`s k = 1 / c k`
  of Bolte–Sabach–Teboulle) and the partial gradients as the blocks of `Φ'`; proximal gradient iterates for
  nonconvex `g` are hypotheses `IsProxAt (γ k g) (x (k + 1)) (x k - γ k • f' (x k))`, and their results have the prefix
  `proxGrad_` (the `forwardBackward_` results are for convex `g` with single-valued steps).
- Semialgebraic sets `IsSemialgebraic (S : Set V)` live in any real vector space `V`: finitely many polynomials in linear
  functionals decide membership by their signs. So `ℝ`, `ι → ℝ`, `EuclideanSpace ℝ ι`, matrices and products need no
  separate notions and no coordinates; in `ι → ℝ` with `ι` finite it is the usual definition
  (`isSemialgebraic_pi_iff_exists_biUnion`). A semialgebraic map `IsSemialgebraicFun f` has a semialgebraic graph; its rules
  have the attribute `fun_prop`, and the tactic `semialg` proves `IsSemialgebraic {x | φ x}` along a first-order formula `φ`.
  The dimension is a hypothesis only where it is needed: projections and
  quantifiers do without it, and a semialgebraic map has values in a finite-dimensional space
  (`IsSemialgebraicFun.finiteDimensional`). Functions of one variable are defined on all of `ℝ`; a function on an interval is
  given by its graph over the interval (`isSemialgebraicFun_indicator`). The ends of intervals are filters `l` such as `𝓝[>] a`
  and `atTop`, with the hypotheses `[TendstoIxxClass Icc l l]` and `l ≤ cofinite`.
- `IsSemialgebraicEReal (f : V → EReal)` means that the epigraph `{(x, s) | f x ≤ s}` in `V × ℝ` is semialgebraic. The graph
  over `ℝ`, which the literature uses, does not see where `f` is `⊥` and where it is `⊤`; for functions that are never `⊥`
  the two agree (`isSemialgebraicEReal_iff_graph_of_ne_bot`), and `isSemialgebraicEReal_iff_graph` has the general case. Users prove
  it by `fun_prop (disch := semialg)`, with the facts about sets in the context: real valued functions and indicators enter by
  `isSemialgebraicEReal_coe` and `IsSemialgebraic.isSemialgebraicEReal_convexIndicator`, and `semialg` accepts
  inequalities in `EReal` in formulas. Theorems on semialgebraic objectives assume this predicate for the nonsmooth
  terms and `IsSemialgebraicFun` for the smooth ones; the KL exponent they give is an existence statement.
- Smooth nonlinear programs follow [NW]: one family `c : ι → H → ℝ` with equality indices `E : Set ι` and
  `c i ≥ 0` otherwise, the Lagrangian `nlpLagrangian f c λ = f - ∑ λ i c i` (the convex KKT files use `g i ≤ 0` and
  `+ μ i g i`), Mathlib's `posTangentConeAt` as tangent cone, gradients in the cones and constraint qualifications,
  and Mathlib's `fderiv ℝ (fderiv ℝ L) x w w` for `⟪w, ∇²L w⟫`. Each constraint gets only the smoothness its role
  needs: strict differentiability `HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x` for the equality constraints under
  MFCQ or LICQ, differentiability for the active inequality constraints, continuity for the inactive ones; twice
  differentiability at `x` (differentiability near `x` plus differentiability of `fderiv` at `x`) for the active
  constraints in the second-order necessary conditions and for those with `λ i ≠ 0` in the sufficient ones.
- Proximal gradient steps take the step size: `proxGradStep f' g γ x = prox_{γ g} (x - γ f' x)`. Variable steps
  are a sequence `γ k`; results that need only the sufficient decrease condition at the steps take it as hypothesis
  (`_of_descent`), and backtracking is the hypothesis `γ (k + 1) = backtrack (P (k + 1)) (γ k) β` with the condition
  as a predicate on the step (`ProxGradSufficientDecrease f f' g x`).
  Splitting steps are functions of the operators and the step (`forwardBackwardStep`, `douglasRachfordStep`,
  `tsengStep`, `peacemanRachfordStep = R_{γB} ∘ R_{γA}`, `chambollePockStep` on `WithLp 2 (H × K)`); the
  methods iterate them, projected where needed.
- Line search conditions are predicates on the step (`ArmijoCondition f f' c₁ x p α`, `WolfeConditions`,
  `StrongWolfeConditions`, `GoldsteinConditions`) with the gradient `f'` as a separate map, so that the convergence
  theorems need no differentiability of `f`. An exact line search is the hypothesis that the next iterate is at least
  as good as every point `x k - t f' (x k)` of the search (for the steps the proof needs), so every method that does
  as well is covered. Quadratics are a hypothesis `∀ z, f z = ⟪Q z, z⟫ / 2 - ⟪b, z⟫` with symmetric
  `Q : H →L[ℝ] H` and bounds `m ‖z‖² ≤ ⟪Q z, z⟫ ≤ M ‖z‖²` in place of eigenvalues. Hessians are maps
  `A : E → E →L[ℝ] E` with `HasFDerivAt f' (A x) x` (or within a ball), Newton's iterates `newtonSeq f' A x₀`;
  NW's condition (3.35) for unit steps is `(fun k ↦ f' (x k) + A (p k)) =o[atTop] p` with the Hessian `A` at
  `x⋆` and coercivity `μ ‖z‖² ≤ ⟪A z, z⟫` in place of positive definiteness. Quasi-Newton matrices are `B : E →L[ℝ] E` with `(B : E →ₗ[ℝ] E).IsSymmetric` and positive
  definiteness as the inequality `∀ z ≠ 0, 0 < ⟪B z, z⟫`; trace and determinant are `LinearMap.trace` and
  `LinearMap.det`. Superlinear convergence is `(fun k ↦ x (k + 1) - x⋆) =o[atTop] fun k ↦ x k - x⋆`.
  On spaces without an inner product, as the boxes `ι → ℝ` with the sup norm of global optimization, the Hessian is
  the second derivative `f'' : E → E →L[ℝ] E →L[ℝ] ℝ` (the derivative of `f' : E → E →L[ℝ] ℝ`, within the set), with
  positive semidefiniteness `0 ≤ f'' x v v` and interval Hessians as bounds on the matrices `(f'' x eᵢ eⱼ)`.
  Local rates are stated with the predicates `ConvergesQ*`/`ConvergesR*` of `ConvergenceRates.lean`
  (`ConvergesQSuperlinearly` is this `=o` form), which are upper bounds (`Q₁ ≤ q`, `Q_p < ∞`, `R₁ ≤ q`,
  `R₂ < 1`); theorems with explicit constants keep their statements and are bridged to the predicates.
  Trust-region runs are the predicate `IsTrustRegionRun` (NW's Algorithm 4.1) on iterates, steps and radii, with
  the model `quadraticModel` and the conditions (4.20), (4.25) on the steps as hypotheses of the convergence
  theorems; `‖B k‖` in (4.20) is replaced by a uniform bound `β > 0`, and dogleg steps are the predicate
  `IsDoglegStep`. The local theory takes the weaker `IsLocalTrustRegionRun` (only what the proofs use, eventually),
  which runs of Algorithm 4.1 and of NW's Algorithm 11.5 (`IsEquationTrustRegionRun`) satisfy, and Newton steps
  implicitly, as any `p_kᴺ` with `B k p_kᴺ = -∇f (x k)`. Nonlinear least squares take a residual `r : E → F` and a
  Jacobian `J : E → E →L[ℝ] F` between Hilbert spaces, with NW's `Jᵀ` as Mathlib's adjoint; Gauss–Newton and
  Levenberg–Marquardt steps enter through their equations `J† J p = -J† r` and `J† J p + λ p = -J† r`, and a
  Levenberg–Marquardt run is an `IsTrustRegionRun` with `B k = J (x k)† J (x k)`. A run of the linear conjugate
  gradient method is the predicate `IsCGRun A b x r p` with NW's formulas (5.24) (Lean's `x / 0 = 0` keeps the run at
  the solution once `r k = 0`); Krylov subspaces `krylovSubspace A v k = span {v, …, A^(k - 1) v}` and polynomials
  `Q(A)` live in `Module.End ℝ H`, and the eigenvalue bounds use Mathlib's `Module.End.HasEigenvalue`. Nonlinear
  conjugate gradient methods take the iteration and the directions `p (k + 1) = -∇f (x (k + 1)) + β (k + 1) p k` as
  hypotheses, like the line search methods.
- Pattern search is the predicate `IsPatternSearchRun f ρ D θ x γ` (NW's Algorithm 9.2 without the stopping test);
  the bounds on the step size factors that convergence needs are hypotheses of the theorems. Positive spanning is
  Mathlib's `PointedCone.hull ℝ D = ⊤`, and the cosine measure the predicate `CosineMeasureGe D δ`. Finite
  difference gradients are vectors of `H` for an `OrthonormalBasis`.
- Stochastic methods live on a probability space `(Ω, P)` with a filtration `ℱ : Filtration ℕ m0`; a run of the
  stochastic gradient method is the predicate `IsSGDSeq ℱ P α x g` (adapted iterates, `g k` `ℱ (k + 1)`-measurable,
  square integrable, since Mathlib's conditional expectation of a non-integrable function is `0`). Unbiasedness is a
  hypothesis on conditional expectations `P[· | ℱ k]` in the scalar form the proofs use, as an inequality
  (`⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]`, or Bottou–Curtis–Nocedal's
  `μ ‖∇f (x k)‖² ≤ E[⟪∇f (x k), g k⟫ | ℱ k]`); the vector form `E[g k | ℱ k] = u` implies them. Second moments are
  bounded in total expectation (`E ‖g k‖² ≤ G²`) for the convex rates and conditionally for the smooth and almost
  sure results.
- Layered networks act on a family of spaces `H : ℕ → Type u`, with weights `W k : H k →L[ℝ] H (k + 1)` and
  layers numbered from `0`; averagedness of activations is the predicate `IsNormAveraged α R`,
  `‖(R x - R y) - (1 - α)(x - y)‖ ≤ α ‖x - y‖`, which allows `α ∈ [0, 1]` and normed spaces (`IsAveraged` gives it
  in Hilbert spaces). Proximity operators are `IsProx R`, `x - R x ∈ ∂f (R x)` for a proper lsc convex `f`, which
  needs no completeness and is `R = prox f` in complete spaces. Equilibria of equilibrium networks are hypotheses
  `IsFixedPt (layer W (U x + b) R) (z x)`, not a definition, with a firmly nonexpansive activation `R`.
- Global optimization follows [HT]: objectives are real valued, with Mathlib's `ConvexOn ℝ D` and `ConcaveOn ℝ D`,
  and the convex envelope `convexEnvelope D f` is the supremum in `ℝ` of the convex minorants on `D` (for convex `D`
  and `f` with a convex minorant, Rockafellar's `conv (f + ι_D)` on `D`), the form the lower bounds need; concave
  envelopes are written `-convexEnvelope D (fun z ↦ -f z)`, and products enter as `∑ i, ∑ j, A i j * (x i * x j)`
  with `A : Matrix ι ι ℝ` (equal to `x ⬝ᵥ A *ᵥ x` by `sum_sum_mul_mul_eq_dotProduct_mulVec`). Branch and bound runs
  on subdivision trees `S : List ι → Set X`; boxes are pairs of corners, simplices vertex families
  `V : Fin (n + 1) → E`, both bisected along a longest edge. Relaxation bounds on boxes go through
  `IsBoxRelaxation f a b R ω` and `relaxationBoxBound`, proved once for every tree of boxes; McCormick and αBB are
  instances. The least value found so far (incumbent, record value) is `bestValue f x k` of `BestValue.lean`, also
  for the first-order methods. d.c. functions are real valued as well (`IsDC C f`: `f = p - q` on `C`, `p`, `q` convex
  on `C`); the d.c. results that need conjugates or `ε`-subdifferentials (Toland–Singer duality, Hiriart-Urruty's
  condition, the DCA) take `EReal`-valued `g`, `h` and minimize `g - h` on `dom g`, as in [BC]. Outer approximation
  runs are the predicate `IsOuterApproxSeq f D Dk l x` with cuts `l : ℕ → X → ℝ`, and concavity cuts the predicate
  `IsValidCut γ f D L`.
- Bregman distances take the derivative as an argument, `bregmanDist w w' x y` with `w : E → ℝ` and
  `w' : E → StrongDual ℝ E` on a real normed space; that `w' y` is a derivative of `w` within `C` is a hypothesis at
  the points where it is used. A step of mirror descent is the predicate `IsMirrorStep C h w' t g x x'`, the
  variational inequality of the step and not a minimization problem; `h` is the part of the objective that is not
  linearized (`h = 0` for the plain method). Theorems on where a minimizer lies relative to the domain use
  `EReal`-valued functions. On the simplex, statements for users are about vectors `ι → ℝ`; the `ℓ₁` norm enters
  through `PiLp 1`.
- Relative smoothness and relative strong convexity are inequalities between Bregman distances,
  `bregmanDist f f' x y ≤ L * bregmanDist w w' x y` and the reverse with `μ`, not predicates, like Lipschitz gradients
  elsewhere. Runs of the Bregman proximal gradient method are hypotheses `IsMirrorStep C g w' (t k) (f' (x k)) (x k)
  (x (k + 1))`. A run of the non-Euclidean gradient method is the predicate `IsNonEuclideanGradientRun f' ρ τ x v`, whose
  directions need not attain the dual norm (`ρ ≤ 1`); for `ρ < 1` runs exist in every normed space.
- Runs of the incremental and of the dual projected subgradient method are the predicates `IsIncrementalSubgradientRun f C e t
  x z u` (with an order `e k` of the components in each cycle; subgradients of `f i + ι_C`, so that extended-valued
  components enter through their values on the domain) and `IsDualSubgradientRun f g X t x l`. Constraints `g i y ≤ 0`
  on a set `X` have the dual function `dualFunction f g X : (ι → ℝ) → EReal` (its subgradients are stated on
  `EuclideanSpace ℝ ι`) and the violation `infeasibility g y`;
  the optimal value `p` is given by `IsGLB`, so that no solution is assumed. `nlpDual` is the case `X = univ`.
- The dual objective of `min f x + g (A x)` is `fenchelDual f g A w = -f* (A† w) - g* (-w)`. Runs of the dual proximal
  gradient methods are the predicates `IsDualProxGradRun f g A L x y` and `IsFastDualProxGradRun f g A L t u y w`, in primal
  form; the solution `u` of a subproblem `max ⟪·, v⟫ - f` is given by `HasSubgradientAt f v u`, and a pair of primal and
  dual solutions by the inclusions `A† ys ∈ ∂f xs`, `-ys ∈ ∂g (A xs)`. Products of Hilbert spaces are `PiLp 2 E`.
- Runs of alternating minimization are the predicate `IsAltMinRun F x` on `x : ℕ → ∀ j : Fin p, E j`; the points within a
  cycle are `altMinIter (x k) (x (k + 1)) i`, and minimality in a block is stated with `Function.update`. `F` is a function
  on the plain product; where the inner product matters, `f` lives on `PiLp 2 E` and is composed with `toLp 2`. Two blocks
  are a pair, `IsAltMinPairRun F u v`. The convergence theorem takes `HasBlockDecreaseAt F i w` for the
  points `w` with `F w ≤ F (x 0)` as hypothesis, which follows from continuity within a product domain at these points.
- The space of `m × n` matrices is `Matrix m n ℝ` itself, with Mathlib's Frobenius norm (scope `Matrix.Norms.Frobenius`)
  and, in the same scope, our inner product `trace (Xᵀ * Y)`. Nothing is a global instance, since Mathlib leaves the norm of
  a matrix open. The space of symmetric matrices is the subspace `symmetricMatrices n`, whose elements are `⟨X, hX⟩` with
  `hX : X.IsHermitian`. Not `EuclideanSpace ℝ (m × n)` or operators: a user has a `Matrix`, and `prox` and
  `fenchelConjugate` apply to functions of it without a conversion. Results on proximal points are equations
  between matrices.
  - For real matrices the scope also has its own norm structure, `frobeniusNormedAddCommGroupReal`: Mathlib's Frobenius
    norm over Mathlib's uniform structure of matrices, with high priority. With Mathlib's instance alone `‖A‖` does not
    elaborate for a linear map `A : Matrix m n ℝ →L[ℝ] F`, since instance search does not see that the topology of the norm
    is the one of matrices. A topology instance taken from the norm, with high priority, repairs `‖A‖` too, but then
    `IsTopologicalRing (Matrix n n ℝ)` and `CompleteSpace (symmetricMatrices n)` are not found. With our structure
    operator norms, adjoints, completeness and Mathlib's continuity lemmas for matrices all work.
  - Its limit: only real matrices. It equals Mathlib's instance by `rfl`, and Mathlib's lemmas on the Frobenius norm and on
    normed rings apply to it, also with `rw` and `simp`.
  - In this scope `‖X‖` and `prox` refer to the Frobenius norm even if another scope `Matrix.Norms.*` is open, in
    either order. Do not open a second one: its lemmas do not apply to `‖X‖`.
- Spectral functions are written `fun X ↦ f (eigenvalueVector X)` with `f : EuclideanSpace ℝ n → EReal` and
  `IsPermSymmetric f`; there is no predicate for them. Theorems take any diagonalization, `U ∈ orthogonalGroup n ℝ` and
  `X = U * diagonal v * Uᵀ`, with `v` in any order; the order of Mathlib's eigenvalues never enters a statement.
  For singular values the function is `fun X ↦ f (singularValueVector X)` with `IsAbsPermSymmetric f`, and a factorization is
  `X = U * diagonal v * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, where `U : Matrix m ι ℝ` and `V : Matrix n ι ℝ` have
  `ι = Fin (min (card m) (card n))` columns: no rectangular diagonal matrix, no case `m ≤ n`. A full decomposition and one with
  fewer columns are translated by lemmas; separable functions take any number of columns.
  The proofs are done once, for a map `γ : V → E` with `IsNormalDecomposition γ 𝒟 G K` (after Lewis 1996):
  a set `𝒟` of isometries `E → V` with `D (γ X) = X` for some `D ∈ 𝒟`, a trace inequality on `K`, and a set `G` of
  symmetries of `E`.
  Multiples of real-valued functions are `((α * g X : ℝ) : EReal)`, multiples of functions with the value `⊤`
  (`logDetBarrier`) are `(α : EReal) * f X`.
- Essentially smooth, essentially strictly convex and Legendre functions (`IsEssentiallySmooth`,
  `IsEssentiallyStrictlyConvex`, `IsLegendre`) are predicates on `f : H → EReal` with Rockafellar's conditions on
  `fun y ↦ (f y).toReal` in the interior of the domain. Convexity and properness are fields, lower semicontinuity only of
  `IsLegendre`. `IsEssentiallySmooth` uses `fderiv` and makes sense in normed spaces, for mirror descent. That `∂f` has at
  most one element at each point characterizes it in finite dimension (in Banach spaces for `int (dom f) ≠ ∅` and Gâteaux
  derivatives, [BauschkeBorweinCombettes2001, Theorem 5.6]), and is a theorem, not the definition. `IsLegendre` is
  self-dual under conjugation in finite dimension only: the local boundedness of `(∂f)⁻¹` that Bauschke, Borwein and
  Combettes add in reflexive spaces is not a part of it, and there is a counterexample on `ℓ²` in `LegendreExamples.lean`.
- Clarke's cones of a set: `clarkeTangentCone C x` is defined by neighborhoods, in any topological vector space, and contains
  `x ∈ closure C` as a condition, so that it lies in Mathlib's `posTangentConeAt C x` at every point; the forms by the distance
  function and by sequences are theorems. `clarkeNormalConeDual C x` (in the dual) and `clarkeNormalCone C x` (vectors of an inner
  product space) are its polars with the condition `x ∈ C`, as for `normalCone`. `ClarkeRegularSetAt C x` is regularity of the set,
  `ClarkeRegularAt f x` that of a function. The contingent cone is always Mathlib's.
- Limiting and Fréchet normals of a set have no definition of their own: they are the elements of
  `limitingSubdifferential (convexIndicator C) x` and `frechetSubdifferential (convexIndicator C) x`, with the descriptions of
  [RW, Definition 6.3] as theorems (`ClarkeConeGeometry.lean`). `hypertangentCone C x` contains `x ∈ closure C` as a condition, like
  `clarkeTangentCone C x`. "`C` is closed near `x`" is `∃ V ∈ 𝓝 x, IsComplete (C ∩ V)` in finite dimension and in complete spaces;
  in other spaces this asks for more, and the docstrings say "complete near `x`".
- Problems with Lipschitz data have the constraints `y ∈ C`, `g i y ≤ 0` (`i : ι`), `h j y = 0` (`j : κ`) with two finite index
  types, and all multipliers `l`, `r i`, `s j` enter with a plus sign, as for convex programs; `isKKTPoint_iff_isClarkeMultiplier`
  translates to the smooth programs with `c i ≥ 0`. Lipschitz constants of the whole system refer to `constraintMap g h`, with
  the Euclidean norm; an objective is one more inequality (`Sum.elim`). The rules assume `∃ V ∈ 𝓝 x, IsComplete (C ∩ V)`, which
  holds for closed sets in complete spaces (`IsClosed.exists_isComplete_inter`). The constraint qualification is
  `NoAbnormalMultiplierAt g h C k x`; the classical conditions are theorems that imply it for every
  `k ≥ 0` (use them with `IsLocalMinOn.exists_kkt_of_forall_nonneg`). In general it is not monotone in `k`.
- Perturbed constraints `g i y + p i ≤ 0`, `h j y + q j = 0` have one perturbation vector `w : EuclideanSpace ℝ (ι ⊕ κ)`; normal
  multipliers are vectors of the same space, so that they are gradients of `perturbedValue f g h C`. Calmness of a problem is
  `IsCalmProblemAt`; "calm" without "problem" is kept for set-valued maps. `HasCompactSolutions f g h C Ω` says that the perturbed
  problems have solutions in the compact set `Ω`. A set constraint is assumed complete near the point, not closed; results that
  only depend on its closure (multipliers of calm problems, value functions) have any set in a Banach space.
- The generalized Jacobian `clarkeJacobian F x : Set (E →L[ℝ] G)` is the convex hull of the limits of derivatives
  `jacobianLimits F x ∅`; results are for maps between finite-dimensional normed spaces that are Lipschitz near `x`. For
  real-valued functions it is `clarkeSubdifferentialDual` (a theorem). The inverse function theorem returns an
  `OpenPartialHomeomorph` that is `F` as a function, like Mathlib's.
- Verified computation: expressions are a data type with a real semantics (`ArithExpr`) and a computable form with
  rational constants (`RatArithExpr`); tests are `Bool`-valued functions with a theorem that `true` implies the
  claim, checked by the kernel with `decide +kernel`. Networks with rational weights are computed exactly over `ℚ`
  (`matrixNetwork`, interval bound propagation `ibp`), with theorems that cast them to the real networks
  `layeredNetwork (matrixWeight A)` (Euclidean) and `layeredNetwork (matrixWeightPi A)` (sup norm).

## 6. Proof standards

- No `sorry`, `axiom` or `native_decide`. CI builds with `--wfail`, so every warning fails.
- `verify/Axioms.lean` checks every declaration for the axioms used (only `propext`, `Classical.choice` and
  `Quot.sound`); `verify/check_sources.sh` checks that every file is part of the build, that no escape hatch
  (`implemented_by`, `extern`, debug options) is used in the library, in `verify/NonVacuity.lean` and in `Examples/`,
  and that no line of a Lean file (in the library, `Examples/`, `verify/` and `tools/`) is longer than 100 characters,
  except lines that contain a URL. `verify/examples.sh` builds the examples, checks their axioms, and
  checks that the Lean names in `GETTING_STARTED.md` exist.
- Independent kernels: CI re-checks every declaration and its dependencies with con-leche (`verify/con-leche.sh`),
  an external checker with a proof of consistency, and the website build with Tenet.
- Against vacuous statements: `verify/Vacuity.lean` tries, by bounded automation, to refute the hypotheses of every
  theorem and to prove or refute every `Prop`-valued definition for all arguments, with an allow-list for intended
  hits; `verify/NonVacuity.lean` applies at least one main theorem of each file to concrete data (the files on
  verified computation through the concrete theorems of the library).
- Code follows Mathlib's style guide and documentation guidelines, and every public declaration has a docstring.
- File headers name the authors, `Harald Schilly, Claude Opus 5.5` (see `README.md`, "Use of AI"); code adapted
  from another library names its source and authors. Where whole files are adapted (`Semialgebraic/`, from the project
  oka), the header also keeps their copyright line and says which commit it is and what was changed.

## 7. Relation to Mathlib

The library builds on Mathlib master and adds what Mathlib does not have: convex analysis with `EReal` values
(conjugates, subdifferentials, normal cones, infimal convolution), monotone operators, proximal maps and splitting
methods, first-order methods and their rates, nonsmooth analysis (Clarke, Fréchet and limiting subdifferentials),
fixed point theorems beyond dimension one (Brouwer, Schauder, Kakutani, KKM), duality and linear programming, and
verified interval computation. Before a new notion is defined, Mathlib and its open pull requests are searched; the
`mathlib-sync` procedure re-checks this list and the PRs below when Mathlib is updated.

Open Mathlib pull requests the library follows:

| PR | Content | When it lands |
|---|---|---|
| #45868 | subgradients along a bilinear pairing | our names already match; bridge lemma |
| #39168 | subgradients of `\|·\|` and `ℓ¹` (`IsAbsSubgradient`) | bridge from `subdifferential_abs_*` |
| #41494 | first-order convexity inequalities | our statements match; use Mathlib's |
| #43429 (its predicate `LipschitzSmoothWith`, #39574, was withdrawn) | the descent lemma | bridge from its form to `Convex.descent_lemma` |
| #41501 | Baillon–Haddad, `CocoerciveWith` | bridge from its form |
| #45720 | the coercion `Dyadic → ℝ` in the `inclusion` tactic | rename it in the bridge |
| #47157 | the supporting hyperplane theorem | compare with the normal cone results and with `Convex.exists_ne_zero_forall_inner_sub_nonpos` (`EssentiallySmooth.lean`) |
| #47864 | the Fenchel–Moreau theorem and subdifferentials of convex functions | compare its conjugate and subdifferential with ours; bridge lemmas |
| #37951 | `PointedCone.dual` takes a cone instead of a set | adapt the bridges in `Polar.lean` and the cones in `MinkowskiWeyl.lean` |
| #39393 | von Neumann's minimax theorem for matrix games | bridge for two-player Nash equilibria |
| #41477 | Hilbert–Schmidt inner product and norm | replace `frobeniusNorm` in `Broyden.lean` by it; compare with `frobeniusInnerProductSpace` (`SpectralFunction.lean`). An inner product, a `ProperSpace` instance or a changed norm in Mathlib's scope `Matrix.Norms.Frobenius` would clash with our scoped instances there; then drop ours |
| #44928 | the Brunn–Minkowski inequality | Grünbaum's theorem, which gives `θ = 1 - 1/e` in `CuttingPlaneSchemes.lean` |
| #44900 | the conic Carathéodory theorem | replace `exists_linearIndepOn_of_mem_finiteCone` (`LinearProgramming.lean`) |
| #46264 | extreme subsets, the prolongation criterion for `intrinsicInterior` | replace ours in `RelativeInterior.lean`; compare its results on extreme subsets with `Faces.lean` |
| #45046 | faces in convex spaces (`IsFaceOf`) | compare with `Convex ℝ F ∧ IsExtreme ℝ C F` in `Faces.lean`; bridge lemma |
| #44369 | Straszewicz' theorem | cite it in `MinkowskiTheorem.lean`; we do not have it |
