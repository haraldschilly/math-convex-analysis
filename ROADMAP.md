# Roadmap

Status: `[ ]` open, `[~]` in progress, `[x]` done (proved, no `sorry`). Each item names the main result.
The order follows dependencies: later milestones use earlier ones.

## M0. Foundations
- [x] effective domain, proper functions, epigraph for `f : H → EReal`
- [x] `ConvexFun` (convex epigraph) and the bridge to Mathlib's `ConvexOn`
- [x] indicator function `ι_C`: convex iff `C` convex, lower semicontinuous iff `C` closed,
  `ι_{C ∩ D} = ι_C + ι_D`
- [x] bridge to `ConvexOn ℝ s f` for any `s`: `f + ι_s` is convex iff `ConvexOn ℝ s f`
- [x] lower semicontinuity: closed epigraph, Mathlib's `LowerSemicontinuous`

## M1. Subdifferential
- [x] subgradient, subdifferential `∂f x`; Fermat's rule `0 ∈ ∂f x ↔ IsMinOn f univ x` for proper `f`, and
  a version without hypotheses; a function with a subgradient is proper
- [x] `∂f x` is convex and closed; `∂f` is a monotone operator
- [x] normal cone `N_C x = ∂ι_C x`; `N_C x` is a closed convex cone, empty if `x ∉ C`
- [x] nonempty and bounded subdifferential at points of continuity (Hahn–Banach): if `f ≤ M` on a ball of radius
  `δ` around `x`, every `u ∈ ∂f x` has `‖u‖ ≤ (M - f x) / δ` (no convexity needed); `∂f x` is nonempty if
  moreover `f` is convex and `f x > ⊥` (complete `H`); in particular at points of `dom f` where `f` is
  continuous, and in finite dimension at interior points of `dom f` where `f x > ⊥`
- [x] continuity of convex functions: bounded above near `x` and `f x > ⊥` imply continuous at `x`; a convex
  function that is `⊥` somewhere is `⊥` on the interior of its domain; in finite dimension continuity on the
  interior of the domain
- [x] sum rule (Moreau–Rockafellar) `∂(f + g) x = ∂f x + ∂g x` for convex `f`, `g` with `f` continuous at a point
  `x₀ ∈ dom f ∩ dom g` (equivalently, for convex `f`: bounded above near a point of `dom g`), at every `x`,
  complete `H`; also with `g` continuous, and in finite dimension at a point of `interior (dom f) ∩ dom g`. No
  properness is assumed. The hypothesis `x₀ ∈ dom f` matters: `ContinuousAt` in `EReal` also holds where `f ≡ ⊤` nearby. On
  `ℝ`, `f = ι_{(-∞, 0]}` and `g y = -√y` (`⊤` for `y < 0`) give `∂(f + g) 0 = ℝ` but `∂g 0 = ∅`, although `f` is
  continuous at `1 ∈ dom g`. The optimality condition and `∂(f + ι_C) = ∂f + N_C` are now corollaries.
- [x] chain rule `∂(f ∘ A) x = A† (∂f (A x))` for convex `f` and a bounded linear map `A` between Hilbert spaces,
  if `f` is continuous at a point `A x₀ ∈ dom f`. Proved with the sum rule as one theorem,
  `∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for convex `f`, `g` with `g` continuous at `A x₀ ∈ dom g`, `x₀ ∈ dom f`
  (separation in `K × ℝ`); the sum rule is the case `A = id`, the chain rule the case `f = 0`. Both conditions are
  needed: `A t = (t, 0)`, `f (a, b) = -√b` on `{a ≤ 0, b ≥ 0}` is continuous at `A 1 ∉ dom f` and
  `∂(f ∘ A) 0 = [0, ∞)`, `∂f 0 = ∅`; and the condition must be on `g` in `K`, not on `f` or on `g ∘ A`: `A = 0`,
  `f = 0`, `g t = -√t` give `∂(f + g ∘ A) 0 = {0}`, `∂g 0 = ∅`.
- [x] normal cone of an affine subspace: `N_{A⁻¹{b}} x = (ker A)ᗮ`, `= range A†` in finite dimension. The
  indicator `ι_{Ax=b}` is continuous at no point of `{Ax = b}` unless `A = 0`, so the rules above never give its
  subdifferential; KKT with equality constraints uses this formula.
- [x] chain rule `∂(f ∘ A) x = A† (∂f (A x))` for surjective `A`, any `f`, no qualification and no convexity
  (`u ⊥ ker A`, then the open mapping theorem `ContinuousLinearMap.exists_preimage_norm_le` and Riesz give `w`
  with `A† w = u`); needed in M3 for the prox of `f ∘ L` with `L L† = id`
- [x] scaling `∂(c f) x = c • ∂f x` for `c > 0`, with `(c : EReal) * f y` (there is no `SMul ℝ EReal`), and
  `ConvexFun.const_mul` for `c ≥ 0`; needed in M3 (`prox_{γf}`) and M5 (multiples `λᵢ fᵢ`)
- [x] finite sums `∂ ∑ fᵢ x = ∑ ∂fᵢ x` for convex `fᵢ`, if all but one `fᵢ` are continuous at a common point of
  all domains (in finite dimension: interior to all but one domain), by induction; no properness needed (if some
  `fᵢ` takes the value `⊥`, both sides are empty). The form for KKT: `∂(g + ∑ fᵢ) = ∂g + ∑ ∂fᵢ` with all `fᵢ`
  continuous. With `ConvexFun.add` (one summand never `⊥`), `ConvexFun.sum`, the domain of a sum, continuity of
  `EReal` sums at points where all summands are `< ⊤`, and the easy inclusion `∑ ∂fᵢ x ⊆ ∂(∑ fᵢ) x`
- [x] max formula ([BC, Theorem 17.18]): for convex `f` bounded above near `x`, `f x > ⊥` (complete `H`), some
  `v ∈ ∂f x` has `⟪d, v⟫ ≥ α` iff `f x + t α ≤ f (x + t • d)` for all `t > 0` (equivalently for small `t > 0`),
  stated without directional derivatives; the maximum of `⟪d, ·⟫` on `∂f x` is attained; existence of subgradients
  is the case `d = 0`
- [x] max rule ([BC, Theorem 18.5], of Dubovitskii and Milyutin, which assumes continuity at `x`) for finitely many
  convex functions upper semicontinuous at `x` (complete `H`; needed for inactive and active functions,
  counterexamples in `MaxRule.lean`): `∂(⨆ fᵢ) x` is the closed convex hull of `⋃ ∂fᵢ x` over the active `i`. In
  every Hilbert space the hull is closed (`subdifferential_iSup_eq_convexHull`, M9): each `∂fᵢ x` is bounded, closed
  and convex, hence weakly compact (Banach–Alaoglu through the Riesz isometry, `WeakConvergence.lean`), and the
  convex hull of finitely many compact convex sets is compact in any real topological vector space
  (`isCompact_convexHull_iUnion`)
- [x] constrained optimality `0 ∈ ∂f x + N_C x` for continuous convex `f : H → ℝ`, convex `C`, `x ∈ C`, complete `H`
  (generalizes `math-nonsmooth-optimality`)

## M2. Conjugation
- [x] Fenchel conjugate `f*`, Fenchel–Young inequality `⟪x, u⟫ - f x ≤ f* u`, `f*` convex and lower
  semicontinuous, `f** ≤ f`, all for every `f`; calculus for `f + c`, `f + ⟪a, ·⟫`, `f (· + a)`, `c f` (`c > 0`)
- [x] Fenchel–Moreau: `f** = f` iff `f` is proper, convex, lower semicontinuous (or `f ≡ ±∞`), complete `H`; via
  affine minorants (`exists_affine_minorant_of_lt`); the real valued case; a closed convex set is the intersection
  of the half-spaces `⟪·, u⟫ ≤ σ_C u`
- [x] `u ∈ ∂f x ↔ f* u = ⟪x, u⟫ - f x` (for finite `f x`), `↔ f x + f* u = ⟪x, u⟫` for proper `f`, and
  `u ∈ ∂f x → x ∈ ∂f* u`, for every `f`; the converse wherever `f** x = f x`; `∂f* = (∂f)⁻¹` and `f*` proper for
  proper lsc convex `f`
- [x] `f*` is proper iff `dom f ≠ ∅` and `f` has an affine minorant; weak Fenchel–Rockafellar duality
  `sup_w -f* (A† w) - g* (-w) ≤ inf_x f x + g (A x)` for every `f`, `g`, `A`; `(⨅ fᵢ)* = ⨆ fᵢ*`; support
  functions (convex, lsc, positively homogeneous, `N_C x` through `σ_C`)
- [x] examples: `ι_C* = σ_C` (support function), `‖·‖* = ι_ball`, `(½‖·‖²)* = ½‖·‖²`

Needed first (from the review of M0 and M1): `ConvexFun.iSup` (the epigraph of a supremum is an intersection, so
`f*` is convex), composition with affine maps, the convexity inequality on `dom f`. Fenchel–Young is stated as `↑⟪x, u⟫_ℝ - f x ≤ f* u`.
Mathlib has `ConvexOn.sSup_affine_eq` and `ConvexOn.exists_affine_le_of_lt` (`Mathlib/Analysis/Convex/Approximation.lean`):
a lower semicontinuous convex `φ : E → ℝ` on a closed convex set is the supremum of its continuous affine minorants;
`FenchelMoreau.lean` restates this for `EReal` values with vectors of `H`.

## M3. Proximal operator and Moreau envelope
- [x] existence and uniqueness of `prox_f x` for proper lsc convex `f` (complete `H`), by a minimizing sequence that
  is Cauchy by strong convexity (no weak compactness)
- [x] `p = prox_f x ↔ x - p ∈ ∂f p` (`←` for every `f`, no completeness); `prox_f` is firmly nonexpansive;
  `prox_{ι_C}` is the nearest point of `C`, `x - p ∈ N_C p`; fixed points are minimizers; `prox_{γ f}`
- [x] Moreau envelope: real valued, convex, `C¹` with `∇(e_γ f) = (id - prox_{γf}) / γ`, `γ⁻¹`-Lipschitz; descent
  inequality; same infimum and minimizers as `f`; `(e_γ f)* = f* + γ ‖·‖² / 2`; Moreau's identity
  `e₁ f + e₁ f* = ‖·‖² / 2`; `id - prox f = prox f*` firmly nonexpansive
- [x] Moreau decomposition `x = prox_f x + prox_{f*} x`

Mathlib has the projection onto a complete convex set (`exists_norm_eq_iInf_of_complete_convex`) and its
characterization `norm_eq_iInf_iff_real_inner_le_zero`, which says `x - p ∈ N_K p`
(`Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean`). Needed: `∂f x = {∇f x}` for differentiable convex `f`
(also for M7). `H × ℝ` has no inner product instance; a projection onto an epigraph needs `WithLp 2 (H × ℝ)`.

## M4. Monotone operators
- [x] monotone and maximal monotone set-valued operators `H → Set H`; `∂f` is monotone for every `f`
- [x] resolvent of a monotone operator is firmly nonexpansive, single valued and nonexpansive; the resolvent of `∂f` is
  `prox f`
- [x] `∂f` is maximal monotone for proper lsc convex `f` (Rockafellar), via surjectivity of `id + ∂f` (the existence
  of proximal points) and the easy direction of Minty's theorem
- [x] Minty's theorem (`Minty.lean`, [BC, Theorem 21.1]; Fitzpatrick function [BC, Definition 20.51, Propositions
  20.56, 20.58]; resolvents [BC, Corollary 23.11]): `T` monotone is maximal monotone iff `id + T` is surjective,
  also for `γ T`; via the Fitzpatrick function on `WithLp 2 (H × H)` (convex, lsc, `≥ ⟪x, u⟫` with equality exactly
  on the graph) and its proximal point at `(x, x)`, which is `(J_T x, x - J_T x)`. The resolvent of a maximal
  monotone operator as a function `resolventMap T`, firmly nonexpansive on all of `H`, with
  `resolventMap ∂f = prox f`; the proximal point algorithm for maximal monotone operators converges weakly to a zero
- [x] maximal monotonicity is Mathlib's `Maximal IsMonotoneOp`; closed convex values and a closed graph; inverses,
  nonnegative multiples and sums of monotone operators; the scaled resolvent `J_{γ ∂f} = prox (γ f)`

## M5. Duality and KKT
- [x] Fenchel–Rockafellar duality: weak duality for every `f`, `g`, `A`; strong duality with dual attainment and no
  primal minimizer if `g` is bounded above near `A x₀`, `x₀ ∈ dom f` (`FenchelRockafellar.lean`, via the sandwich
  theorem `exists_affine_sandwich` in `SumRule.lean`); primal–dual and primal optimality conditions; Fenchel duality (`A = id`)
- [x] Lagrangian duality for `min f₀ x` s.t. `gᵢ x ≤ 0`, `A x = b` (Hilbert `H`, finite-dimensional `K`): weak duality
- [x] Slater's condition implies strong duality and existence of a dual solution, without a primal minimizer and
  without continuity of `f₀`, `gᵢ` or completeness (`PolyhedralDuality.lean`): `exists_le_lagrangian_of_le`
  (multipliers `μ ≥ 0`, `ν` with `p ≤ L(·, μ, ν)` for any lower bound `p`), the `EReal` form
  `exists_iInf_lagrangian_eq` (no lower bound needed), `exists_dual_eq_primal` for inequality constraints on a convex
  set (no lower bound on the primal needed); `exists_lagrangeMultipliers_of_le` needs no topology; at a minimizer, a saddle point
  (`isSaddlePointOn_lagrangian`); sensitivity: `-μ ∈ ∂v 0` for the value function `v` of the perturbed problem
  (`exists_neg_mem_subdifferential_valueFunction`, `KKT.lean`)
- [x] KKT conditions: sufficient for any functions (`isMinOn_of_kkt`); necessary under Slater for convex `f₀`, `gᵢ`
  without continuity (`exists_kkt_of_isMinOn`, in `PolyhedralDuality.lean` since 2026-12-01), with an abstract convex
  constraint set (`KKT.lean`, continuous `f₀`), with gradients, and in the matrix form of [BV] on `ℝⁿ` (`exists_kkt_euclidean`); `∂f x = {∇f x}` for
  differentiable convex `f` (`Gradient.lean`); under the refined Slater condition at a minimizer with no continuity of
  `f₀` (`exists_kkt_of_isMinOn_of_affine`, also with `A x = b`: `exists_kkt_of_isMinOn_of_eq_of_affine`)

For Slater-type KKT the interior form of the sum rule suffices: `f₀ + ∑ ι_{fᵢ ≤ 0}` is continuous at a Slater
point, and `ι_{Ax = b}` is the summand without continuity. The refined Slater condition (affine inequality constraints
need only be feasible) needs no relative interior for real valued `f₀`, `gᵢ`. `PolyhedralDuality.lean` ([R, Section 28])
proves it without a primal minimizer: multipliers `μ ≥ 0` for the convex and `λ ≥ 0` for the affine inequalities with
`p ≤ L(·, μ, λ)` (`exists_le_lagrangian_of_le_of_affine`), the zero-gap `EReal` form with dual attainment, a saddle
point and the KKT conditions at a minimizer, also with equality constraints `A x = b` (finite-dimensional `K`). It
needs neither continuity of `f₀`, `gᵢ` nor completeness, and holds for linear functionals on any real vector space
(the `_of_linear` versions): Slater for the convex constraints on the polyhedron (no topology); then, for
`φ = f₀ + ∑ μᵢ gᵢ` and `L y = (ℓ k y)_k`, the partial minimum `ψ t = inf {φ y | L y = t}` on the finite-dimensional
range of `L` is convex and bounded below (a midpoint argument), hence continuous, and the separation of its strict
epigraph from the polyhedron is not vertical; the nonhomogeneous Farkas lemma (from closedness of finitely generated
cones, also without completeness and as an iff) gives the multipliers. With no affine inequalities this is Slater
duality without continuity. ReasBook proves [R, Theorem 28.2] on `Fin n → ℝ` via the perturbation function and
relative interiors; nothing was adapted.

Strong Fenchel–Rockafellar duality without attainment of the primal infimum comes from the sandwich theorem
(`exists_affine_sandwich`, from which the sum rule is derived); the qualification is the continuity form only.
Open, not needed for M6 and M7: the relative-interior qualification of [R, Section 31] and the strong relative interior
of [BC]; the exact formulas `(f ∘ A)* u = min {f* w | A† w = u}` and `(f + g)* = f* □ g*` under continuity (short
corollaries of strong duality).

Useful: for `x ∈ C` the normal cone is an inner dual cone, `N_C x = ProperCone.innerDual ({x} - C)`
(`Mathlib/Analysis/Convex/Cone/InnerDual.lean`), which connects it to Mathlib's cone duality and Farkas lemmas.

## M6. Linear programming
- [x] strong duality for linear programs (standard form, matrices), with attainment on both sides and no Slater
  condition, and the full duality theorem (all feasibility cases, `sInf = sSup`, the dual of the dual, the inequality
  form): Carathéodory's theorem for cones (`exists_linearIndepOn_of_mem_finiteCone`, [R, Corollary 17.1.2]),
  finitely generated cones are closed (`isClosed_finiteCone`, in any Hausdorff real TVS; since M20
  from the theorem of Minkowski and Weyl), Farkas' lemma for cones (locally convex spaces) and matrices with variants, the bridge to Mathlib's
  `PointedCone.FG` and `ProperCone`, weak duality, existence of a primal solution
- [x] complementary slackness, and the duality gap `∑ (c j - (yᵀ A) j) x j`

## M7. Algorithms
- [x] gradient descent for `L`-smooth convex `f`: `f xₖ - f* ≤ L ‖x₀ - x*‖² / (2k)`, with the descent lemma
- [x] subgradient method with diminishing and constant step sizes (best iterate)
- [x] proximal gradient (ISTA), `O(1/k)`, from the fundamental inequality of the step; the proximal point method,
  `O(1/k)` in the values; gradient descent and the proximal point method as special cases
- [x] FISTA: `F x_{N+1} - F x⋆ ≤ L ‖x₀ - x⋆‖² / (2 t_N²)` for any momentum sequence with
  `t (k + 1)² - t (k + 1) ≤ t k²` (`fista_rate`), hence `O(1/k²)` for the Beck–Teboulle sequence
  (`fista_rate_beckTeboulle`) and for `t k = (k + a) / a`, `a ≥ 2` (`fista_rate_of_linear`,
  `a² L ‖x₀ - x⋆‖² / (2 (N + a)²)`), from the Lyapunov lemmas `fista_lyapunov_succ_le`, `fista_lyapunov_le`
- [x] sufficient decrease and Fejér monotonicity of the proximal gradient step; linear convergence of the iterates for
  strongly convex `f` (`ista_norm_sub_sq_le_of_strongConvexOn`, factor `1 - γ μ`); ISTA with any step `γ ≤ 1 / L` and for real-valued `g`

- [x] weak convergence in Hilbert spaces (`WeakConvergence.lean`, Mathlib's `WeakSpace`): bounded sequences have
  weakly convergent subsequences, convex lsc `f : H → EReal` are weakly lsc, Opial's lemma; Fejér monotone
  sequences, the demiclosedness principle and the Krasnosel'skiĭ–Mann theorem (`Fejer.lean`;
  [BC, Lemma 2.47, Theorems 4.27, 5.5 and 5.15]), relaxed for averaged maps ([BC, Proposition 5.16]); averaged and
  firmly nonexpansive maps as predicates (`Averaged.lean`)
- [x] Baillon–Haddad: `∇f` of a convex `L`-smooth `f` is `1/L`-cocoercive, and conversely (`Cocoercive.lean`); gradient
  descent with steps `γ ∈ (0, 2 / L)`, `f (x (N + 1)) - f x⋆ ≤ ‖x₀ - x⋆‖² / (γ (1 - γ L / 2) (N + 1))`; the
  forward–backward step with `γ ∈ (0, 2 / L)` is averaged, its fixed points are the minimizers of `f + g`
- [x] convergence of the iterates (`IterateConvergence.lean`): the proximal point method, the proximal gradient method
  with `γ ∈ (0, 2 / L)` (ISTA in particular) and gradient descent with `γ ∈ (0, 2 / L)` converge weakly to a
  minimizer, in norm in finite dimension, all through the Picard iteration of a nonexpansive map

- [x] convergence of the iterates of FISTA (`FistaConvergence.lean`): for momentum weights with `t k ≥ 1`,
  `t (k + 1)² - t (k + 1) ≤ t k²` and `t k → ∞` (no `t 0 = 1` or `y 0 = x 0` needed), both `x k` and `y k` converge
  weakly to a minimizer of `f + g`, in norm in finite dimension; this covers the Beck–Teboulle momentum and
  `t k = (k + a) / a` for every `a ≥ 2`, the critical case `a = 2` included. FISTA is not Fejér monotone, so the
  argument of `IterateConvergence.lean` does not apply; for the Beck–Teboulle momentum this was an open problem until
  October 2025 (U. Jang, E. K. Ryu, arXiv 2510.23513; R. I. Boţ, J. Fadili, D.-K. Nguyen, arXiv 2510.22715). The
  theorem is a mild generalization of Theorem 6.1 of Bauschke and Moursi's self-contained Hilbert-space account (arXiv
  2601.15398), whose proof it follows; they assume `t k ≥ (k + 2) / 2`, which excludes `a > 2`, the case of Chambolle
  and Dossal (JOTA 166, 2015), here reproved by the same argument. Steps: the Lyapunov energy bounds the iterates,
  weak cluster points are minimizers, the inner products `⟪x k, z₁ - z₂⟫` converge by an averaging lemma, and Salzo's
  form of Opial's lemma (arXiv 2511.12665, now in `WeakConvergence.lean`, from which Opial's lemma is derived)
  concludes.

## M8. Further topics
- [x] Ekeland's variational principle (complete metric spaces; `Ekeland.lean`), with Caristi's fixed point theorem and
  approximate critical points of differentiable functions bounded below
- [x] Clarke generalized gradient for locally Lipschitz functions (`Clarke.lean`, with `f°` in `ClarkeDeriv.lean`; since
  2026-12-01 derived from `ClarkeBanach.lean`), in real inner product spaces instead of `ℝⁿ`: finiteness, sublinearity, the max formula, Fermat's rule, scaling, strictly differentiable and convex `f`,
  the sum rule (via the convex sum rule for `f° + g°`), Lebourg's mean value theorem, the chain rule with a strictly
  differentiable inner map, upper semicontinuity of `f°` and the closed graph of `∂_C f`
- [x] Clarke regularity and calculus (`ClarkeRegular.lean` in normed spaces; the subdifferential equality rules and the
  max rule in `Clarke.lean` and `ClarkeBanach.lean`): `ClarkeRegularAt` (the one-sided directional derivative
  exists and equals `f°`), for convex, strictly differentiable and `C¹` functions, nonnegative multiples, finite sums
  and maxima; equality in the sum rule for regular functions; the max rule `∂_C (max Fᵢ) x ⊆ co ⋃ active ∂_C Fᵢ x`
  (closed convex hull in Hilbert space, convex hull in finite dimension) with equality for regular `Fᵢ`
- [x] **Clarke's theorem on limits of gradients** (`ClarkeGradientLimits.lean`, finite dimension):
  `∂_C f x = convexHull {lim ∇f (x k) : x k → x, x k ∉ S, f differentiable at x k}` for every null set `S`, via
  Rademacher's theorem, Tonelli along lines parallel to `v` and absolute continuity of `f` on segments.
  Also `f°(x; v) = limsup ⟪∇f y, v⟫` over differentiability points `y → x` outside `S`
  (`clarkeDeriv_eq_limsup_inner_gradient`); the max rule holds with the convex hull in every Hilbert space.
- [x] equality in the chain rule (`Clarke.lean`, `ClarkeBanach.lean`): `∂_C (f ∘ G) x = G'(x)† ∂_C f (G x)` for `G`
  strictly differentiable and `f` regular (then `f ∘ G` is regular), or `-f` regular, or `f` convex, or `G'(x)`
  surjective (no regularity, via the open mapping property of `G`)
- [x] Clarke's generalized gradient in normed spaces (`ClarkeBanach.lean`): `clarkeSubdifferentialDual f x` in the
  dual, nonempty, convex, weak-* compact and bounded by the Lipschitz constant, the max formula, Fermat's rule,
  scaling, differentiable, `C¹` and convex `f`, the sum, finite-sum and chain rules (inclusion, and equality under regularity or
  surjectivity) from one Hahn–Banach argument on `range A`, Lebourg's mean value theorem, the closed graph in
  `E × WeakDual ℝ E`, the `⊇` half of the max rule for regular functions (the bridge to the Hilbert-space version
  through the Riesz map is in `Clarke.lean`); equality in the dual chain
  rule also for regular `-f` and for convex `f`. Open: convexity only near `x` (instead of on `univ`) in the convex
  cases of the Clarke theorems
- [x] ε-subdifferentials ([R, Section 23]; they are not in [BC]) and the Brøndsted–Rockafellar theorem
  (`EpsSubdifferential.lean`, [BC, Theorem 16.58]; density of `dom ∂f`, [BC, Corollary 16.39]): `∂_ε f x` closed and
  convex, its conjugate characterization `f x + f* u ≤ ⟪x, u⟫ + ε`, nonempty on `dom f` for `ε > 0` for lsc convex
  `f`; Brøndsted–Rockafellar via Ekeland and the sum rule (`‖x - x₀‖ ≤ ε / μ`, `‖u - u₀‖ ≤ μ`), hence `dom ∂f` is
  dense in `dom f` and the range of `∂f` is dense in `dom f*`
- [x] fixed points: Brouwer (`Brouwer.lean`, an analytic proof with Milnor's volume polynomial instead of Sperner's lemma:
  Mathlib's change of variables formula makes it shorter, about 550 lines), the no-retraction theorem, Kakutani for
  closed-graph correspondences (then `Kakutani.lean`, now `KakutaniFanGlicksberg.lean`), Nash equilibria of finite games in mixed strategies (`Nash.lean`).
- [x] Tychonoff's fixed point theorem in Hausdorff locally convex spaces (`Tychonoff.lean`, also in the Granas–Dugundji
  form) and the **Kakutani–Fan–Glicksberg theorem** (`KakutaniFanGlicksberg.lean`, closed graph or upper
  hemicontinuous with closed values, nonempty convex values, on a compact convex set of a locally convex space; no
  Hausdorff assumption needed), with Kakutani's theorem in normed spaces as a corollary and, in complete spaces, the
  form for closed convex domains and compact range (Bohnenblust–Karlin in Banach spaces); both through one
  approximation lemma with gauges of convex neighbourhoods. `Hemicontinuity.lean` (formerly `Kakutani.lean`) keeps
  the closed-graph criteria
- [x] **Himmelberg's fixed point theorem** (`KakutaniFanGlicksberg.lean`): a correspondence on a convex (not necessarily
  closed) set `C` of a locally convex space, with nonempty convex values in a compact `L ⊆ C`, and closed graph
  relative to `C` (or upper hemicontinuous with closed values), has a fixed point; no completeness and no Hausdorff
  assumption. The compact Kakutani–Fan–Glicksberg theorem and the form for closed convex domains with compact range
  (Bohnenblust–Karlin, now
  `exists_mem_self_of_isClosed_graph_of_isClosed_of_isCompact_of_locallyConvexSpace`, without completeness, also
  for upper hemicontinuous correspondences) are corollaries; since 2026-12-01 the values and the graph need be closed
  only relative to `C` and `C × C`
- [x] the **hairy ball theorem** (`HairyBall.lean`): on an even-dimensional sphere (the unit sphere of a space of odd
  dimension) every continuous tangent field vanishes somewhere, and every continuous map `g` of the sphere has a point
  with `g x = c x`, in particular a fixed or an antipodal point; Milnor's analytic proof, sharing the volume
  polynomial and the change of variables step with `Brouwer.lean`, a smooth approximation from Mathlib's partitions
  of unity, and the root `i` of `(1 + X²)ⁿ` with odd `n`
- [x] Poincaré–Miranda (`PoincareMiranda.lean`, on boxes in `ι → ℝ` and `EuclideanSpace ℝ ι`, also with signs chosen per
  coordinate as in Miranda's existence test of interval methods), the KKM lemma in any real topological vector space
  and Ky Fan's infinite version for KKM maps (`IsKKMMap`, `KKM.lean`), and Schauder's fixed point theorem in real normed
  spaces, also in the Granas–Dugundji form (`C` convex, `f` maps `C` into a compact `L ⊆ C`, no completeness) and, in
  Banach spaces, for closed convex `C` with a totally bounded image (`Schauder.lean`); all from Brouwer through the
  probability simplex (`Simplex.lean`) and one Schauder projection lemma

## M9. Open items of M1–M8

The open items listed under M1–M8, finished before the paper, in this order:
- [x] iterate convergence (M7): Fejér monotonicity, Opial, Krasnosel'skiĭ–Mann
- [x] Baillon–Haddad and steps in `(0, 2 / L)` (M7)
- [x] the converse of Minty's theorem (M4), via the Fitzpatrick function
- [x] ε-subdifferentials and Brøndsted–Rockafellar (M8)
- [x] KKT with affine constraints without a primal minimizer (M5)
- [x] Clarke: regular functions, equality in the sum rule, the max rule, limits of gradients (M8)
- [x] the max rule in infinite dimension: the convex hull of the subdifferentials is closed (M1)
- [x] fixed points: Poincaré–Miranda, KKM (and Ky Fan's infinite version), Schauder (M8)
- [x] fixed points: Kakutani–Fan–Glicksberg (with Tychonoff), the hairy ball theorem (M8)
- [~] Newton-type methods and global optimization: moved to M10
- [x] convergence of the iterates of FISTA (M7), including the critical case

## M10. Newton-type methods and global optimization

Newton-type methods for zeros and minimizers, interval methods and branch and bound from global optimization, with the
Kantorovich theorem first.
- [x] the **Kantorovich theorem** for Newton's method (`Kantorovich.lean`), for `F : E → G` between Banach spaces with
  `F'` given within a set `D`: in the affine covariant form of Deuflhard (`‖F'(x₀)⁻¹ (F' x - F' y)‖ ≤ ω ‖x - y‖`,
  `h = ω η ≤ 1/2`) and the classical form (`h = β L η ≤ 1/2`), the Newton iterates are defined, stay in the ball of
  radius `t* = 2η / (1 + √(1 - 2h))`, converge to a zero `x*`, with the majorant bounds `‖x* - x k‖ ≤ t* - t k`, the
  error bound `‖x* - x k‖ ≤ 2 (2h)^(2^k - 1) η / 2^k` (quadratic for `h < 1/2`), and uniqueness in
  `closedBall x₀ t* ∪ ball x₀ t**` (the closed ball of radius `t**` fails for `h < 1/2`); the Banach perturbation
  lemma; local quadratic convergence near a regular zero (`ω ρ < 2/3`, the Traub–Woźniakowski radius) and uniqueness
  of a regular zero for `ω ρ < 2`; for minimization (`F = ∇f`), the limit is a strict local minimizer if the Hessian
  at `x₀` is `⪰ μ` and `L η < μ / 2` (`newton_kantorovich_eventually_lt`, with a second-order sufficient condition; `newton_kantorovich_isLocalMin` for
  `IsLocalMin`; invertibility of the Hessian follows from `⪰ μ` by Lax–Milgram)
- [x] **interval Newton and Krawczyk** on boxes (`IntervalNewton.lean`): for a set of matrices that encloses the slopes
  of `f` (from entrywise Jacobian bounds by the mean value theorem), the Krawczyk test `K(X) ⊆ X` gives a zero (Brouwer
  on the box), and `K(X) ⊆ int X` gives invertibility of `Y` and of every enclosed matrix and a unique zero; interval
  Newton: every zero lies in `N(X)`, the exclusion test `N(X) ∩ X = ∅`, the existence test `N(X) ⊆ X` for a compact
  convex enclosure (via Kakutani; convexity is necessary when only slopes at `x₀` are enclosed, counterexample in the
  docstring), uniqueness, the nested
  iteration keeps every zero, and `diam X (k + 1) ≤ 2 β L (diam X k)²` if `‖(A - B) v‖ ≤ L diam X k ‖v‖` on the enclosures,
  so `diam X k ≤ q^(2^k - 1) diam X 0` with `q = 2 β L diam X 0` (`intervalNewton_diam_le_pow`, quadratic convergence
  of the boxes);
  applied to the gradient: exclusion and localization of local minimizers in a box. Miranda's test is
  `PoincareMiranda.lean`. The operators are the exact ranges and solution sets, so a test with an interval enclosure
  follows by inclusion; the convergence theorem covers the idealized method (the exact solution set or its interval
  hull, `diam_Icc_sInf_sSup`), not computed enclosures that overestimate it; slope enclosures come from entrywise
  Jacobian bounds or from any compact convex set of Jacobians; interval arithmetic itself is in M11
- [x] **cubic regularization of Newton's method** (`CubicNewton.lean`, Nesterov–Polyak 2006): for `f` whose Hessian
  is `L`-Lipschitz on a set `F` whose interior contains the level set of `x 0` (so `x⁴` and `exp` are covered; the
  steps stay in `F` by Nesterov–Polyak's first-exit argument), the Taylor bounds, the characterization of the global minimizers of the cubic model (the
  stationarity and the second-order condition `A + M/2 ‖h‖ ⪰ 0`, and their existence in finite dimension); for every
  step satisfying them and `M ≥ L`: decrease by `M/12 ‖h‖³`, `‖∇f‖ ≤ (L + M)/2 ‖h‖²`, the Hessian bound
  `⪰ -(2L + M)/2 ‖h‖`; for `f` bounded below along the iterates `∑ ‖h k‖³ < ∞`, gradients tend to `0`, the rate
  `O(N^(-2/3))` for the gradient with the matching Hessian bound at the same iterate, and every cluster point is
  second-order stationary; for convex (or star-convex) `f` the rate `9 (L + M) D³ / (2 (k + 5)²)` at
  `x (k + 1)`, one index better than [Nesterov, (4.1.26)] and without its hypothesis `f x₀ - f* ≤ 3c`. Not done: local
  quadratic convergence, the line search for `M`
- [x] **convergence of branch and bound** for global minimization (`BranchAndBound.lean`, namespace `BranchAndBound`,
  Horst–Tuy, Chapter IV): a run (`IsRun`) is a sequence of finite partitions of a finitely branching tree of sets with
  best-first selection (a special case of bound-improving selection), a known feasible point in every selected piece,
  and a deletion rule that never loses a better point; its invariants are proved, and best-first runs exist, also with
  deletion by bound and by infeasibility. For an exhaustive subdivision and consistent lower bounds the bounds and the
  incumbent converge to the infimum of `f` on `D` (no minimizer needed), cluster points of the evaluated points are
  global minimizers, and the stopping test `incumbent - bound ≤ ε` is sound; with Horst–Tuy's consistency along the
  nested sequences of the run (`IsConsistentRun`) the same holds without exhaustiveness. The Lipschitz method on a box
  with longest-edge bisection ([HT, Chapter XI]) satisfies all hypotheses and reaches `ε`-optimality within
  `max 1 ((K ‖b - a‖ / ε)ⁿ)` steps; inclusion functions give consistent bounds (interval branch and bound). Not done:
  deletion with the interval Newton exclusion test (it excludes only interior local minimizers)

Further open items: Himmelberg's form of Kakutani–Fan–Glicksberg (done); an equality chain
rule for Clarke gradients under regularity (done); Clarke's generalized gradient in Banach spaces (done); the [BC]
citations checked against the book (done on 2026-11-30); the paper.

## M11. Interval and ball arithmetic

Interval arithmetic itself and ball (midpoint–radius) arithmetic, which fit the interval methods of M10 and say
something about verified global optimization.
- [x] **interval arithmetic** (`IntervalArithmetic.lean`, on Mathlib's `NonemptyInterval ℝ`): operations `+`, `-`,
  `*`, inverse, `exp`, `log`, `sqrt`, powers with the inclusion property, exactness, isotonicity and the least-interval
  characterization; boxes; arithmetic expressions (with `+`, `*`, … notation) with their natural interval extension and
  **Moore's fundamental theorem** (the range lies in the interval evaluation, [Neumaier, Theorem 1.4.1]), isotonicity,
  the dependency problem, Moore's single-use theorem (exact range), outward rounding (the rounded results are the
  intervals containing the natural extension); **convergence** of the natural extension in width for every expression
  defined on the box (`√` contributes `√(width)`) and **linear convergence** for `sqrt` arguments away from `0`
  (Neumaier's "Lipschitz at `x°`"; the condition cannot be dropped, `√x` on `[0, 1]`); the **mean value form** encloses
  the range, with an enclosure of `f(c)`, the a posteriori overestimation bound `∑ length(Gᵢ) |Xᵢ - cᵢ|` and
  overestimation `n L w²` (Krawczyk–Nickel, quadratic); interval branch and bound (Moore–Skelboe) with the natural
  extension (no condition on square roots) or the mean value form (with derivative enclosures of length `O(w)` or only
  bounded) converges, via `BranchAndBound.lean`; Mathlib's `inclusion` tactic: its `+`, `-` are exact and its `*` an
  outward rounding of the exact product on finite intervals with endpoints in any ordered type mapped into `ℝ`. The
  bridge for its `exp`, `log`, `√`, inverse, natural powers, `roundOut` and rational constants is in
  `IntervalDyadic.lean`
- [x] **interval differentiation** (`IntervalDerivative.lean`): symbolic partial derivatives `ArithExpr.pderiv` (no
  simplification, so a defined enclosure certifies smoothness on the box) with `HasFDerivAt`/`ContDiffAt`
  correctness; derivative enclosures by Moore's theorem, also with outward rounding, converging linearly with no
  condition on square roots; the mean value form with computed derivatives encloses the range and converges
  quadratically, and interval branch and bound with it converges; slope enclosures of systems `F : ι → ArithExpr ι`
  from the interval Jacobian, hence the interval Krawczyk test with automatically computed slopes and an enclosure
  `Fx₀` of `F(x₀)` (`existsUnique_eq_zero_of_intervalKrawczyk_pderiv`, needing only `x₀ ∈ X` and the computed
  inclusions); the interval Newton test with these slopes (`existsUnique_eq_zero_of_intervalNewton_subset_pderiv`)
  still assumes the interval matrix regular and the exact Newton set included (`IsSmoothAt` is a sufficient syntactic
  condition, not equivalent to smoothness). The
  symbolic form was chosen over interval dual numbers because the derivative is again an `ArithExpr`, so the whole
  theory applies unchanged; the intervals are those of forward-mode automatic differentiation (Rall; Neumaier,
  Section 2.2). The Hansen–Sengupta operator (`HansenSengupta.lean`), one interval Gauss–Seidel sweep with enclosures
  `G ∋ Y A` and `b ∋ Y f(x₀)`: every zero lies in it, an empty result excludes zeros ([Neumaier, Theorem 5.1.8 (i),
  (ii)]), and if `X' ⊂ int X` (rows without repetition) every matrix of `G` is invertible and the zero is unique
  ([Neumaier, Theorem 5.1.8 (iii)], Moore–Qi; `existsUnique_eq_zero_of_hansenSengupta`, `_pderiv`), so the test
  certifies regularity itself; with slopes at `x₀` only, a zero in `X'` ([Neumaier, Corollary 5.4.3 (iii)];
  `exists_eq_zero_of_hansenSengupta`). Rows with `0 ∈ Gᵢᵢ` are skipped, intersections are Mathlib's `Interval ℝ`
  `⊓`. The dyadic operator `RatArithExpr.hansenSenguptaBox` (intersecting sweep) gives exclusion
  (`exists_ne_zero_of_hansenSenguptaBox_eq_none`), enclosure (`mem_hansenSenguptaBox_of_eq_zero`,
  `mem_Icc_of_hansenSenguptaEnclosureTest`) and the test `hansenSenguptaTest`, proved through the real theorem. Not
  done: genuine slope arithmetic, second derivatives, the H-matrix conclusion, extended division for `0 ∈ Gᵢᵢ`,
  iterated sweeps, Hansen–Sengupta pruning in branch and bound
- [x] **ball arithmetic** (`BallArithmetic.lean`): balls (center, radius) in normed rings with van der Hoeven's ball
  order (a partial order in normed groups); `+`, `-`, scalars, `*`, powers, Horner's scheme for polynomials and the
  inverse (Neumann series) with the inclusion property and isotonicity; rounding as any enlargement; balls in `ℝ` are
  intervals (an order isomorphism `Ball ℝ ≃o NonemptyInterval ℝ` that carries ball addition and negation to the
  interval operations), and the ball product overestimates the interval product by at most `3/2` (Rump); an
  `Inclusion.ToSet` instance for Mathlib's `inclusion` tactic
- [x] **the radii polynomial theorem** (`RadiiPolynomial.lean`; a norm form of [DLM2007, Theorem 2.1], as in van den
  Berg–Lessard), over real and complex Banach spaces (`RCLike 𝕜`): for `F` with an injective approximate inverse `A`,
  `‖A F x̄‖ ≤ Y`, `‖1 - A F' x‖ ≤ Z` on the whole ball and `Y + Z r ≤ r`, a unique zero in the ball (Banach's fixed
  point theorem for `x - A F x`); the forms with `Z₀ + Z₁ r`, with a Lipschitz derivative (`Y + Z₀ r + Z₂ r²/2 ≤ r`)
  and an explicit radius, with an existence radius `r` and a uniqueness radius `R ≥ r`
  (`exists_eq_zero_of_radii_polynomial_lipschitz_of_le`: `Y + Z₀ r + Z₂ r²/2 ≤ r`, `Z₀ + Z₂ R < 1`), in finite
  dimension and for scalar `f : 𝕜 → 𝕜` (`existsUnique_eq_zero_of_radii_polynomial_deriv`,
  `exists_eq_zero_of_radii_polynomial_lipschitz_of_le_deriv`; discs for `𝕜 = ℂ`; the form on `ℝ` with an interval,
  `existsUnique_eq_zero_of_radii_polynomial_real`, is now a corollary); Kantorovich's radius as the root of a radii
  polynomial and the simplified Newton method from a Lipschitz bound of `F'` at `x₀` only, with uniqueness in
  `closedBall x₀ t⋆`; a ball Krawczyk test
- [x] **computer-assisted existence proofs checked by Lean** (`ComputerAssistedProofs.lean`): `x = exp (-x)` has
  exactly one solution in `0.5671432904 ± 10⁻¹⁰`, with the bounds computed by Mathlib's `dyadic_interval` tactic in
  the kernel (no extra axioms); `x² = 2` near `1.41421356`, also with the derivative bound computed in ball arithmetic;
  the intersection of the circle `x² + y² = 4` and the hyperbola `x y = 1` near `(1.93185165, 0.51763809)`. Complex and
  matrix examples by the dyadic Krawczyk test, with reusable bridges from a unique zero of a real system in a box
  (`RatArithExpr.HasUniqueZero`, the conclusion of the Krawczyk and Hansen–Sengupta tests): a zero of `f : ℂ → ℂ` in a
  rectangle `[a, b] ×ℂ [c, d]` from the system of real and imaginary parts
  (`RatArithExpr.existsUnique_eq_zero_complex_of_hasUniqueZero`; `z³ - 2z + 2` near `0.88465 + 0.58974 i` within
  `10⁻¹⁴`); eigenpairs `A *ᵥ v = λ • v`, `v 0 = 1` (`RatArithExpr.eigenSystem`,
  `existsUnique_eigenpair_of_hasUniqueZero`, [Rump, Section 13.4]; the eigenpair `(3 + √3, (1, 1 + √3, 2 + √3))` of a
  3×3 matrix); matrix square roots `X * X = A` (`RatArithExpr.mulSelfSystem`,
  `existsUnique_mul_self_eq_of_hasUniqueZero`; the principal root of `[[4, 1], [2, 3]]`). Kernel times 0.11 s, 0.15 s
  and 0.34 s. Not done: an `inclusion` extension for dyadic balls, automatic real/imaginary splitting of complex
  expressions
- [x] **complex roots of polynomials in discs** (`ComplexRoots.lean`, 2026-12-01): the radii polynomial theorem over
  `ℂ` for polynomials with Gaussian rational coefficients (Mathlib's `QuadraticAlgebra ℚ (-1) 0` as `GaussRat`,
  coefficient lists as Mathlib's `Polynomial.ofCoeffList`). The test `GaussRat.rootDiscTest p z₀ a r R` computes the
  Taylor coefficients `bⱼ` at `z₀` (`CoeffList.taylor`, proved equal to `Polynomial.taylor`), `Z₀ ≥ ‖1 - a b₁‖` and
  `Z₂ = normBound a · ∑_{j ≥ 2} j ‖bⱼ‖ R^{j-2}` with sqrt-free modulus bounds (`GaussRat.normBound w ≥ ‖w‖`, one
  Newton step for the square root), checks `‖a b₀‖² ≤ (r - Z₀ r - Z₂ r²/2)²` exactly and `Z₀ + Z₂ R < 1`, in exact
  rational arithmetic; soundness (`GaussRat.exists_eval_eq_zero_of_rootDiscTest`): a simple root in `closedBall z₀ r`,
  the only root in `closedBall z₀ R`. The test for all roots (`GaussRat.rootsTest`,
  `GaussRat.exists_roots_eq_of_rootsTest`): `n` disjoint discs, each with a root, for a polynomial of degree at most
  `n` (trailing zero coefficients removed by `CoeffList.trim`), give all roots with multiplicity (`Polynomial.roots`),
  each simple; the forms `…_of_toPoly_eq` state the results for the user's `P : ℂ[X]` with `toPoly p = P`. Examples
  (`ComputerAssistedProofs.lean`): the root of `z³ - 2z + 2` within `10⁻¹⁷`, unique within `0.4` (kernel 0.03 s; the
  rectangle test with half-side `10⁻¹⁷` needs precision `2⁻⁸⁰` and 0.1 s and proves uniqueness only in the square),
  all five roots of `z⁵ - z - 1` within `10⁻¹⁶`, all simple (0.3 s), both square roots of `i` (0.03 s); the kernel's
  peak memory stays about 0.1 GB above the imports. Not done: systems in `ℂⁿ` (the theorem covers them; a test would
  need complex matrix norms), analytic functions other than polynomials, multiple roots and clusters (Rouché-type
  tests; Neumaier's criterion for `k` roots of an analytic function in a disc and the method of Rump and Oishi, [Rump,
  Section 13.3]), automatic computation of the centers and approximate inverses in Lean
- [x] **links between the interval models** (from the review of M11): balls in `ℝ` and intervals
  (`Ball.orderIsoInterval`); the Krawczyk operator in interval arithmetic (`intervalKrawczyk`, with an interval matrix,
  an interval enclosure `Fx₀` of `f x₀`, and interval sums and products) encloses `krawczyk f 𝒜 Y x₀ (box X)`, and the Krawczyk test holds with it
  (`existsUnique_eq_zero_of_intervalKrawczyk`, `RadiiPolynomial.lean`). Slope enclosures from interval
  differentiation (`isSlopeEnclosure_of_isRoundedEval_pderiv`, `IntervalDerivative.lean`) and the Krawczyk and
  interval Newton tests with them. A computable dyadic evaluator of expressions with rational
  constants (`RatArithExpr.dyadicEval`, `IntervalDyadic.lean`) whose results satisfy `IsRoundedEval`
  (`isRoundedEval_dyadicEval`), and the dyadic Krawczyk test `krawczykTest` with
  `existsUnique_eq_zero_of_krawczykTest`, run by `decide +kernel` (`x = exp(-x)` within `10⁻¹⁵`, `x log x = 1`, circle
  ∩ hyperbola within `10⁻¹³`, each under 0.1 s; the complex and matrix examples take up to 0.35 s). A dyadic
  Hansen–Sengupta test (`existsUnique_eq_zero_of_hansenSenguptaTest`; circle ∩ hyperbola on a box of half-widths
  `1/2 × 1/20`, where the Krawczyk test fails, in about 0.09 s, and the enclosure `[1.9246, 1.9391] × [0.5166, 0.5187]`
  of the solution from the operator, in about 0.07 s). Automatic reification of real expressions: see the
  tactics below
- [x] **dyadic bound tests and branch and bound** (`IntervalBranchAndBound.lean`): bisection of dyadic boxes along a
  widest side (`DyadicInterval.bisect`) and the adaptive bisection test `DyadicInterval.allPieces` (structural
  recursion on a depth bound, evaluated by the kernel, `forall_of_allPieces`); the mean value form computed in dyadic
  arithmetic with the symbolic derivatives (`RatArithExpr.meanValueEval`, `eval_mem_of_meanValueEval`, [Neumaier,
  Theorem 2.3.3]); a box test with the natural extension and, on pieces of width at most `mvfWidth`, the mean value
  form; bound tests for `c ≤ e`, `c < e`, `e ≤ c`, `e < c` (`le_eval_of_lowerBoundTest`, …), an exclusion test for
  systems (`forall_exists_ne_zero_of_exclusionTest`) and a global minimum test (`exists_isMinOn_of_minimumTest`,
  `sInf_mem_Icc_of_minimumTest`: the minimum exists and lies in `[L, U]`; Moore–Kearfott–Cloud, Algorithm 11.1, with
  the incumbent given). Examples in `ComputerAssistedProofs.lean`: the global minimum of the six-hump camel function
  on `[-2, 2] × [-1, 1]` in `[-1.035, -1.03162]` (3.5 s, 201 boxes, by the symmetry `f (-x, -y) = f (x, y)` on half
  the box), `x e⁻ˣ < 0.3679` on `[0, 10]` (2.4 s), `(x - 1)(x - 2)(x - 3)(x - 4) > -1.01` on `[0, 5]` (1 s), no real
  solution of `x² + y² = 1`, `x y = 0.51` (1.2 s). Not done: a best-first search with an incumbent updated in the
  kernel, monotonicity and Newton-based pruning, a verified simplification of the derivative expressions (they are
  evaluated unsimplified), a lighter dyadic interval type for the kernel; continuity from the final pieces instead
  of the natural extension on the whole box (the minimum test needs the latter, which fails for `(x² - x + 1)⁻¹` on
  `[0, 1]`). One-variable forms and default values for `prec`, `depth`, `mvfWidth` are provided by the tactic
  `dyadic_bound` below
- [x] **reification and tactics** (`IntervalTactic.lean`, 2026-12-01): proof-producing reification of real terms
  (rational constants found by `norm_num`, the variables, `+`, `-`, `*`, `/`, `⁻¹`, natural, integer and
  integer-valued real powers, `exp`, `log`, `√`, `|·| = √(·²)`, unfolding of other definitions) into `RatArithExpr`
  with a proof of `e.toArithExpr.eval v = t` (lemmas `RatArithExpr.eval_add_of`, …). The tactic `dyadic_bound` proves
  `∀ x ∈ Icc a b, f x < c` (also `≤`, `>`, `≥`, `≠`, conjunctions and `¬ (f₁ = g₁ ∧ …)`, the latter by the exclusion
  test) for one or several real variables or `x : Fin n → ℝ` (boxes `Icc ![…] ![…]`, `Icc 0 1`, or coordinatewise);
  `dyadic_unique_zero` proves `∃! x ∈ Icc a b, f x = g x` and square systems on boxes in `Fin n → ℝ` (given as
  `x ∈ Icc L H` or coordinatewise) by the Krawczyk test or, if it fails, the Hansen–Sengupta test. The tests run first
  in compiled code in the elaborator: `x₀` by Newton's method and `Y` by inverting the Jacobian in floating point, the
  precision from the box, the width of the mean value form as the cheapest of six, a budget of boxes, and error
  messages with the failing box and, if one is found, a point that refutes the bound; then `decide +kernel`. Options
  `(prec := …) (depth := …) (mvfWidth := …) (maxBoxes := …)`. Seven examples of `ComputerAssistedProofs.lean` now use
  the tactics (statements unchanged; kernel times within about 25 % of the hand-written proofs in both directions:
  `x e⁻ˣ < 0.3679` 3.2 s against 2.9 s, the quartic 0.9 s against 1.2 s, the exclusion 1.6 s against 1.35 s in the
  same run; the Krawczyk examples as fast or faster, without the `simp` translation); tests with error messages in
  `IntervalTacticTests.lean`. New test `RatArithExpr.neTest` for `e ≠ c`. On an empty box `dyadic_bound` proves the
  goal vacuously. Not done: trigonometric functions (no `ArithExpr` constructor), other real powers, open boxes, boxes
  depending on other variables, `∃!` in several separate variables, a tactic for global minima, complex zeros with
  automatic splitting into real and imaginary parts

## M12. Smoothing and lower complexity bounds

From Nesterov's *Lectures on Convex Optimization* (2nd ed., 2018): the smoothing technique for nonsmooth problems,
and lower complexity bounds, which show what no method can do better.
- [x] **the complexity of global optimization** (`GlobalComplexity.lean`, [Nesterov, Section 1.1.3]): a model of
  deterministic adaptive zero-order methods; the uniform grid method (Theorem 1.1.1, Corollary 1.1.1 in the strict
  form); the resisting-oracle lower bound, sharpened from Nesterov's `⌊L/(2ε)⌋ⁿ` (Theorem 1.1.2) to
  `(⌊L/(2ε)⌋ + 1)ⁿ`; hence the **exact complexity** `(⌊L/(2ε)⌋ + 1)ⁿ` of finding an `ε`-optimal point of an
  `L`-Lipschitz function on `[0, 1]ⁿ` (sup norm, strict goal), for methods answering with a queried point
  (`isLeast_pow_output_eq_query`) and for all deterministic methods when `n ≥ 1` and `ε ≤ L/2`
  (`isLeast_pow_of_two_mul_le`; otherwise no query is needed, `isLeast_ite_pow`). The textbook proof of Theorem 1.1.2
  has two repairable gaps, documented in the file: it counts test points in overlapping closed boxes
  (`exists_forall_norm_sub_gridPoint_two_le`), and the method's answer need not be a test point. For the non-strict
  goal `≤ ε` the complexity is `⌈L/(2ε)⌉ⁿ` (`isLeast_ceil_pow_output_eq_query`, `isLeast_ite_ceil_pow`; the `_mem_Icc`
  variants for methods that answer in the cube; the lower bounds hold for globally Lipschitz `f`; no query if
  `n = 0` or `ε ≥ L/2`), so Corollary 1.1.1 uses one grid point per axis too many when `L/(2ε)` is an integer; this
  was Remark 4.6 of the note `notes/lipschitz-complexity`, where a review found an error in the unformalized case
  `ε = L/2`. Literature (checked against the originals on 2026-11-30): as an optimal worst-case error the value
  is Sukharev 1971 (best-query answers, passive = sequential, the cube in (2.7)) and, for adaptive methods with an
  arbitrary answer, Novak 1988, Proposition 1.3.6, with the same proof idea; the library adds the complexity form for
  the strict goal with all edge cases and the formal proof. Open: the formal comparison with the Lipschitz
  branch-and-bound bound
- [x] **smoothing** (`Smoothing.lean`, `SmoothingComplexity.lean`, [Nesterov, Section 6.1], Nesterov 2005): for
  `f x = sup_{u ∈ Q} ⟪A x, u⟫ - φ u` and a `σ`-strongly convex prox-function `d`, the smoothing `f_μ` is convex and
  differentiable with gradient `A† u_μ x` (the unique maximizer, a proximal point), the gradient is
  `‖A‖² / (μ σ)`-Lipschitz (Theorem 6.1.1), and `f_μ ≤ f ≤ f_μ + μ D` ((6.1.16)); Theorem 6.1.1 needs no bounded `Q` (with
  `0 ≤ d ≤ D` on `Q`, `diam Q ≤ √(8D/σ)`, `diam_le_of_strongConvexOn`), `φ` and `d` need only be lsc on `Q`. The Huber function is the smoothing of the norm (`nesterovSmoothing_closedBall_eq_huber`,
  [Nesterov, (6.1.43)], [Beck, (6.43)]) and its Moreau envelope (`moreauEnvelope_norm`); for `d = ½‖·‖²` the
  smoothing is the Moreau envelope of `f` (`coe_nesterovSmoothing_eq_moreauEnvelope`, [BC, Proposition 14.1]).
  FISTA with the Beck–Teboulle weights has its rate against every point of `dom g`, not only a minimizer
  (`fista_rate_beckTeboulle_of_mem_dom`, from `t (k + 1)² - t (k + 1) = t k²`). So S-FISTA on `f + f_μ + g` gives
  `H (x (N + 1)) - H z ≤ μ D + 2 L̃ ‖x 0 - z‖² / (N + 2)²` for every `z` (`sfista_rate`) and, with `μ` chosen for `N`
  and `‖x 0 - z‖ ≤ R`, the `O(1/N)` bound `2√2 ‖A‖ R √(D/σ) / (N + 2) + 2 L_f R² / (N + 2)²` for all `x (M + 1)`,
  `M ≥ N` (`sfista_complexity`). The rate holds for any smooth approximation in Beck's sense
  (`sfista_rate_of_smoothApprox`, `sfista_complexity_of_smoothApprox`), with the Huber function and the Moreau
  envelope of a Lipschitz function as instances (`sfista_complexity_huber`, `sfista_complexity_moreauEnvelope`).
  [Beck, Theorem 10.57] assumes bounded level sets and compares with a minimizer of the smoothed problem;
  [Nesterov, Theorem 6.1.3] uses another method on a bounded set and bounds the primal–dual gap
- [x] **lower bound for smooth convex optimization** (`SmoothLowerBound.lean`, [Nesterov, Section 2.1.2]): Nesterov's
  worst function `f_k`, written with the difference operator as `f_k x = L/8 (‖D x - e₀‖² - 1)`, its minimizer and
  minimal value ((2.1.17), (2.1.19)), Lemma 2.1.5 and Corollary 2.1.1, and **Theorem 2.1.7** for any `x0` and
  `2k + 1 ≤ n` (`LowerBound.exists_le_sub_of_forall_mem_span`, also for `k = 0`): if the test points satisfy Assumption 2.1.4, then
  `f (x k) - f* ≥ 3 L ‖x0 - x*‖² / (32 (k + 1)²)` for the minimizer `x*` nearest to `x0` and
  `‖x k - z‖² ≥ ‖x0 - z‖² / 8` for every minimizer `z`, and so does every point of `x0 + span` of the first `k`
  gradients (`LowerBound.exists_le_sub_of_mem_span`). Hence FISTA (with `g = 0`) is optimal up
  to the factor `64/3`: on the worst function `3 L R² / (32 (N + 2)²) ≤ f (x (N + 1)) - f* ≤ 2 L R² / (N + 2)²` with
  `R = ‖x0 - x*‖` (`LowerBound.exists_le_sub_le_of_fista`, with `acceleratedGradient_rate`). ReasBook also proves Theorem 2.1.7
  (`Chap02/Theorem_2_8.lean`); nothing was adapted from it

## M13. Coverage of the basic theory and operator splitting

The coverage items of the external review of 2026-11-30 (its section 2.2), added on 2026-12-01.
- [x] subdifferential rules without a qualification condition of the sum rule (`SubdifferentialCalculus.lean`,
  `Subgradient.lean`): `∂(f + c) = ∂f`, the tilt `∂(f + ⟪a, ·⟫) x = ∂f x + a` (every `f`); locality of `∂`
  (`ConvexFun.subdifferential_eq_of_le_of_eventuallyEq`); `N_C x = {0}` at interior points of any `C`
  ([BC, Proposition 6.44 (ii)] for convex `C`); `∂(f + ι_C) x = ∂f x` for convex `f` at `x ∈ int C` (no continuity);
  the max rule for two functions, and `subdifferential_iSup_eq_convexHull` for finitely many, without convexity of the
  inactive functions
- [x] differentiable convex functions (`Gradient.lean`, `SmoothConvex.lean`): the gradient inequality from a
  directional derivative within a convex set (`ConvexOn.add_hasLineDerivWithinAt_le`, containing
  [BC, Proposition 17.6]; `ConvexOn.add_hasLineDerivAt_le` has the name and statement of open Mathlib PR #41494),
  its converse, monotone gradient ⇔ convex, `IsMinOn f C x ↔ -∇f x ∈ N_C x` for `f` convex on `C` (no closedness,
  no qualification; [BC, Proposition 27.8] with a Fréchet in place of a Gâteaux gradient); strong convexity: the
  gradient inequality, strong monotonicity and their converses
- [x] infimal convolution (`InfimalConvolution.lean`, [BC, Definition 12.1]): domain ([BC, Proposition 12.6 (ii)]),
  convexity ([BC, Proposition 12.11]), `ι_C □ ι_D = ι_{C+D}`, `(f □ g)* = f* + g*` ([BC, Proposition 13.24 (i)]),
  `(f + g)* ≤ f* □ g*`; the Moreau envelope as an infimal convolution
- [x] conjugate calculus (`ConjugateCalculus.lean`): `(f (-·))*`, `(f (c • ·))*`, epi-multiplication
  ([BC, Proposition 13.23]); support functions sublinear, `σ_{C+D} = σ_C + σ_D`; `(f + g ∘ A)* u =
  min_w f* (u - A† w) + g* w` with attainment when `g` is convex and bounded above near a point of `A (dom f)`
  ([BC, Theorem 15.27]), with the sum rule `(f + g)* = f* □ g*` (Attouch–Brézis, [BC, Theorem 15.3]) and the
  composition rule `(g ∘ A)* u = min {g* w | A† w = u}` as special cases; no lower semicontinuity needed (the
  forms under `0 ∈ sri (dom g - A (dom f))` for lower semicontinuous `f`, `g` are in `SriQualification.lean`,
  M17-V2)
- [x] prox calculus (`ProxCalculus.lean`): the scaled Moreau decomposition and identity for `γ > 0`
  ([BC, Theorem 14.3], pointwise for every `f`), `prox_{γ f*}` ([BC, Proposition 24.8 (ix)]); translation, tilt,
  constants, linear isometries `H ≃ K`, rescaling and reflection as equalities ([BC, Proposition 24.8]; all but the
  tilt need only proper convex `f`), `prox_{γ e_μ f}` ([BC, Proposition 24.8 (vii)]); `e_γ f x → f x` as `γ ↓ 0`
  ([BC, Proposition 12.33 (ii)]; in general for `f` lsc at `x` with `e_{γ₀} f x > ⊥`, no convexity)
- [x] the Yosida approximation (`Yosida.lean`, [BC, Chapter 23]): resolvent identities ([BC, Propositions 23.20,
  23.31]); `T_γ = γ⁻¹ (id - J_{γT})` is `γ`-cocoercive, `γ⁻¹`-Lipschitz, maximal monotone, has the zeros of `T`,
  `T_{γ+μ} = (T_μ)_γ`; every `γ`-cocoercive `B : H → H` is such a `T_γ` ([BC, Proposition 23.21 (ii)]);
  `(∂f)_γ = ∇ e_γ f`, so `∇ e_γ f` is `γ`-cocoercive; the graph of a maximal monotone operator is
  sequentially closed in strong × weak ([BC, Proposition 20.38 (i)]); its zeros are closed and convex
  ([BC, Proposition 23.39])
- [x] operator splitting (`Splitting.lean`, [BC, Chapters 26 and 28]), with the steps `forwardBackwardStep` and
  `douglasRachfordStep` iterated in Krasnosel'skiĭ–Mann form: forward–backward for maximal monotone `A` plus
  cocoercive `B` (`L ≥ 0`, more general than [BC]'s `β > 0`), relaxed, with `B x k → B x⋆` ([BC, Theorem 26.14
  (i), (ii)]), and the relaxed proximal gradient method ([BC, Corollary 28.9 (i), (ii)], in `IterateConvergence.lean`);
  Douglas–Rachford, relaxed ([BC, Theorem 26.11 (i)–(iv)]: governing, shadow and dual sequences; Lions–Mercier for
  the governing sequence, Svaiter for the shadow sequence), with `B = N_C` for a closed affine subspace `C`
  ([BC, Theorem 26.11 (v)]), and for `min f + g` ([BC, Corollary 28.3 (i)–(iv)], with the dual problem
  `min f* + g* (-·)`); weak closedness of a pair of maximal monotone operators ([BC, Corollary
  26.6], whose printed signs are exchanged)
- [x] Nesterov's accelerated gradient method as FISTA with `g = 0`: the rate and the weak (in finite dimension norm)
  convergence of the iterates; FISTA's steps `x (k + 1) - x k → 0`, `O(1/k)` for the Beck–Teboulle momentum
- [x] strongly convex `f` with `0 ≤ μ ≤ L` and `γ (L + μ) ≤ 2`: the gradient step contracts by `1 - γ μ` (sharper
  than [Nesterov, Theorem 2.1.15], equal at `γ = 2/(L + μ)`), linear convergence of gradient descent and
  forward–backward; Baillon–Haddad from the descent inequality alone
- [x] the nonconvex proximal gradient method: sufficient decrease for every `γ > 0` ([Beck, Lemma 10.4]),
  `min_{k ≤ N} ‖G(x k)‖² = O(1/N)` and `G(x k) → 0` ([Beck, Theorem 10.15])

The items left open here are done in M14: the max rule without convexity of inactive functions, `prox_{γ e_μ f}`,
cocoercive maps as Yosida approximations, [BC, Theorem 26.11 (v)], the dual problem of [BC, Corollary 28.3 (i)]
(see the last item of M14); Tseng, Peaceman–Rachford and ADMM (`TsengPeacemanRachford.lean`, `ADMM.lean`). Open:
[BC, Proposition 23.21 (i)] (cocoercive maps on a subset `D` as Yosida approximations of monotone, not maximal
monotone, operators; the library's Yosida approximation is a function on `H`).

## M14. Remaining basic theory and primal–dual methods

The topics of [BC] the library does not cover yet, and the splitting methods built on M13. Theorem numbers are
added once checked against the book.
- [x] polar sets and cones (`Polar.lean`): the polar cone as a `ProperCone` with bridges to Mathlib's
  `ProperCone.innerDual` and `PointedCone.dual`; the bipolar theorems for cones ([BC, Proposition 6.33,
  Corollary 6.34], via `ProperCone.innerDual_innerDual`) and for sets ([BC, Theorem 7.18, Corollary 7.19]);
  `N_K x = K⊖ ∩ {x}ᗮ` [BC, Example 6.40]; `ι_K* = σ_K = ι_{K⊖}` [BC, Example 13.3]; projections onto cones
  [BC, Proposition 6.28] and Moreau's decomposition [BC, Theorem 6.30] (from the Moreau decomposition
  `prox f + prox f* = id` of `Prox.lean` and `ι_K* = ι_{K⊖}`); the orthant and subspaces. Not done:
  `(K₁ ∩ K₂)⊖ = closure (K₁⊖ + K₂⊖)` [BC, Proposition 6.35], Farkas in the form of [BC, Theorem 6.36], polars under
  linear maps [BC, Proposition 6.37], tangent cones, gauge functions
- [x] sums of maximal monotone operators (`MonotoneSum.lean`): Rockafellar's sum theorem [BC, Corollary 25.4] with
  the special cases of [BC, Corollary 25.5], `A + N_C`, `A +` continuous monotone; the sum rule `∂(f + g) = ∂f + ∂g`
  under `cone (dom ∂f - dom ∂g) = H` and Fermat's rule for `f + g`; 3* monotone operators, Simons' theorem and the
  Brézis–Haraux theorem [BC, Theorems 25.23, 25.24], surjectivity [BC, Corollary 25.27 (i), (ii)]. Proofs by
  Yosida regularization and the uniform boundedness principle, not via Fitzpatrick functions and Attouch–Brézis as
  in [BC]. Not done: [BC, Theorem 25.2] (the form with Fitzpatrick domains), composite sums `A + L* B L`
  [BC, Theorem 25.3, Corollary 25.6], local maximal monotonicity [BC, Section 25.2], parallel sums
  [BC, Section 25.5]. The convenient sum rule [BC, Corollary 16.48 (ii)] (`dom f ∩ int dom g ≠ ∅`, lower
  semicontinuous `g`) is in `SumRule.lean` (last item of M14); [BC, Corollary 16.48 (i)] (`0 ∈ sri (dom f - dom g)`)
  is in `SriQualification.lean` (M17-V2), proved through strong duality, not through `MonotoneSum.lean` (whose sum
  rule needs `cone (dom ∂f - dom ∂g) = H`)
- [x] uniformly and strongly convex functions, uniformly and strongly monotone operators, quasiconvex functions
  (`UniformConvexFun.lean`, `UniformConvexity.lean`): `UniformConvexFun φ f`, `StrongConvexFun m f` for
  `f : E → EReal` ([BC, Definition 10.7], with real upper bounds as for `ConvexFun`; Mathlib's `UniformConvexOn`
  and `StrongConvexOn` for real `f`), exactly one minimizer when bounded below (also used for proximal points);
  [BC, Proposition 10.8]; the subgradient inequality and uniform or strong monotonicity of `∂f` [BC, Proposition
  17.26 (i), Example 22.4 (iii), (iv)]; supercoercivity and exactly one minimizer [BC, Proposition 17.26 (ii), (iii),
  Corollary 11.17]; `IsUniformlyMonotoneOn C φ T`, `IsStronglyMonotone β T` [BC, Definition 22.1], with
  `_singleton_iff` forms, the strongly monotone gradient of a strongly convex `f : H → ℝ`, and uniform monotonicity
  of `∂f` on `C` from uniform convexity of `f + ι_C` (on bounded sets from uniform convexity on balls,
  [BC, Example 22.5]); strongly monotone maximal
  monotone operators are surjective with unique preimages [BC, Proposition 22.11 (ii), Corollary 23.37 (ii)];
  [BC, Theorem 18.15 (i) ⇔ (vii)]: `f*` is `L⁻¹`-strongly convex iff `∇f` is `L`-Lipschitz (and `f*` is
  differentiable at every subgradient of a strongly convex `f`, without lsc); quasiconvexity as
  Mathlib's `QuasiconvexOn` [BC, Definition 10.20, Examples 10.21, 10.23, Propositions 10.24, 10.25]. In
  `Splitting.lean`: forward–backward [BC, Theorem 26.14 (iii)] and Douglas–Rachford [BC, Theorem 26.11 (vi)] with `A`
  or `B` uniformly monotone on bounded sets converge in norm to the unique zero, and for `f + g` [BC, Corollaries
  28.9 (iii), 28.3 (v)]. Not done: the exact modulus [BC, Definition 10.11, Propositions 10.12–10.15],
  [BC, Proposition 10.17, Corollary 10.18], strictly and uniformly quasiconvex functions [BC, Definition 10.27],
  supercoercive moduli [BC, Proposition 22.11 (i), Corollary 23.37 (i)], [BC, Theorem 11.10] for quasiconvex `f`,
  uniform convexity on a nonconvex subset of `dom f` ([BC, (10.3)]; here uniform convexity on `C` is that of
  `f + ι_C`). Mathlib search (2026-12-01, `gh search prs` for "maximal monotone",
  "strongly monotone", "monotone operator", "Fitzpatrick", "strongly convex conjugate", "uniformly convex
  function", "quasiconvex"): no open PR on these topics
- [x] recession cones and recession functions; existence of minimizers without coercivity
  (`Recession.lean`): `rec C` [BC, Definition 6.48] as a convex cone [BC, Proposition 6.49], closed and
  independent of the base point for closed convex `C` [R, Theorems 8.2, 8.3] via Mathlib's `asymptoticCone`,
  `rec C = {0}` iff bounded in finite dimension [BC, Corollary 6.52]; `rec f` [BC, Definition 9.28] with
  `epi (rec f) = rec (epi f)` [BC, Proposition 9.29], [BC, Proposition 9.30] (lsc, limit and supremum of
  difference quotients, `rec f ≥ 0` if `f` is bounded below, for every proper `f`), positive homogeneity
  [BC, Example 10.6], level sets
  [R, Theorem 8.7], `rec f = σ_{dom f*}` [BC, Proposition 13.49]; existence of minimizers in a Hilbert space from a
  bounded sublevel set [BC, Theorem 11.10], and in finite dimension without directions of recession
  [R, Theorems 27.1(d), 27.2] or when every direction of recession is one of constancy [R, Theorem 27.1(b)].
  Not done: `rec C = (bar C)⊖` and the barrier cone [BC, Proposition 6.49(v)], the sequential characterizations
  [BC, Proposition 6.51], sums and compositions [BC, Proposition 9.30(vi), (vii)], `rec f* = σ_{dom f}` for `f`
  that are not lsc [R, Theorem 13.3]
- [x] best approximation (`BestApproximation.lean`): the projection theorem [BC, Theorem 3.16] and the
  properties of projections (in `Prox.lean`); firmly
  quasinonexpansive maps [BC, Definition 4.1] with `Fix T = ⋂ H(x, T x)` [BC, Corollary 4.25]; Haugazeau's
  `Q(x, y, z)` as the projection onto `H(x, y) ∩ H(y, z)` [BC, Definition 29.24, Corollary 29.25]; strong
  convergence to a projection [BC, Proposition 4.21] (with the `limsup`); alternating projections converge
  weakly [BC, Corollary 5.26] (two sets), in norm in finite dimension; odd nonexpansive iterations
  [BC, Theorem 5.14 (ii)] and von Neumann's theorem for two closed subspaces [BC, Corollary 5.30]; Dykstra's
  algorithm for two sets [BC, Theorem 30.7] with [BC, Lemma 30.6] for `m = 0`; Haugazeau's algorithm
  [BC, Theorem 30.8, Corollaries 30.10, 30.15], for one firmly nonexpansive map (resolvents: [BC, Corollary 30.11]).
  Not done: Dykstra for `m` sets [BC, Theorem 30.7], von Neumann–Halperin for `m` closed affine subspaces
  [BC, Corollary 5.30], POCS with `m` sets [BC, Theorem 5.23, Corollary 5.24], [BC, Corollary 30.9]
  (subgradient projectors); the strongly convergent forward–backward method [BC, Corollary 30.12,
  Example 30.13] and most of [BC, Section 30.1] (Halpern-type iterations) were added in M17-F
- [x] Tseng's forward–backward–forward method and the Peaceman–Rachford method (`TsengPeacemanRachford.lean`):
  `tsengStep`; Tseng's method with projection onto a closed convex `C` [BC, Theorem 26.17 (i)–(iii)] (`B` monotone
  on `dom A` and Lipschitz on `C ∪ dom A`, `A + B` maximal monotone; variable steps `γ k ∈ [ε, (1 - ε) / L]` where
  [BC] has a constant step; (iii) under uniform monotonicity of `A + B` on bounded sets), without projection
  [BC, Remark 26.18 (iv)], and for `f + g` [BC, Proposition 28.14]; `peacemanRachfordStep = R_{γB} R_{γA}`, Douglas–
  Rachford with relaxation `2`, which the Douglas–Rachford theorem excludes; the shadow sequence converges in norm
  when the operator whose resolvent is applied first is uniformly monotone on bounded sets [BC, Proposition 26.13]
  (there on `H`), and for `f + g` [BC, Proposition 28.8]; the variant with the operator applied second uniformly
  monotone (same proof) is not in [BC]. Not done: constant-step and finite-dimensional corollaries, [BC, Example 28.15], Tseng
  with `B` single-valued only on a set `D`
- [x] primal–dual operators and the Chambolle–Pock method (`PrimalDual.lean`): the product operator `A × B` on
  `WithLp 2 (H × K)` [BC, Proposition 20.23] and the skew operator `(x, y) ↦ (L† y, -L x)` [BC, Example 20.35] are
  maximal monotone, so is the primal–dual operator `M (x, y) = (A x + L† y) × (B y - L x)` [BC, Proposition 26.32
  (iii)] (via `add_continuous`); its zeros are the Kuhn–Tucker points [BC, (26.95)], for `A = ∂f`, `B = ∂g*` the pairs
  `-L† y ∈ ∂f x`, `y ∈ ∂g (L x)`, which solve `min f + g ∘ L` and the dual `max -f* (-L† y) - g* y` with zero gap
  [BC, Theorem 19.1] (ii) ⇒ (i) (no convexity needed; the dual of `Conjugate.lean` with `w = -y`); the
  preconditioned proximal point method `-P (z (k + 1) - z k) ∈ M (z (k + 1))` for a self-adjoint
  (`LinearMap.IsSymmetric`) strongly positive `P` converges weakly to a zero (`Minty.lean`; Opial's lemma in the
  `P`-norm, `exists_mem_tendsto_toWeakSpace_of_tendsto_inner_map` in `WeakConvergence.lean`); the Chambolle–Pock
  method with `θ = 1` and `τ σ ‖L‖² < 1` [ChambollePock2011] (primal update first, their Algorithm 1 up to an index
  shift, the order of [HeYuan2012], [Condat2013], [Vu2013]; `chambollePockStep` on `WithLp 2 (H × K)`), proved as the
  preconditioned proximal point method with the metric `P = [[τ⁻¹, -L†], [-L, σ⁻¹]]` [HeYuan2012], converges weakly
  to a Kuhn–Tucker point, for monotone inclusions (`J_{τA}`, `J_{σB}`) and for `min f + g ∘ L` (`prox_{τf}`,
  `prox_{σg*}`; no properness assumed, the Kuhn–Tucker point gives it), in norm in finite dimension (`ProperSpace`)
- [x] ADMM (`ADMM.lean`) for `min f x + g z` s.t. `A x + B z = c` in Hilbert spaces, in the form of [Beck, Section
  15.2] with unscaled multipliers, `EReal`-valued convex `f`, `g` (no lower semicontinuity, no properness: the
  Kuhn–Tucker point gives it), the iterates given as minimizers of the subproblems, with no solvability assumed for
  other right-hand sides: the optimality condition of the subproblems without a sum rule; the dual operators
  `T y = {c - A x | -A† y ∈ ∂f x}` are monotone and contained in `∂φ` for `φ y = f* (-A† y) + ⟪c, y⟫`
  (`admmDualTerm`), whose subdifferential is maximal monotone once `f` is proper and `φ` finite somewhere; the
  zeros of `T_g + T_f` are the Lagrange multipliers; Kuhn–Tucker points solve the primal and the dual problem
  (`admmDual`, [Beck, (15.2)]) with zero gap, and every zero of `∂φ_g + ∂φ_f` is a Lagrange multiplier for the
  primal part of every Kuhn–Tucker point; ADMM is the Douglas–Rachford method on `(∂φ_g, ∂φ_f)` ([Gabay1983],
  [EcksteinBertsekas1992]; resolvents of monotone operators are unique, so those of `ρ T` computed by ADMM are those
  of `ρ ∂φ`); if a Kuhn–Tucker point `(x⋆, z⋆, y⋆)` exists, the multipliers converge weakly (in norm if `K` is
  finite-dimensional) to a Lagrange multiplier of `(x⋆, z⋆)`, `A x k` and `c - B z k` converge weakly to the same `u`
  (the Douglas–Rachford dual sequence, [BC, Theorem 26.11 (iv)]), `A x k + B z k - c → 0`, `B z (k + 1) - B z k → 0`
  and `f (x k) + g (z k) →` the optimal value (bounds of [Boyd et al. 2011]); if the subproblems are solvable for
  every right-hand side (implied by [Beck, Assumption 15.2 (D)] with `G = Q = 0`; automatic for `B = -id` and lsc
  `g`, where the `z`-step is a proximal step), `T = ∂φ` and `u = A x'`, `c - u = B z'` for a Kuhn–Tucker point
  `(x', z', y')`. Without solvability this fails even in finite dimension for lsc `f`, `g` (the example in the module
  docstring: `g` the indicator of a closed convex cone whose projection `B (dom g)` is not closed). The general
  form `A x + B z = c` costs nothing over `L x = z` on this route. Not done: the ergodic `O(1/N)` rate of
  Chambolle–Pock; over-relaxed ADMM (proximal and linearized ADMM and the ergodic rate [Beck, Theorem 15.4] were done in
  M21-G, `ADMMErgodic.lean`). Convergence of the primal ADMM iterates (injective `A`, `B`, finite-dimensional `H`, `G`) and dual steps
  `τ ρ`, `0 < τ < (1 + √5) / 2`, were done in M16 (`ADMMStep.lean`);
  Vũ–Condat with a smooth term; the composite sum `A + L* B L` [BC, Theorem 25.3, Corollary 25.6] (not needed: the
  primal–dual operator replaces it). optlib proves ADMM in finite dimension for real-valued `f`, `g` with dual step
  sizes `τ ρ`, `τ ∈ (0, (1 + √5)/2)`; the proof here is independent. Mathlib search (2026-12-01,
  `gh search prs --repo leanprover-community/mathlib4` for "ADMM", "primal-dual", "Chambolle", "saddle point",
  "alternating direction", "Douglas-Rachford", "monotone operator product"): no open PR on these topics (Mathlib has
  `IsSaddlePointOn`, #31547, merged)
- [x] the open items of M13: the max rule `subdifferential_iSup_eq_convexHull` needs convexity only of the active
  functions (`MaxRule.lean`; the separation proof uses convexity only there, so no re-indexing was needed);
  `prox_{γ e_μ f} x = x + γ/(γ+μ) (prox_{(γ+μ) f} x - x)` [BC, Proposition 24.8 (vii)]
  (`ConvexFun.prox_const_mul_moreauEnvelope`, `ProxCalculus.lean`, with a pointwise form for every `f`); every
  `γ`-cocoercive `B : H → H` is the Yosida approximation of index `γ` of the maximal monotone
  `T y = {B x | x - γ B x = y}` [BC, Proposition 23.21 (ii)] (`exists_isMaximalMonotone_yosidaApprox_eq`, no
  completeness, and the equivalence `forall_mul_norm_sub_sq_le_inner_iff_exists_yosidaApprox_eq`, `Yosida.lean`);
  the dual problem of [BC, Corollary 28.3 (i)]: `(z - prox_{γ f} z) / γ` minimizes `f* + g* (-·)`
  (`douglasRachford_exists_tendsto_toWeakSpace` and its finite-dimensional form now include it, from
  `isMinOn_fenchelConjugate_add_comp_neg_of_hasSubgradientAt` in `Conjugate.lean`); Douglas–Rachford with
  `B = N_C` for a closed affine subspace `C`: `P_C (x k)` converges weakly to the zero [BC, Theorem 26.11 (v)]
  (`IsMaximalMonotone.douglasRachford_normalCone_tendsto_toWeakSpace`); and from the M14 reviews, a lower
  semicontinuous convex function on a Banach space is continuous on `int dom f` [BC, Corollary 8.39 (ii)]
  (`ConvexFun.continuousAt_of_lowerSemicontinuous`, by Baire's theorem, with the bound moved by convexity
  [BC, Theorem 8.38], `ConvexFun.exists_eventually_le_of_eventually_le`, `Continuity.lean`; no properness), hence the
  sum rule `∂(f + g) = ∂f + ∂g` under `dom f ∩ int dom g ≠ ∅` for lower semicontinuous `g`
  [BC, Corollary 16.48 (ii), (iii)] (`subdifferential_add_of_lowerSemicontinuous`,
  `subdifferential_add_of_effectiveDomain_eq_univ`, `SumRule.lean`); from the review of these items,
  `cont f = int dom f` ([BC, Corollary 8.39 (ii)], `ConvexFun.setOf_continuousAt_inter_effectiveDomain_eq_interior`;
  lower semicontinuity is needed only on `int dom f`), `int dom f ⊆ dom ∂f` for lower semicontinuous `f`
  ([BC, Proposition 16.27], `ConvexFun.nonempty_subdifferential_of_lowerSemicontinuous`) and the projection onto a
  closed affine subspace as Mathlib's `EuclideanGeometry.orthogonalProjection`
  (`prox_convexIndicator_affineSubspace`). Not done: [BC, Proposition 23.21 (i)] (see
  M13). [BC, Corollary 16.48 (i), (iv)] (the conditions with `sri` and `ri`) came later, in M17-V2. Mathlib search (2026-12-02,
  `gh search prs` for "lower semicontinuous convex continuous", "convex Baire", "cocoercive", "Moreau envelope",
  "proximal operator", "Douglas-Rachford", "subdifferential sum"): only #41501 (Baillon–Haddad), already tracked

## M15. Neural networks

Forward and backward propagation through layered networks, seen through convex analysis and nonsmooth calculus.
Smooth reverse-mode differentiation (backpropagation computes the adjoint of the derivative) and certificate
checking for interval and linear bound propagation are formalized in TorchLean (arXiv 2602.22631); this milestone
covers what it leaves open: activations as proximal operators, equilibrium networks, backpropagation at kinks and
conservative fields. It also redoes interval bound propagation, for robustness certificates of this library's
`layeredNetwork` (the networks of the Lipschitz certificates and of backpropagation), checked by the kernel instead
of compiled code.
- [x] activation functions as proximal operators (`ProxActivation.lean`, after Combettes–Pesquet 2020, "Deep neural
  network structures solving variational inequalities", Section 2): `IsProx R` (`x - R x ∈ ∂f (R x)` for a proper
  lsc convex `f`; equal to `R = prox f` in complete spaces, `isProx_iff_exists_prox_eq`) and `IsProxActivation R`
  (in addition `0` minimizes `f`; `isProxActivation_iff : IsProx R ∧ R 0 = 0`, and the form `R = prox f` of
  [Definition 2.20], `isProxActivation_iff_exists_prox_eq`), both without completeness; the characterization on `ℝ`
  [BC, Proposition 24.31] (`isProx_iff_real`, `exists_prox_eq_iff_real`: monotone and 1-Lipschitz) and
  [Combettes–Pesquet, Proposition 2.3] (`isProxActivation_iff_real`), proved by constructing `f` (the supremum of
  affine functions `proxPotential h φ` with `h x = ∫₀ˣ φ`), not through Minty and Rockafellar as in [BC]; the
  construction is the Hilbert-space theorem `prox_proxPotential` (a gradient `R` of a convex `h` with convex
  `‖·‖²/2 - h` is a prox, [BC, Theorem 18.15] (iii)/(vi) ⇒ (ix) with `β = 1`; differentiability is not assumed but
  follows from the two inequalities); [Propositions 2.21 (i)–(iii), 2.22 (iii)] (`R 0 = 0`, firmly nonexpansive,
  `‖R x‖ ≤ ‖x‖`, `id - R`); the closure properties [Proposition 2.18 (i)–(v)] on `ℝ`; examples: ReLU and saturation
  as projections, parametric ReLU with its explicit potential, soft thresholding as `prox (γ |·|)`
  [BC, Example 24.34], and activation-function lemmas for ReLU, saturation, parametric ReLU, soft thresholding,
  `tanh`, the shifted sigmoid, `(2/π) arctan`, `arsinh` (via `isProxActivation_of_hasDerivAt`, `0 ≤ φ' ≤ 1`);
  separable activations on `EuclideanSpace ℝ ι` [Proposition 2.24] with the prox of a separable sum
  (`prox_sum_apply_euclideanSpace`, [Combettes–Wajs, Example 2.19] for the standard basis). In `Averaged.lean`:
  `IsAveraged.comp` [BC, Proposition 4.44] and the norm form `IsNormAveraged` (`α ∈ [0, 1]`, normed spaces). In
  `FiniteSum.lean`: `lowerSemicontinuous_sum_ereal`. Softmax [Example 2.23] followed after M19, in
  `EntropicMirrorDescent.lean`, with Pinsker's inequality in place of a bound on log-sum-exp. Not done: the
  explicit potentials of `tanh`, sigmoid, arctan [Examples 2.11–2.13] (only their existence follows from the
  characterization); bent identity, ISRU, ISRLU, Elliot, logarithmic [Examples 2.8–2.10, 2.15, 2.17];
  [Proposition 2.18 (vi)]; [Proposition 2.21 (iv)] (bounded range iff bounded domain); [Proposition 2.22 (i), (ii),
  (iv)] in `A(H)` (`L* ∘ R ∘ L`, convex combinations, `(R₁ - R₂ + id)/2`; they need the proximal average; (ii) and
  (iv) are done on `ℝ` as [Proposition 2.18 (ii), (v)]). Theorem numbers of Combettes–Pesquet are those of the
  arXiv version (1808.07526)
- [x] Lipschitz certificates for layered networks driven by averaged activation operators
  (`LipschitzCertificate.lean`, after Combettes–Pesquet 2020, SIAM J. Math. Data Sci.): layers `layer W b R`
  (`x ↦ R (W x + b)`), the network `layeredNetwork W b R` on a family of normed spaces `H : ℕ → Type u`, its parts
  `layeredNetworkFrom W b R k j` (layers `k, …, k + j - 1`) with the splitting lemma; the bound
  `networkLipschitzBound W α n L` by the recursion `θ(n+1, L) = (1 - α n) θ(n, L ∘ W n) + α n ‖L‖ θ(n, W n)`,
  with the closed form (4.4) as a theorem (`networkLipschitzBound_eq_sum`, sum over subsets `J ⊆ range n` of
  `bernoulliWeight α n J * blockNormProd W n L J`); [Theorem 4.2] `norm_layeredNetwork_sub_le` for `R k`
  `α k`-averaged in norm form (`IsNormAveraged`) for `k < n` and nonexpansive `R n`, in normed spaces with
  `α k ∈ [0, 1]` and any `L` (also `IsAveraged`, firmly nonexpansive and `IsProx` corollaries in Hilbert spaces);
  [Proposition 4.3 (i)–(iv)] (`‖W_{m-1} ∘ ⋯ ∘ W_0‖ ≤ θ ≤ ∏ ‖W k‖`, equality cases `α ≡ 0`, `α ≡ 1`, the formula
  for `α ≡ 1/2`), `networkLipschitzBound_congr`; [Proposition 4.5] monotonicity in `α`; [Example 3.4] separable
  averaged activations on `EuclideanSpace ℝ ι` and on `ι → ℝ` with the sup norm; strictness for two layers and an
  example with a nilpotent weight on `EuclideanSpace ℝ (Fin 2)` (`θ = ‖N‖²/2 < ‖N‖²`). Layers and constants are
  numbered from 0 (`W k` is the paper's `W_{k+1}`). Not done: [Proposition 4.3 (v)] (the recursion over the last
  nonlinear layer), the sharper bounds for separable activations [Section 5] (suprema over diagonal operators with
  entries in `[1 - 2α, 1]`) and the positivity result for nonnegative weights. Theorem numbers are those of the
  arXiv version (1903.01014)
- [x] monotone operator equilibrium networks (`EquilibriumNetwork.lean`, after Winston–Kolter 2020, NeurIPS,
  arXiv 2006.08591): equilibria are hypotheses `IsFixedPt (layer W (U x + b) R) (z x)` with a firmly nonexpansive
  `R` (every `IsProx`), and `I - W` is `m`-strongly monotone in the form `m ‖v‖² ≤ ⟪v - W v, v⟫`. The equilibrium
  as the inclusion `0 ∈ T z + (I - W) z - c` for the resolvent `R` of a monotone `T`, and `0 ∈ ∂f z + (I - W) z - c`
  for `R = prox f` [Theorem 1]; a firmly nonexpansive `R` is the resolvent of the maximal monotone `R⁻¹ - id`
  [BC, Proposition 23.8], without completeness; existence and uniqueness for every bias in Hilbert spaces
  (`existsUnique_isFixedPt_layer`, via [BC, Proposition 22.11 (ii)]); `m ‖z - z'‖ ≤ ‖c - c'‖` and the
  `‖U‖ / m`-Lipschitz equilibrium map (Pabbaraju–Winston–Kolter, ICLR 2021); the parameterization
  `W = (1 - m) I - A† A + B - B†` (`monDEQWeight`) gives strong monotonicity, and in finite dimensions every such `W`
  has this form with square `A, B : H →L[ℝ] H` [Proposition 1] (`A` the square root of the symmetric part in an
  eigenbasis); forward–backward `x (k + 1) = J_{α T} (x k - α ((I - W) x k - c))` with the linear rate
  `√(1 - 2 α m + α² ‖I - W‖²)^k` for `0 < α < 2 m / ‖I - W‖²` [(6)], [BC, Proposition 26.16 (ii)] (the paper's
  boundary case `α = 2 m / L²` has factor `1` and is excluded), the `prox_{α f}` form, and the damped iteration
  `P_C ((1 - α) z + α (W z + c))` for projections (`prox_{α ι_C} = P_C`); `J_{α T} = R` when the values of `T` are
  cones (ReLU); Peaceman–Rachford in the order of [(7), Algorithm 2] (reflect in `T` first, output
  `z k = J_{α T} u k`) with the linear rate `√(1 - 4 α m / (1 + α ‖I - W‖)²)^k` for every `α > 0`, from the
  contraction of the reflected resolvent of the affine `B = (I - W) · - c`, with `J_{α B} y = (I + α (I - W))⁻¹
  (y + α c)` (the `V` of Algorithm 2; (7) has the sign of `α (U x + b)` wrong), and in the order of [BC, (26.51)]
  (its iterates are their `2 z k - u k`) by `IsMaximalMonotone.peacemanRachford_tendsto_of_uniformlyMonotone`; the
  derivative of a firmly nonexpansive map and the adjoint of a firmly nonexpansive linear map are firmly
  nonexpansive, and these linear maps form a closed convex set containing the diagonal maps with entries in `[0, 1]`
  (all choices `relu' 0 ∈ [0, 1]`) and the derivatives of separable activations; `I - D W` is invertible
  (`IsFirmlyNonexpansive.isUnit_id_sub_comp`, by solving `(I - D W) v = w` as an equilibrium with the linear
  activation `D`, instead of the eigenvalue argument of [Theorem 2]) with `‖(I - D W)⁻¹‖ ≤ 1 + ‖W‖ / m`; the
  equilibrium is differentiable in parameters `θ` of `W θ` and `c θ`, with derivative
  `(I - D W θ₀)⁻¹ D (W' (·) z⋆ + c')`, if `R` has the Fréchet derivative `D` at the one point `W z⋆ + c` (no
  implicit function theorem: the equilibrium is calm, `m ‖z θ - z θ₀‖ ≤ ‖c θ - c θ₀ + (W θ - W θ₀) z θ₀‖`); the
  backward equilibrium `v = D† (W† v + g)` exists and is unique, `(I - D W)⁻† g = g + W† v` [(11)–(13)] and
  `⟪g, (I - D W)⁻¹ D e⟫ = ⟪v, e⟫` for every firmly nonexpansive linear `D` (no derivative, for the kinks item);
  backpropagation [Theorems 2, 3]: the derivative of `ℓ ∘ z` in the parameters is `h ↦ ⟪v, W' h z⋆ + c' h⟫`, the
  gradients in the input, the bias, `U` and `W` are `U† v`, `v`, `v ⊗ x` and `v ⊗ z⋆`. Also
  [Combettes–Pesquet 2020a, Theorem 3.8] and [Theorem 4.7 (ii)] for one repeated layer (`m = 1` of their Model 4.1,
  Condition 3.1 with its index `m = 0`): `P (W · + b)` is `α`-averaged if `‖W v - 2 (1 - α) v‖ + ‖W v‖ ≤ 2 α ‖v‖`,
  which follows from `‖W - 2 (1 - α) I‖ + ‖W‖ ≤ 2 α` [Proposition 3.6 (iii)], and the relaxed deep weight-tied
  network converges weakly to a fixed point, the solution of `b ∈ z - W z + ∂φ z`; generalized to firmly
  nonexpansive `P`, `α ∈ (0, 1]` and `ρ k ∈ [0, 1 / α]`. Not done: Clarke generalized Jacobians where `R` is not
  differentiable [Theorem 2] (the next item; for the generalized Jacobian of the equilibrium `ConservativeJacobian.lean`, M26-E); strict differentiability; the convolutional and multi-tier
  parameterizations [Section 4]; the converse of [Proposition 1] in infinite dimensions (needs square roots of
  positive operators); the Lipschitz bound in the weights of Pabbaraju–Winston–Kolter; Combettes–Pesquet for
  `m ≥ 2` layers (Condition 3.1 for products of weights between different spaces, [Lemma 3.7], the variational
  inequality on the product space), [Theorem 4.7 (i), (iii)–(vi)] and the non-autonomous [Section 5]. Theorem
  numbers are those of the arXiv versions
- [x] backpropagation at kinks, without conservative fields (`NonsmoothBackprop.lean`): networks
  `layeredNetwork W b (fun k ↦ separableActivation (σ k))` on `EuclideanSpace ℝ (ι n)` with a scalar activation
  `σ k i` and a chosen derivative `σ' k i : ℝ → ℝ` per neuron, which must be the derivative outside a countable set
  `K k i` near whose points `σ k i` is Lipschitz; `jacobianProduct W d n` (the `linearNetwork` of the factors
  `diag (d k) ∘ W k`, with `norm_jacobianProduct_le`) and `backprop W b σ σ' n x`, its value at
  `d k i = σ' k i (y_k i)`, with the reverse-mode recursion of the adjoint (`adjoint_backprop_succ`) and the gradient
  `J† ∇ℓ` of a loss; correct where every activation is differentiable at its pre-activation
  (`hasFDerivAt_layeredNetwork_backprop`); **correct almost everywhere, uniformly in the choice**
  (`ae_forall_hasFDerivAt_layeredNetwork`; `ae_hasFDerivAt_layeredNetwork_backprop` for locally Lipschitz
  activations with countably many kinks, `ae_forall_hasFDerivAt_layeredNetwork_relu` for all values of `relu' 0` at
  once, `ae_hasFDerivAt_layeredNetwork_deriv` for Mathlib's `deriv`, `ae_backprop_eq`, the loss gradient in
  `ae_hasGradientAt_comp_layeredNetwork`). For the input and ReLU this is Berner–Elbrächter–Grohs–Jentzen 2019
  [Theorem III.1], with the same induction, and their Section IV sketches it for locally Lipschitz activations with
  countably many kinks; the file adds the formalization, a separate activation and choice per neuron, an exceptional
  set independent of the choice, and the derivative in any parameter: networks `paramNetwork x A σ` whose
  pre-activations `A k p (z k p)` depend on `p` in a finite-dimensional space, automatic differentiation
  `paramBackprop` in `p`, and the a.e. theorem `ae_forall_hasFDerivAt_paramNetwork`, with weights, biases and input
  depending differentiably on `p` in `ae_forall_hasFDerivAt_layeredNetwork_param` (for ReLU and `p` the weights and
  biases the setting of Bertoin–Bolte–Gerchinovitz–Pauwels 2021 [Theorem 1], without the loss); the input case is
  `p = x` (`paramBackprop_eq_backprop`). The key lemma: at almost every point of a level set the derivative of any
  `g : E → F` vanishes where it exists (`ae_eq_zero_of_hasFDerivAt_of_eq`, from unique differentiability at Lebesgue
  density points, `ae_uniqueDiffWithinAt`); classical for Lipschitz `g` [Evans–Gariepy, Theorem 3.3 (i), as cited by
  Berner et al.]. No definability [Bolte–Pauwels 2021, Corollaries 5, 6] or piecewise analyticity
  (Lee–Yu–Rival–Yang 2020) is needed; in turn those cover general programs, and Lee et al. non-Lipschitz primitives.
  The counterexample `relu x - relu (-x) = x` (a variant of [Bolte–Pauwels 2020, Section 1.1]) as a network of
  widths 1, 2, 1 (`ReluSubReluNeg`): backpropagation with `relu' 0 = s` returns `2 s • id` at `0`, the derivative iff
  `s = 1/2`; for the loss `v ↦ v 0` the output `2 s e₀` lies in `∂_C (ℓ ∘ network) 0 = {e₀}` iff `s = 1/2`; on `ℝ`,
  Clarke's sum rule [Clarke, Proposition 2.3.3] gives `∂f 0 = {1} ⊂ [0, 1] + [0, 1] = [0, 2]`, and `2 s ∈ [0, 2]` iff
  `s ∈ [0, 1]`. Clarke's gradient formula [Clarke, Theorem 2.5.1] for an oracle equal to the gradient off a null set,
  and for a network loss: `∂_C (ℓ ∘ network) x` is the convex hull of limits of backpropagation outputs at nearby
  points off a null set. Also `locallyLipschitz_layeredNetwork`, `deriv relu = reluDeriv 0` (PyTorch's choice).
  Not done: arbitrary locally Lipschitz activations (the derivative of `G · i` vanishes a.e. on the preimage of any
  null set, by the coarea formula or Ambrosio–Dal Maso; the proof here needs countably many kinks); the finite union
  of manifolds of Bolte–Pauwels; explicit formulas for the derivative in the weights (`paramBackprop` uses `fderiv`
  of the affine maps); generalized Jacobians of vector-valued maps (since M26-E in `ConservativeJacobian.lean`; the matrix form of `jacobianProduct` is in
  `NetworkVerification.lean`)
- [x] conservative fields (`ConservativeField.lean`, after Bolte–Pauwels 2021, Math. Program., journal numbering):
  `IsConservativeMap F J` (conservative Jacobians, [Definition 4]) and `IsConservativeField f D` (the chain-rule
  form of [Lemma 2]): `F` locally Lipschitz and along every curve absolutely continuous on `[0, 1]` (Mathlib's
  `AbsolutelyContinuousOnInterval`), for almost every `t`, `(F ∘ γ)'(t) = A γ'(t)` for every `A ∈ J (γ t)`; in
  addition `J` has nonempty values, a closed graph and is locally bounded (`IsLocallyBoundedClosedGraph` in
  `Hemicontinuity.lean`), the hypotheses of [Lemma 2]: Definition 4 does not ask for them (without them `J ≡ ∅` would
  be conservative), and Definition 1 does not imply local boundedness (`spikeField`, `{0, n + 1}` at `1 / (n + 1)`, a
  closed-graph field of `0` with the chain rule that is not locally bounded, `not_locallyBounded_spikeField`), so
  `IsConservativeField` is strictly stronger than Definitions 1, 2 in general, with the same path differentiable
  functions; the two are related through the Riesz map [Remark 7]; `PathDifferentiable f` [Definition 3]; compact
  values; the chain rule on any interval (affine reparametrization, `AbsolutelyContinuousOnInterval.comp_mul_add`);
  the integral formula `f (γ 1) - f (γ 0) = ∫₀¹ ⟪v t, γ' t⟫` for every selection, measurable or not, its
  coordinatewise form for maps and the mean value inequality `‖F y - F x‖ ≤ C ‖y - x‖` for `‖A‖ ≤ C` on the segment
  (for the interval bound propagation item: Lipschitz certificates valid at kinks); uniqueness of the potential up to
  a constant. **Theorem 1** for maps and fields (`IsConservativeMap.ae_hasFDerivAt`,
  `IsConservativeField.ae_eq_singleton_gradient`): along lines with the disintegration of Haar measure, measurability
  from the closed graph (no measurable selections), Rademacher for locally Lipschitz maps. **Corollary 1**
  (`∂_C f x ⊆ conv (D x)`, `∂_C f` conservative), Fermat's rule [Proposition 1], **Corollary 2** in the faithful form
  `PathDifferentiable f ↔ ∃ g, IsConservativeField g (clarkeSubdifferential f)` for locally Lipschitz `f` (via
  `IsConservativeField.of_clarkeSubdifferential`: Theorem 1 and Rademacher instead of Valadier's chain rule) and the
  chain-rule form (iii), Corollary 3; examples: `{∇F}` for `C¹` maps, `∂_C f` for locally Lipschitz Clarke regular
  `f` and `∂f` for convex `f` [Proposition 2 (i), (ii)], `-D` for `-f`, fields that are gradients outside a countable
  set with arbitrary values on it, and ReLU with `reluField s` (`{0}`, `{1}`, and `[min s 0, max s 1] = conv {0, 1, s}`
  at the kink; the closed graph forces `0, 1` into it, so the `D(0) = {0}` mentioned for `|·|` in Section 5.2 has no
  closed graph); calculus: the chain rule [Lemma 5] (`IsConservativeMap.comp`), the outer chain rule `A† g` for any
  conservative mapping (more general than [Lemma 6]), sums of maps and fields and finite sums [Corollary 4], pairs
  (`prodMk`), convex hulls and smaller closed-graph fields [Remark 3 (e)], and the separable activation with diagonal
  values in scalar fields (a case of [Lemma 3]); closed graphs and local boundedness of these constructions from one
  lemma, `IsLocallyBoundedClosedGraph.image2`. **Backpropagation**: `backpropJacobians W b σ D n x`, the
  `jacobianProduct W d n` over `d k i ∈ D k i (y_k i)`, is a conservative Jacobian of the network when every `D k i`
  is conservative for `σ k i` (the special case of [Theorem 8] for layered networks, vector-valued), and contains
  `backprop W b σ σ' n x` for every choice `σ' k i t ∈ D k i t`; in a parameter for any conservative Jacobians of the
  input and of the pre-activation maps (`paramJacobians`), with the `C¹` case containing `paramBackprop`
  (`paramBackpropJacobians`) and the training corollary for `C¹` weights and biases
  (`isConservativeMap_layeredNetwork_param`); the loss form of [Corollary 6]: `A† g` over the backpropagation
  Jacobians and `g ∈ Dℓ (N x)` is a conservative field of `ℓ ∘ N`, reverse mode returns an element of it, the gradient
  almost everywhere, and the integral formula [(20)]; the a.e. statements are Theorem 1 with Theorem 8, which need no
  definability (definability gives the manifold description of [Corollaries 5, 6]); ReLU networks with any
  `relu' 0 = s`; the counterexample: the output `2 s • id` of `x ↦ relu x - relu (-x) = x` lies in a conservative
  Jacobian of the identity, and for the loss `v ↦ v 0` the output `2 s e₀` lies in a conservative field of the loss
  but in `∂_C = {e₀}` only for `s = 1/2`. General lemmas in other files: `AbsoluteContinuity.lean` (curves,
  reparametrization, Rademacher for locally Lipschitz maps, Fubini along lines, `eq_of_ae_hasFDerivAt_zero`),
  `Hemicontinuity.lean` (closed projections, `IsLocallyBoundedClosedGraph`), `MaxRule.lean` (Carathéodory with
  `finrank + 1` points, `convexHull_eq_image_fin`), `Clarke.lean`, `ClarkeRegular.lean`, `EquilibriumNetwork.lean`.
  Not done (the equivalence with the circulation definition [Definitions 1, 2] is the next item): general
  componentwise aggregation [Lemma 3] and its
  converse [Lemma 4]; prox-regular and definable functions [Proposition 2 (iii), (iv)]; Section 4 (variational
  stratification, Morse–Sard, KL inequality, finite length) and the finite union of manifolds of [Corollaries 5, 6];
  general computational graphs [Theorem 8]; stochastic gradient methods [Section 6]. Mathlib has absolutely
  continuous functions, the FTC and Rademacher's theorem but no conservative fields; no open PR covers them (open PR
  #44098: a translation lemma for absolute continuity, contained in `comp_mul_add`)
- [x] results for the note on Bolte–Pauwels Definition 1 (`CirculationField.lean`,
  `ConservativeFieldCounterexamples.lean`, `notes/conservative-local-boundedness/`): [Definitions 1, 2] by
  circulations (`IsCirculationConservative`, with integrability along loops as a field, and `IsCirculationPotential`;
  integrands `maxPairing`, `minPairing` as `sSup`, `sInf`); along every curve the integrands are integrable and agree
  a.e. [Remarks 1, 3 (a)], path independence, existence and uniqueness of the potential, `f (γ b) - f (γ a) = ∫ₐᵇ`;
  the chain rule from circulations and back ([Lemma 2] without local boundedness, no measurable selections: Lebesgue
  differentiation for `f ∘ γ`); **every potential is locally Lipschitz** (the claim of [Remark 3 (d)], whose argument
  via local boundedness fails): `locallyLipschitz_of_boundedVariationOn_comp`, a zigzag curve through pairs with
  `|f x - f y| > 4ᵏ ‖x - y‖` obtained by Lipschitz extension; `isConservativeField_iff_isCirculationConservative`
  (the library's definition is Definitions 1, 2 plus local boundedness). Counterexamples: the spike field is
  circulation-conservative and not locally bounded (`not_forall_locallyBounded_of_isCirculationConservative`, chain-rule
  form `not_forall_locallyBounded_of_hasDerivAt_comp`); its convex hull has no closed graph ([Remark 3 (e)], second sentence); a field on
  `ℝ²` (`sgdField`, potential `w₁ + w₂²/2`, `{(1, s), (-1/s, s)}` on `{0} × (0, ∞)`) with closed graph, no critical
  point and SGD iterates with steps `o(1 / log k)`, `∑ α = ∞`, `∑ α² < ∞`, bounded, whose cluster points are
  `[0, 1] × {0}`: `not_theorem9` ([Theorem 9] fails as stated). In `AbsoluteContinuity.lean`: `comp_neg`, `comp_mul_add`
  for `c ≠ 0`, `trans` (adjacent intervals). Not formalized: semialgebraicity (Mathlib has no o-minimal structures) and
  the probabilistic setting of Theorem 9; that potentials in the sense of Definition 2 are path differentiable in the
  library's sense (needs Theorem 1 for fields that are not locally bounded); the note's examples with `√|x|` and for
  sums and automatic differentiation. Reviewed, see Reviews
- [x] kernel-checked robustness bounds for small networks (`NetworkVerification.lean`): networks with matrix weights,
  `matrixWeight A` on `EuclideanSpace ℝ (ι k)` (in `NonsmoothBackprop.lean`, also used for `ReluSubReluNeg`) and
  `matrixWeightPi A` on `ι k → ℝ` with the sup norm, both equal to `matrixNetwork A b σ` (the layers `x ↦ (σ k i ((A
  k x + b k) i))ᵢ` over any ring, computable over `ℚ`); **the matrix form of backpropagation**
  (`jacobianProduct_matrixWeight`, `backprop_matrixWeight`: the matrix `jacobianMatrix A d n = diag (d (n-1)) A (n-1)
  ⋯ diag (d 0) A 0` at the pre-activations `A k x_k + b k`, entries by `jacobianMatrix_succ_apply`); **interval bound
  propagation** [Gowal et al. 2018, Section 3, (5)–(7)]: the image box `[A⁺ l + A⁻ u, A⁺ u + A⁻ l]` of a matrix
  (`mulVecBox`, with `A⁺ = max A 0`, `A⁻ = min A 0` in `mulVecBox_fst`; equivalent to the midpoint–radius form (6)),
  monotone activations at the corners (`ibpLayer`), `ibp A b τ n B`, sound over any linearly ordered ring
  (`matrixNetwork_mem_ibp`, `image_matrixNetwork_subset_ibp`, on Euclidean spaces `ofLp_layeredNetwork_mem_ibp`), and
  over `ℚ` equal to the real computation with the cast data (`matrixNetwork_ratCast`, `ibp_ratCast`; ReLU is exact
  over `ℚ`, so no rounding and no dyadics are needed); the test `ibpRobustTest` with the last layer elided into the
  margin [(9)] and its soundness (`matrixNetwork_lt_of_ibpRobustTest`, `layeredNetwork_lt_of_ibpRobustTest`, for a
  common strictly increasing last activation, the identity for logits; closed balls, where Gowal et al. take open
  ones); the Lipschitz route (a) of [Combettes–Pesquet, Theorem 4.2] for the sup norm: `matrixLipschitzBound`, the
  recursion of `networkLipschitzBound` with maximal absolute row sums, equal to it (`norm_mulVecLin_eq` from
  Mathlib's `Matrix.linfty_opNorm_eq_opNorm`, `networkLipschitzBound_matrixWeightPi`), and `lipschitzRobustTest`
  compares it with the margin at `x₀` (`layeredNetwork_lt_of_lipschitzRobustTest`, with `isNormAveraged_pi`); a toy
  classifier `ℝ² → ℝ²` with three hidden ReLU neurons (`ToyClassifier`, on Euclidean space and on `Fin 2 → ℝ`,
  related by `networkPi_ofLp`): robust at `x₀ = (1/2, -1/4)` with radius `0.37` in the sup norm by IBP
  (`network_one_lt_zero`, kernel time about `0.04` s; IBP is exact here, its lower bound `3/2 - 4 ε` certifies every
  `ε < 3/8`), not with `3/8` (`network_tie`; the failing tests are kernel-checked examples), with radius `1/6` by the
  Lipschitz bound `33/4` (`networkPi_one_lt_zero`, `network_one_lt_zero_by_lipschitz`, about `0.03` s), and with
  radius `0.37` by `dyadic_bound` on the explicit margin (`network_one_lt_zero_by_dyadicBound`, about `1.3` s with up
  to `3000` boxes); for this the reification of `IntervalTactic.lean` handles `max` and `min` as `(s + t ± |s - t|) /
  2` (`RatArithExpr.max`, `RatArithExpr.min` in `IntervalDyadic.lean`). Not done: route (b), interval enclosures of
  `backpropJacobians` over a box with `IsConservativeMap.norm_sub_le` (local Lipschitz constants valid at kinks;
  needs bounds on the Euclidean operator norm of interval matrices or a sup-norm mean value inequality, and the
  forward boxes of IBP to decide the sign of each pre-activation); linear relaxations (CROWN/DeepPoly); outward
  rounding to dyadics and boxes materialized as vectors for deep networks. TorchLean (arXiv 2602.22631) proves IBP
  sound for its own computation-graph semantics and checks IBP and CROWN-style certificates with a checker of the
  same shape, run as compiled code (runtime floats for VNN-COMP); here the tests are stated for this library's
  `layeredNetwork` and run in the kernel by `decide +kernel` on exact rationals. No Mathlib PR covers neural networks
  or bound propagation (searched 2026-12-02)

## Checks against vacuous statements

The kernel checks proofs, not whether a statement says something. Two checks beyond the axiom check:
- [x] **the scan** (`verify/Vacuity.lean`, in CI): for every theorem of the library, private ones included (and
  the lemmas Lean generates, such as `eq_def`), the hypotheses become local assumptions and a `positivity` check (a
  hypothesis `a < 0`, `a ≤ 0` or `a = 0` with `0 ≤ a` or `0 < a` by `positivity`), `contradiction`, `linarith`,
  `omega`, `nlinarith`, `simp_all`, `simp_all; linarith` and a bounded `aesop` try to prove `False`, each under
  2,000 (thousand) heartbeats; theorems with conclusion `False` are skipped, negated conclusions are not opened, so
  their hypotheses are scanned too. Every `Prop`-valued definition and inductive predicate is tried for
  `∀ args, P args` and `∀ args, ¬ P args` (`simp_all`, `linarith`, `constructor` and `cases` for structures, `aesop`),
  and every `Set`-valued definition for `univ` and `∅`. Thirteen canaries in the file check that each check finds
  what it should and by the expected tactic; an unknown module in `VACUITY_MODULES` or an empty scan is an error.
  A review of the scan found that structures were not split, the class test was dead and the canaries did not
  check which tactic fired; fixed. `aesop` has no canary of its own. Result at the first run: 3,017 theorems scanned (51 more without hypotheses
  or with conclusion `False`), 45 predicates, 33 set-valued definitions, **no hit**, so nothing to fix and an empty
  allow-list; about 3.5 min and 2.8 GB on the development machine. This is a heuristic: it finds only contradictions
  that this automation sees, and the absence of hits proves nothing about consistency
- [x] **`verify/NonVacuity.lean`** (in CI with `-DwarningAsError=true`, about 6 s; `check_sources.sh` also greps it
  for `sorry` and the escape hatches): 111 examples apply at least one main theorem of each file to concrete data
  (`x²` and `ι_[0,1]` on `ℝ`, step sizes at the edge of the allowed range, iterates defined by recursion, a ReLU
  network on `ℝ²` with weights `[[1, -1], [2, 1/2]]`, `W = ½ id` for the equilibrium networks, `√2` by the radii
  polynomial, Newton–Kantorovich for `x²/2 - 1/4`, KKT with an active constraint, a tangent field on `S²`). The verified
  computation files are covered by the concrete theorems of `ComputerAssistedProofs.lean`, `IntervalTacticTests.lean`
  and `ConvexAnalysis.ToyClassifier`, which instantiate their soundness theorems. The header of the file lists
  the covered theorems by file and what is not covered (among others `intervalNewton_tendsto_diam`,
  `peacemanRachford_tendsto_of_isFixedPt_layer`, the lower bounds of `GlobalComplexity` for general methods) and the
  degenerate witnesses (ADMM with `f = g = 0`)
- [x] both described in the paper, in the section on what the machine checks and in the proof standards

## M16. Coverage of optlib, line search, stochastic and quasi-Newton methods

The library together with Mathlib should cover what optlib (`optsuite/optlib`) proves, in this library's setting;
a comparison of the two found the following gaps. Proofs are written anew; where an optlib proof is adapted, the file
header names its authors. Line search, stochastic gradient and quasi-Newton methods are in neither library.
- [x] Fréchet and limiting subdifferentials (`f : H → EReal`): ε-characterization, Fréchet ⊆ limiting, equal to `∂f`
  for convex `f` and to `{∇f}` where `f` is differentiable, Fermat's rule, sums with smooth functions, closed limiting
  graph along `f`-attentive sequences, separable sums on products, proximal points of nonconvex functions (existence
  for proper lsc `f` bounded below in finite dimension, `x - p ∈ ∂̂f p`), limiting ⊆ Clarke for locally Lipschitz `f`
  [RW, Chapters 8, 10]. Done in `LimitingSubdifferential.lean`: `HasFrechetSubgradientAt` (ε-form, equivalent to the
  lower-limit form of [RW, Definition 8.3]), `frechetSubdifferential`, `limitingSubdifferential` (sequences, `f x`
  finite; in infinite dimension the strong limiting subdifferential, inside Mordukhovich's weak* one),
  `IsCriticalPoint`; `∂̂f x` closed and convex, `∂_L f x` closed (via a closure in `H × EReal × H`), the closed graph
  of `∂_L f` along `f`-attentive convergence for any filter, `IsCriticalPoint f x ↔ infEDist 0 (∂_L f x) = 0` and the
  bridge `ENNReal.ofReal r ≤ infEDist 0 (∂_L f x) ↔ ∀ u ∈ ∂_L f x, r ≤ ‖u‖`; `∂̂f = ∂_L f = ∂f` for convex `f` with no
  further hypothesis; `∂̂φ x = {∇φ x}` for differentiable `φ`, `φ` differentiable iff `u ∈ ∂̂φ x` and `-u ∈ ∂̂(-φ) x`,
  `∂_L φ x = {∇φ x}` for strictly differentiable `φ` (through `∂_L ⊆ ∂_C`, [RW, Theorem 9.18]); Fermat's rule; scaling
  by `c > 0`; `∂̂f + ∂̂g ⊆ ∂̂(f + g)`, `∂̂(f + φ) = ∂̂f + ∇φ` for differentiable `φ`, `∂_L(f + φ) = ∂_L f + ∇φ` for
  `φ` with a gradient near `x` continuous at `x` (so `C¹`); separable sums on `WithLp 2 (H × K)`, for `∂̂` with no
  hypothesis and for `∂_L` with `f`, `g` lower semicontinuous at the point (more general than [RW, Proposition 10.5],
  which also assumes `df (x̄)(0) = 0`; lower semicontinuity at the point cannot be dropped, a counterexample is in the
  module docstring), and with a `C¹` coupling term `Φ` as in [BST, Proposition 2.1], with the blocks of `∇Φ` as
  partial gradients; `∂_L f ⊆ ∂_C f` for every real valued `f` (no Lipschitz hypothesis; for `f` not Lipschitz near
  `x` the library's `∂_C f x`, the polar of `f°(x; ·)`, contains Clarke's set and can be larger) and `∂_C f x = conv
  ∂_L f x` for `f` Lipschitz near `x` in finite dimension [RW, Theorem 9.61], where `∂_L f x` is then nonempty,
  compact and bounded by the Lipschitz constant; proximal points: the proximal subgradient inequality for every `f`,
  `(x - p) / γ ∈ ∂̂f p` if `dom f ≠ ∅` and `f p > ⊥`, and nonempty compact sets of proximal points of `γ f` for lsc `f
  ≥ a - b ‖·‖²` with `2 γ b < 1` and `dom f ≠ ∅` in a proper space (prox-boundedness, [RW, Theorem 1.25]; bounded
  below is `b = 0`). Witnesses in `verify/NonVacuity.lean`: `∂̂(-|·|) 0 = ∅`, `∂_L(-|·|) 0 = {-1, 1}`, `∂_L |·| 0 =
  [-1, 1]`, the proximal points `±1` of `-|·|` at `0`. Left out, as not needed by the KL and PALM items: horizon
  subgradients `∂^∞f`, proximal subgradients as a set, the rest of [RW, Theorem 1.25] (continuity of the Moreau
  envelope, outer semicontinuity of the proximal map), sum and chain rules for two nonsmooth functions (they need
  qualification conditions), and the `∂_L` sum rule under strict differentiability of `φ` at `x` alone [RW, Exercise
  10.10]. Neither subdifferential is in Mathlib or an open Mathlib PR (searched for Fréchet, limiting and regular
  subdifferentials and proximal points).
- [x] the Kurdyka–Łojasiewicz property: desingularizing functions, KL at noncritical points, the uniformized KL
  property on compact sets, Łojasiewicz exponents, and the abstract convergence theorem of Attouch–Bolte–Svaiter
  (sufficient decrease, relative error and continuity give finite length and convergence to a critical point).
  Done in `KurdykaLojasiewicz.lean`, citing Attouch–Bolte–Svaiter [ABS] and BST by the numbers of the authors'
  public versions: `IsDesingularizing η φ` (the class `Φ_η`: continuous and concave on `[0, η)`, `φ 0 = 0`, `C¹`
  with `φ' > 0` on `(0, η)`; `mono`, `add`, nonnegative, strictly increasing, the concavity inequality
  `φ'(s)(s - t) ≤ φ s - φ t`), `HasKLPropertyAt f x₀` ([ABS, Definition 2.4], [BST, Definition 2.3]; `x₀ ∈ dom ∂_L f`
  as `(∂_L f x₀).Nonempty`, `η` real, the neighbourhood as `∀ᶠ x in 𝓝 x₀`, the inequality `1 ≤ φ'(f x - f x₀) ‖u‖`
  for all `u ∈ ∂_L f x`) with the equivalence to the references' form with `dist (0, ∂_L f x) ∈ [0, ∞]`
  (`hasKLPropertyAt_iff_infEDist`), and `IsKLFunction` (KL at every point of `dom ∂_L f`; properness and lower
  semicontinuity are separate hypotheses). Basic results: KL at every noncritical point of `dom ∂_L f` with a
  linear `φ` [ABS, Remark 2.5 (a)], for every `f` (no lower semicontinuity needed); the Łojasiewicz functions
  `c s^(1-θ)`, `θ ∈ [0, 1)` [BST, Remark 3.4 (ii)], and the Łojasiewicz inequality `(f x - f x₀)^θ ≤ c ‖u‖` ⇒ KL;
  convex `f` with growth `f x ≥ f x₀ + c ‖x - x₀‖^p`, `p ≥ 1`, is KL at `x₀` with exponent `1 - 1/p`, so `‖·‖`
  (`θ = 0`) and `‖·‖²/2` (`θ = 1/2`) are KL functions in any real inner product space; the uniformized KL property
  on a compact set where `f` is constant [BST, Lemma 3.6], for every `f` in any real inner product space. The
  abstract convergence theorem [ABS, Theorem 2.9] as three theorems (`HasKLPropertyAt.summable_norm_sub_of_descent`,
  `.tendsto_of_descent`, `.isCriticalPoint_of_descent`) with (H1)–(H3) as in [ABS, Section 2.3] (values in `EReal`,
  `f (x 0)` may be `⊤`, no sign condition on `b`), for every `f` in any real inner product space: no lower
  semicontinuity, completeness or finite dimension is needed, since (H3) gives the cluster point and the convergence
  of the values. The bounded form `IsKLFunction.exists_tendsto_of_descent` (finite dimension, `f > ⊥`, (H3) along
  every convergent subsequence, as [BST, Lemma 3.5] gives for PALM), the abstract form of the argument of [BST,
  Theorem 3.1] and [ABS, Theorem 4.2]. Tools for package C: `antitone_of_descent`, `tendsto_apply_of_descent`,
  square-summable steps under (H1) with values bounded below (`summable_norm_sub_sq_of_descent`,
  `tendsto_norm_sub_of_descent`), `LowerSemicontinuousAt.exists_tendsto_of_descent` (real limit of the values, steps
  → 0 and `x (ψ j + 1) → z`), `Antitone.tendsto_of_tendsto_comp`, `isKLFunction_iff` (KL at critical points suffices),
  and the instance `instProperSpaceWithLpProd` (in `LimitingSubdifferential.lean`) for `WithLp p (H × K)`. The proximal
  point method
  for nonconvex `f` [ABS, Section 4]: sufficient decrease of an exact step `f p + ‖p - x‖² / (2γ) ≤ f x` for every
  `f`, (H3) for lower semicontinuous `f > ⊥` along every convergent subsequence ([ABS, Remark 5.2 (a)]), and
  convergence of bounded iterates `x (k + 1) ∈ prox_{γ_k f}(x k)`, `γ_k ∈ [γ₀, γ₁]`, to a critical point of a lower
  semicontinuous KL function `f > ⊥` (`proximalPoint_exists_tendsto_of_isKLFunction`; [ABS, Theorem 4.2] treats an
  inexact method for `f` continuous on its domain), and in any space at a KL cluster point, where lower
  semicontinuity alone suffices (`dom f ≠ ∅` and `f > ⊥` follow). Witnesses in
  `verify/NonVacuity.lean`: `|x|` and `‖x‖²/2` are KL functions, the uniformized property for `|x|` on `{0}`, the
  abstract theorem and both proximal point theorems for `‖x‖²/2` with the iterates `2⁻ᵏ`, and a staircase
  `1 / ⌊1 / |x|⌋` without the KL property at `0` [ABS, Remark 2.5 (d)]. Left out: the
  convergence rates under a Łojasiewicz exponent (finite, linear, sublinear; Attouch–Bolte 2009, [BST, Remark
  3.4]), done in M27-A; the KL property of semi-algebraic functions (done in M27-E)
  and of tame functions (needs o-minimal geometry); the local convergence theorems [ABS, Theorems 2.10, 2.12] and the
  inexact methods of [ABS, Sections 3–6]; the forward–backward method is item C. Neither the KL property nor the
  Łojasiewicz inequality is in Mathlib or an open Mathlib PR (searched for Kurdyka, Lojasiewicz, Łojasiewicz, KL
  property, desingularizing).
- [x] PALM / two-block coordinate descent (Bolte–Sabach–Teboulle 2014) and the nonconvex proximal gradient
  method under KL: sufficient decrease, subgradient bound, the limit set, finite length, convergence of the iterates.
  Done in `PALM.lean`, with `ClusterPoints.lean` and general tools in `KurdykaLojasiewicz.lean`, citing [BST] and
  [ABS] by the numbers of the authors' public versions. `ClusterPoints.lean`: for a bounded sequence in a proper
  metric space the set `ω` of cluster points is nonempty and compact, `dist (x k, ω) → 0`, and `ω` is connected if
  `dist (x (k + 1), x k) → 0` ([BST, Lemma 3.5 (ii), (iii), Remark 3.3]; Mathlib's `omegaLimit` has no
  connectedness result). In `KurdykaLojasiewicz.lean`: the proximal inequality of a linearized step (a proximal point
  of `s σ` at `x - s v` minimizes `σ y + ⟪y - x, v⟫ + ‖y - x‖² / (2 s)`, every `σ : H → EReal`), the convergence of
  the values along proximal steps at a point of lower semicontinuity, criticality of cluster points of descent
  sequences with convergent values (no KL needed), constancy of `f` on the cluster points of bounded descent
  sequences, and KL at isolated points of the domain; the proximal point results are their case `v = 0`. In
  `PALM.lean`: sufficient decrease of a proximal gradient step `σ p + h p + (1 / (2 s) - L / 2) ‖p - x‖² ≤ σ x + h x`
  ([BST, Lemma 3.2, Remark 3.2 (i)], every `s > 0`). PALM: the predicate `IsPALMSeq f g Φ' s t z` on
  `z : ℕ → WithLp 2 (H × K)` (steps `s k = 1 / c k`, `t k = 1 / d k`, partial gradients as the blocks of `Φ'`,
  proximal points through `IsProxAt`), for `f : H → EReal`, `g : K → EReal` and `Φ` with gradient `Φ'`; hypotheses
  in the generality of [BST, Assumption B]: block Lipschitz moduli `L₁ y`, `L₂ x`, steps with `γ s k L₁ (y k) ≤ 1`,
  `γ t k L₂ (x (k + 1)) ≤ 1`, `γ > 1`, `s k, t k ∈ [τ₀, τ₁]` (BST's `λ⁻`, `λ⁺`; `τ₀` serves in the decrease lemmas
  only for positivity), `Φ'` Lipschitz on bounded sets; each lemma takes the weakest form its proof needs. Results:
  sufficient decrease with the constant `(1 - 1/γ) / (2 τ₁)` for every `f`, `g` [BST, Lemma 3.3 (i)]; steps
  square-summable and `→ 0` for values bounded below along the iterates [Lemma 3.3 (ii)], and steps `→ 0` near a
  cluster point at which `f`, `g` are lsc and `> ⊥` (no lower bound); the subgradient bound [Lemma 3.4] with a
  Fréchet subgradient and the constant `M + 3 / τ₀`; the limit set [Lemma 3.5]: `Ψ (z k) → Ψ w` at every cluster
  point `w` (lower semicontinuity of `f`, `g` at `w` only), cluster points are critical (any Hilbert spaces), and
  for bounded iterates in finite dimension `Ψ` is finite and constant on them and they form a nonempty compact
  connected set; convergence [Theorem 3.1]: bounded iterates converge to a critical point of a KL function `Ψ` and
  have finite length, in finite dimension, through `IsKLFunction.exists_tendsto_of_descent`; the same at a KL
  cluster point in Hilbert spaces (finiteness of `f`, `g` somewhere follows from KL at the point); the special case
  of a globally Lipschitz `Φ'` and constant steps `τ L < 1` (optlib's setting); existence of PALM iterates for lsc
  prox-bounded `f`, `g` in finite dimension [Remark 3.1 (i)]. No convergence theorem assumes `f`, `g` or `Ψ`
  bounded below (BST does). The proximal gradient method for nonconvex `g` (`IsProxAt` iterates with steps
  `γ k ∈ [γ₀, γ₁]`, `γ₁ L < 1`, prefix `proxGrad_`), with the same results: sufficient decrease for every `g`,
  square-summable steps, steps `→ 0` near a cluster point, the subgradient bound `(1 / γ₀ + L) ‖x (k + 1) - x k‖`,
  `F (x k) → F w` at cluster points, cluster points critical, `F` constant on the connected set of cluster points,
  convergence of bounded iterates to a critical point of a KL function `f + g` [ABS, Theorem 5.1, Remark 5.2 (a)],
  [BST, Proposition 3.1] (`γ₁ L < 1` is the uniform form of BST's `t_k > L_h`), the form at a KL cluster point, and
  existence of the iterates; proved directly (a corollary of PALM with a trivial second block would need the KL
  property of `Ψ` on the product from that of `f + g`). It complements `forwardBackward_tendsto_sub_of_bddBelow`
  (convex `g`, `γ L < 2`, no KL, no boundedness, steps `→ 0`): for nonconvex `g`, with `γ₁ L < 1`, a KL function
  and bounded iterates, the iterates converge. Witnesses in `verify/NonVacuity.lean`: the indicator `ι` of
  `{-1, 1}` with `Φ (x, y) = (x - y)² / 2` on `ℝ²`, steps `3/4`, `γ = 4/3`, `L₁ = L₂ = 1` and the iterates
  `(1, -1), (-1, -1), …`; `x² / 2 + ι` on `ℝ` with steps `1/2` and the iterates `0, -1, -1, …` (KL since the domains
  are discrete); the smooth KL function `(x - y)² / 2` (Łojasiewicz exponent `1/2`, a line of critical points) with
  the PALM iterates `(-1/3 + (4/3) 4⁻ᵏ, -1/3 - (2/3) 4⁻ᵏ)` (steps `1/2`, `γ = 2`) and the gradient iterates
  `(1/2 + 2⁻ᵏ/2, 1/2 - 2⁻ᵏ/2)` (`L = 2`, step `1/4`). Left out: PALM with `p > 2` blocks [BST, Section 3.6], the
  convergence rates under a Łojasiewicz exponent [BST, Remark 3.4] (done in M27-A), the inexact forward–backward method of [ABS,
  Section 5] (with `g` continuous on its domain), and the projected gradient method [ABS, Theorem 5.3] as a separate
  statement (it is the case of an indicator; done in M27-E). optlib's `Optlib/Algorithm/BCD` (real valued `f`, `g`, global Lipschitz
  constant, constant steps) is covered; no proof was adapted from it. Mathlib has no PALM, block coordinate descent,
  alternating minimization or nonconvex proximal gradient method, and no open Mathlib PR proposes one (searched for
  PALM, block coordinate, coordinate descent, alternating minimization, proximal alternating, proximal gradient,
  forward-backward, Kurdyka, Lojasiewicz).
- [x] first-order conditions for smooth nonlinear programs: linearized cone, tangent cone ⊆ linearized cone, KKT
  under the Abadie condition, under LICQ and under linear constraints [Nocedal–Wright, Chapter 12]; the
  Mangasarian–Fromovitz condition; second-order necessary and sufficient conditions. Done in
  `NonlinearProgramming.lean`, citing [NW] by result: the program `min f` s.t. `c i = 0` (`i ∈ E : Set ι`),
  `c i ≥ 0` (`i ∉ E`) with finitely many `c : ι → H → ℝ` on a real Hilbert space, NW's signs (Lagrangian
  `f - ∑ λ i c i`, `λ i ≥ 0` for `i ∉ E`). Definitions: `feasibleSet`, `activeSet` (NW's `E ∪ {i | c i x = 0}`),
  `linearizedCone` (closed, convex), `LICQAt`, `MFCQAt`, `AbadieCQAt` (`posTangentConeAt Ω x = F(x)`, equivalent at
  feasible points to `F ⊆ T`, `abadieCQAt_iff`), `LinearCQAt` (affine active constraints), `nlpLagrangian`,
  `IsKKTPoint` (NW (12.34) with `∇f = ∑ λ i ∇c i`; `∇ₓL = 0` is `IsKKTPoint.fderiv_nlpLagrangian_eq_zero`),
  `criticalCone`. NW's tangent cone [Definition 12.2] is Mathlib's `posTangentConeAt`, proved literally
  (`mem_posTangentConeAt_iff_exists_seq_div`). First order: `T ⊆ F` with no differentiability hypothesis
  [Lemma 12.2 (i)], `⟪∇f, d⟫ ≥ 0` on the tangent cone [Theorem 12.3], KKT from `⟪∇f, d⟫ ≥ 0` on `F` with the
  library's nonhomogeneous Farkas lemma [Lemma 12.4], so KKT for a local minimizer on any set `s` with `F ⊆ T_s`
  (optlib's domain) and under Abadie, with no differentiability of the constraints; Lyusternik's theorem as a curve
  (`exists_hasDerivAt_eq_of_hasStrictFDerivAt`, since the docking pass after M26 from the Lyusternik–Graves
  theorem), its form for constraints with independent gradients, and the tangent cone of a level
  set `= ker G'`; MFCQ ⇒ `T = F` (the curve for the equality constraints, strict directions, closedness of the
  tangent cone), LICQ ⇒ MFCQ, so LICQ ⇒ `T = F` [Lemma 12.2 (ii)]; affine active constraints ⇒ `T = F` [Lemma 12.7];
  KKT under LICQ with unique multipliers [Theorem 12.1, Exercise 12.17], under MFCQ and for affine active
  constraints; under MFCQ the set of multipliers is bounded, closed and so compact, and nonempty at a local
  minimizer (one direction of [Gauvin1977]). These need `f` differentiable at `x`, the equality constraints strictly
  differentiable at `x`, the active inequality constraints differentiable at `x` and the inactive ones continuous at
  `x` (NW: `C¹`). Bridges to the convex case: Slater's condition (concave inequality constraints, affine equality
  constraints with independent gradients) ⇒ MFCQ, and KKT points of convex programs are global minimizers. Second
  order: Taylor's formula of order two with Peano remainder for `φ` differentiable near `x` with `fderiv ℝ φ`
  differentiable at `x` (`isLittleO_sub_sub_fderiv_fderiv`, through Mathlib's symmetry of the second derivative
  and the mean value theorem) and its form along a filter; the critical cone at a KKT point is
  `F ∩ {⟪∇f, w⟫ = 0}` [(12.54), (12.55)]; the necessary conditions under LICQ, `fderiv ℝ (fderiv ℝ L) x w w ≥ 0` on
  the critical cone [Theorem 12.5], with the Lyusternik curve for all active constraints, for `f` and the active
  constraints twice differentiable at `x` and the inactive ones continuous; the sufficient conditions with
  quadratic growth `f y ≥ f x + σ ‖y - x‖²` near `x` on `Ω` and a strict local minimizer [Theorem 12.6], no
  constraint qualification, `ProperSpace H`, for `f` and the `c i` with `λ i ≠ 0` twice differentiable at `x` and
  no hypothesis on the other constraints, through a cluster point of the directions `(y - x) / ‖y - x‖` instead of
  subsequences (NW: `C²`). Witnesses in `verify/NonVacuity.lean`: [NW, Example 12.1] (`min x₁ + x₂` on
  `x₁² + x₂² = 2`, nonconvex) with LICQ, the unique multiplier `λ = -1/2`, the Hessian of the Lagrangian equal to
  the identity, and the second-order necessary and sufficient conditions; [NW, Example 12.9] (`(1, 0)` a strict
  local minimizer of (12.72) with `λ = 0.3`, the Hessian `diag(-0.8, 1.4)` indefinite and positive on the critical
  cone `{(0, w₂)}`; NW print `-0.4` for the first entry, a misprint by their (12.73b)); KKT for an affine
  constraint, MFCQ from a Slater point there, and the KKT point a global minimizer; MFCQ without LICQ (`x ≥ 0`
  written twice) with a nonempty compact segment of multipliers; the cusp `x₂ ≥ -x₁²`, `x₂ ≤ x₁²` of
  [NW, Section 12.6], where Abadie holds but LICQ, MFCQ and the affine condition fail, with KKT under Abadie; and a
  degenerate problem without KKT multipliers (`min x` s.t. `-x² ≥ 0`, a one-dimensional form of [NW, (12.32)]:
  LICQ and Abadie fail and no multiplier exists). Left out: the converse of Gauvin's theorem (bounded multipliers
  ⇒ MFCQ), other constraint qualifications (Guignard, constant rank), the geometric condition `-∇f x ∈ N_Ω(x)`
  [NW, Section 12.7], sensitivity and duality [NW, Sections 12.8, 12.9], and second-order conditions under MFCQ
  (they need the max over the multiplier set). optlib's `Optlib/Optimality/Constrained_Problem.lean` is covered
  (there on `EuclideanSpace ℝ (Fin n)` with `C¹` data, a domain, and `F = T` as hypothesis of the KKT theorem); no
  proof was adapted from it. Mathlib has the Lagrange multiplier rule for equality constraints (its module lists
  KKT as a TODO) but no KKT conditions, constraint qualifications or second-order conditions; PR #45891 (merged
  after M17) added `HasDerivAt.mem_posTangentConeAt`, which replaced the library's local form in the docking pass
  after M17; no open PR covers the rest (searched for KKT,
  Karush, LICQ, Mangasarian, constraint qualification, tangent cone, Lagrange multiplier, Lyusternik, critical
  cone, second order optimality, Taylor second order).
- [x] ADMM with dual step `τ ρ`, `τ ∈ (0, (1 + √5) / 2)` (Fazel–Pong–Sun–Tseng 2013), and convergence of the primal
  iterates when the linear maps are injective. Done in `ADMMStep.lean`, citing [FPST, Theorem B.1] by the numbers of
  the authors' public version (new bib entry `FazelPongSunTseng2013`, Crossref-checked), for `min f x + g z` s.t. `A x
  + B z = c` in Hilbert spaces with `EReal`-valued convex `f`, `g`, the subproblems of `ADMM.lean` (iterates as
  `IsMinOn` hypotheses, no uniqueness or solvability for other data) and `y (k + 1) = y k + τ ρ r (k + 1)`. The bound
  `(1 + √5) / 2` is written as this expression (the golden ratio; Mathlib's `Real.goldenRatio` is the same abbrev, but
  its import pulls in Fibonacci and irrationality files), the names say `goldenRatio`. The Lyapunov inequality [FPST,
  (B.13)] with `S = T = 0`, `Σ_f = Σ_g = 0` for every `τ > 0` (`admm_norm_sub_sq_add_le`; FPST's multiplier is `-y`),
  from the monotonicity of `∂f`, `∂g` at the iterates, at the Kuhn–Tucker point and between consecutive `z`-iterates;
  for `0 < τ < (1 + √5) / 2` the Lyapunov function `admmLyapunov` (`‖y - y⋆‖² + τ ρ² ‖B z - B z⋆‖² + τ ρ² a ‖r‖²`)
  decreases by `τ ρ² α (‖r‖² + ‖B Δz‖²)` (`admmLyapunov_succ_add_le`, with the constants of
  `exists_admmLyapunov_constants`; FPST's cases (B.8), (B.9) in one lemma). If a Kuhn–Tucker point `(x⋆, z⋆, y⋆)`
  exists: `y k` converges weakly to a Lagrange multiplier of `(x⋆, z⋆)`, the residuals `A x k + B z k - c` and `B z (k
  + 1) - B z k` tend to `0`, and `f (x k) + g (z k)` tends to the optimal value
  (`admm_exists_tendsto_toWeakSpace_of_lt_goldenRatio`, cf. [FPST, Theorem B.1 (c), (B.14)]; in norm for
  finite-dimensional `K`, `admm_exists_tendsto_of_lt_goldenRatio`), with no lower semicontinuity, constraint
  qualification, injectivity or finite dimension (FPST assume all of them, and do not state the values): the weak
  limit comes from Salzo's form of Opial's lemma on the multipliers of `(x⋆, z⋆)` (the Lyapunov functions of two
  multipliers differ by `-2 ⟪y (k + 1), y₁ - y₂⟫` plus a constant), and weak cluster points are multipliers by the
  limit of the subgradient inequalities at the iterates (no closed graph of `∂f`, `∂g` needed). Primal convergence:
  for lower semicontinuous `f`, `g`, finite-dimensional `H`, `G` and injective `A`, `B` (FPST's positive definiteness
  of `λ A* A`, `λ B* B`), with any Hilbert space `K`, `(x k, z k, y k)` converges in norm to a Kuhn–Tucker point `(x',
  z', y')`, `y'` is a multiplier of `(x⋆, z⋆)`, and the values converge to `f x' + g z'`
  (`admm_exists_tendsto_of_injective_of_lt_goldenRatio`, [FPST, Theorem B.1 (c)]; the multipliers converge in norm
  because `y k - y 0` lies in the finite-dimensional `range A + range B + ℝ c`, new
  `tendsto_of_tendsto_toWeakSpace_of_forall_mem` in `WeakConvergence.lean`), and the case `τ = 1` in the form of
  `ADMM.lean` (`admm_exists_tendsto_of_injective`, derived from the general theorem). Shared with `ADMM.lean` (now
  public there): the optimality conditions of the subproblems for any multiplier update
  (`admm_hasSubgradientAt_fst_of_isMinOn`, `admm_hasSubgradientAt_snd_of_isMinOn`), the Lagrangian bounds
  (`add_sub_inner_le_of_hasSubgradientAt`, `add_sub_inner_le_of_kkt`, from which `isMinOn_add_of_eq_of_kkt` follows)
  and the squeeze of the values (`tendsto_add_of_hasSubgradientAt_of_kkt`, used by both convergence proofs). Witnesses
  in `verify/NonVacuity.lean`: `f = (x - 1)² / 2`, `g = z² / 2` on `ℝ`, `A = id`, `B = -id`, `c = 0`, `ρ = 1`, with
  the recursively defined iterates from `(0, 0)` for every `τ` and the Kuhn–Tucker point `(1/2, 1/2, 1/2)`: `τ = 3/2`
  (`(x 1, z 1, y 1) = (1/2, 1/4, 3/8)`) for the norm and the primal theorem, `τ = 1` for
  `admm_exists_tendsto_of_injective` (the branch `τ ≤ 1` of the constants). Left out: convergence with the semi-proximal
  terms `S`, `T` and the moduli `Σ_f`, `Σ_g` of FPST (the optimality conditions of such steps are in `ADMMErgodic.lean`
  since M21-G); `τ ∈ (0, 2)` when one block is
  absent [FPST, Theorem B.1 (d)]; convergence of `A x k`, `B z k` for `τ ≠ 1` (for `τ = 1` weakly in `ADMM.lean`): the
  counterexample in the module docstring of `ADMM.lean` has `y k = 0` and zero residuals, so its iterates are `τ`-ADMM
  iterates for every `τ`, and there `B z k` does not converge into the closure of the set of `B z⋆` of solutions, so
  only an unidentified limit could be stated, which for `τ ≠ 1` has no Douglas–Rachford proof here; primal convergence
  in infinite-dimensional `H`, `G`; an example where `τ ≥ (1 + √5) / 2` fails (a numerical search over the scalar
  quadratic problems `f = a x² / 2`, `g = b z² / 2`, `A = 1`, `B = -1` found no divergence for `τ < 2`, so none is
  claimed). The ergodic `O(1/N)` rate of [Beck, Theorem 15.4] was done in M21-G (`ADMMErgodic.lean`).
  Glowinski's book, the classical source of the bound `(1 + √5) / 2`, is not cited (no result number checked); FPST
  base their proof on ideas of Fortin–Glowinski. optlib's `Optlib/Algorithm/ADMM` (finite dimension, real-valued lsc
  `f`, `g`, injective `A`, `B`, a minimizer assumed to exist and a Kuhn–Tucker point given; its uniqueness condition
  `Admm_sub_Isunique` holds trivially) is covered; no proof was adapted from it. Mathlib has no ADMM, and no open
  Mathlib PR proposes one (searched for ADMM, alternating direction, method of multipliers, augmented Lagrangian,
  Lagrange multiplier).
- [x] accelerated methods: FISTA with variable steps and weights (the basis of backtracking), Nesterov's second
  method (Auslender–Teboulle), the three-sequence form as FISTA. Done in `AcceleratedVariants.lean`, with the general
  results in `Algorithms.lean`, citing [Beck, Chapter 10] and Tseng's 2008 manuscript [Tseng2008] by the numbers of
  its public version (new bib entries `Tseng2008` and `AuslenderTeboulle2006`, the latter Crossref-checked; Tseng
  relates his Algorithm 1 to Auslender–Teboulle, whose paper was not checked, so no result of it is cited). In
  `Algorithms.lean`: the fundamental inequality of the proximal gradient step under the sufficient decrease
  condition `f x⁺ ≤ f x + ⟪f' x, x⁺ - x⟫ + ‖x⁺ - x‖² / (2 γ)` [Beck, Theorem 10.16, (10.20)], with no Lipschitz
  constant and for any map `f'` (`proxGradStep_le_linearization_of_descent`, `proxGradStep_le_of_descent`), and
  `descent_lemma_of_mul_le_one` (steps `γ ≤ 1 / L` satisfy it); the proximal gradient method with variable steps
  under it, `F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 ∑_{k ≤ N} γ k)` for every `y ∈ dom g` (`ista_rate_of_descent`,
  [Beck, Theorem 10.21]); FISTA with variable steps under it and weights `γ (k + 1) (t (k + 1)² - t (k + 1)) ≤ γ k t
  k²`: the Lyapunov step `fista_lyapunov_succ_le_of_descent` (energy `2 γ k t k² (F (x (k + 1)) - F x⋆) + ‖t k x (k +
  1) - (t k - 1) x k - x⋆‖²`), `fista_lyapunov_le_of_descent` and the rate `fista_rate_of_descent`, `F (x (N + 1)) -
  F x⋆ ≤ ‖x 0 - x⋆‖² / (2 γ N t N²)` [Beck, Theorem 10.34]. The fixed-step results (`proxGradStep_le_linearization`,
  `proxGradStep_le`, `ista_rate`, `fista_lyapunov_succ_le`, `fista_lyapunov_succ_le_of_sq_sub_eq`,
  `fista_lyapunov_le`, `fista_lyapunov_le_of_sq_sub_eq`, `fista_rate`) are now derived from these, with unchanged
  statements; one private Lyapunov step serves both the minimizer and the equal-weights forms. In
  `AcceleratedVariants.lean`: `backtrack P s β` (the first trial step `s β^i` with `P`), `backtrack_spec` and
  `backtrack_steps_spec` (if `P` holds on `(0, δ]`, the step satisfies `P` and lies in `[min s (β δ), s]` [Beck, Remark
  10.19]; along a sequence that backtracks from the previous step, the steps are nonincreasing [Beck, Section 10.4.2],
  which the rates do not need [Beck, Remark 10.22]; generic in `P`, for reuse by the line-search item); the
  predicate `ProxGradSufficientDecrease f f' g x τ` [Beck, (10.20)] and `proxGradSufficientDecrease_of_mul_le_one`
  [Beck, Remark 10.17]; the proximal gradient method and FISTA with backtracking (Beck's procedures B2 and B3 for
  step sizes, `β = 1 / η`; both start each search at the previous step): `ista_rate_backtrack` (`‖x 0 - y‖² / (2 (N
  + 1) min τ (β / L))`, [Beck, Theorem 10.21]) and `ista_rate_backtrack_of_trial` (any trial steps `σ k ≥ min τ (β /
  L)`, so also restarts at `τ` and growing steps, [Beck, Remark 10.22]), `fista_rate_backtrack` (weights `t (k + 1)²
  - t (k + 1) ≤ t k²`, the proof of [Beck, Theorem 10.34] with [Beck, Remark 10.35]) and
  `fista_rate_backtrack_beckTeboulle`
  (`2 ‖x 0 - x⋆‖² / (min τ (β / L) (N + 2)²)`, [Beck, Theorem 10.34]; Beck's `α L_f` is `1 / min τ (β / L)`); FISTA
  with variable steps and weights `θ 0 = 1`, `θ k ∈ (0, 1]`, `(1 - θ (k + 1)) γ (k + 1) / θ (k + 1)² ≤ γ k / θ k²`
  (`fista_rate_of_weights_of_descent` under the sufficient decrease condition, `fista_rate_of_weights` for
  `0 < γ k ≤ 1 / L`; `θ N² / (2 γ N) ‖x 0 - x⋆‖²`, [Tseng2008, Algorithm 2] with variable steps, the bound (26) in
  the proof of [Tseng2008, Corollary 2 (a)], optlib's `NesterovAccelerationFirst`; it is `fista_rate_of_descent`
  with `t = 1 / θ`, and the translation is public: `fista_weights_inv_iff`, `fista_momentum_inv_eq`), with
  `two_div_add_two_pos_le_one` and `two_div_weights_le` (`θ k = 2 / (k + 2)` is admissible for nonincreasing steps,
  [Tseng2008, (19)]); the fixed step `1 / L` with `θ k = 2 / (k + 2)` is the existing `fista_rate_of_linear_two`;
  Nesterov's second method `y k = (1 - θ k) x k + θ k z k`, `z (k + 1) = prox_{(γ k / θ k) g} (z k - (γ k / θ k) f'
  (y k))`, `x (k + 1) = (1 - θ k) x k + θ k z (k + 1)`: the step inequality for any comparison point `w ∈ dom g`
  (`nesterovSecond_step_le`, [Tseng2008, (24)] without the term `Δ_f / θ`, under the sufficient decrease condition),
  the rate `θ N² / (2 γ N) ‖z 0 - x⋆‖²` under the sufficient decrease condition (`nesterovSecond_rate_of_descent`)
  and for `γ k ≤ 1 / L` (`nesterovSecond_rate`; the bound (26) in the proof of [Tseng2008, Corollary 1 (a)], optlib's
  `NesterovAccelerationSecond`), and `2 L ‖z 0 - x⋆‖² / (N + 2)²` for `θ k = 2 / (k + 2)`, `γ k = 1 / L`
  (`nesterovSecond_rate_two_div`); Tseng needs `f` smooth only on `dom g` for Algorithm 1, here `f` is smooth on
  `H`; the three-sequence form `threeSequence_eq` (`y (k + 1) = x (k + 1) + θ (k + 1) (1 / θ k - 1) (x (k + 1) - x
  k)`, the momentum of `fista_rate_of_weights`, for any rule computing `x (k + 1)`; Tseng uses these `z k` in the
  proof of [Tseng2008, Proposition 2]) with `threeSequence_rate_of_weights` (variable steps, weights in `(0, 1]`),
  `threeSequence_rate` (`θ k = 2 / (k + 2)`, step `1 / L`) and `acceleratedGradient_threeSequence_rate` (`g = 0`,
  optlib's `NesterovSmooth`). Since `θ 0 = 1`, `x 0` does not enter the second method or the three-sequence form
  (optlib and Tseng take `x 0 = z 0`), and the bounds use `z 0`. Witnesses in `verify/NonVacuity.lean`: `x² +
  ι_[0,1]` on `ℝ` with steps found by backtracking from `1` with `β = 1/3` (ISTA, FISTA with the Beck–Teboulle
  weights; at `1` the step `1` is rejected and `1/3` accepted, `backtrack_sqDecrease_one`), ISTA with the trial
  step `1` restarted in every iteration, with the steps `1/4,
  1/8, 1/8, …` below `1 / L` and `θ k = 2 / (k + 2)` (FISTA with weights in `(0, 1]`, Nesterov's second method, the
  three-sequence form), and the three-sequence form with `L = 4`. Left out: rates against any comparison point for
  variable steps (Tseng's case (20) with equality; the fixed-step form is `fista_rate_of_sq_sub_eq`); Tseng's
  Corollaries 1 (a) and 2 (a) themselves (best-iterate bounds against `ε`-minimizers) and his Bregman distances,
  non-Euclidean norms and constraint sets `X_k`; the second method with backtracking (`nesterovSecond_rate_of_descent`
  already takes the sufficient decrease condition, only the step sequence would be new); Armijo backtracking for
  gradient descent as a separate statement (it is `ista_rate_backtrack` with `g = 0`, where
  `ProxGradSufficientDecrease` is Armijo's condition with the constant `1/2`); Armijo and Wolfe conditions for
  general descent directions are the line-search item, which can reuse `backtrack` and `backtrack_steps_spec`.
  optlib's `Optlib/Algorithm/Nesterov` (Hilbert spaces, convex real-valued `h`, the proximal minimizer as hypothesis,
  no lower semicontinuity) is covered for lower semicontinuous `h` (automatic in finite dimension); a form with the
  prox optimality condition as hypothesis is not stated; no proof was adapted from optlib, and its Lean files have no
  backtracking. Mathlib has no accelerated or proximal gradient method and no
  backtracking, and no open Mathlib PR proposes one (searched for FISTA, Nesterov, accelerated, backtracking, line
  search, Armijo, proximal gradient, gradient descent).
- [x] smaller items: strictly convex iff strictly monotone gradient; the first-order condition for quasiconvex
  functions; `(L/2)‖·‖² - f` convex iff `∇f` is `L`-Lipschitz for convex `f`; `prox` of `f + (l/2)‖· - a‖²`;
  subgradient method with steps `t_k → 0`, `∑ t_k = ∞` and with fixed-distance steps; Lipschitz iff bounded
  subgradients; `∂‖·‖` and `∂|·|`; LASSO as an example of ISTA and FISTA. Done, each in the file it belongs to.
  `SmoothConvex.lean` [BC, Proposition 17.10]: the strict gradient inequality
  `StrictConvexOn.add_hasGradientWithinAt_lt`, strict monotonicity of the gradient
  `StrictConvexOn.inner_sub_sub_pos_of_hasGradientWithinAt`, the converses `strictConvexOn_of_forall_add_inner_lt`
  (any map `f'`) and `strictConvexOn_of_inner_sub_sub_pos`, and the equivalences
  `strictConvexOn_iff_forall_add_inner_lt`, `strictConvexOn_iff_inner_sub_sub_pos`, on any convex set with
  Fréchet gradients within the set (Mathlib has only the one-dimensional `StrictMonoOn.strictConvexOn_of_deriv`;
  PR #41494 has the strict inequality with `fderiv`, whose name pattern is followed); the mean value theorem on a
  segment with gradients within `s`, `exists_mem_Ioo_sub_eq_inner_of_hasGradientWithinAt`, now also gives the
  convex and strongly convex converses `convexOn_of_inner_sub_sub_nonneg`, `strongConvexOn_of_mul_norm_sub_sq_le_inner`
  and their iff forms from gradients within `s` (was: gradients at the points); `HasGradientAt.hasGradientWithinAt`
  is public. `UniformConvexity.lean`: `QuasiconvexOn.apply_sub_nonpos_of_hasFDerivWithinAt` (`f' (y - x) ≤ 0` for
  `f : E → ℝ` quasiconvex on `s`, `x, y ∈ s`, `f y ≤ f x` and a Fréchet derivative within `s` at `x`, any real
  normed space), with the gradient forms `QuasiconvexOn.inner_sub_nonpos_of_hasGradientWithinAt` and
  `_of_hasGradientAt`; the necessary half of [ArrowEnthoven1961] (new bib entry, Crossref-checked). `Cocoercive.lean`:
  `convexOn_div_two_mul_norm_sq_sub` (an `L`-Lipschitz gradient within a convex set makes `(L/2)‖·‖² - f` convex
  there, no convexity of `f`, any sign of `L`) and `convexOn_div_two_mul_norm_sq_sub_iff` (for convex `f` and `L ≥
  0`; [Beck, Theorem 5.8] (i) ⇔ (v) in a Euclidean norm, (2.1.12) of [Nesterov, Theorem 2.1.5]), through the
  descent inequality and the Baillon–Haddad theorem; `norm_sq_le_two_mul_mul_sub_of_forall_le` and
  `norm_sq_le_two_mul_mul_sub_of_isMinOn`, `‖∇f x‖² ≤ 2 L (f x - m)` for every lower bound `m` (no convexity, `L ≥
  0`; for `L = 0` it gives `∇f x = 0`), with the forms `norm_sq_div_le_sub_of_forall_le`,
  `norm_sq_div_le_sub_of_isMinOn` (`‖∇f x‖² / (2L) ≤ f x - m`) for `L > 0`. `ProxCalculus.lean`:
  `isProxAt_add_mul_norm_sub_sq_iff` (every `f`, `l > -1`) and `ConvexFun.prox_add_mul_norm_sub_sq`,
  `prox_{f + (l/2)‖· - a‖²} x = prox_{(l+1)⁻¹ f} ((l+1)⁻¹ (x + l a))` for lsc convex `f` on a complete space, `l >
  -1` ([BC, Proposition 24.8 (i)] with `γ = 1`, `u = 0`, [Beck, Theorem 6.13]; [BC] has `l ≥ 0`), with no
  properness, through the new `prox_eq_prox_of_isProxAt_iff` (equal sets of proximal points, one existing, give
  equal `prox`). `Algorithms.lean` (subgradient method): `subgradientMethod_le_of_norm` (the basic inequality with
  `‖u k‖²`, from which `subgradientMethod_le` now follows); [Beck, Theorem 8.25] for `C = H`:
  `exists_subgradientMethod_lt_of_tendsto_div` and `subgradientMethod_tendsto_inf'_of_tendsto_div` (`∑ t k = ∞` and
  `∑ t k² / ∑ t k → 0`; the best value `min_{k ≤ N} f (x k)` tends to `f x⋆`),
  `exists_subgradientMethod_lt_of_tendsto_div_of_pos` (Beck's hypotheses: steps not all `0` and (8.28), through
  `tendsto_sum_atTop_of_tendsto_sum_sq_div`), `exists_subgradientMethod_lt_of_tendsto_zero` and
  `subgradientMethod_tendsto_inf'_of_tendsto_zero` (`t k → 0`, `∑ t k = ∞`, through
  `tendsto_sum_sq_div_sum_of_tendsto_zero`); `exists_subgradientMethod_lt_of_diminishing` (square-summable steps)
  is now derived from them; normalized steps as a variant of [Nesterov, Theorem 3.2.2], with a bound `G` on the
  subgradients along the iterates in place of Nesterov's Lipschitz constant on `B(x⋆, R)`:
  `exists_subgradientMethod_le_of_mul_norm_eq` (`t k ‖u k‖ = h k` whenever `u k ≠ 0`; a vanishing subgradient is a
  minimizer; bound `G (‖x 0 - y‖² + ∑ h k²) / (2 ∑ h k)`), `exists_subgradientMethod_le_of_mul_norm_eq_const`
  (fixed distance `h k = s`: `G ‖x 0 - y‖² / (2 N s) + G s / 2`, optlib's bound with `N = k + 1`) and
  `exists_subgradientMethod_lt_of_mul_norm_eq_of_tendsto_zero` (Nesterov's step lengths (3.2.14)); Lipschitz and
  subgradients [Beck, Theorem 3.61]: `LipschitzOnWith.norm_le_of_hasSubgradientAt` (a neighbourhood suffices, no
  convexity), `lipschitzOnWith_of_norm_le` (one subgradient of norm `≤ K` at each point of `U`; no convexity, `U`
  any set), `lipschitzOnWith_iff_norm_le` (convex `f : H → ℝ` continuous on an open `U`; Beck: proper convex `f :
  E → (-∞, ∞]` on `X ⊆ int dom f` in finite dimension) and `lipschitzWith_iff_norm_le` (global).
  `Subgradient.lean`: `subdifferential_norm_zero` (`= closedBall 0 1`), `subdifferential_norm_of_ne_zero`
  (`= {‖x‖⁻¹ • x}`) [BC, Example 16.32], `subdifferential_abs_zero` (`= Icc (-1) 1`), `subdifferential_abs_of_pos`,
  `subdifferential_abs_of_neg` [BC, Example 16.15]. The open Mathlib PR #39168 defines a predicate
  `Convex.IsAbsSubgradient` for `|·|` on `ℝ` and its lift `IsL1Subgradient` to `Fin n → ℝ`; our results are about
  `subdifferential` and cover every inner product space, so there is no shared name to use (recorded in the module
  docstring and in section 7 of `DESIGN.md`). `ProxActivation.lean`: `softThreshold τ x = x - max (-τ) (min x
  τ)`, with `prox_const_mul_abs` and `isProxActivation_softThreshold` stated with it. New file `Lasso.lean` [Beck,
  Example 10.38]: `hasGradientAt_norm_sub_sq_div_two` (`∇ (‖A · - b‖² / 2) = A† (A x - b)` for `A : H →L[ℝ] K`),
  `norm_adjoint_apply_sub_sub_le` (`‖A‖²`-Lipschitz, `‖A‖² = ‖A† A‖` by Mathlib), `convexOn_norm_sub_sq_div_two`;
  `prox_mul_sum_abs` (`prox_{τ ‖·‖₁}` is coordinatewise soft thresholding on `EuclideanSpace ℝ ι`, from
  `prox_sum_apply_euclideanSpace` and `prox_const_mul_abs`), `proxGradStep_mul_sum_abs`, `convexOn_mul_sum_abs`,
  `continuous_mul_sum_abs`; `ista_rate_lasso` (`γ > 0`, `γ ‖A‖² ≤ 1`, which allows `A = 0`) and
  `fista_rate_lasso` (step `1 / L` for any `L > 0` with `‖A‖² ≤ L`, Beck–Teboulle weights, every comparison point)
  with the iterations written with soft thresholding, as corollaries of `ista_rate_coe` and
  `fista_rate_beckTeboulle_of_mem_dom`. Witnesses in `verify/NonVacuity.lean`: `x²` strictly convex from its
  gradient; the first-order condition for the nonconvex quasiconvex `x³`; `‖∇(x²)‖` `2`-Lipschitz from the
  convexity of `‖x‖² - x² = 0`, and `(2x)² ≤ 4 x²`; the quadratic perturbation of `ι_[0,1]` with `l = 1` and with
  the nonconvex `l = -1/2`; `1/2 ∈ ∂|·| 0` and `∂‖·‖ e₀ = {e₀}` on `ℝ²`; the subgradient method for `x²` with
  steps `1 / (2 (k + 2))` and iterates `1 / (k + 1)` (best value `→ 0`), for `|x|` with fixed length `2` and
  iterates `(-1)ᵏ`, and for `|x|` with fixed length `1` from `10`, whose iterates reach `0` and take the
  subgradient `0`; `|·|` `1`-Lipschitz so subgradients bounded by `1`; ISTA (step `1/2`) and FISTA (`L = 2`) for
  `min (x₁ + x₂ - 1)² / 2 + ‖x‖₁ / 2` on `ℝ²` with the rank-one `A = ⟪(1, 1), ·⟫` (minimizers not `0`). Left out:
  the converse of the quasiconvex first-order condition (the sufficiency half of [ArrowEnthoven1961], for
  differentiable `f` on open convex sets; it needs a separate argument and nothing uses it); the general form of
  [BC, Proposition 24.8 (i)] with `γ ≠ 1`, a tilt and a constant in one statement (the tilt is
  `ConvexFun.prox_add_inner`, a constant `prox_add_const`, and `γ` multiplies an `EReal` sum); the subdifferential of
  `‖·‖₁` as a set and the LASSO optimality conditions (PR #39168's subject; ISTA and FISTA need only the prox); a
  separate `lasso` objective definition (the statements write `‖A x - b‖² / 2 + μ ∑ i, |x i|`). optlib's files
  `Optlib/Convex/ConvexFunction.lean` (strict part), `QuasiConvexFirstOrder.lean`, `Function/Lsmooth.lean`
  (`lipschitz_to_lnorm_sub_convex`, `lipshictz_iff_lnorm_sub_convex`), `Function/Proximal.lean`
  (`proximal_add_sq`), `Algorithm/SubgradientMethod.lean`, `Algorithm/LASSO.lean` and `Convex/Subgradient.lean`
  (`SubderivAt_of_norm_at_zero`, `SubderivAt_abs`) are covered; no proof was adapted from them. Mathlib and open
  Mathlib PRs were searched for strictly convex gradient, strict monotone gradient, quasiconvex, Lipschitz gradient,
  `LipschitzSmoothWith`, prox and proximal, subgradient method, subgradient, subdifferential, LASSO, soft
  thresholding and least squares gradient: only #41494 (strict gradient inequality with `fderiv`), #39574, #43429
  and #41501 (`LipschitzSmoothWith`, already followed) and #39168 (above) touch these items.
- [x] line search: Armijo and Wolfe conditions, existence of Wolfe steps, Zoutendijk's theorem, backtracking. Done in
  `LineSearch.lean`, citing [NW, Chapter 3] by result (numbers checked against the book). The predicates
  `ArmijoCondition f f' c₁ x p α` ((3.4)), `WolfeConditions` ((3.6)) and `StrongWolfeConditions` ((3.7)) on a step `α`,
  with the gradient `f'` as a separate map, and `StrongWolfeConditions.wolfeConditions` (along `⟪f' x, p⟫ ≤ 0`).
  Existence: every `α ∈ (0, δ]` satisfies the Armijo condition for `f` with a gradient at `x` and `c₁ < 1`
  (`exists_forall_armijoCondition`), so Armijo backtracking terminates (`armijoCondition_backtrack`, [NW, Algorithm
  3.1], with the library's `backtrack`); [NW, Lemma 3.1] for `f` with gradients along the ray `x + t p`, `t ≥ 0`,
  bounded below on it, `0 < c₁ < 1` (NW: `c₁ < c₂ < 1`, `f` `C¹`): for `c₁ ≤ c₂` a strong Wolfe step exists with no
  continuity of the gradient (`exists_strongWolfeConditions`; the step is an interior minimizer of `f (x + t p) - c₁ t
  ⟪f' x, p⟫` on `[0, T]`, where the graph lies strictly below the Armijo line and the tangent is parallel to it), and
  for `c₁ < c₂` an interval `(a, b)`, `0 < a < b`, of strong Wolfe steps if the slope `t ↦ ⟪f' (x + t p), p⟫` is
  continuous on `(0, ∞)` (`exists_Ioo_strongWolfeConditions`).
  Zoutendijk [NW, Theorem 3.2]: one step `c₁ (1 - c₂) ⟪f' x, p⟫² / ‖p‖² ≤ L (f x - f (x + α p))` from the Wolfe
  conditions and a Lipschitz bound between the two points only (`WolfeConditions.mul_inner_sq_div_le`, which also
  gives `L > 0`), and `∑ ⟪f' (x k), p k⟫² / ‖p k‖² < ∞` (`= ∑ cos² θ k ‖f' (x k)‖²`) for Wolfe steps `α k ≥ 0` along
  descent directions, `0 < c₁`, `c₂ < 1`, values bounded below along the iterates and `f'` `L`-Lipschitz on the level
  set `{f ≤ f (x 0)}` (`summable_inner_sq_div_norm_sq_of_wolfeConditions`; NW: `f` bounded below, `C¹` with a Lipschitz
  gradient on an open neighbourhood of the level set; here `f'` is any map and `f` need not be differentiable), and
  `f' (x k) → 0` under the angle condition `δ ‖f' (x k)‖ ‖p k‖ ≤ -⟪f' (x k), p k⟫` ([NW, (3.17), (3.18)],
  `tendsto_gradient_of_wolfeConditions`). Steepest descent with Armijo steps along `-f' (x k)` (`c₁ > 0`) bounded
  below by `ℓ > 0` and values bounded below give `∑ ‖f' (x k)‖² < ∞` with no differentiability
  (`summable_norm_sq_of_armijoCondition`); constant steps `γ < 2 / L` are Armijo steps with `c₁ = 1 - γ L / 2`, and
  `gradientDescent_summable_norm_sq` in `Cocoercive.lean` is now derived from it. For convex `f`, Armijo steps `0 ≤ α
  k ≤ τ` and any `c₁ > 0`: `(2 ∑_{k ≤ N} α k + τ / c₁) (f (x (N + 1)) - f y) ≤ ‖x 0 - y‖² + τ / c₁ (f (x 0) - f y)`
  (`steepestDescent_armijo_mul_sub_le`; the gradient inequality, the expansion of `‖x (k + 1) - y‖²`, and `α k² ‖f'
  (x k)‖² ≤ (τ / c₁) (f (x k) - f (x (k + 1)))`). Steepest descent with Armijo backtracking, for an `L`-Lipschitz
  gradient,
  trial steps `σ k ≥ min τ (2 β (1 - c₁) / L)` (a fixed `τ`, or the previous step, as in
  `ista_rate_backtrack_of_trial`) and steps `backtrack (ArmijoCondition f f' c₁ (x k) (-f' (x k))) (σ k) β`: the
  steps lie in `[min τ (2 β (1 - c₁) / L), σ k]` (`armijoCondition_backtrack_neg`, through
  `armijoCondition_of_mul_le`, the descent lemma), the decrease `f (x (k + 1)) ≤ f (x k) - c₁ min τ (…) ‖f' (x k)‖²`,
  and for values bounded below along the iterates `∑ ‖f' (x k)‖² < ∞`, `f' (x k) → 0`, with no convexity
  (`steepestDescent_armijo_summable`); for convex `f`, every `c₁ ∈ (0, 1)` and trial steps `σ k ≤ τ` the rate
  `f (x (N + 1)) - f y ≤ (‖x 0 - y‖² + τ / c₁ (f (x 0) - f y)) / (2 (N + 1) ℓ + τ / c₁)`
  (`steepestDescent_armijo_rate_of_le`); for convex `f` and `1/2 ≤ c₁ < 1` the rate `f (x (N + 1)) - f y ≤ ‖x 0 - y‖² /
  (2 (N + 1) min τ (2 β (1 - c₁) / L))` (`steepestDescent_armijo_rate`), derived from `ista_rate_of_descent` with `g =
  0` (for `c₁ ≥ 1/2` the Armijo condition along `-f' x` implies Beck's (10.20); for `c₁ = 1/2` the bound is that of
  `ista_rate_backtrack_of_trial`). Witnesses in `verify/NonVacuity.lean`, all for `x²` on `ℝ`: the strong Wolfe step
  `1/2` from `1` along `-1` (`c₁ = 1/4`, `c₂ = 1/2`) and an interval of them; Armijo backtracking from `1` with `β =
  1/3`, `c₁ = 1/2`, where the step `1` is rejected and `1/3` accepted (`backtrack_armijo_sq_one`), in the three
  steepest-descent theorems; Zoutendijk with the angle condition for the Wolfe steps `1/2` and the iterates `2⁻ᵏ`.
  Left out: the Goldstein conditions, the sharper bound with `τ (1 / c₁ - 2)` in place of `τ / c₁` (the reviews'
  form; the simpler one suffices for `O(1 / k)`), the rates of steepest descent with exact line searches, on
  quadratics [NW, Theorem 3.3] (Kantorovich's inequality) and near a nondegenerate minimizer [NW, Theorem 3.4], the
  line search algorithms with interpolation and zoom [NW, Section 3.5, Algorithms 3.5, 3.6], and Newton's method
  with Hessian modification [NW, Section 3.4]; all but the sharper bound and Section 3.5 were added in M17-I
  (`LineSearchRates.lean`, `NewtonLineSearch.lean`). Mathlib has no line search, and no open Mathlib PR proposes one
  (searched for Wolfe, Armijo, line search, Zoutendijk, steepest descent, descent direction); optlib has none;
  ReasBook's formalization of Sun–Yuan (branch v4.30.0) treats line searches in its Chapter 2 (found in M17-I).
- [x] stochastic gradient methods: rates in expectation for convex and strongly convex problems, almost sure
  convergence (Robbins–Siegmund). Done in `StochasticGradient.lean`, citing Bottou–Curtis–Nocedal
  [BottouCurtisNocedal2018] by the numbers of arXiv version 3 (checked against that text),
  Nemirovski–Juditsky–Lan–Shapiro [NemirovskiJuditskyLanShapiro2009] (numbers checked against the authors' public
  version) and Robbins–Siegmund [RobbinsSiegmund1971] without a result number (new bib entries, Crossref-checked).
  Setting: a probability space `(Ω, P)` with a filtration `ℱ : Filtration ℕ m0`, any real inner product space `H`
  (complete where a vector-valued conditional expectation or the descent lemma is needed), and the predicate
  `IsSGDSeq ℱ P α x g` (`x (k + 1) = x k - α k • g k`, `x 0` `ℱ 0`-measurable, `g k` `ℱ (k + 1)`-measurable,
  `x 0` and `g k` in `L²`); `x k` adapted and in `L²`, and all other integrability facts are derived. Unbiasedness is
  assumed in the scalar forms the proofs use, as inequalities, `⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]` and BCN's
  (4.7a) `μ ‖∇f (x k)‖² ≤ E[⟪∇f (x k), g k⟫ | ℱ k]` (which admits scaled directions); subgradients, lower bounds and
  the Polyak–Łojasiewicz inequality are needed only along the iterates and almost surely; the vector form
  `E[g k | ℱ k] = u` gives them by the pull-out property of the inner product
  (`condExp_inner_ae_eq_of_condExp_ae_eq`, `IsSGDSeq.condExp_inner_sub_ae_eq`, `IsSGDSeq.condExp_inner_gradient_ae_eq`,
  the last with `μ = 1` and equality). Results: (1) convex `f` (measurable, subgradients `u k ∈ ∂f (x k)`, minimizer
  `x⋆`, `E ‖g k‖² ≤ G²`): `2 ∑_{k<N} α k (E f (x k) - f x⋆) ≤ E ‖x 0 - x⋆‖² + G² ∑ α k²`
  (`two_mul_sum_mul_integral_sub_le`, NJLS (2.14)), the best iterate and the weighted average
  (`exists_integral_sub_le`, `integral_average_sub_le`, NJLS (2.15), (2.16); their (2.18) (a) with the diameter);
  for `m`-strongly convex `f` and steps `β / (γ + k)` with `2 m β > 1`, `2 m α 0 ≤ 1`,
  `E ‖x k - x⋆‖² ≤ max (β² G² / (2 m β - 1)) (γ E ‖x 0 - x⋆‖²) / (γ + k)`
  (`integral_norm_sub_sq_le_div_of_strongConvexOn`, NJLS (2.8)–(2.10); no measurability of `f`);
  (2) Robbins–Siegmund for deterministic `a k`, `b k` (`ae_tendsto_and_summable_of_condExp_le`: nonnegative adapted
  `V`, `c`, `V k` integrable, `E[V (k+1) | ℱ k] ≤ (1 + a k) V k + b k - c k` a.s.; `V k` converges and `∑ c k < ∞`
  a.s.), through Mathlib's `Submartingale.exists_ae_tendsto_of_bdd` for the nonnegative supermartingale
  `V k / π k + ∑_{j<k} c j / π (j+1) + ∑_{j≥k} b j / π (j+1)`, `π k = ∏_{j<k} (1 + a j)`; the integrability of `c k`
  is derived; almost sure convergence of SGD for `∑ α k² < ∞` and `E[‖g k‖² | ℱ k] ≤ A ‖x k - x⋆‖² + B`
  (deterministic `a k = A α k²`, `b k = B α k²`): `‖x k - x⋆‖` converges and `∑ α k ⟪u k, x k - x⋆⟫ < ∞` a.s. when
  `⟪u k, x k - x⋆⟫ ≥ 0` (`ae_tendsto_norm_sub_and_summable`), `x k → x⋆` a.s. when `m ‖x k - x⋆‖² ≤ ⟪u k, x k - x⋆⟫`,
  `m > 0`, `∑ α k = ∞` (`ae_tendsto_of_mul_norm_sq_le`), and the forms for convex `f`
  (`ae_tendsto_norm_sub_of_hasSubgradientAt` with `∑ α k (f (x k) - f x⋆) < ∞`, `ae_frequently_lt_of_hasSubgradientAt`:
  `liminf f (x k) = f x⋆` a.s. for `∑ α k = ∞`) and for strongly convex `f` (`ae_tendsto_of_strongConvexOn`, with
  subgradients); (3) `f` with an `L`-Lipschitz gradient: BCN's Lemma 4.4 in conditional expectation and in
  expectation (`condExp_comp_succ_le`, `integral_comp_succ_le`, under (4.7a) and (4.9)); under the
  Polyak–Łojasiewicz inequality (4.12), which strong convexity gives (`two_mul_mul_sub_le_norm_sq_of_strongConvexOn`),
  Theorem 4.6 (`integral_sub_le_of_polyakLojasiewicz_of_const`) and Theorem 4.7
  (`integral_sub_le_div_of_polyakLojasiewicz`), both with the extra hypothesis `α c μ ≤ 1`, which cannot be dropped
  (`f = 0`, `g = 0`, `M > 0`, `M_G = 0`, large `c`) and which BCN derive in (4.16) from `M_G ≥ μ²` and `c ≤ L`
  (`mul_mul_le_one_of_mul_mul_le`; `c ≤ L` for strongly convex `f` on a nontrivial space,
  `le_of_strongConvexOn_of_lipschitz`), with iterates from `0`; in BCN's form with strong convexity and `μ² ≤ M_G`
  (`integral_sub_le_of_strongConvexOn_of_const`, `integral_sub_le_div_of_strongConvexOn`);
  (4) nonconvex `f`: `∑_{k<N} α k E ‖∇f (x k)‖² ≤ 2 (E f (x 0) - f_inf) / μ + L M / μ ∑ α k²` for `α k L M_G ≤ μ`
  (`sum_mul_integral_norm_sq_le`), Theorem 4.8 (`sum_integral_norm_sq_le_of_const`), (4.30a) with the condition only
  eventually (`summable_mul_integral_norm_sq`, no sign condition on `M`), (4.30b)
  (`tendsto_sum_mul_integral_norm_sq_div`) and Theorem 4.9 as `∃ᶠ k, E ‖∇f (x k)‖² < ε`
  (`frequently_integral_norm_sq_lt`). Helpers: in `Algorithms.lean` `abs_le_of_lipschitz_gradient` (quadratic growth
  with `L / 2`), `continuous_of_lipschitz_gradient`, `two_mul_mul_sub_le_norm_sq_of_strongConvexOn`,
  `sub_le_inner_of_hasSubgradientAt` and `exists_le_div_of_two_mul_sum_mul_le` (the best iterate, now also used by
  `exists_subgradientMethod_le`); here `le_add_pow_mul_of_le_mul_add` and `le_div_of_le_mul_add` (the two
  recursions), `frequently_lt_of_summable_mul` and `mul_norm_sub_sq_le_inner_of_strongConvexOn`. Witnesses in
  `verify/NonVacuity.lean`: SGD on `x²` with the noisy gradients `2 x k + ξ (k + 1)` for independent fair signs
  `ξ k = ±1` (the product of fair coins, Mathlib's `Measure.infinitePi`, the natural filtration,
  `iIndepFun.condExp_natural_ae_eq_of_lt`), from `x 0 = 1`, with the steps `1 / (4 + k)` (the convex bound, the
  weighted average, the strongly convex rate, almost sure convergence and `liminf`, Theorems 4.7, 4.9 and (4.30b))
  and `1/4` (Theorem 4.6 in both forms, Theorem 4.8); the noise is nondegenerate at every step. Left out:
  Robbins–Siegmund with adapted random `a k`, `b k` (needs a localization by stopping times; the SGD applications
  need only deterministic ones), mirror descent and NJLS's step policies (special `α k` in the bounds above), NJLS's
  (2.13) for smooth strongly convex `f` (the distance bound with `f x ≤ f x⋆ + L / 2 ‖x - x⋆‖²`), almost sure
  convergence to a random minimizer for convex `f` with several minimizers in finite dimension (needs the distances to
  all points of a countable dense subset of the minimizers to converge simultaneously, and a cluster-point argument;
  not cheap), rates of averaged iterates for strongly convex objectives, BCN's
  Corollaries 4.11, 4.12 and the mini-batch, noise-reduction and second-order methods of BCN Sections 5–6, and
  convergence of the iterates for nonconvex objectives. Neither Mathlib nor an open Mathlib PR has the
  Robbins–Siegmund lemma or stochastic approximation (searched for Robbins, Siegmund, Robbins-Monro, almost
  supermartingale, supermartingale convergence, nonnegative supermartingale, stochastic approximation, stochastic
  gradient, SGD; only Ville's inequality, #45429, concerns nonnegative supermartingales); optlib has no stochastic
  methods; ReasBook has the stochastic projected subgradient method in expectation ([Beck, Theorem 8.35]) and stochastic
  complexity bounds for an augmented Lagrangian method, but no Robbins–Siegmund lemma was found (text search of its
  version branches, 2026-12-26).
- [x] quasi-Newton methods: the BFGS update (secant equation, positive definiteness under the curvature condition),
  global convergence for strongly convex functions with Wolfe steps, the Dennis–Moré characterization of
  superlinear convergence. Done in `QuasiNewton.lean`, citing [NW, Chapters 3, 6] by result (numbers checked against
  the book) and Byrd–Nocedal–Yuan [ByrdNocedalYuan1987] and Dennis–Moré [DennisMore1974] as sources without numbers
  (new bib entries, Crossref-checked). Hessian approximations are `E →L[ℝ] E`, rank-one terms Mathlib's
  `InnerProductSpace.rankOne`, symmetry `LinearMap.IsSymmetric`, positive definiteness `∀ z ≠ 0, 0 < ⟪B z, z⟫`.
  Updates, in any real inner product space: `bfgsUpdate B s y = B - (B s)(B s)ᵀ / ⟪s, B s⟫ + y yᵀ / ⟪y, s⟫` ((6.19))
  and `bfgsInvUpdate Hm s y = (I - ρ s yᵀ) Hm (I - ρ y sᵀ) + ρ s sᵀ` ((6.17)), with their formulas and quadratic
  forms; the secant equations `B⁺ s = y` ((6.6)) and `H⁺ y = s`; symmetry preserved (`isSymmetric_bfgsUpdate`,
  `isSymmetric_bfgsInvUpdate`); positive definiteness preserved under `⟪y, s⟫ > 0` ([NW, Section 6.1]; for `H⁺` with
  no symmetry of `Hm`, for `B⁺` with symmetric `B`); the two updates inverse to each other
  (`bfgsUpdate_apply_bfgsInvUpdate_apply`: `B (Hm z) = z` and symmetric `B` give `B⁺ (H⁺ z) = z`); Wolfe steps give
  `(c₂ - 1) α ⟪f' x, p⟫ ≤ ⟪y, s⟫` and `⟪y, s⟫ > 0` ((6.7), (6.8), `WolfeConditions.inner_sub_smul_pos`); along the
  method with Wolfe steps all `B k` stay symmetric positive definite, `⟪f' (x k), p k⟫ ≤ 0`, with `< 0` where the
  gradient does not vanish, and after a zero gradient `p k = 0`, `s = y = 0`, `bfgsUpdate B 0 0 = B`, so the method is
  stationary (`bfgs_isSymmetric_and_pos`, `bfgsUpdate_zero_zero`). In finite dimension: the Weinstein–Aronszajn identity for linear maps
  (`det_one_add_comp_comm`, from `Matrix.det_one_add_mul_comm`), the rank-two determinant formula, `0 < det B`
  (`det_pos_of_isSymmetric`) and `log det B + dim E ≤ trace B` for symmetric positive definite `B`
  (`log_det_add_finrank_le_trace`, so `ψ ≥ dim E`, NW's Exercise 6.9; Mathlib's spectral theorem), `trace B⁺`
  ((6.44)), `det B⁺ = det B ⟪y, s⟫ / ⟪s, B s⟫` for symmetric `B` with `⟪s, B s⟫ ≠ 0` ((6.45); for singular `B` both
  sides vanish), and the step `ψ B⁺ ≤ ψ B + (M - 1 - log m) + log cos² θ` of `ψ = trace - log det` ((6.50) with (6.43)
  and Exercise 6.8, the per-step form of (6.51), `trace_sub_log_det_bfgsUpdate_le`). Global convergence [NW, Theorem 6.5]: `liminf ‖f' (x k)‖ = 0` (as `∃ᶠ
  k, ‖f' (x k)‖ < ε` for every `ε > 0`) for the method `B k (p k) = -f' (x k)`, `x (k + 1) = x k + α k p k`, `B (k +
  1) = bfgsUpdate (B k) (x (k + 1) - x k) (f' (x (k + 1)) - f' (x k))`, Wolfe steps (`0 < c₁`, `c₂ < 1`) and values
  bounded below along the iterates, for any map `f'` that is `m`-strongly monotone and
  `1/M`-cocoercive on the level set (NW's (6.40), (6.41); `bfgs_frequently_norm_lt`, no differentiability of `f`;
  the counting step is `exists_frequently_le_of_sum_neg_log_le`); `x k → x⋆` with `x⋆` the minimizer, which exists
  and is unique, for `f` with a gradient, `StrongConvexOn` its level set (which includes convexity of the level set)
  and `f'` cocoercive there (`bfgs_tendsto`), or `L`-Lipschitz there (`bfgs_tendsto_of_lipschitzOn`, cocoercive with
  `M = L² / m`; NW's (6.39) gives it with `L = M`), and for `f` strongly convex on `E` with a Lipschitz gradient
  (`bfgs_tendsto_of_strongConvexOn`). The convergence theorems take `ProperSpace E`; no gradient needs to be
  nonzero. NW's Assumption 6.1 (`C²`, Hessian bounds on a convex
  level set) gives these hypotheses; no second derivative is used. The theorem is stated for the `B`-form, in which
  NW prove it; the `H`-form of Algorithm 6.1 is the same method when `B 0 (H 0 z) = z`, by
  `bfgsUpdate_apply_bfgsInvUpdate_apply` (the right-inverse direction; the left inverse is not stated), but a
  separate statement in the `H`-form is not given. Dennis–Moré [NW,
  Theorem 3.7] (the iff; NW's Theorem 3.6 is the related admissibility of the unit step) for any map `G` between real
  normed spaces with a derivative `A` at its zero `x⋆` (NW: `G = ∇f`, `f` `C²`, `A = ∇²f x⋆` positive definite), the
  iteration `x (k + 1) = x k + p k`, `B k (p k) = -G (x k)`, `x k → x⋆`: `(B k - A) (p k) = o(p k)` implies
  `x (k + 1) - x⋆ = o(x k - x⋆)` if `μ ‖v‖ ≤ ‖A v‖`, `μ > 0` (`isLittleO_sub_of_dennisMore`), the converse holds with
  no condition on `A` and without the hypothesis `x k → x⋆`, which follows from the superlinear rate
  (`dennisMore_of_isLittleO_sub`, `tendsto_of_isLittleO_sub`), the iff (`isLittleO_sub_iff_dennisMore`) and its form
  for injective `A` in finite dimension (`isLittleO_sub_iff_dennisMore_of_injective`, `ProperSpace E`). Witnesses in
  `verify/NonVacuity.lean`: one BFGS step on `ℝ²` from `B = id` with `s = (1, 0)`, `y = (2, 1)` (positive definite,
  secant equation, determinant `2`; `B⁺ = [[2, 1], [1, 3/2]]`); a BFGS run for `x²` on `ℝ` from `B 0 = id` with the
  Wolfe steps `1/4, 1/2, 1/2, …`, the iterates `2⁻ᵏ` and `B k = 2 id` for `k ≥ 1`, in
  `bfgs_tendsto_of_strongConvexOn` (in one dimension BFGS is the secant method); a BFGS run for `x₁² + 2 x₂²` on `ℝ²`
  from `(1, 1)` with `B 0 = id` and exact line searches (steps `5/18`, `9/20`; `x 1 = (4/9, -1/9)`, `B 1 = [[46, 22],
  [22, 169]] / 45`, checked in Lean), which reaches the minimizer after two steps and stays there; Dennis–Moré for
  `G = id` on `ℝ²` with `B k = diag (1 + 2⁻ᵏ, 2)` from `e₀`, superlinear although `B k` does not converge to `id`, with
  both directions of the iff. Left out: the superlinear convergence of BFGS [NW, Theorem 6.6] (Lipschitz Hessian at `x⋆` and the
  summability (6.52), whose proof NW omit), the R-linear rate behind (6.52), the admissibility of the unit step [NW,
  Theorem 3.6] (added in M17-I, `NewtonLineSearch.lean`), the `H`-form of the convergence theorem as a separate statement, DFP, SR1 and the Broyden class, the
  variational characterization (6.16), limited-memory BFGS. Mathlib has no quasi-Newton method, BFGS update or
  Dennis–Moré theorem, and no open Mathlib PR proposes one (searched for BFGS, quasi-Newton, Dennis, superlinear,
  secant); the open PR #34875 (Sherman–Morrison for matrices) and the closed PR #43776 (rank-one determinant formula)
  touch the determinant computation. optlib has no quasi-Newton methods; ReasBook's formalization of Sun–Yuan
  (branch v4.30.0) treats them in its Chapter 5 (found in M17-I).

## M17. Further gaps from the textbooks

A survey of 2026-12-03 compared the library with the tables of contents of its reference texts and cross-checked
every numbered citation (no wrong number found); its coverage estimates are in the next section. The packages below
were selected from its proposals; the emphasis is on global optimization and on linear and nonlinear optimization,
as completely as possible. They are done
in this order, each with a review.

Fixed points, monotone operators and first-order methods:
- [x] A. quasi-Fejér sequences and the inexact Krasnosel'skiĭ–Mann iteration [BC, Section 5.4]. Done in
  `QuasiFejer.lean`: the deterministic lemma [BC, Lemma 5.31] (`exists_tendsto_and_summable_of_succ_le`, proved
  anew: the Robbins–Siegmund lemma of `StochasticGradient.lean` goes through martingales); `QuasiFejerMonotone x C`
  as [BC, Definition 5.32] (squared distances, errors `ε ≥ 0` summable and depending on `z ∈ C`), implied by
  Fejér monotonicity and by the unsquared form `‖x (k + 1) - z‖ ≤ ‖x k - z‖ + ε k`; [BC, Theorem 5.33] (i), (ii),
  (iv) (convergence of `‖x k - z‖`, boundedness, weak convergence to a point of `C` iff the weak sequential
  cluster points lie in `C`) and the norm version in proper spaces; (iii), the convergence of `d_C (x k)`, for
  errors independent of `z` (squared and unsquared forms), since it fails for [BC]'s definition, even for closed
  convex `C`: `(-1)ᵏ e k` for an orthonormal sequence `e` is quasi-Fejér monotone with respect to `{0} ∪ {e j}`
  and to its closed convex hull, with `d_C` alternating between `0` and `1`
  (`quasiFejerMonotone_neg_one_pow_smul`, `quasiFejerMonotone_neg_one_pow_smul_closure_convexHull`, both from
  `quasiFejerMonotone_neg_one_pow_smul_of_forall_inner`; applied in `ℓ²` in `verify/NonVacuity.lean`; [BC]'s
  proof takes the infimum over `z` of inequalities whose errors depend on `z`). This does not affect [BC]'s
  applications: Section 5.5 uses only (i), (ii), (iv), and for the inexact iteration the error of (5.43) does not
  depend on the fixed point, so `d_{Fix T} (x k)` converges (`inexactKrasnoselskiiMann_tendsto_infDist`). The
  inexact Krasnosel'skiĭ–Mann iteration [BC, Proposition 5.34]: quasi-Fejér and `d_{Fix T}` convergent in every
  real normed space, `T x k - x k → 0` and weak convergence to a fixed point in Hilbert spaces, in norm in proper
  spaces; its relaxed form for `α`-averaged maps with `ρ k ∈ [0, 1 / α]` (not in [BC]; the reduction of
  [BC, Proposition 5.16]). `Fejer.lean` now shares the one-step inequality
  `LipschitzWith.norm_add_smul_sub_sub_sq_le`, the residual bound `inexactKrasnoselskiiMann_norm_sub_succ_le` (the
  exact `krasnoselskiiMann_norm_sub_succ_le` is its case `e = 0`) and the relaxation lemmas; its exact
  Krasnosel'skiĭ–Mann theorems are the case `e = 0` with equal hypotheses but stay, with their own short proofs,
  since the rate `krasnoselskiiMann_norm_sub_sq_mul_sum_le` and the splitting files use them. Witnesses: an inexact
  run for the projection onto `[0, 1]` with errors `1 / (k + 1)²`; a run with `t k = 1 / (k + 2)` and
  non-summable errors `e k = 1 / (k + 1)` (the phenomenon of [BC, Remark 5.35] with simpler data); the averaged
  form with `α = 1/2`, `ρ k = 3/2`; the run from `1`, which is quasi-Fejér but not Fejér monotone; the
  closed-convex counterexample in `ℓ²`. Reviewed (Claude): no wrong statement; acted on all findings (the
  counterexample for closed convex sets, `d_{Fix T}`, the normed-space generality, the witnesses, citations). Left
  out: the ergodic results of [BC, Section 5.5] (Theorem 5.36, Corollary 5.37), and the convergence of `d_C (x k)`
  in finite dimension for errors depending on `z`. Mathlib has no Fejér or quasi-Fejér sequences and no
  Krasnosel'skiĭ–Mann iteration; no open PR (searched 2026-12-03 for Fejer, Fejér, quasi-Fejer, Krasnoselskii,
  Krasnoselskii-Mann, Mann iteration, nonexpansive, fixed point iteration, averaged operator, Robbins Siegmund,
  almost supermartingale); optlib has none; ReasBook (v4.30.0) has [BC, Lemma 5.31, Definition 5.32, Theorems 5.33 and
  5.36, Proposition 5.34, Corollary 5.37], with Theorem 5.33 for errors independent of the point of `C` (an earlier
  record that it has none was wrong).
- [x] B. the projected subgradient method with Polyak and dynamic steps [Beck, Section 8.2]. Done in
  `ProjectedSubgradient.lean`, for real-valued `f` on a convex `C` with subgradients `u k ∈ ∂(f + ι_C) (x k)` (which
  contain Beck's `∂f (x k)`; only the values on `C` matter) and the step as the hypothesis `IsProxAt (convexIndicator
  C) (x (k + 1)) (x k - t k • u k)` (a nearest point; no completeness or closedness): the fundamental inequality
  [Beck, Lemma 8.11] and its strongly convex form; Polyak's step size (any `t k` where `u k = 0`): Fejér monotonicity
  with respect to the minimizers on `C`, `f (x k) → f⋆`, the best value within `G d(x 0, X⋆) / √N` [Beck, Theorem
  8.13], convergence of the iterates to a minimizer in proper spaces for `f` lower semicontinuous on a closed `C` (no
  convexity of `f`; [Beck, Theorem 8.17]) and weakly in Hilbert spaces for `f` moreover convex on `C`; the dynamic
  steps `1 / (‖u k‖ √(k + 1))` with the bound `G (‖x 0 - y‖² + 1 + log N) / (2 √N)` for the best value and, for convex
  `f`, the weighted average [Beck, Theorem 8.28], also for `N = 1`, from bounds for normalized steps and general
  weights; the strongly convex case with `t k = 2 / (σ (k + 1))`: `2 G² / (σ (k + 1))` for the best value and the
  average with weights `n`, and `2 G / (σ √(k + 1))` for their distance to the minimizer [Beck, Theorem 8.31] (the
  ergodic part for `k ≥ 1`, where Beck's weights are defined); constant, diminishing ([Beck, Theorem 8.25]) and
  normalized steps on `C`. The thirteen `subgradientMethod_*` theorems of `Algorithms.lean` moved here and are now the
  case `C = univ` of the projected ones, with names and statements unchanged (the step `x k - t k • u k` is its own
  nearest point in `H`); `Algorithms.lean` keeps the step-size lemmas and the Lipschitz characterization. The
  finite-horizon bounds hold for every best iterate (`∀ k < N, f (x m) ≤ f (x k)`) with `‖u k‖ ≤ G` only up to the
  horizon ([Beck, Remark 8.14]); the `∃ k < N` forms of the unconstrained method follow through
  `exists_forall_le_of_pos`. Witnesses: Polyak's step for `-x` on `[0, 1]` and, with active projections, for `-a` on
  `{a + b ≤ 1, b ≥ 0}` in `ℝ²` from `(0, 1)` (in one dimension Polyak's step never leaves `C`); constant and dynamic
  steps from `1/2` with active projections, also with iterates written as `prox ι01`; `x²` on `[1, 2]` from `2` with
  the strongly convex steps, every step projected back. Reviewed (Claude): no wrong statement; acted on all findings
  (non-degenerate and two-dimensional witnesses, best-iterate form, `G` up to the horizon, citations of the bounded
  basic inequality to the proof of [Beck, Theorem 8.25], names, the `prox` route, Beck's exact hypotheses of Theorem
  8.25 for the best value, a shared Jensen step, Mathlib's Gauss sum; Mathlib has no quadratic growth lemma for
  strongly convex functions, so `StrongConvexOn.mul_norm_sub_sq_le_sub_of_isMinOn` stays). Left out: the `O(1 / √k)`
  rate for compact `C` [Beck, Theorem 8.30] (done later in M21-C), the complexity form [Beck, Theorem 8.18] (a rewriting of the
  rate), and the convex feasibility problem with the greedy projection algorithm [Beck, Section 8.2.3] (needs the
  subdifferential of `max_i d_{S_i}`; alternating projections are in `BestApproximation.lean`). Mathlib has no
  subgradient method; no open PR (searched 2026-12-03 for subgradient method, projected subgradient, Polyak step,
  projected gradient, subgradient; only #45868 and #39168 on subgradients); optlib has the unconstrained method only;
  ReasBook (v4.30.0) has the projected method after [Beck, Chapter 8].
- [x] C. the conditional gradient (Frank–Wolfe) method [Beck, Chapter 13]. Done in `ConditionalGradient.lean`,
  for `F = f + g` on a convex set `C` of a real inner product space, `f` with an `L`-Lipschitz gradient within `C`
  (Beck: `L`-smooth on an open set containing `dom g`), `g : H → ℝ` convex on `C` (Beck's proper closed convex `g`
  with compact domain `C` enters as `fun x ↦ (g x).toReal`; `g = 0` is the classical method). A run is the predicate
  `IsCondGradSeq f' g C x p t` (`x 0 ∈ C`, steps `p k ∈ C` minimizing `⟪f' (x k), ·⟫ + g` on `C`, `x (k + 1) = x k
  + t k (p k - x k)`; existence of steps on compact `C` for `g` lower semicontinuous on `C`,
  `exists_isMinOn_inner_add`); the step rules are `t k = 2 / (k + 2)`, `t k = condGradAdaptiveStep …` or
  `IsExactLineSearchStep F …`, as a disjunction that may change from step to step. The conditional gradient norm
  `condGradGap` (the real supremum over `C`, Beck's Definition 13.2 and (13.4)): its value at a step, `S ≥ 0`,
  `S = 0` iff `-f' x ∈ ∂(g + ι_C) x` [Beck, Theorem 13.6], `F x - F y ≤ S x` for convex `f` and every `y ∈ C`
  [Beck, Lemma 13.12]; the fundamental inequality [Beck, Lemma 13.7] (from the new descent lemma on convex sets
  `Convex.descent_lemma` in `Algorithms.lean`, of which `descent_lemma` is now the case `C = H`), the adaptive and
  exact line search steps and the sufficient decrease [Beck, Lemma 13.8]; without convexity of `f`, for adaptive or
  exact steps and `Ω` a diameter bound [Beck, Theorem 13.9]: monotone values, strict decrease at non-stationary
  points, `S (x k) → 0` (no lower bound of `F` assumed: it follows from `Ω`, `L` and the step at `x 0`), the
  `O(1 / √k)` bound of the best `S` for `F ≥ m` on `C` (Beck's `F_opt` replaced by any lower bound), stationary
  cluster points for closed `C` and lower semicontinuous `g` (no compactness); for convex `f` and the steps `2 / (k +
  2)`, adaptive or exact line search [Beck, Theorem 13.14]: `F (x k) - F y ≤ 2 L Ω² / k` for every `y ∈ C`, and
  `S (x n) ≤ 8 L Ω² / (k - 2)` for some `n ∈ [⌊k / 2⌋ + 2, k]` with no minimizer assumed (the proof compares with
  `⨅ y : C, F y`), from [Beck, Lemma 13.13] for `p = 1` (Beck extends a lemma of Bach 2015); strongly convex sets
  `IsStronglyConvexSet σ C` [Beck, Definition 13.22] (convex for `σ ≥ 0`, `IsStronglyConvexSet 0 C ↔ Convex ℝ C`,
  monotone in `σ`, every set for `σ < 0`), closed balls `1 / r`-strongly convex [Beck, Example 13.24] (directly,
  not through Theorem 13.23), linear minimization over balls [Beck, Example 13.10], [Beck, Lemma 13.26], and the
  linear rate `(1 - λ)ᵏ`, `λ = min (σ δ / (8 L)) (1 / 2)`, for `g = 0`, `σ ≥ 0`, convex `f` with `‖f'‖ ≥ δ ≥ 0` and
  adaptive or exact steps [Beck, Theorem 13.27] (no compactness; every `y ∈ C` in place of a minimizer).
  Witnesses: `x² - x` on `[0, 1]` (generalized steps with `g = -x`) from `0` with the steps `2 / (k + 2)` (iterates
  `0, 1, 1/3, 2/3, …`), with exact line search (steps `1/2, 0, 0, …`), and with adaptive steps for `L = 4`
  (iterates `1/2 - 2^(-(k + 1))`, never stationary), including a stationary cluster point obtained from compactness;
  `‖y - (2, 0)‖² / 2` on the unit disk of `ℝ²` with adaptive steps from `(0, 1)` for the linear rate (in one
  dimension runs reach the minimizer after finitely many steps). Reviewed (Claude): no wrong statement, all
  constants and numbers confirmed; acted on all findings (the gap rate without a minimizer, no lower bound in Theorem
  13.9 (b), (d), redundant convexity hypotheses removed, the predicates `IsCondGradSeq`, `condGradAdaptiveStep`,
  `IsExactLineSearchStep`, the rename `condGrad_tendsto_condGradGap_zero`, non-degenerate and two-dimensional
  witnesses, a witness for exact line search, the reference to Bach, docs; `p = x ⇒ S = 0` is one lemma,
  `condGradGap_eq_zero_of_eq`, and the linear rate uses the sufficient decrease lemma). Left out: Canon and Cullum's
  negative result [Beck, Theorem 13.20] (needs Lemmas 13.15, 13.16 on series and the convergence of the iterates),
  the strong convexity of level sets [Beck, Theorem 13.23], the power method [Beck, Example 13.11], the randomized
  block method [Beck, Section 13.4] and [Beck, Lemma 13.13] for `p > 1` (only needed there), and Nesterov's analysis
  for Hölder continuous gradients [Nesterov, Section 6.4]. Mathlib has no conditional gradient method, Frank–Wolfe
  gap or strongly convex sets; no open PR (searched 2026-12-03 for Frank-Wolfe, Frank Wolfe, conditional gradient,
  linear minimization oracle, strongly convex set, duality gap; the only hit, #39030, is unrelated); optlib has none;
  ReasBook (v4.30.0) has the generalized conditional gradient method in finite dimension ([Beck, Theorems 13.6, 13.9,
  13.14, 13.27] with their lemmas; an earlier record that it has none was wrong).
- [x] D. cyclic monotonicity and Rockafellar's characterization of subdifferentials [BC, Sections 22.2–22.4],
  [R, Section 24]. Done in `CyclicMonotone.lean`, for operators `T : H → Set H` on a real inner product space:
  `IsNCyclicallyMonotone n T` (cycles `x : Fin n → H` closed by `finRotate n`; trivial for `n ≤ 1`, so
  `IsCyclicallyMonotone` agrees with [BC, Definition 22.13] for `n ≥ 2`), `IsCyclicallyMonotone`,
  `IsMaximalCyclicallyMonotone` (definitionally Mathlib's `Maximal IsCyclicallyMonotone T`,
  `isMaximalCyclicallyMonotone_iff_maximal`); `2`-cyclic = monotone, `n`-cyclic ⇒ `m`-cyclic for `m ≤ n`,
  subsets; `∂f` cyclically monotone [BC, Proposition 22.14] and paramonotone [BC, Example 22.4 (i)] for every `f`
  (no properness or convexity), `IsParamonotone` [BC, Definition 22.1 (i)] and [BC, Proposition 22.17] (maximally
  monotone + `3`-cyclically monotone ⇒ paramonotone). Rockafellar's antiderivative `rockafellarFunction T x₀ u₀`
  ([BC, (22.15)], chains from `(x₀, u₀)`, with the chain sums `rockafellarChainSum`): convex, lower semicontinuous, `0` at
  `x₀`, proper, `T ⊆ ∂f`, in every inner product space; hence [R, Theorem 24.8] (`T` cyclically monotone iff `T ⊆
  ∂f` for a proper lsc convex `f`), maximally cyclically monotone ⇒ `T = ∂f`, maximally monotone + cyclically
  monotone ⇒ `T = ∂f` (no completeness), and in Hilbert spaces [BC, Theorem 22.18], [R, Theorem 24.9]
  (`isMaximalCyclicallyMonotone_iff_exists_eq_subdifferential`). Uniqueness [BC, Proposition 22.19]: `∂f ⊆ ∂g` for
  proper lsc convex `f`, `g` on a Hilbert space implies `f = g + c` ([BC] assumes `∂f = ∂g`, [R]'s proof of
  Theorem 24.9 uses the inclusion on `ℝⁿ`; the library did not have it; proved by comparing the Moreau envelopes:
  `prox_{γg} = prox_{γf}` since `prox_{γf} x` exists, so the gradients agree, with their convergence as `γ ↓ 0`,
  instead of [BC]'s route through the conjugate), so the antiderivative of `∂f` is `f - f x₀`. Completeness cannot
  be dropped (a continuous linear functional on the finitely supported sequences that is not `⟪·, u⟫` has empty
  subdifferential, like twice it; recorded in the module docstring, not formalized). On `ℝ`: monotone = cyclically
  monotone [BC, Theorem 22.22] (proof by removing the lexicographic maximum of a rotated cycle) and maximally
  monotone operators are subdifferentials [BC, Corollary 22.23] (`ProxActivation.lean` keeps its explicit
  construction, which gives the function and needs no maximality argument; its docstring now points here).
  Linear `A : H →ₗ[ℝ] H` (no continuity): cyclically monotone iff Mathlib's `IsPositive` (symmetric, `⟪A x, x⟫ ≥
  0`), [R, Section 24] (the remark after Theorem 24.9; `⇒` for continuous `A` through the antiderivative, which is
  differentiable with gradient `A x`, and Mathlib's `second_derivative_symmetric`; for linear `A` through the
  compression of `A` to `span {v, w}`), with the form for `H →L[ℝ] H`. The rotation by `π/2` in an oriented plane (Mathlib's
  `Orientation.rightAngleRotation`) is maximally monotone but not `3`-cyclically monotone [BC, Example 22.15],
  and not paramonotone (so [BC, Proposition 22.17] needs its `3`-cyclic hypothesis).
  Witnesses: multiplication by `I` on `ℂ`; the antiderivative of `∂(x²)` from `(0, 0)` is `x²`; the floor function
  on `ℝ` is contained in a subdifferential; `x ↦ 2 x` is a subdifferential; the matrices `[[2, 1], [1, 2]]`
  (cyclically monotone) and `[[0, -1], [1, 0]]` (not); `x ↦ 2 x` as a linear map; `∂ι_[0,1]` paramonotone and
  maximally cyclically monotone, with Rockafellar's characterization; multiplication by `I` on `ℂ` not
  paramonotone; `x²` and `x² + 1`. Left out: the
  rotation by `θ` is `n`-cyclically monotone iff `θ ≤ π / n` [BC, Remark 22.16] (from the literature, no proof in
  [BC]), the Fitzpatrick functions of order `n` [BC, Exercises 22.9–22.14], and the order-theoretic description of
  monotone operators on `ℝ` [BC, Propositions 22.20, 22.21] (not needed by the proof). Mathlib has no cyclically
  monotone or maximally monotone operators; no open PR (searched 2026-12-03 for cyclically monotone, cyclic
  monotone, cyclical monotonicity, Rockafellar, subdifferential monotone, maximal monotone, monotone operator; the
  only hit, #46264, is on extreme subsets); optlib has none; ReasBook proves [R, Theorems 24.8, 24.9] (uniqueness
  for `∂f = ∂g`) on `Fin n → ℝ` with the dot product and the one-dimensional equivalence for `Fin 1 → ℝ`, with
  [R]'s proofs (not adapted). Reviewed (Claude): no wrong statement, no vacuity, all cited numbers confirmed; acted
  on all findings (dead code in the uniqueness proof and its attribution, the inclusion and completeness remarks,
  "every real inner product space" for [R, Theorem 24.8], `gra A ≠ ∅` dropped from [BC, Theorem 22.22], the merged
  cyclic-sum lemma, the names `rockafellarChainSum`, `sum_inner_finRotate_comp_perm`, the ReasBook scope,
  [BC, Proposition 12.33 (ii)], witnesses for maximal cyclic monotonicity and non-paramonotonicity, and the linear
  case for linear maps without continuity).
- [x] E. variational inequalities: Hartman–Stampacchia, Ky Fan's minimax inequality, Fan–Browder, Leray–Schauder
  (Granas–Dugundji). Done in three files, all numbers checked against Granas–Dugundji [GD]. `KyFan.lean`, in every
  real topological vector space (no Hausdorff condition): the KKM lemma in a nonempty compact convex set
  (`IsKKMMap.inter_iInter_nonempty_of_isCompact`, closed sets, points in the set; from the finite KKM lemma and
  compactness), Ky Fan's minimax inequality [GD, Theorems (7.1.5), (7.1.7)] at a level `c` with the two properties
  the proof uses (`exists_forall_le_of_isClosed_of_convex`: `{y ∈ C | φ x y ≤ c}` closed in `C`,
  `{x ∈ C | c < φ x y}` convex) and in the usual form (`φ` lower semicontinuous on `C` in `y`, Mathlib's
  `QuasiconcaveOn` in `x`), and the Fan–Browder theorem [GD, Theorem (7.1.2)] for `T x ∩ C` convex and nonempty and
  fibers open in `C`; in normed spaces Fan's best approximation theorem and Fan's fixed point theorem for maps
  pointing into a compact convex set [GD, Theorem (7.1.9)] ((5.8.4) in Hilbert spaces; the inward condition with
  any `t > 0`, which convexity reduces to [GD]'s segment). `VariationalInequality.lean`, for `F : H → H` on a real
  inner product space: the predicates `IsVISolution K F x`, `IsMintySolution K F x` and `IsHemicontinuousOn K F`
  ([GD]'s hemicontinuity, with `ContinuousOn.isHemicontinuousOn`); the solutions as `-F x ∈ N_K x`,
  `0 ∈ F x + N_K x`, nearest points `x` to `x - γ F x` (convex `K`, no completeness) and `P_K (x - γ F x) = x`
  (closed convex `K`, Hilbert); Hartman–Stampacchia on compact convex sets [GD, Theorem (5.8.3)] in every inner
  product space (from Ky Fan's inequality); the passage from `K ∩ closedBall x₀ R` to `K` under
  `⟪F x, x - x₀⟫ ≥ 0` on the sphere (`IsVISolution.of_inter_closedBall`), hence Hartman–Stampacchia on closed
  convex sets of proper spaces for continuous `F` with `{x ∈ K | ⟪F x, x - x₀⟫ < 0}` bounded (weaker than [GD]'s
  coercivity; `F = 0` qualifies); Minty's lemma (monotone ⇒ Minty solution; hemicontinuity at the point and convex
  `K` ⇒ solution, no monotonicity), convexity and closedness of the solution set, at most one solution for
  strictly monotone `F`; existence for monotone hemicontinuous `F` on nonempty bounded closed convex sets of
  Hilbert spaces (the Minty half-spaces are a KKM map of weakly closed sets and `K` is weakly compact, so the KKM
  lemma applies in `WeakSpace ℝ H`, the route of the hint to [GD, (D.4) of Section 4.6]; [GD] prove (4.4.6) with
  their elementary KKM principle (4.4.3)) and on closed convex sets with `{x ∈ K | ⟪F x, x - x₀⟫ < 0}` bounded;
  [GD, Theorem (4.4.6)] as stated there (`exists_isVISolution_sub_of_monotoneOn_of_coercive`: under [GD]'s
  coercivity, `F - u` has a solution for every `u`); a unique solution for strongly monotone `F`; monotone
  hemicontinuous `F` is maximal monotone (extending `IsMonotoneOp.isMaximalMonotone_of_continuous`); the
  Minty–Browder theorem [GD, Theorem (4.4.7)] for `IsMonotoneOp fun x ↦ {F x}`; Stampacchia's theorem
  [GD, Theorem (4.4.4)] for Mathlib's `IsCoercive` bilinear forms (equivalent to [GD]'s coercivity by
  homogeneity; Mathlib has Lax–Milgram, its case `K = H`); the nonexpansive fixed point theorem
  [GD, Theorem (4.4.8)] for maps pointing into a bounded closed convex `K`, with the public last step
  `IsVISolution.isFixedPt_of_exists_add_smul_mem` (for self-maps the Browder–Göhde–Kirk theorem
  [GD, Theorem (4.1.3)] in Hilbert spaces; item F adds the self-map corollary). Monotonicity on `K` is the
  hypothesis `0 ≤ ⟪x - y, F x - F y⟫`, the order of `isMonotoneOp_singleton_iff`. `LeraySchauder.lean`, in real
  normed spaces, from Schauder's theorem in [GD]'s form (no closed `C`, no completeness) by a Urysohn function
  instead of topological transversality: the nonlinear alternative [GD, Theorem (6.5.2)] (`U = C ∩ O`, `O` open,
  `0 ∈ U`, `f` compact on the closure of `U` in `C`: a fixed point, or `x = t f x` with `t ∈ (0, 1)` on the
  boundary of `U` in `C`) and its form for a closed ball, the conditions of Rothe and Altman
  [GD, Corollary (6.5.3)] for a positively homogeneous `p` vanishing only at `0`, the Leray–Schauder alternative
  [GD, Theorem (6.5.4)] for completely continuous `f` on a convex `C ∋ 0`, Schaefer's theorem (`C = E`), and
  [GD, Theorem (6.5.6)] (`y = x - μ f x` solvable for completely continuous `f` with quasinorm `< 1 / |μ|`, the
  quasinorm as the hypothesis `‖f x‖ ≤ c ‖x‖` for large `‖x‖` for every `c > q`). Witnesses: Ky Fan for
  `(y - 1/2) (x - y)` and Fan–Browder for `ball (1 - x) (1/2)` on `[0, 1]`; Fan's fixed point theorem for the
  non-self map `2 - 3 x` on `[0, 1]`; the solution `1/2` of the VI of `x - 1/2` on `[0, 1]` and its Minty form;
  `x + 1` on `[0, ∞)`; the monotone, not strongly monotone `x³ - 1` on `[0, ∞)`; `x - (2, 0)` on the unit disk of
  `ℝ²`; the unique solution for the strongly monotone `x - 1` on `[0, ∞)`; (4.4.8) for the non-self map `2 - x` on
  `[0, 1]`; `x + x³` is surjective (Minty–Browder); Stampacchia for `2 x y` on `[1, 2]` with `l x = 3 x` (interior
  solution) and `l x = 5 x` (boundary solution); Schaefer for `cos` and for the unbounded `1 - x`, the
  Leray–Schauder alternative for `1 / (1 + x)` on `[0, ∞)`, Rothe for `(1 - x) / 2` on `[-1, 1]`, Altman for
  `(1 + x) / 3` with `C = [0, ∞)`, the nonlinear alternative for the constant `2` on the unit ball, (6.5.6) for
  `x / 2 + 1`. Reviewed by Claude and by Gemini (Google): no wrong statement, all [GD] numbers and DOIs
  confirmed; acted on all findings (the predicate `IsHemicontinuousOn`, hemicontinuity only at the point in
  Minty's lemma, the monotonicity order and `IsMonotoneOp` in Minty–Browder, maximal monotonicity, coercivity
  with `< 0`, the faithful (4.4.6) with `u`, (5.8.4) in normed spaces through (7.1.9), the inward condition with
  `t > 0`, `Convex (T x ∩ C)` in Fan–Browder, the level-`c` form of Ky Fan's inequality and the note on
  `QuasiconcaveOn.convex_gt`, (6.5.6), the renames `..._of_continuousOn_of_coercive`,
  `..._of_monotoneOn_of_coercive`, `..._of_stronglyMonotoneOn`, docstrings on `IsCoercive`, (D.4), (4.1.3), the
  level `c = sup φ x x` and the spheres `dist x x₀ = R`, non-self maps, an unbounded Schaefer map, a boundary
  Stampacchia solution, `C ≠ univ` and `ℝ²` witnesses). The sphere lemmas stay public, as they are the general
  forms; the closedness argument of the nonlinear alternative stays as it is. Left out: the Fan coincidence
  theorem and the `F*`-map form of Fan–Browder [GD, Theorems (7.1.2), (7.1.3)], the two-function inequalities
  (7.1.6), (7.1.8) (Liu), von Neumann–Sion (7.1.4) (Mathlib has Sion's theorem, `Mathlib.Topology.Sion`), the
  inf–sup form of (7.1.7) (the existence form contains it); the elementary KKM principle (4.4.3) and the KKM route
  to Minty's theorem (4.4.9)–(4.4.11) (`Minty.lean` proves Minty's theorem); the Leray–Schauder principle (6.5.1)
  through admissible homotopies and essential maps (topological transversality, [GD, Section 6.4]) and (6.5.5)
  (needs Borsuk's antipodal theorem); variational inequalities in reflexive Banach spaces [GD, (D.4) of
  Section 4.6] and for set-valued or pseudomonotone operators. Mathlib has no KKM lemma, Ky Fan inequality,
  Fan–Browder theorem, variational inequalities, Leray–Schauder or Schaefer theorem (it has Sion's minimax theorem
  and Lax–Milgram); no open PR (searched 2026-12-03 for variational inequality, Ky Fan, minimax inequality,
  Hartman Stampacchia, Stampacchia, Leray Schauder, Schaefer fixed point, Fan Browder, KKM, Minty, Browder,
  nonlinear alternative, hemicontinuous, monotone operator, quasiconcave; the only related hits are the merged
  Sion PR #31560 and the open #39393 on von Neumann's theorem); optlib has none; in ReasBook no such existence theorem
  was found (text search of its version branches, 2026-12-26).
- [x] F. Browder–Göhde–Kirk [BC, Theorem 4.29] and Halpern iterations [BC, Section 30.1]. Done in
  `Halpern.lean`, for `T : H → H` nonexpansive on a real Hilbert space; the forms of [BC] for a self-map of a
  closed convex `D` (`LipschitzOnWith 1 T D`, `MapsTo T D D`) follow through `T ∘ P_D`, which is nonexpansive with
  the fixed points `D ∩ Fix T` (`fixedPoints_comp_prox_convexIndicator`); this is stated for Browder's theorem and
  for the Halpern–Wittmann theorem, the other results transfer in the same way. Fixed point sets: for `T`
  quasinonexpansive on `D` (the explicit inequality, no predicate; see DESIGN), `D ∩ Fix T` is closed for closed
  `D` in every normed group (no continuity; [BC, Proposition 4.23 (ii)]) and convex for convex `D`
  ([BC, Proposition 4.22]); for `T` nonexpansive on `D` [BC, Corollary 4.24] (no completeness); `(id + T) / 2` is
  firmly quasinonexpansive [BC, Proposition 4.2]; the fixed points of an average `∑ ω i S i` of quasinonexpansive
  maps with a common fixed point are the common fixed points [BC, Proposition 4.47] (on `H`). The
  Browder–Göhde–Kirk theorem [BC, Theorem 4.29] (`exists_isFixedPt_of_lipschitzOnWith_of_mapsTo`) as the case
  `t = 1` of the inward fixed point theorem of `VariationalInequality.lean`. The approximating curve
  [BC, Proposition 4.30]: existence and uniqueness of `z = ε u + (1 - ε) T z` for `ε ∈ (0, 1]` (Banach's fixed
  point theorem, in Banach spaces; on `D` for self-maps), the first identity of (iv), (v) `‖z ε‖ → ∞` as `ε ↓ 0`
  if `Fix T = ∅`, (vi) `‖u - z‖² + ‖z - y‖² ≤ ‖u - y‖²`, and (vii) Browder's theorem `z ε → P_{Fix T} u` as
  `ε ↓ 0`; the curve is a hypothesis for all small `ε > 0` (`∀ᶠ ε in 𝓝[>] 0`), so on `D` the anchor `u` may lie
  outside `D` (with the curve on all of `(0, 1)` this would force `u ∈ D`). A form of Xu's sequence lemma
  (`tendsto_zero_of_le_one_sub_mul_add`: `a (n + 1) ≤ (1 - γ n) a n + γ n b n + c n` eventually, `γ n ∈ [0, 1]`,
  `∑ γ n = ∞`, `limsup b n ≤ 0`, `∑ c n` summable; Xu's two cases combined, cited without a lemma number) and
  asymptotic regularity from a step recursion (`tendsto_sub_succ_of_norm_sub_succ_le`); the Halpern–Wittmann
  theorem [BC, Theorem 30.1] (`halpern_tendsto`, weights `t n ∈ [0, 1]` where [BC] has `(0, 1)`; on `D`
  `halpern_tendsto_of_mapsTo`), the variant under Xu's condition `t n / t (n + 1) → 1` (Xu, Bull. Austral. Math.
  Soc. 2002; `halpern_tendsto_of_tendsto_div`), and strong convergence of every asymptotically regular run
  (`halpern_tendsto_of_tendsto_sub`); [BC]'s proof is reorganized (one ball for all starts instead of the
  reduction to `x 0 = u`, both estimates (30.12) and (30.19) from the sequence lemma, the `limsup` (30.16) through
  weak cluster points). Halpern's iteration for averages of nonexpansive maps [BC, Corollary 30.2] and for averaged
  projections onto `m` closed convex sets, a strongly convergent algorithm for `P_{⋂ C i} u` (the sequence `x n`
  of [BC, Example 30.4], general weights). Haugazeau's method for the maps `(id + R i) / 2` of nonexpansive `R i`
  [BC, Remark 30.14] (`haugazeau_half_tendsto`, with a control as in Haugazeau's theorem) gives the strongly
  convergent forward–backward method [BC, Corollary 30.12] and the proximal gradient form
  `haugazeau_forwardBackward_tendsto` [BC, Example 30.13] (roles of `f`, `g` exchanged as everywhere in the
  library), both for `γ L ≤ 2` where [BC] has `γ L < 2` (the forward–backward step is nonexpansive up to the
  endpoint, `IsMaximalMonotone.lipschitzWith_forwardBackwardStep`). Item 2 of the task (the curve) is
  [BC, Proposition 4.30], not a result of Section 30.1. Witnesses: Browder–Göhde–Kirk for `1 - x` on `[0, 1]`;
  Halpern with `t n = 1 / (n + 2)` for the reflection of `ℝ²` in a line (fixed points: the line; its Picard
  iteration does not converge), also under Xu's condition; the form on `D = [0, 2]` with anchor `2` for a map
  nonexpansive on `D` but not on `ℝ`; the curve `1 + ε` for the projection onto `[0, 1]` with anchor `2`, the curve
  `1 + 2 ε` on `D = [0, 2]` with the anchor `3 ∉ D`; the unbounded curve `(1 - ε) / ε` of `x + 1`; averaged
  projections onto `[0, 1]` and `[1/2, 2]`; the strongly convergent forward–backward method for `∂ι_[0,1]` and
  `max (x - 1/2) 0` (zeros `[0, 1/2]`) and the proximal gradient form for `⟪e₀, x⟫²` on `ℝ²` (minimizers a line),
  both at the endpoint step `γ = 2 / L`. Reviewed by Claude and by Gemini (Google): no wrong statement, the
  M14 citation fix, all [BC] numbers and DOIs confirmed; acted on all findings (the attribution to Xu and the
  ratio condition to Xu 2002 (Bull. Austral. Math. Soc.), `c n ≥ 0` dropped from the sequence lemma, the domain
  forms of the fixed point set lemmas without completeness, closedness of `D` or continuity, `[NormedSpace ℝ H]`
  where no inner product is used, the curve for small `ε` only, `γ L ≤ 2`, [BC, Remark 30.14] with the family
  version, the renames `haugazeau_forwardBackward_tendsto` and `tendsto_sub_succ_of_norm_sub_succ_le`,
  `halpern_norm_sub_apply_le`, special cases and citations in the docstrings, non-degenerate witnesses with
  non-singleton solution sets, and the stale counts in the header of `verify/NonVacuity.lean`). Not done: a
  predicate for quasinonexpansive maps (recorded in DESIGN), and separate domain forms of the remaining results
  (they follow through `T ∘ P_D`). Left out: Dykstra's algorithm for `m` sets [BC, Theorem 30.7] (the bookkeeping
  of the `m` delayed corrections `q (n - m)` and [BC, Lemma 30.6] for general `m` make it a package of its own;
  `BestApproximation.lean` has two sets, and Example 30.4 and Haugazeau's [BC, Corollary 30.15] already give
  strongly convergent algorithms for `P_{⋂ C i}` with `m` sets), Halpern for compositions of averaged maps
  [BC, Corollary 30.3] and the sequence `y n` of [BC, Example 30.4] (both need [BC, Corollary 4.51] for `m` maps),
  items (i)–(iii), (viii)–(xii) of [BC, Proposition 4.30], and the Browder–Göhde–Kirk theorem in uniformly convex
  Banach spaces. Mathlib has no Browder–Göhde–Kirk theorem, Halpern iteration or approximating curve; it has the
  mean ergodic theorem [BC, Corollary 30.5] (`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`),
  the linear case with `t n = 1 / (n + 2)`. No open PR (searched 2026-12-03 for Browder Gohde Kirk, nonexpansive
  fixed point, nonexpansive, Kirk fixed point, Halpern, Wittmann, approximating curve, Dykstra; the only hit,
  #45387, is on row-stochastic matrices); optlib has none; ReasBook (v4.30.0) proves [BC, Theorem 4.29]; no Halpern
  iteration was found (text search of its version branches, 2026-12-26).

Global optimization (Horst–Tuy):
- [x] G. concave minimization: minima at extreme points, convex envelopes, simplicial bisection and simplicial branch
  and bound (Horst–Tuy, Chapters I, IV). Done in `ConcaveMinimization.lean` and `SimplicialBranchAndBound.lean`.
  Extreme points: the minimizers of a concave function form a face, and a lower semicontinuous concave function
  on a nonempty compact convex set of a Hausdorff locally convex space attains its minimum at an extreme point
  ([HT, Theorem I.1], Bauer's minimum principle; Mathlib's Krein–Milman lemma on the face of minimizers); on the
  convex hull of a finite set at a point of the set, with no continuity (Mathlib's
  `ConcaveOn.exists_le_of_mem_convexHull`; [HT, Section IV.4.2], (15)). Convex envelopes: `convexMinorants D f`
  and `convexEnvelope D f` (the pointwise supremum in `ℝ`, [HT, Definition IV.11]), real valued like [HT] (it is
  Rockafellar's `conv (f + ι_D)` on `D`); convex, below `f` and the greatest convex minorant on a convex `D` with
  `f` bounded below, with a characterization lemma; same infimum and every minimizer of `f` a minimizer of the
  envelope ([HT, Theorem IV.4], without compactness or semicontinuity); equal to `f` at extreme points
  ([HT, Corollary IV.4], proved with a two-valued convex minorant instead of Carathéodory); larger on smaller sets;
  envelope of a sum at least the sum; adding an affine function ([HT, Theorem IV.9]). For `f` concave on the convex
  hull of finitely many points: the envelope at `x` is the infimum of `∑ w i f (v i)` over the weights representing
  `x`, and the infimum is attained ([HT, Theorem IV.6], Falk–Hoffman); on a simplex (affinely independent
  vertices) it is the barycentric interpolation `∑ w i f (v i)` and affine (concave and convex) there
  ([HT, Theorem IV.7], (30'')); on an interval the secant. Separable functions on a product of convex sets: the
  envelope is the sum of the envelopes ([HT, Theorem IV.8], Falk), proved by fixing all coordinates but one and
  induction over the coordinates instead of [HT]'s conjugates, so neither lower semicontinuity nor compactness is
  needed; for concave summands on a box, the sum of the secants. Simplicial bisection (namespace
  `ConvexAnalysis.Simplicial`): the simplex is the convex hull of a vertex family `V : Fin (n + 1) → E` in a real
  inner product space (affine independence not needed), `bisect` replaces one endpoint of a longest edge
  (`Finset.exists_max_image`) by the midpoint ([HT, Section IV.3.1], (11)), the tree `bisectionTree`/
  `bisectionSet` over `List Bool` as for boxes; the halves cover the simplex (`isSubdivision_bisectionSet` for every
  `D` in the simplex); [HT, Proposition IV.2 (i)]: `n` bisections shrink the diameter by `√3 / 2`
  (`diam_bisectionTree_le_of_length`, `diam_bisectionTree_append_le`; HT's colouring argument with the theorem of
  Apollonius from Mathlib), so depth `k` has diameter at most `(√3 / 2) ^ (k / n)` times the initial one, and
  bisection is exhaustive ([HT, Proposition IV.2 (ii)]). Simplicial branch and bound: the vertex bound
  ([HT, (15), (38)]) and the convex envelope bound `envelopeBound` (infimum of the envelope of the simplex over its
  feasible part, [HT, (40)] and the algorithm of Horst 1976 in [HT, Section VII.2]; a linear program for polytopes
  `D`, `isGLB_envelopeBound`): the envelope bound is a lower bound and does not decrease from a simplex to a half
  with a feasible point ([HT, Section VII.2.1]) for every `f` bounded below on the initial simplex, the vertex bound
  for concave `f`, and the envelope bound is at least the vertex bound; both are consistent for `f` continuous
  there, with no concavity (compare [HT, Proposition IV.3], cases (38) and (40); through the infimum bound
  `minBound` and `BranchAndBound.IsConsistent.of_le`, now in `BranchAndBound.lean`, the remark of
  [HT, Section IV.4.5]); hence convergence for every closed `D` in the initial simplex, convex or not, and `f`
  continuous there: on every run the bounds and incumbent values tend to `min_D f` and cluster points of the
  evaluated points minimize `f` on `D` (`exists_isMinOn_and_tendsto_envelopeBound`, `_vertexBound` (concave `f`),
  `_of_minBound_le`, `isMinOn_of_mapClusterPt_envelopeBound`), the least envelope bounds increase
  (`monotone_envelopeBound_sel`; `IsRun.monotone_bound` and the theorems using it now ask monotonicity only for
  children with a feasible point), and the best-first run with deletion is a run (`isRun_envelopeBound`). Affine
  independence is inherited along the tree (`AffineIndependent.bisect`, `AffineIndependent.bisectionTree`), so the
  affine form of the envelope applies at every node. Witnesses: `-t²` on `[-1, 2]` (extreme point) and on `[0, 1]`
  (envelope `-t`), `-x₀² - x₁²` on the unit square (envelope `-x₀ - x₁`), `-‖x‖²` at the center of the square
  (Theorem IV.6 on a polytope that is not a simplex), `-‖x‖²` on the triangle `0, e₀, e₁` (vertex minimum, the
  bisection tree and its rate, the convergence of the simplicial method with the envelope bound, evaluating at the
  first vertex) and on the nonconvex set `{e₀, e₁}` (infeasible simplices deleted; the LP form of the bound).
  Reviewed by Claude and by Gemini (Google): no wrong statement; [HT, Proposition IV.2 (i)]
  `δ(M_{n+q}) ≤ (√3/2) δ(M_q)` confirmed from the page image (HT's (11) refers to "Definition IV.10", a typo for
  IV.9), all numbers and bibliography data confirmed. Acted on: the envelope bound without concavity (bounded below
  for validity and monotonicity, continuity for consistency and convergence), `isConsistent_vertexBound` without
  concavity, the LP form `isGLB_envelopeBound`, the junk value `sInf ∅ = 0` on infeasible nodes documented,
  `IsConsistent.of_le` moved, the weaker monotonicity hypothesis, the witness on a nonconvex `D`, the wording of
  [HT, Theorem I.1] (HT states it for concave `f : D → ℝ`; without semicontinuity it fails: on the closed disk,
  `0` inside and `-θ / (2π)` at `e^{iθ}` is concave without minimum;
  since formalized with a similar function, `exists_concaveOn_closedBall_forall_not_isMinOn`), the assumptions of HT's cases (38) and (40),
  the citation of Horst 1976 for Theorem IV.7, the wording of the rate argument, the condition for the equality
  with Rockafellar's `conv (f + ι_D)`, public `_of_nonempty` forms of the envelope lemmas, the bounds in normed
  spaces (inner product only for the rate and convergence), "extreme subset" for "face", `AffineIndependent.bisect`,
  `ConvexOn.eqOn_convexEnvelope`, `convexEnvelope_mono`, `convexEnvelope_convexEnvelope`,
  `diam_bisectionSet_append_le`, the square witness. Not done: Mathlib's `isCompact_stdSimplex` (deprecated since
  2026-08-29, so the compactness of the weights is proved from `Icc`); `ConvexOn.comp_affineMap` in the separable
  theorem (building `update y j` as an affine map is longer than the direct check); renaming the simplicial
  `isSubdivision_bisectionSet`/`isExhaustive_bisectionSet`, which parallel the box versions in another namespace
  (recorded in the module docstring); symmetric `vertexBound` corollaries; a citation of Kearfott for the rate (HT
  does not cite him at Proposition IV.2). Left out: the partition property of radial subdivisions (disjoint
  interiors, [HT, Proposition IV.1]), which convergence does not need; general radial and ω-subdivisions, non-exhaustive subdivisions ([HT, Example IV.4])
  and the normal simplicial algorithms of [HT, Chapter VII]; the evaluated point is any feasible point of the
  selected simplex (the LP solution of [HT] is a special case), and pieces of uncertain feasibility are outside
  the model of `BranchAndBound.lean`; the global affine form `a x + α` of the envelope on a simplex ([HT, (30)]; the
  barycentric form and affineness on the simplex are proved); the epigraph and conjugate characterizations
  ([HT, Lemma IV.1, Theorem IV.5]) and the duality of [HT, Section IV.4.4]; the inequality
  `inf_K f = inf_{ext K} f` without semicontinuity in finite dimension (it needs Minkowski's theorem, which Mathlib
  lacks; done in M20-E). Mathlib has no convex envelope, concave minimization, simplicial subdivision or branch and bound; no open
  PR (searched 2026-12-03 for convex envelope, concave minimization, extreme point minimum, Bauer maximum
  principle, convex hull function, simplicial subdivision, longest edge bisection, branch and bound; #42647
  (polytopes) is related); optlib has none; ReasBook has Rockafellar's `EReal`-valued `convexHullFunction` on
  `Fin n → ℝ` ([R, Section 5]), a different setting, not adapted.
- [x] H. outer approximation, concavity cuts, d.c. functions and d.c. programming (Horst–Tuy, Chapters I–III, X).
  Done in `DCFunctions.lean`, `DCProgramming.lean`, `OuterApproximation.lean` and `ConcavityCuts.lean`. d.c.
  functions: `IsDC C f` ([HT, Definition I.2], real valued, `ConvexOn ℝ C` as in the other HT files, so `C` is
  convex); convex and concave functions, constants; closure under `+`, `-`, real multiples, finite sums and linear
  combinations, max and min of two and of finitely many (`Finset.sup'`/`inf'`), `|f|`, `max f 0`, `min f 0`
  (`IsDC.max_zero`, `IsDC.min_zero`; HT's `f⁻ = min {0, f}`, not Mathlib's `negPart`) with HT's decompositions ([HT,
  Theorem I.7]); weakly convex functions (`f + c ‖·‖²` convex), functions with a Lipschitz gradient on a convex set
  (any `L`, via `convexOn_div_two_mul_norm_sq_sub`, complete space), `C²` functions on an open set of a Hilbert space
  on every compact convex subset (the local step of [HT, Corollary I.1]; Hartman's theorem [HT, Theorem I.8], which
  gives d.c. on all of `ℝⁿ`, is not formalized, HT omits its proof), `⟪x, y⟫` ([HT, Example I.6]). Canonical d.c.
  program (`min c` on `C ∩ {g ≥ 0}`, `C` convex, `c` linear, [HT, Definitions I.5, I.6]): `g ≤ 0` on `C ∩ {c ≤ c x̄}`
  where `g` is lower semicontinuous (`IsMinOn.reverseConvex_nonpos`, the necessary part of [HT, Theorem X.1], proved
  directly by moving towards the essential point instead of HT's duality between objective and constraints), hence an
  essential reverse convex constraint is binding at every minimizer (`IsMinOn.reverseConvex_binding`, the first step
  of the proof of [HT, Theorem I.10]) and HT's condition (9) `max {g z | z ∈ C, c z ≤ c x̄} = 0`
  (`IsMinOn.isGreatest_reverseConvex`); no convexity of `g` is needed. d.c. programming (`EReal`, Hilbert spaces):
  Toland–Singer duality `⨅ x ∈ dom g, (g x - h x) = ⨅ v ∈ dom h*, (h* v - g* v)` for any `g` and `h` proper convex lsc
  ([BC, Corollary 14.20] assumes `g ∈ Γ₀`; if `g` takes `⊥` both sides are `⊥`, if `g ≡ ⊤` both are `⊤`);
  Hiriart-Urruty's global optimality condition `x ∈ argmin_{dom g} (g - h) ↔ ∀ ε > 0, ∂_ε h x ⊆ ∂_ε g x` for `h`
  convex lsc, `g` arbitrary, `g x`, `h x` finite (necessity for every `ε`, without convexity and with only `g x`
  finite: `IsMinOn.epsSubdifferential_subset`), hence `∂h x ⊆ ∂g x` and criticality at global minimizers; the DCA
  (`IsDCASeq g h x y`: `y k ∈ ∂h (x k)`, `y k ∈ ∂g (x (k + 1))`, equivalently `x (k + 1)` minimizes `g - ⟪y k, ·⟫`
  with finite value, `hasSubgradientAt_iff_isMinOn_add_inner`): monotone decrease without convexity, sufficient
  decrease `(ρg + ρh) / 2 ‖x (k + 1) - x k‖²` with the strong convexity moduli, steps tending to `0` for `ρg + ρh > 0`
  and `g - h` bounded below on `dom g` (through `tendsto_norm_sub_of_descent` of `KurdykaLojasiewicz.lean`); limits of
  convergent subsequences of `(x k, y k)` critical (`ȳ ∈ ∂g x̄ ∩ ∂h x̄`) for `g`, `h` lower semicontinuous at `x̄`,
  with no convexity, strong convexity, lower bound or completeness: the values are bounded below along the
  subsequence, hence converge, and `y (k + 1) ∈ ∂_{εₖ} g (x (k + 1))` with `εₖ` the decrease of `g - h`
  (`IsDCASeq.hasEpsSubgradientAt`) passes to the limit by the closed graph of `∂_ε` as `ε → 0` for any lsc function
  (`hasSubgradientAt_of_tendsto_hasEpsSubgradientAt`); in finite dimension with bounded `y` every cluster point is
  critical. HT contains neither Toland duality nor the DCA nor HU's condition (checked); they are cited from [BC],
  Toland 1979, Singer 1979, Hiriart-Urruty 1989 and Pham Dinh–Le Thi 1997 without theorem numbers (the papers were not
  checked). Outer approximation: `IsOuterApproxSeq f D Dk l x` (a run that does not stop: (3), (4), (6) of [HT,
  Section II.1], `x k` minimizes `f` on `Dk k`), nested relaxations, the monotone values (7); the convergence
  principle [HT, Theorem II.1] in a first-countable space, in a form that contains HT's (ii), (iii) (along a further
  subsequence `lᵣ(xʳ) - lᵣ(x̄) → 0`, and `lᵣ(xʳ) → 0` forces `x̄ ∈ D`; HT's form is `mem_of_tendsto_of_tendsto_cuts`):
  cluster points lie in `D` and minimize `f` there. Cutting planes for `D = {g ≤ 0}`, `g` convex on a
  finite-dimensional (`ProperSpace`) inner product space ([HT, Theorem II.2]): `K` compact convex with `g < 0`
  (possibly empty), `y k ∈ conv (K ∪ {x k})`, `g (y k) ≥ 0`, `p k ∈ ∂g (y k)`, cuts `linearizationCut g (p k) (y k) = ⟪p k, · - y k⟫ + g (y k)`;
  validity, (4) (`linearizationCut_pos`, for any convex `K` and any `g`), and the convergence condition, proved
  directly from `δ ‖x - y‖ ≤ (‖x‖ + R) ⟪p, x - y⟫` and bounded subgradients on bounded sets, without HT's extraction
  of convergent subgradients; Kelley–Cheney–Goldstein (`y = x`, no Slater point) and Veinott's supporting hyperplane
  method (`K = {w}`, cut `⟪p k, · - y k⟫ ≤ 0`) as corollaries; the optimality of cluster points needs only `f` lower
  semicontinuous there (HT: continuous). Projection cuts `⟪x k - π (x k), · - π (x k)⟫` for a nonempty closed convex
  `D` of a Hilbert space ([HT, Theorem II.3], HT in `ℝⁿ`), with the projection `prox (convexIndicator D)`. Concavity
  cuts: `IsValidCut γ f D L` ([HT, Definition III.1], any `L`); the convex-set lemma behind Tuy's cut (`x₀ + ∑ tᵢ uᵢ ∈ G`
  for `∑ tᵢ / θᵢ ≤ 1`; with rays for `θᵢ = +∞` and `∑_{I} tᵢ / θᵢ < 1`); Tuy's concavity cut at a nondegenerate vertex
  in the coordinates `Basis.repr (x - x₀)` of the edge directions, strict form `∑ tᵢ / θᵢ > 1` for `f x < γ` ([HT,
  Theorem III.1, Corollary III.1]); the cut (8) with infinite `θᵢ`, proved without continuity of `f` from the strict
  inequality; degenerate vertices: every `π` with `π uᵢ ≥ 1 / θᵢ` (`≥ 0` for `θᵢ = +∞`) gives a valid cut ([HT,
  Proposition III.1]); `f` is concave on a convex set `C` containing the vertex and the points `x₀ + θᵢ uᵢ`, `D` need
  not lie in `C`. Witnesses in `verify/NonVacuity.lean`: `x³` on `[-1, 1]`, `max (x³, -x²) - |x|`; Toland duality for
  `x² - |x|` and for `ι_[0,1] - |x|`, HU's condition for `x² - |x|` at `1/2`; the DCA for `x² - |x|` from `2`
  (descent) and the non-stopping DCA run `1 + 2⁻ᵏ` for `x² - (x² / 2 + |x|)` (critical cluster point `1`); Kelley's
  method on `{x² ≤ 1}` with `f = -x` from `[-2, 2]` (Newton's iterates, limit feasible and optimal, and an
  `IsOuterApproxSeq`); projection cuts and Veinott's method (`K = {0}`, `g = ‖z‖² - 1`) on the unit disk of `ℝ²` with
  `f z = -z₀` from `{z₀ ≤ 1}`, the run `x k = (1, 3⁻ᵏ)` that never stops (`π x = x / ‖x‖`, the cuts `⟪x j, z⟫ ≤ ‖x j‖`);
  Tuy's cut for `-‖x‖²` on the quadrant of `ℝ²`, the cut (8) for `-x₀²`, and the degenerate cut for the quadrant
  spanned by `e₀`, `e₁`, `e₀ + e₁`; the canonical program `min x` on `[0, 1] ∩ {x² ≥ 1/4}`. Not formalized: Hartman's
  theorem and `C²` d.c. on all of `ℝⁿ`; products of d.c. functions, `d_M²` ([HT, Example I.4]), piecewise linear
  functions ([HT, Corollary I.3]), uniform approximation ([HT, Corollary I.2]); the reduction to canonical form ([HT,
  Theorem I.9]), the rest of [HT, Theorem I.10] (a solution on `∂H ∩ ∂G`), HT's duality between objective and
  constraints and the sufficiency in [HT, Theorem X.1] (under stability), HT's outer approximation algorithms for
  canonical d.c. problems ([HT, Sections X.1.2–X.1.3]); constraint dropping and vertex enumeration ([HT, Sections
  II.3, II.4]); the deepest cut (7), Lemma III.1, convergence of cutting procedures ([HT, Section III.3]), cuts for
  reverse convex constraints ([HT, Section III.4]), generalized concavity cuts and negative edge extensions ([HT,
  Sections III.5, III.6]); the ε-subdifferential form of Toland's dual correspondence. Mathlib has no d.c. functions,
  Toland duality, DCA, outer approximation, cutting planes or concavity cuts, and no open PR (searched 2026-12-03 for
  difference of convex, DC function, DC programming, DCA, Toland, outer approximation, cutting plane, Kelley,
  concavity cut); optlib has none; ReasBook has the intersection cuts of integer programming and states [BC, Corollary
  14.20] with `sorry`
  (`toland_singer_inf_sub_eq_inf_conjugate_sub`, v4.30.0 branch), not adapted.
  Reviewed by Claude and by Gemini (Google): no wrong statement; all HT and BC numbers and the bibliography data
  confirmed. Acted on: DCA criticality without (strong) convexity, completeness, lower bound or steps tending to `0`
  (both reviewers; approximate subgradients `y (k + 1) ∈ ∂_{εₖ} g (x (k + 1))` and a closed-graph lemma for lsc
  functions); Toland–Singer for any `g`; `IsMinOn.epsSubdifferential_subset` and `subdifferential_subset` without
  hypotheses on `h x`; the canonical d.c. results under lower semicontinuity of `g` at the point, the binding
  statement derived from the nonpositivity one, the `IsGreatest` form of (9), names mentioning the reverse convex
  constraint, and "binding at every solution" attributed to the proof of Theorem I.10; `IsDC.max_zero`/`min_zero`
  instead of `posPart`/`negPart` (Mathlib's `negPart` is `max (-f) 0`); `supportingCut` renamed `linearizationCut`,
  its positivity (4) as a lemma without compactness or continuity, `isOuterApproxSeq_linearizationCut` without them,
  `ProperSpace` instead of `FiniteDimensional`, the helper on compact `K` private; lower semicontinuity of `f` for
  optimality in all outer approximation theorems; Veinott's cut as `⟪p k, · - y k⟫ ≤ 0`; the degenerate concavity cut
  with `θᵢ = +∞`, `isValidCut_concavityCut` from its strict form; witnesses for projection cuts and Veinott's method
  with `K ≠ ∅` (a non-stopping run on the disk), the degenerate cut, Toland with a restricted domain and a DCA run
  that never stops (`x² - (x² / 2 + |x|)` instead of the suggested `x² - 2 (|x| - log (1 + |x|))`, which is convex as
  well and needs logarithms); Mathlib's `EReal.sub_top` and `EReal.coe_sub` in place of private helpers; the
  docstrings (HT's proof of III.1 already gives the strict inequality, HT Sections III.5, III.6, Theorem I.9, HT's
  pointers to Hiriart-Urruty and Toland–Singer, no unchecked claim about Hiriart-Urruty's hypotheses). Not done: the
  Lipschitz-gradient d.c. lemma keeps `[CompleteSpace H]`, because Mathlib's `HasGradientWithinAt` needs it; the
  private `exists_coe_of_ne` stays (Mathlib has `EReal.coe_toReal` but no existence form); `tendsto_norm_sub` keeps
  its lower bound on `dom g` (the criticality theorems no longer need it).

Nonlinear optimization (Nocedal–Wright, Nesterov):
- [x] I. rates of line search methods: steepest descent with exact steps (Kantorovich's inequality), Newton's method
  with unit steps and Hessian modification [NW, Sections 3.3–3.5]. Done in `LineSearchRates.lean` and
  `NewtonLineSearch.lean`. Kantorovich's inequality `4 m M ⟪Q x, x⟫ ⟪x, y⟫ ≤ (m + M)² ‖x‖⁴` for symmetric `Q` with
  `m ‖z‖² ≤ ⟪Q z, z⟫ ≤ M ‖z‖²`, `0 ≤ m`, `Q y = x` ([NW, Exercise 3.8], `Q⁻¹ x` given implicitly; any real inner
  product space, proved from `‖A z‖² ≤ (M - m) ⟪A z, z⟫` for `A = Q - m` and the Cauchy–Schwarz inequality for
  `⟪A ·, ·⟫`, no spectral theorem); [NW, Theorem 3.3]: for `f = ⟪Q z, z⟫ / 2 - ⟪b, z⟫` every point at least as good
  as the exact line search along `-∇f` satisfies `f x' - f x⋆ ≤ ((M - m) / (M + m))² (f x - f x⋆)`, the iterated
  form in `f` and in the `Q`-norm of (3.29), the exact step (3.25), (3.27), the gradient `Q x - b`; [NW, Theorem
  3.4] (NW give no proof): for `f` with a gradient near `x⋆`, `f' x⋆ = 0`, `f'` differentiable at `x⋆` with
  symmetric derivative `A`, `m ≤ A ≤ M`, `m > 0`, iterates `x k → x⋆` eventually at least as good as the line
  search over `t ∈ [0, 1 / m]` (so `f` may be unbounded below away from `x⋆`): for every
  `r > (M - m) / (M + m)` eventually `f (x (k + 1)) - f x⋆ ≤ r² (f (x k) - f x⋆)` (comparison with the model step,
  explicit `ε`-bookkeeping; NW: `C²`, `r < 1`); linear rates of steepest descent under the Polyak–Łojasiewicz
  inequality along the iterates: Armijo steps `α k ≥ ℓ` give `(1 - 2 c₁ μ ℓ)ᴺ` (no differentiability), exact line
  searches with an `L`-Lipschitz gradient `(1 - μ / L)ᴺ`, and both for strongly convex `f` (backtracking with
  `ℓ = min τ (2 β (1 - c₁) / L)`); the Goldstein conditions (3.11) for any `c`, existence of a Goldstein step on the
  Armijo line for `0 < c ≤ 1/2` (continuity along the ray on `(0, ∞)`, bounded below; intermediate value theorem),
  the exact step on a quadratic is a Goldstein step for `c ≤ 1/2` ([NW, Exercise 3.4]), Zoutendijk's theorem and
  `f' (x k) → 0` under the angle condition for Goldstein steps (NW's remark after Theorem 3.2; needs the Lipschitz
  bound on a convex set containing the iterates, or the level set, since the descent lemma is used on the segment);
  a second-order Taylor bound from a linearization of the gradient at the base point (a derivative gives it near
  the point). Newton, in real Banach spaces: [NW, Theorem 3.5] from the local theorem of `Kantorovich.lean` with
  `ω = β L`: for `f' x⋆ = 0`, derivatives `A x` within `closedBall x⋆ ρ`,
  `A x⋆` invertible (positive definiteness not needed), `‖A x⋆⁻¹‖ ≤ β`, `A` `L`-Lipschitz on `closedBall x⋆ ρ`,
  `β L ρ ≤ 1/2`: iterates stay in the ball, converge, `‖x (k + 1) - x⋆‖ ≤ β L ‖x k - x⋆‖²` ((3.33)),
  `‖x (k + 1) - x k‖ ≤ 2 β ‖f' (x k)‖` and `‖f' (x (k + 1))‖ ≤ 2 L β² ‖f' (x k)‖²` (NW's (iii)). [NW, Theorem 3.6]
  with (3.35) in the form `f' (x k) + A (p k) = o(‖p k‖)` (`A` the Hessian at `x⋆`, `μ ‖z‖² ≤ ⟪A z, z⟫`, `f'`
  differentiable at `x⋆`, `x k → x⋆`; by coercivity `x k + p k - x⋆ = o(‖p k‖)`, so all expansions are at `x⋆`):
  `p k → 0` (needs only continuity of `f'` at `x⋆`), eventually descent directions (needs only coercivity and the
  `o`-condition), the unit step eventually
  satisfies Armijo, Wolfe, strong Wolfe (`c₂ > 0`) and Goldstein for `0 ≤ c₁ < 1/2`, and unit steps give
  superlinear convergence (through the new `isLittleO_sub_of_isLittleO_add_apply` of `QuasiNewton.lean`, from which
  the sufficiency of Dennis–Moré is now derived); NW's (3.35) with Hessians `B k → A` and Newton's directions with a
  Hessian continuous at `x⋆` satisfy the hypothesis, so Newton's method eventually takes unit (strong Wolfe) steps
  and converges superlinearly (`isLittleO_sub_of_newton`, `eventually_strongWolfeConditions_one_of_newton`). NW
  allow `c₁ ≤ 1/2` (Theorem 3.6 has no proof in NW), which is wrong for `c₁ = 1/2`: for `x² / 2 - x⁴ / 4` and
  Newton's directions the unit step violates Armijo at every `x ∈ (0, 1/2]`
  (`f (x + p) - f x - ⟪f' x, p⟫ / 2 = -p³ (x + p / 4) > 0`), and Newton's method from `1/2` with the halving steps
  `α k = x k / (2 |p k|)` satisfies the strong Wolfe conditions with `c₁ = 1/2`, `c₂ = 5/8` and (3.35)
  (`strongWolfeConditions_halving_and_not_armijoCondition_one`). Hessian modification: `cos θ ≥ 1 / C` for
  `B p = -g` with `m ‖z‖² ≤ ⟪B z, z⟫`, `‖B z‖ ≤ C m ‖z‖` ((3.19); for nonsymmetric `B` a condition number bound alone
  gives no descent, so the coercivity constant enters), and `f' (x k) → 0`
  for any such `B k` (bounded modified factorization property (3.39)) with Wolfe or Goldstein steps and
  `f' (x k) ≠ 0` (the argument of (3.19), (3.20); NW's Theorem 3.8, compact level set and `C²`, is proved in
  Moré–Sorensen and not reproduced). Witnesses in `verify/NonVacuity.lean`: steepest descent on `diag (1, 3)` with
  the zigzag `2⁻ᵏ (1, (-1)ᵏ / 3)`, exact steps `1/2`, attaining the rate `1/4` with equality; the linear rates for
  `x²` (backtracking, exact) and the exact PL rate on `diag (1, 3)`; a Goldstein step, the existence theorem and
  Goldstein-Zoutendijk for `x²`; Theorem 3.4 for `x² / 2 + x⁴ / 4` and on `diag (1, 3)` with the zigzag
  (`r = 3/4`); Newton for `x² / 2 + x⁴ / 4` from `1/4` (`β = 1`, `L = 3/2`, `ρ = 1/4`) with its superlinear rate and
  eventual strong Wolfe unit steps; Theorem 3.6 along the halving Newton run for `x² / 2 - x⁴ / 4` (Armijo with
  `c₁ = 1/4`, strong Wolfe, Goldstein eventually; never with `c₁ = 1/2`); modified Newton with `B k = 2` for `x²`.
  Left out: the step-length algorithms of [NW, Section 3.5] (interpolation, Algorithms 3.5, 3.6 and their
  termination), the modification strategies of Section 3.4 (eigenvalue modification, modified Cholesky and
  symmetric indefinite factorizations), the quadratic rate of Algorithm 3.2 when the modification eventually
  vanishes, negative curvature directions; `0 ≤ c₁` is kept in the unit-step theorems (a negative `c₁` is not an
  Armijo parameter). Mathlib has no line
  search, Goldstein conditions, steepest descent, Kantorovich inequality, Cauchy–Schwarz for positive maps or
  Newton's method for optimization, and no open PR proposes them (searched 2026-12-03 for Kantorovich inequality,
  steepest descent, exact line search, Goldstein, line search, Polyak-Lojasiewicz, Wolfe, Newton method, Newton's
  method, quadratic convergence, Hessian; #42957 and #43052 are Hessians on manifolds). optlib has no line search or
  Newton method. ReasBook's formalization of Sun–Yuan [SunYuan2006] (branch v4.30.0, not on `main`) treats line
  searches, steepest descent and Newton's method (Chapters 2, 3) and quasi-Newton methods (Chapter 5) with matrices
  on `Fin n → ℝ`; its Theorem 3.1.5 (steepest descent on quadratics with the Kantorovich bound, via the spectral
  theorem) has no `sorry`, its Theorem 3.1.7 (the analogue of NW's Theorem 3.4) has one there (complete on
  `book/optimization-lean432`). The M16 records "ReasBook
  has no line search / quasi-Newton methods" were wrong and are corrected in `LineSearch.lean` and
  `QuasiNewton.lean`; nothing is adapted.
  Reviewed by Claude and by Gemini (Google): no wrong statement; both confirmed the `c₁ = 1/2` counterexample
  (NW: "the Wolfe conditions (3.6) with c1 ≤ 1/2", no proof; the errata page lists the 2nd edition as "not yet
  posted").
  Acted on: the counterexample as a complete Newton run with strong Wolfe steps in the library (FINDINGS.md links
  it); Theorems 3.4 and 3.6 with a derivative of `f'` at `x⋆` instead of a strict derivative (the Taylor bound
  with a base-point linearization; for 3.6 the expansion at `x⋆` through `x k + p k - x⋆ = o(‖p k‖)`), Theorem 3.4
  with line searches over `[0, 1 / m]`, eventually; `tendsto_zero_of_isLittleO_add_apply` with continuity of `f'`,
  `eventually_inner_le_of_isLittleO_add_apply` with only coercivity and the `o`-condition; Newton corollaries
  (NW's remark after 3.5); Theorem 3.5 in Banach spaces with derivatives within the ball, split into
  `newtonSeq_mem_closedBall_and_isInvertible`, `tendsto_newtonSeq_of_mul_le_half` and
  `norm_newtonSeq_succ_sub_le_mul_sq` (replacing `newton_quadratic`); `hasGradientAt_quadratic`;
  `quadratic_goldsteinConditions` (Exercise 3.4); Hessian modification with `‖B k z‖ ≤ C m k ‖z‖` (no separate
  `M k`) and a remark on nonsymmetric `B`; `0 ≤ L` separated from the Goldstein step lemma
  (`nonneg_of_norm_sub_le_mul_norm_sub`) and a Goldstein–Zoutendijk core lemma for iterates in a convex set;
  continuity on `(0, ∞)` in the Goldstein existence theorem; a remark that `f' x⋆ = 0` is automatic in NW's
  setting of Theorem 3.4; DESIGN §5 conventions; a pointer to Mathlib's `antilipschitz_of_forall_le_inner_map`;
  2-D witnesses for Theorem 3.4 and the exact PL rate, witnesses for superlinear Newton; the M16 records on
  optlib/ReasBook. Not done: dropping `0 ≤ c₁` (optional; kept, see above).
- [x] J. trust-region methods: the Cauchy point, the dogleg, global convergence, the exact subproblem [NW, Chapter 4].
  Done in `TrustRegion.lean`, in real inner product spaces (the convergence theorems in Hilbert spaces), with model
  Hessians `B : E →L[ℝ] E` (symmetric, positive semidefinite as `∀ z, 0 ≤ ⟪B z, z⟫`). The model `quadraticModel c g B`
  ((4.2)); the Cauchy point `cauchyPoint g B Δ` ((4.11), (4.12)), in the trust region, minimizing the model along
  `-g` ((4.9), (4.10), Algorithm 4.2), with the decrease `‖g‖ min (Δ, ‖g‖ / β) / 2` of [NW, Lemma 4.3] for every `β`
  with `⟪B g, g⟫ ≤ β ‖g‖²` (`‖B‖ ≤ β` gives it); [NW, Theorem 4.4] for fractions of the Cauchy decrease (no
  `‖p‖ ≤ Δ` needed) and for exact solutions. The dogleg method: `doglegPU` ((4.15)), `doglegPath` ((4.16)),
  [NW, Lemma 4.2] (norm monotone, model antitone on `[0, 2]`) for positive semidefinite `B` with `B p^B = -g` (NW:
  positive definite; `⟪p^U, p^B - p^U⟫ ≥ 0` from the Cauchy–Schwarz inequality `inner_map_sq_le_mul`; for singular
  `B`, `p^B` is unique only up to `ker B`, and every solution works); a dogleg step `IsDoglegStep g B pB Δ p` is a
  minimizer of the model on the feasible part of the path: dogleg steps exist (compactness, any `B`), `p^B` is one if
  `‖p^B‖ ≤ Δ`, otherwise some dogleg step lies on the boundary (the path at the supremum of the feasible parameters,
  NW's step), and every dogleg step does at least as well as the Cauchy point (which lies on the path), hence
  satisfies (4.20) with `c₁ = 1/2`. Dogleg steps are not unique for singular `B` (`B = diag (1, 0)`, `g = (1, 0)`,
  `p^B = (-1, 5)`: the model is constant on the second segment); uniqueness for positive definite `B` and an explicit
  definition of NW's step are not formalized (the convergence theory needs only the minimizing property). The
  Moré–Sorensen theorem [NW, Theorem 4.1], both directions, for symmetric `B` and `Δ > 0` in every real inner product
  space (`isMinOn_quadraticModel_iff`, and `isMinOn_quadraticModel_iff_isPositive` with Mathlib's `IsPositive` for
  `B + λ I` through `isPositive_add_smul_one_iff`; necessity by feasible directions and continuity instead of NW's
  Lagrange multiplier rule and density argument; `Δ > 0` is needed: for `Δ = 0` the point `0` solves every
  subproblem; the sufficiency needs no feasibility hypothesis), with the identity
  `m q - m p = (⟪B (q - p), q - p⟫ + λ ‖q - p‖²) / 2 + λ (‖p‖² - ‖q‖²) / 2`, and the unconstrained case behind
  [NW, Lemma 4.7 (i)]. The continuity steps are shared with `CubicNewton.lean` through the new public lemmas
  `nonneg_of_forall_Ioo`, `nonneg_of_forall_ne`, `norm_add_smul_inner_div_eq` and `nonneg_of_forall_inner_ne_zero`
  (used by `IsMinOn.isCubicNewtonStep` as well). Algorithm 4.1 is the predicate `IsTrustRegionRun f f' B Δmax η x p Δ`
  (NW's constants `1/4`, `3/4`, `2`, radius bound `Δmax`, ratio `reductionRatio` of (4.4) with Lean's `x / 0 = 0`;
  under (4.20) a zero predicted reduction occurs only at `∇f (x k) = 0`); [NW, Theorem 4.5] as
  `IsTrustRegionRun.frequently_norm_lt` (`∃ᶠ k, ‖∇f (x k)‖ < ε` for every `ε > 0`; stated for `0 ≤ η < 1/4`, NW:
  `η = 0`; for `η > 0` it also follows from Theorem 4.6, but its core `not_eventually_le_norm` is needed for these
  `η` in the proof of Theorem 4.6) and [NW, Theorem 4.6] as `IsTrustRegionRun.tendsto_gradient` (`0 < η < 1/4`),
  with NW's hypotheses: `‖B k‖ ≤ β`, `f` bounded below on the level set, a gradient that is `L`-Lipschitz on
  `S (R₀) = Metric.thickening R₀ S`, (4.20) (with `β` in place of `‖B k‖`, which NW's form implies, as
  `min (Δ, ‖g‖ / β)` is antitone in `β`) and (4.25), no `c₁ ≤ 1`, `γ ≥ 1` or symmetry of `B k`; the model error
  bound (4.27) (`abs_sub_quadraticModel_le`, with `L / 2`), the ratio bound `ρ ≥ 1/2` for small radii
  (`one_half_le_reductionRatio`) and the step bound `IsTrustRegionRun.le_apply_sub_apply_succ` are separate lemmas.
  NW's proof of Theorem 4.6 has three slips, avoided here and recorded in `FINDINGS.md` (the conclusion is
  unaffected): (4.34) sums `Δ k ≥ R` although only `‖p k‖ ≤ γ Δ k` is assumed (here `R / γ`); the case split
  (4.34)/(4.35) must run over the steps taken only; and `R` may equal `R₀`, while the closed ball `B (x m, R₀)` need
  not lie in the open `S (R₀)` (here `R ≤ R₀ / 2`). No statement of Chapter 4 was found false. Witnesses in
  `verify/NonVacuity.lean`: for `g = (3, 4)`, `B = diag (1, 2)` the Cauchy point `(-3/5, -4/5)` for `Δ = 1` with
  Lemma 4.3, the full step `(-3, -2)` as dogleg step for `Δ = 4`, boundary dogleg steps for `Δ = 1` and, on the
  second segment, `Δ = 7/2`, with (4.20); the singular `B = diag (1, 0)` with a boundary dogleg step and the model
  constant on the second segment; `isMinOn_quadraticModel_iff` with `λ = 2` for the indefinite `diag (-1, 2)`,
  `g = (3/5, 16/5)`, `p = (-3/5, -4/5)`; a run of Algorithm 4.1 for `x²` with `Δmax = 4` through every branch (step
  `0`: `B = 0`, the Cauchy step `-2`, `ρ = 0`, rejected, radius `2 → 1/2`; step `1`: `B = 4`, full step on the
  boundary, `ρ = 3/2`, accepted, radius doubled; then interior full steps, radius kept), in Theorems 4.5 (`η = 0`)
  and 4.6 (`η = 1/8`). Left out: the local superlinear convergence of the trust-region Newton method [NW, Theorem
  4.9] (needs steps asymptotically similar to Newton steps, (4.53), the second-order Taylor bound with a Lipschitz
  Hessian, the degenerate steps `p k = 0` with Lean's `ρ = 0`, and the argument that the radius stays bounded away
  from `0`; a package of its own size; done in M18-B, `TrustRegionLocal.lean`), Theorem 4.8 (no proof in NW), the two-dimensional subspace minimization and
  Steihaug's method (Section 4.1, Chapter 7), Algorithm 4.3 (Newton's method on `λ`, the hard case), Lemma 4.7 (ii),
  and Section 4.5. Mathlib has no trust-region methods; no open PR (searched 2026-12-03 for trust region,
  trust-region, Cauchy point, dogleg, More Sorensen). optlib has none. ReasBook's Sun–Yuan formalization (branch
  v4.30.0, Chapter 6, matrices on `EuclideanSpace ℝ (Fin n)`) has the subproblem characterization (Theorem 6.1.2),
  Cauchy decrease (Lemmas 6.1.3–6.1.5), the double dogleg path (Theorem 6.1.11) and Steihaug's method; its global
  convergence (Theorem 6.1.10, Lemmas 6.1.6, 6.1.7) contains `sorry` (complete, partly with changed hypotheses, on
  `book/optimization-lean432`); nothing
  is adapted.
  Reviewed by Claude and by Gemini (Google): no wrong statement; all NW numbers and both new bibliography entries
  confirmed; the Moré–Sorensen necessity proof is sound in every inner product space; the (4.34) slip confirmed
  (Claude on the rendered page, Gemini with an explicit example). Acted on: non-uniqueness of `p^B` and of dogleg steps
  (prose, a singular witness), Theorem 4.5 for `η > 0` no longer listed as a generalization, the two further slips in
  NW's proof, docstrings (`cauchyPoint_decrease_of_nonpos`, Algorithm 4.2, feasibility in the sufficiency, the ratio
  `1/2` lemma, Lemma 4.7 (i), (4.27)), the redundant `g ≠ 0` in `cauchyPoint_eq_of_pos`, witnesses (every branch of
  the run, the second dogleg segment, the iff in the Moré–Sorensen witness), names (`quadraticModel`,
  `reductionRatio`, `quadraticModel_zero_sub_quadraticModel`, `le_apply_sub_apply_succ`), (4.8c) with `IsPositive`,
  the remark on `β` and nonsymmetric `B k`, the shared continuity lemmas with `CubicNewton.lean`,
  `abs_inner_apply_self_le_of_norm_le`, `‖g‖ ^ 4`, line length. Not done: an explicit definition of NW's dogleg
  step and uniqueness for positive definite `B` (optional; the minimizing property suffices for the theory).
- [x] K. conjugate gradients: linear CG (expanding subspaces, finite termination, eigenvalue rates) and nonlinear CG
  (Fletcher–Reeves with strong Wolfe steps) [NW, Chapter 5]. Done in `ConjugateGradient.lean` and `NonlinearCG.lean`,
  with `A : H →L[ℝ] H` symmetric and positive definite (`∀ z ≠ 0, 0 < ⟪A z, z⟫`) and quadratics as the hypothesis
  `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` (DESIGN §5). Linear CG: Krylov subspaces
  `krylovSubspace A v k = span {v, …, A^(k - 1) v}` in `Module.End ℝ H` (NW's `K(r₀; k)` is `k + 1`), with
  `mem_krylovSubspace_iff` (the vectors `q(A) v`, `deg q < k`); nonzero conjugate vectors are linearly independent
  [NW, Exercise 5.2]; for the conjugate direction method (5.6), (5.7) expanding subspace minimization [NW, Theorem
  5.2] (`inner_conjugateDirection_eq_zero`, no symmetry or nonzero directions needed; `conjugateDirection_isMinOn`) in
  every real inner product space and termination in `n` steps [NW, Theorem 5.1]
  (`conjugateDirection_apply_finrank_eq`, via `conjugateDirection_apply_eq_of_span_eq_top`), with the step formula
  needed only for the first `k` steps. Algorithm 5.2 is the predicate `IsCGRun A b x r p` with the formulas (5.24)
  (with Lean's `x / 0 = 0` the run stays at the solution once `r k = 0`, `IsCGRun.r_eq_zero_of_le`), also defined by
  recursion (`cgState`, `isCGRun_cgState`). [NW, Theorem 5.3] in every real inner product space: `r k = A (x k) - b`,
  the CG step is the exact step (5.7), conjugacy (5.19) for all `i ≠ j` (`inner_map_p_p`, by induction with
  `A p i ∈ span {r i, r (i + 1)}` in place of (5.23) and Exercise 5.6 inside), orthogonality (5.11), (5.16), the
  equalities (5.17), (5.18) for every `k` (`span_r_eq_krylovSubspace_and_span_p_eq`; NW assume that `x k` is not the
  solution; in `FINDINGS.md`), `x_eq_of_r_eq_zero_of_le`, uniqueness of runs (`eq_cgState`); the optimality on
  `x₀ + 𝒦ₖ(A, r₀)` for every `k` (`le_add_of_mem_krylovSubspace`) and its polynomial form (5.29), (5.30)
  (`inner_sub_le_inner_aeval`); in finite dimension, with Mathlib's spectral theorem, the eigenvalue bound (5.33)
  (`inner_sub_le_of_abs_eval_le`, from `inner_map_aeval_le_of_abs_eval_le`), termination after `r` steps for
  eigenvalues in a set of `r` reals [NW, Theorem 5.4] (`apply_eq_of_card_le`) and after `n = dim H` steps
  (`apply_eq_of_finrank_le`), Luenberger's bound [NW, Theorem 5.5] for any set `s` of at most `k` reals with `c ≤ 2 τ`
  and the other eigenvalues in `[a, c]` (`inner_sub_le_of_mem_or_mem_Icc`) and in NW's sorted form with Mathlib's
  `eigenvalues` (`inner_sub_le_eigenvalues`), and the Chebyshev rate (5.36) for eigenvalues in `[a, c]`, `κ = c / a`
  (`inner_sub_le_chebyshev`, with Mathlib's `T_real_cosh` and `abs_eval_T_real_le_one`; NW give no proof of 5.5 and
  (5.36)). NW's sketch of Theorem 5.5 claims that its polynomial attains the bound "precisely" on the remaining
  eigenvalues; for `k ≥ 1` and `λ₁ < λₙ₋ₖ` it stays strictly below it (recorded in `FINDINGS.md`). Nonlinear CG, for
  directions `p (k + 1) = -∇f (x (k + 1)) + β (k + 1) p k` with `|β (k + 1)| ≤ β^FR (k + 1)` ((5.47); Fletcher–Reeves,
  its restarted versions, FR-PR; stated as `|β (k + 1)| ‖∇f (x k)‖² ≤ ‖∇f (x (k + 1))‖²`, free of `x / 0 = 0`): the
  bounds (5.53) of [NW, Lemma 5.6] for every `0 ≤ c₂ < 1` from the second strong Wolfe condition alone, with no
  nonzero gradients needed (`nonlinearCG_inner_bounds`; Exercise 5.12), descent for `c₂ < 1/2`
  (`nonlinearCG_inner_neg`), the bounds (5.66) (`nonlinearCG_abs_inner_succ_le`) and (5.67)
  (`nonlinearCG_norm_sq_le`), Al-Baali's theorem [NW, Theorem 5.7] (`nonlinearCG_frequently_norm_lt`,
  `fletcherReeves_frequently_norm_lt`: `‖∇f (x k)‖ < ε` infinitely often) with Zoutendijk's theorem of
  `LineSearch.lean`, under weaker hypotheses than NW's Assumptions 5.1 (a gradient Lipschitz on the level set and
  values bounded below along the iterates; no bounded level set, no bound (5.59) on the gradients, since `‖∇f (x k)‖⁴`
  cancels in the Zoutendijk sum; no relation between `c₁` and `c₂`, NW: `c₁ < c₂`, the existence of strong Wolfe steps
  needs `c₁ ≤ c₂`; no nonzero gradients, since a run that reaches a stationary point stays there; in `FINDINGS.md`,
  with the slip in NW's (5.64)–(5.68)), and the restart result (5.61), (5.62) for any method with descent directions
  and Wolfe steps (`frequently_norm_lt_of_frequently_eq_neg`). Witnesses in `verify/NonVacuity.lean`: an exact run of
  CG for `A = [[2, 1], [1, 2]]`, `b = (1, 0)` from `0` (steps `1/2`, `2/3`, `β₁ = 1/4`) solving the system in `2`
  steps, with conjugacy, orthogonality, Theorems 5.1, 5.2, Luenberger's bound (attained at the first step,
  `‖x 1 - x⋆‖²_A = 1/6`) and the Chebyshev bound with eigenvalues in `[1, 3]`; Theorem 5.4 for `diag (1, 1, 2)` on
  `ℝ³` with the recursive run (termination in `2` steps for every `b`, `x₀`); a Fletcher–Reeves run for `x² / 2` with
  iterates `4⁻ᵏ`, directions `-(4/3) (1 - 4^(-(k + 1))) 4⁻ᵏ` and strong Wolfe steps (`c₁ = 1/8`, `c₂ = 1/4`, the
  curvature condition with equality) in `fletcherReeves_frequently_norm_lt`, also with `c₁ = 1/2 > c₂`; Luenberger's
  bound with `s = {4}`, `[a, c] = [1, 2]`, `k = 1` and `inner_sub_le_eigenvalues` for `diag (1, 2, 4)` with `cgState`;
  the example `1/4 < 1/3` against NW's sketch; steepest descent with a restart at every step in
  `frequently_norm_lt_of_frequently_eq_neg`. Left out: preconditioned CG (Algorithm 5.3, (5.40)), the cluster
  heuristics, the Polak–Ribière, PR+ and Hestenes–Stiefel methods and (5.49), (5.50), Powell's example [NW, Theorem
  5.8] (NW give no proof; Powell's construction would be a package of its own), global convergence of PR+ with a
  modified line search (Gilbert–Nocedal), the reduction of Algorithm 5.4 to Algorithm 5.2 on quadratics with exact
  line searches, and the `n`-step quadratic convergence (5.51). Mathlib has no conjugate gradient or conjugate
  direction method and no Krylov subspaces; no open PR (searched 2026-12-03 for conjugate gradient, Krylov, Krylov
  subspace, conjugate directions, Fletcher-Reeves, Polak-Ribiere, nonlinear CG, Chebyshev polynomial bound, Chebyshev
  extremal). optlib has none. ReasBook's Sun–Yuan formalization (branch v4.30.0, Chapter 4) has conjugate families and
  the termination of quadratic conjugate direction methods (Definition 4.1.1, Theorem 4.1.3) on
  `EuclideanSpace ℝ (Fin n)` with matrices; its linear CG theorem (4.2.1) and the Fletcher–Reeves and Dai–Yuan
  theorems (4.3.5, 4.3.6) contain `sorry` (complete on `book/optimization-lean432`); nothing is adapted. Reviewed by
  Claude and by Gemini (Google): no wrong
  statement; both FINDINGS claims confirmed (Theorem 5.5: the maximum is strictly below the ratio for `k ≥ 1`,
  `λ₁ < λₙ₋ₖ`; the slip in Theorem 5.7 with an off-by-one in (5.68)); a Lipschitz gradient on the level set suffices,
  since Zoutendijk's argument uses only the endpoints. Acted on: the Krylov equalities for every `k` (a false remark
  in the docstring), `hg` dropped from Al-Baali's theorem, `hβ` without denominator, the step formula of the conjugate
  direction theorems only for `j < k`, the remarks on `c₁ ≤ c₂`, FINDINGS (the 5.7 slip moved to the slips, the
  general 5.5 fact, the Krylov weakening), `x_eq_of_r_eq_zero_of_le`, `inner_r_r`, `eq_cgState`, the exported bounds
  (5.66) and `(1 - c₂) |⟪g, p⟫| ≤ ‖g‖²`, `r_succ_eq_neg_add`, `natDegree_C_sub_C_mul_X_le`,
  `inner_map_self_nonneg_of_pos` reused, an unused import dropped, docs, line length, witnesses (above), consistent
  witness names (`lcg…`, `fr…`, `lcgDiag`). Not done: a 2-D Fletcher–Reeves witness (optional; the 1-D runs exercise
  every hypothesis); moving `frequently_norm_lt_of_frequently_eq_neg` to `LineSearch.lean` (it is NW's restart result
  (5.61), (5.62) of Chapter 5 and stays with the conjugate gradient methods).
- [x] L. nonlinear least squares: Gauss–Newton and Levenberg–Marquardt [NW, Chapter 10]. Done in
  `NonlinearLeastSquares.lean`, for residuals `r : E → F` between real Hilbert spaces (NW's `Jᵀ` is Mathlib's
  adjoint, which needs completeness; `m ≥ n` plays no role), with Jacobians `J : E → E →L[ℝ] F`
  (`HasFDerivAt r (J x) x` where needed) and the steps given by their equations. The gradient `J† r` (10.4) and the
  Hessian `J† J + (v ↦ (J' v)† r)` (10.5) (`hasFDerivAt_adjoint_apply`; the Hessian when `J = Dr` near `x`); the
  model (10.32) is `‖J p + r‖² / 2` (`quadraticModel_adjoint_comp_self`). Gauss–Newton: the steps (10.23) are the
  minimizers of `‖J p + r‖² / 2` (10.26) (from Mathlib's normal equations), descent (10.25), strict unless
  `J† r = 0` (no full rank needed), the angle condition `cos θ ≥ γ / β` under the full-rank condition (10.28) and
  `‖J‖ ≤ β` (`gaussNewton_angle`; sharper than NW's `γ² / β²`), and [NW, Theorem 10.1] from Zoutendijk's theorem
  (`gaussNewton_tendsto_gradient`: `r`, `J` Lipschitz and `‖J‖ ≤ β` on the level set, full rank at the iterates;
  `_of_lipschitz` with `J† r` Lipschitz on the level set; no bounded level set; the Wolfe conditions use the field
  `J† r`, the gradient when `J = Dr`; runs that reach a stationary point stay there). Local convergence (NW's
  (10.30) is a heuristic "≈" with `‖(J† J)⁻¹ H‖`): one step from `y` satisfies
  `‖y + p - x⋆‖ ≤ σ / γ² ‖y - x⋆‖ + (L / (2 γ) + M / γ²) ‖y - x⋆‖²` for a stationary `x⋆`, `J` the derivative of
  `r` and `L`-Lipschitz on a convex set, full rank at `y`, and `‖(J y - J x⋆)† r x⋆‖ ≤ σ ‖y - x⋆‖ + M ‖y - x⋆‖²`
  (`σ`, `M` measure the second-order term `H`; `σ = L ‖r x⋆‖`, `M = 0` is always admissible, and `σ = 0` when
  `H (x⋆) = 0` with `H` Lipschitz) (`gaussNewton_norm_add_sub_le`); on a ball with
  `q = σ / γ² + (L / (2 γ) + M / γ²) δ ≤ 1` the unit steps stay in it with `‖x k - x⋆‖ ≤ qᵏ ‖x 0 - x⋆‖`, converge
  for `q < 1` (`gaussNewton_tendsto`), and quadratically for `σ = 0`, NW's case `H (x⋆) = 0`
  (`gaussNewton_tendsto_of_sq`), in particular for zero residuals (`gaussNewton_tendsto_of_eq_zero`).
  Levenberg–Marquardt: [NW, Lemma 10.2] in Hilbert spaces from `isMinOn_quadraticModel_iff`
  (`isMinOn_closedBall_norm_apply_add_sq_iff`; the sufficiency `isMinOn_closedBall_norm_apply_add_sq_of_add_smul_eq`
  without `Δ > 0`); NW's remark before the lemma (`λ > 0` unless the Gauss–Newton step lies strictly inside)
  fails on the boundary, where `λ = 0` is the only multiplier, and for rank-deficient `J` also strictly outside
  unless `p^GN` is the minimum-norm step (`J = [1 0]`, `r = -1`, `Δ = 2`, `p^GN = (1, 5)`); the correct dichotomy
  `λ > 0` iff no Gauss–Newton step lies in the closed trust region is `levenbergMarquardt_pos_iff` (in
  `FINDINGS.md`); exact solutions satisfy (10.42) with `c₁ = 1/2` (`levenbergMarquardt_decrease_of_isMinOn`); the
  step `levenbergMarquardtStep A r λ = -(A† A + λ I)⁻¹ A† r` is the unique solution of (10.33) for `λ > 0` and the
  Gauss–Newton step for `λ = 0` under full rank (Lax–Milgram through `isInvertible_of_mul_norm_sq_le_inner`;
  `eq_levenbergMarquardtStep_of_pos`, `eq_levenbergMarquardtStep_zero`), solves the subproblem with
  `Δ = ‖p (λ)‖`, and `‖p (λ)‖` is antitone on `λ > 0`, strictly if `A† r ≠ 0` (NW: nonincreasing; on `λ ≥ 0` under
  full rank), with `‖p (λ)‖ ≤ ‖A† r‖ / λ → 0` ([NW, (4.39), (4.40)], proved from the equations for any positive
  semidefinite, not necessarily symmetric `B`, without NW's eigenvalue decomposition:
  `norm_le_norm_of_apply_add_smul_eq_neg`, `norm_lt_norm_of_apply_add_smul_eq_neg`); [NW, Theorem 10.3] from
  Theorem 4.6 (`levenbergMarquardt_tendsto_gradient`: a run `IsTrustRegionRun` with `B k = J (x k)† J (x k)`, `J`
  the derivative of `r`, bounded by `β` and Lipschitz on a set containing `S (R₀)`, (10.42) with `β²` for
  `‖J k† J k‖`; no Lipschitz or norm bound of `r` is needed, since the mean value theorem on balls of radius
  `R₀ / 2` gives both on `S (R₀ / 2)`; `_of_isBounded` with NW's hypotheses in finite dimension, continuous `r`,
  by compactness) and its form for `0 ≤ η < 1/4` from Theorem 4.5 (`levenbergMarquardt_frequently_norm_lt`).
  Witnesses in `verify/NonVacuity.lean`, for `r (y) = (y, y²)` from `ℝ` to `ℝ²` (gradient `y + 2 y³`): a
  Gauss–Newton run from `1` with Wolfe steps (`c₁ = 1/4`, `c₂ = 1/2`, iterates `2⁻ᵏ`) in Theorem 10.1, the unit
  steps from `1/2` in the zero-residual theorem, a Levenberg–Marquardt run from `1` (`Δmax = 4`; an approximate
  step to the solution with `ρ = 2` accepted, radius doubled, then zero steps with `ρ = 0`, radius quartered) in
  both forms of Theorem 10.3 and the `η = 0` form; for `(y, 1/8 + y²)` (a nonzero residual, `σ = 1/4`, `q = 1/2`)
  the unit steps from `1/4` in the linear local theorems; for `r (y) = y` a Levenberg–Marquardt run with the exact
  steps `p (1) = -x k / 2`, `ρ = 1` and iterates `2⁻ᵏ` that never reaches the solution, in Theorem 10.3; for the
  Rosenbrock residual `(1 - x₀, 10 (x₁ - x₀²))` at `(0, 1)` its Jacobian `diag (-1, 10)` (`hasFDerivAt_rosR`), the
  gradient, the Gauss–Newton step `(1, -1)` and the Levenberg–Marquardt step `(1/101, -1/2)` for `λ = 100` with
  Lemma 10.2, the positive multiplier and `‖p (100)‖ < ‖p (0)‖`; the boundary and the rank-deficient cases against
  NW's remark. Left out: Section 10.2 (linear least squares: QR, SVD, CG), the implementation of the
  Levenberg–Marquardt method ((10.36)–(10.41), scaling), its local convergence (needs [NW, Theorem 4.9], left out
  in J; done for zero residuals in M18-B, `TrustRegionLocal.lean`), large-residual methods and orthogonal distance regression, NW's asymptotic constant
  `‖(J† J (x⋆))⁻¹ H (x⋆)‖` (needs second derivatives of `r`), the continuity of `λ ↦ p (λ)`, and the monotonicity
  of `‖p (λ)‖` for `-γ² < λ < 0` (NW's interval `(-λ₁, ∞)`; the method uses `λ ≥ 0`). No statement of Chapter 10
  was found false; the remark before Lemma 10.2 is the only slip found. Mathlib has no Gauss–Newton or
  Levenberg–Marquardt method (it has the normal equations of linear least squares,
  `ContinuousLinearMap.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero`, from PR #42122, used here); no open
  PR (searched 2026-12-03 for Gauss-Newton, Levenberg, Marquardt, nonlinear least squares, least squares; #39735
  on Tikhonov-regularized matrix inverses is related, not used). optlib has none. ReasBook's Sun–Yuan
  formalization (branch v4.30.0, Chapter 7, matrices on `EuclideanSpace ℝ (Fin n)`) has local Gauss–Newton rates
  for `C²` residuals (7.2.2–7.2.4), the strict decrease of the Levenberg–Marquardt step norm and angle (7.3.1,
  7.3.2), the subproblem (7.3.3, 7.3.4), condition numbers (7.3.5) and an Armijo variant (7.3.6); 7.3.7, 7.3.8,
  7.3.10 and 7.4.3 contain `sorry`; nothing is adapted.
  Reviewed by Claude and by Gemini (Google): no wrong statement; all NW numbers and both new bibliography entries
  confirmed; the FINDINGS entry confirmed (NW: "Otherwise, there is a λ > 0 such that … This claim is verified in
  the following lemma"; the lemma gives only `λ ≥ 0`). Acted on: the quadratic slack `M` in the local estimate
  and the quadratic theorem for NW's case `H (x⋆) = 0` (`gaussNewton_tendsto_of_sq`); `r` Lipschitz dropped from
  all three forms of Theorem 10.3 (Gemini's argument with `R₀ / 2`); the rank-deficient case of NW's remark (Lean
  witness); the angle bound `γ / β` (Gemini); strict descent and `gaussNewton_eq_zero_iff` without full rank
  (injectivity); docstrings (the field `J† r` in Theorem 10.1, `T = ∇² f` only for `J = Dr`, `σ = L ‖r x⋆‖`
  admissible, feasibility in the sufficiency of Lemma 10.2, strictness as an addition to NW); the normal
  equations from Mathlib's lemma; the adjoint as Mathlib's `ContinuousLinearMap.adjoint.toContinuousLinearEquiv`;
  uniqueness lemmas for `p (λ)`; a shorter proof of `levenbergMarquardt_pos_iff` through the strict monotonicity;
  names (`isMinOn_closedBall_…`, `norm_le_norm_of_apply_add_smul_eq_neg`, …); witnesses (a nonzero residual in
  the local theorems, a non-terminating Levenberg–Marquardt run, the Rosenbrock Jacobian). Not done: the
  monotonicity of `‖p (λ)‖` on `(-γ², 0)` (optional; see above).
- [x] M. quasi-Newton methods continued: superlinear convergence of BFGS, SR1, DFP and the Broyden class [NW, Chapter
  6]. Done in `QuasiNewtonUpdates.lean` and `QuasiNewtonSuperlinear.lean`, for operators `E →L[ℝ] E` on a real inner
  product space (finite dimension where determinants, traces or spans are used). Updates: DFP (6.13) and its inverse
  form (6.15) with the secant equation, symmetry, positive definiteness for `⟪y, s⟫ > 0` and the inverse relation;
  the duality with BFGS (`dfpUpdate_eq_bfgsInvUpdate`, `dfpInvUpdate_eq_bfgsUpdate`); SR1 (6.24) (the inverse form
  (6.25) is `sr1Update H y s`) with symmetry and the secant equation, the condition (6.26) as the predicate
  `SR1Condition` and the update with skipping `sr1SkipUpdate`; the Broyden class (6.32) with `v` (6.33): secant
  equation, symmetry, positive definiteness for `φ ≥ 0` (as NW state in Section 6.3), `φ = 0, 1` give BFGS, DFP, `B⁺
  = (1 - φ) B_BFGS + φ B_DFP`, SR1 is the member with `φ = ⟪y, s⟫ / (⟪y, s⟫ - ⟪s, B s⟫)`; `μ ≥ 1` (6.38), the update
  is singular at the degenerate value (6.37) (`broydenUpdate_apply_eq_zero`, with the explicit kernel vector
  `B_BFGS⁻¹ v`) and positive definite above it (`inner_broydenUpdate_apply_self_pos_of_one_add_mul_pos`, via
  Cauchy–Schwarz, no determinants). Quadratics: the hereditary property (6.29) of SR1 for any steps and symmetric `A`
  (`sr1_hereditary`), `H n = A⁻¹` after `n` independent steps, with hypotheses only on the steps used, so that they
  apply to runs that break down later; termination after at most `n + 1` unit steps under NW's condition for the
  updates that are used (`sr1_quadratic_termination_of_inner_ne_zero`, no nonsingularity needed) and, with skipping,
  if `H 0, …, H n` are injective (`sr1_quadratic_termination`). [NW, Theorem 6.1] needs three corrections (in
  `FINDINGS.md`): its hypothesis `⟪s k - H k y k, y k⟫ ≠ 0` is vacuous for all `k` (`sr1_not_forall_inner_ne_zero`)
  and for the iterations performed (`∇f_k ≠ 0`; `sr1_eq_zero_of_inner_ne_zero`: it forces `∇f_0 = 0`); under the only
  satisfiable reading (`∇f_{k+1} ≠ 0`) "at most `n` steps" is false
  (`sr1_iterate_one_eq_half_and_iterate_two_eq_zero`: `x² / 2` from `H 0 = 1/2` needs two steps; NW's own proof ends
  at `x_{n+1}`); and with skipping, nonsingular `H k` is needed and not preserved even from a positive definite `H 0`
  (`sr1_iterate_succ_eq_and_inner_eq`: `‖x‖² / 2` on `ℝ²` from `(1, 1)` with `H 0 = diag (3/5, 6/5)` stalls at `(2/5,
  -1/5)`). The Broyden class with exact line searches on quadratics ([NW, Theorem 6.4], stated there without proof):
  hereditary secant equations for all `j < k` (NW omit `j = 0`), conjugate steps and orthogonal gradients for any
  symmetric `B 0` and any `φ j`, whenever the directions exist, with hypotheses only for `j < k`
  (`broyden_quadratic_hereditary`); positive definiteness along the run for `φ j ≥ 0` (`broyden_quadratic_pos`) and
  above the degenerate value, `1 + φ j (μ j - 1) > 0` (`broyden_quadratic_pos_of_one_add_mul_pos`); termination in at
  most `n` iterations for positive definite `B j`, and `B n = A` after `n` nonzero steps; NW's `φ k ≥ φᶜ` admits the
  singular value `φᶜ`. Superlinear convergence: the weighted function `trace (G⁻¹ B) - log (det B)` replaces NW's
  transformation by `G⋆^(-1/2)` (no square roots of operators; `G⁻¹` from `isInvertible_of_mul_norm_sq_le_inner`),
  with its BFGS recursion and lower bound; the core `bfgs_isLittleO_of_summable_sq` gives the Dennis–Moré condition
  for any BFGS steps with `⟪y, s⟫ > 0` whose secant errors `‖y k - G s k‖ ≤ η k ‖s k‖` have `∑ η k² < ∞` (NW's proof
  uses (6.52) only through a term quadratic in the secant error); with the mean value bound (6.54) under Assumption
  6.2 (on a ball) this yields (3.35) for BFGS with Wolfe steps and `∑ ‖x k - x⋆‖² < ∞` (`bfgs_isLittleO_add_apply`),
  and [NW, Theorem 6.6] as `bfgs_isLittleO_sub` (a line search that takes the unit step when it is a Wolfe step, for
  all large `k`, `0 ≤ c₁ < 1/2`; then `α k = 1` eventually and the convergence is superlinear),
  `bfgs_isLittleO_sub_of_eventually_eq_one` and `bfgs_isLittleO_sub_of_summable` (NW's (6.52)). Since superlinear
  convergence implies (6.52), square-summability covers no further runs of Theorem 6.6; it is not recorded as a
  weaker hypothesis. Findings (in `FINDINGS.md`): Theorem 6.6 is false as stated. Its last line needs unit steps that
  NW's Algorithm 6.1 does not take: a BFGS run for `x²` with Wolfe steps `1/2` satisfies (6.52) and converges
  linearly, for `(c₁, c₂) = (1/4, 1/2)` (`not_forall_bfgs_isLittleO_sub_of_wolfeConditions`) and for `(3/4, 7/8)`,
  where the unit step is never admissible (`not_forall_bfgs_isLittleO_sub_of_half_lt`); for `c₁ > 1/2`, which NW's
  (3.6) allows, no line search converges superlinearly on `x²` (`not_isLittleO_of_armijoCondition_sq`). And it needs
  `∇²f x⋆` positive definite, even with unit steps: for `x⁴`, BFGS from `x 0 = 1`, `B 0 = 4 / (1 - r)` (`r³ + r² =
  1`) is the secant method with `x k = rᵏ`, unit Wolfe steps and (6.52), and converges only linearly
  (`not_forall_bfgs_isLittleO_sub_of_quartic`). Witnesses in `verify/NonVacuity.lean`: DFP, SR1 with skipping and
  Broyden (`φ = 1/2`) on `ℝ²` from `B = id`, `s = (1, 0)`, `y = (2, 1)`; the singular update at `φᶜ = -4` and a
  positive definite one at `φ = -2`; the SR1 run for `x² / 2` (both termination theorems); the exact BFGS run for
  `x₁² + 2 x₂²` as a Broyden run (`φ = 0`) and the exact DFP run (`φ = 1`), both with `B 2 = diag (2, 4)`; positive
  definiteness above the degenerate value with `φ = -1` on that quadratic; the core on `ℝ` with `y k = 1 + 1 / (k +
  1)` (secant errors square-summable, not summable); Theorem 6.6 for `x²` from `x 0 = 1`, `B 0 = 1` (the unit step
  rejected once). `QuasiNewton.lean`: `eigenvalues_pos_of_isSymmetric` made public. Left out: [NW, Theorem 6.2] (SR1
  matrix convergence) and [NW, Theorem 6.7] (SR1 trust region, `n + 1`-step superlinear), both stated by NW without
  proof from the literature and long; [NW, Theorem 6.3] (eigenvalue interlacing for rank-two updates, which Mathlib
  lacks, with sorted eigenvalues of `A^(1/2) B⁻¹ A^(1/2)`); the restricted Broyden extension of Theorems 6.5 and 6.6
  (the extra term `φ ⟪s, B s⟫ ‖v‖²` in the trace has no cheap bound); the R-linear rate behind (6.52) (NW omit its
  proof); the claims of Theorem 6.4 that the iterates do not depend on `φ` and agree with CG for `B 0 = I`; the
  Sherman–Morrison form of inverse SR1; a 2-D SR1 witness of the hereditary property with two updates. Mathlib has no
  quasi-Newton method and no open PR (searched 2026-12-03 for BFGS, quasi-Newton, SR1, DFP, Broyden, secant update,
  Dennis–Moré, superlinear); optlib has none. ReasBook's Sun–Yuan formalization (branch v4.30.0, Chapter 5) proves
  the positive definiteness criteria of DFP and the Broyden class and the degenerate value (5.1.5, 5.2.2, 5.2.3); its
  quadratic termination (5.1.2, which states `n + 1` steps for SR1; 5.2.1) and its superlinear theorems for DFP and
  restricted Broyden (5.4.20, 5.4.24) contain `sorry` (complete, partly with changed hypotheses, on
  `book/optimization-lean432`); nothing is adapted.
  Reviewed by Claude and by Gemini (Google): no wrong Lean statement; the findings on Theorems 6.1, 6.4 and 6.6
  confirmed. Acted on: the vacuity of Theorem 6.1 for the iterations performed and the termination under the
  satisfiable reading; a positive definite SR1 stall (rational, replacing `H 0 = 0`); the positive definiteness of
  `∇²f x⋆` in Theorem 6.6 (the `x⁴` run); the square-summability entry reduced to the core lemma; positive
  definiteness for `φ ≥ 0` attributed to NW and the strict version along the quadratic run; hypotheses for `j < k`
  only; redundant hypotheses dropped (`x k → x⋆`, `s ≠ 0`, `broydenVec ≠ 0`), the unit-step hypothesis only
  eventually; statement-describing names for the counterexamples, stated as negated universal statements; Mathlib's
  `Real.inner_apply` and the library's Lax–Milgram inverse in place of local copies; the mean value bound with `max`;
  witnesses (square-summable but not summable secant errors, DFP, negative `φ`).
- [x] N. penalty, exact penalty and augmented Lagrangian methods [NW, Chapter 17], with sensitivity and Lagrangian
  duality [NW, Sections 12.8, 12.9]. Done in `PenaltyMethods.lean`, `AugmentedLagrangian.lean` and
  `Sensitivity.lean`, in the setting of `NonlinearProgramming.lean` (`c : ι → H → ℝ`, `E` the equality indices, a
  real Hilbert space; finite dimension where compactness is used). Quadratic penalty: `Q(·; μ)` for equality and
  inequality constraints via the violations `v i` (`c i`, resp. `min (c i) 0`) (17.2), (17.7), its gradient; Theorem
  17.1 along any filter for approximate minimizers (`Q(x a; μ a) ≤ f y + ε a` on the feasible set, `ε a → 0`) and in
  NW's form with cluster points (via the filter `l ⊓ comap x (𝓝 x⋆)`, no first countability); Theorem 17.2: an
  infeasible limit is stationary for `∑ v i²`, a feasible one under LICQ is a KKT point and `-μ a v i (x a) → λ i`
  (17.10), also for inequality constraints, from a lemma on limits of `u k - ∑ ν k i a k i → 0` with linearly
  independent limits (antilipschitz bound); `μ a → ∞` is kept there as in NW. Exact penalty: `h = ∑ |v i|` (17.27),
  `φ₁` (17.22), directional stationarity (Definition 17.1) as `φ (x + t p) ≥ φ x - ε t` eventually (no directional
  derivatives needed; equivalent to `D(φ; p) ≥ 0` where they exist); Theorem 17.4 (feasible case for one `μ`, and
  stationarity of `h` at points stationary for all `μ > μ̂`); Theorem 17.3, second part: under the second-order
  sufficient conditions quadratic growth of `φ₁(·; μ)` for `μ > ‖λ‖∞` (from `L + ∑ (μ - |λ i|) |v i| ≤ φ₁` and the
  proof of Theorem 12.6), with `f` and the `c i` with `λ i ≠ 0` twice differentiable at `x` and no continuity of the
  inactive constraints; first part under LICQ (a local solution is a local minimizer of `φ₁`, a strict one a strict
  one), with metric regularity of the active constraints (`HasStrictFDerivAt.exists_eventually_norm_sub_le`, since
  the docking pass after M26 from the Lyusternik–Graves theorem, and its LICQ form
  `LICQAt.exists_eventually_norm_sub_le`) giving feasible points `p` with `‖p - y‖ ≤ K h(y)`; the version for Banach
  spaces is in `LyusternikGraves.lean`. Augmented Lagrangian (equality constraints, as in NW):
  `L_A` (17.36), the update (17.39), the gradient (17.37); Finsler's (Debreu's) lemma
  `σ ‖w‖² ≤ B w w + μ̄ ∑ ⟪a i, w⟫²` (compactness of the unit sphere); quadratic growth of `L + (μ / 2) ∑ g i²` at a
  critical point with Hessian positive on `{⟪∇g i, w⟫ = 0}`, with `σ` independent of `μ`; Theorem 17.5 with
  quadratic growth and without LICQ or local optimality (which the second-order conditions imply), and
  `not_isLocalMin_augmentedLagrangian_neg_sq` (the multiplier matters: `min -y²` s.t. `y² = 0` with `λ = 0`); the
  method of multipliers: along approximately stationary points the updates `λ - μ c(x)` converge to some `λ` with
  `∇f x⋆ = ∑ λ i ∇c i x⋆` for any `μ` (`x⋆` need not be feasible), and `x⋆` is a KKT point if moreover `μ k → ∞` and
  `λ k` stays bounded; NW's point, convergence without `μ k → ∞`, is Theorem 17.6 (now in M19-C). Sensitivity: the
  local value `nlpLocalValue`, `p(u) = inf {f y | ‖y - x‖ ≤ r, c i y = u i (i ∈ E), c i y ≥ u i}` (`0` also when `f`
  is unbounded below on the ball, as `sInf` of a set unbounded below), satisfies `p(0) = f x` and `p'(0) = λ` for
  all small `r` under LICQ, strict complementarity and the second-order sufficient conditions (lower bound from the
  quadratic growth lemma with the active constraints, upper bound from metric regularity), and the formula (12.80);
  strict complementarity is not necessary for the result but is used in the proof (dropping it needs a compactness
  argument over the weakly active constraints; not done). Duality: `q λ = ⨅ y, L(y, λ)` in `EReal` (12.82), concave
  (as `ConvexFun (-q)`) with convex domain (Theorem 12.10), weak duality (Theorem 12.11), Theorems 12.12, 12.13
  (with `f x̄ = L(x̂, λ̂)`, a general form assuming only a zero duality gap, and uniqueness: every feasible `y` with
  `f y ≤ f x̄` is `x̂`) and 12.14 (the Wolfe dual (12.88) as `wolfeDualFeasibleSet`, with `λ i ≥ 0` for `i ∉ E` and
  free equality multipliers), for a KKT point with convex Lagrangian, equality constraints allowed; the convex
  minimum lemma `ConvexOn.isMinOn_of_hasGradientAt_eq_zero` stays in `Sensitivity.lean` (moving it to
  `Gradient.lean` would rebuild most of the library). Mapping to existing files: strong duality and the convex
  sensitivity theorem under Slater's condition are `exists_dual_eq_primal` and
  `exists_neg_mem_subdifferential_valueFunction` (`KKT.lean`), the affine and polyhedral cases and NW's Example
  12.11 (LP duality) are in `PolyhedralDuality.lean` and `LinearProgramming.lean`; not repeated. Findings (in
  `FINDINGS.md`): the first part of Theorem 17.3 is false if "first-order necessary conditions" means the KKT
  conditions, as NW use the phrase before Theorem 17.2 (`min -x²` s.t. `x³ = 0`: a KKT point with every multiplier,
  no `φ₁(·; μ)` has a local minimum), and holds if the phrase includes LICQ; the proof of Theorem 17.1 assumes a
  global solution, which the statement does not provide (a gap: the conclusion fails for infeasible problems,
  `min 0` s.t. `x² + 1 = 0`, which NW discuss after Theorem 17.2; a feasible point suffices); weaker hypotheses: in
  Theorems 17.5, 12.13 and 12.14 LICQ only serves to produce multipliers, in 17.5 the local solution is redundant
  (`min x² - y²` s.t. `y² = 0`: the second-order conditions hold exactly for `λ < -1`), in 12.13 and 12.14 convexity
  of the Lagrangian replaces convex `f` and concave `c i`. Witnesses in `verify/NonVacuity.lean`: `min x` s.t.
  `x = 1` with the exact minimizers `1 - 1/(k + 1)` of `Q(·; k + 1)` (Theorems 17.1, 17.2, the method of multipliers
  with `λ k = 0`); `min x²` s.t. `x = 1` with `μ k = k + 1`, `λ 0 = 0` and genuine updates
  `λ (k + 1) = λ k - μ k c (x k)` (the method of multipliers); NW's Example 12.1 (the problem (17.40)) at `(-1, -1)`
  with `λ = -1/2` (Theorems 17.3, both parts and the strict form, 17.4 via the local minimizer of `φ₁(·; 1)`, 17.5,
  sensitivity); `min x₁² - x₂²` s.t. `x₂² = 0` on `ℝ²` with `λ = -2` (Theorem 17.5 without LICQ); NW's Example 17.2,
  `min x` s.t. `x - 1 ≥ 0` (Theorem 17.4 for an inequality and for `h`, sensitivity with an active inequality,
  `p(u) = 1 + u`); `min x²` s.t. `x - 1 ≥ 0` with `λ = 2` (Theorems 12.12–12.14), and with the constraint stated
  twice, LICQ failing and `λ̄ = (1, 1) ≠ λ̂ = (2, 0)` (Theorem 12.13 in all three forms, 12.14). Theorem
  17.6 (local convergence of the method of multipliers with error bounds) followed in M19-C. Left out: the
  bound-constrained formulation and Algorithm 17.4 of Section 17.4 (no convergence theorem in NW), the
  ill-conditioning discussion (17.18)–(17.20), the practical `ℓ₁` penalty method (Framework 17.2) and other exact
  penalties, and inequality constraints in the augmented Lagrangian (NW's slacks (17.47) and bounds (17.48)). Mathlib
  has no penalty function, augmented Lagrangian, dual function or sensitivity result (only equality-constrained
  Lagrange multipliers, `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`); no open PR (searched 2026-12-03 for
  penalty, augmented Lagrangian, method of multipliers, exact penalty, sensitivity, Lagrangian duality, Wolfe dual,
  dual function, KKT). optlib proves weak duality and that KKT multipliers solve the dual
  (`Optlib/Optimality/Weak_Duality.lean`) and has no penalty or augmented Lagrangian method; nothing is adapted.
  Reviewed by Claude and by Gemini (Google): no wrong Lean statement; the findings were recalibrated. Acted on:
  Theorem 17.1 moved to the gaps, with slack `ε a → 0`; the counterexample to Theorem 17.3 strengthened to all `μ`
  (`x³ = 0`) with the reading caveat; the Theorem 17.5 example with `λ < -1` and the negative case for `λ = 0`; the
  duality entries separated (KKT point vs. convex Lagrangian, dual feasibility `λ i ≥ 0` only for `i ∉ E`); `σ` lifted
  out of `∀ μ`; unused continuity hypotheses dropped; the uniqueness corollary of Theorem 12.13 and the Wolfe dual
  feasible set added; `localValue` renamed `nlpLocalValue`; Mathlib's `HasLineDerivAt.tendsto_slope_zero_right` used;
  the documentation of the method of multipliers corrected; new witnesses (Theorem 17.5 without LICQ, a genuine
  multiplier run, an active inequality in the sensitivity theorem, Theorem 12.13 with distinct multipliers, Theorem
  17.4 for an inequality and for `h`, the strict form of Theorem 17.3).
- [x] O. sequential quadratic programming: the Newton–KKT iteration and its local convergence [NW, Chapter 18].
  Done in `SQP.lean`, for equality constraints `c : ι → H → ℝ` on a real inner product space (complete where
  gradients enter), pairs `(x, λ)` in `H × (ι → ℝ)` with the sup norm, gradients and Hessians as maps (`f'`, `c' i`,
  `Hf`, `Hc i`) as in `NewtonLineSearch.lean`. KKT matrix `[[B, -Aᵀ], [A, 0]]` (`kktMatrix`), injective under LICQ and
  `B` positive definite on the null space in any inner product space, invertible for `ProperSpace H` (Lemma 16.1),
  LICQ necessary; the Newton–KKT system (18.9) and the subproblem (18.7) (with `quadraticModel` of
  `TrustRegion.lean`) have the same solutions, unique under Lemma 16.1 (Theorem 16.2); the KKT map (18.3), its
  derivative the KKT matrix (18.4), Newton's step on it is the SQP step. Theorem 18.4: Newton's method for equations
  (Theorem 11.2, (11.9)) as `exists_forall_newtonSeq_quadratic` in `NewtonLineSearch.lean` (derivative within the
  ball, from `norm_newtonSeq_succ_sub_le_mul_sq`), and a Lipschitz KKT Jacobian; `sqp_quadratic` for the Newton–KKT
  iteration (18.9) (Algorithm 18.1 with the subproblem replaced by its first-order conditions) at a KKT point with a
  nonsingular KKT matrix (runs exist from every nearby start, stay near, and converge quadratically), and
  `IsKKTPoint.sqp_quadratic` under Assumptions 18.2 in the notions of `NonlinearProgramming.lean` (LICQ and the
  second-order conditions via `fderiv_fderiv_nlpLagrangian_apply_eq`; `ProperSpace H`; no local solution), where
  moreover each step is the unique solution of the quadratic program (18.7) (symmetric Hessians by Schwarz,
  `isSymmetric_of_hasFDerivAt_gradient`; the reduced Hessian stays positive definite nearby,
  `eventually_forall_inner_pos`, from Finsler's lemma of `AugmentedLagrangian.lean`). Theorem 18.2: the two-sided derivative of
  `t ↦ φ₁(x + t p; μ)` at `0` is `⟪∇f, p⟫ - μ ‖c‖₁` (18.29) and the bound (18.30), for any `B` in (18.9) and with
  `f`, `c` only differentiable at `x`; descent for positive definite `B` with `μ ≥ ‖λ_{k+1}‖∞`, at feasible points
  for a positive definite reduced Hessian, and in general for a reduced Hessian `⪰ m > 0` and `‖B‖ ≤ β` when
  `μ - ‖λ_{k+1}‖∞ > K ‖c‖₁` (`exists_inner_sub_mul_sum_abs_neg`, via `‖p_Y‖ ≤ κ ‖c‖₁` on the span of the
  constraint gradients, `exists_norm_le_mul_sum_abs_inner`). Theorem 18.5 (no proof in NW, from Boggs–Tolle–Wang):
  the null-space projection `nullSpaceProj` (`P = I - Aᵀ(AAᵀ)⁻¹A` as Mathlib's orthogonal projection onto
  `(span ∇c)ᗮ`), and superlinear convergence of a quasi-Newton SQP run with `x k → x⋆` iff
  `P k (B k - ∇²ₓₓL⋆) s k = o(‖s k‖)` (`sqp_isLittleO_sub_iff_nullSpaceProj`), also in the form with multipliers;
  only differentiability of `∇ₓL(·, λ⋆)` and of the `cᵢ` at `x⋆`, continuity of the `c' i` at `x⋆` (approximate
  Jacobians) and the nonsingular KKT matrix are used, `λ k` never enters, no bound on `B k`, any inner product
  space; necessity needs only the differentiability of `∇ₓL(·, λ⋆)` (and derives `x k → x⋆` from superlinearity);
  sufficiency uses uniform invertibility of nearby KKT matrices (`exists_eventually_norm_le_of_tendsto`).
  `l1Infeasibility_univ` moved to `PenaltyMethods.lean`, `hasGradientAt_quadraticModel` to `TrustRegion.lean`.
  Findings (in `FINDINGS.md`): the parenthetical remark after Theorem 18.2 that a positive definite reduced Hessian
  suffices with (18.32) is false as literally stated, also under LICQ and for symmetric `B`
  (`not_forall_l1Penalty_lt_of_reducedHessian`, `min y₂² - y₁²` s.t. `y₁ = 0` at `(1, 0)`; at `(δ, 0)` the
  derivative `2δ² - μδ` is positive for `μ < 2δ`), and true when `μ - ‖λ_{k+1}‖∞` exceeds a multiple of `‖c k‖₁`;
  weaker hypotheses for Theorem 18.5 (above), with the remark that for Theorem 18.4 the Newton–KKT iteration needs
  only a nonsingular KKT matrix while the QP form (18.7) needs the second-order conditions; a misprint in Theorem
  18.6 ("with `r k = s k`" for `r k = y k`). Witnesses in `verify/NonVacuity.lean`: NW's Example 12.1 at `(-1, -1)`
  with `λ = -1/2` (`IsKKTPoint.sqp_quadratic`); an SQP step at the infeasible point `(-2, -2)` (the subproblem,
  Theorem 18.2 with `D = 3/2 - 6 < 0`); a quasi-Newton run on `ℝ²` for `min ‖y‖²/2` s.t. `y₁ = 0` with
  `B k = [[1, 1], [1, 1 + 1/(k + 1)]]` from `(0, 1)`, iterates `(0, 1/(k + 1)!)` that never stop, the projected
  Dennis–Moré condition holding (`P k (B k - I) s k = s k / (k + 1)`) and the unprojected one failing, with
  superlinear convergence from the sufficiency direction. Theorem 18.1 (Robinson's active-set
  identification for the inequality-constrained subproblem) followed in M19-C. Left out: Theorem 18.3 (global
  convergence of line search SQP, no proof in NW, Powell's analysis with the model `q_μ` (18.49) and assumptions along
  the run), Theorem 18.6 (undamped BFGS SQP under `∇²ₓₓL⋆ ≻ 0`, no proof in NW; the damped update of Procedure 18.2 is
  mentioned afterwards with an R-superlinear rate, no theorem), Theorem 18.7 (reduced-Hessian methods, no proof in NW)
  and the practical algorithms of Sections 18.2–18.6 (line search and trust-region SQP, SLQP, second-order
  corrections, null-space methods). Mathlib has Newton's method only for polynomials and no SQP method, KKT matrix or
  merit function; no open PR (searched 2026-12-03 for SQP, sequential quadratic, KKT matrix, saddle point matrix,
  Newton KKT, Lagrange-Newton, Dennis More, merit function). optlib has no SQP method. ReasBook's Sun–Yuan
  formalization (branch v4.30.0) states the Lagrange–Newton method and its convergence (Chapter 12, Theorems 12.1.4,
  12.1.6, 12.3.3, Corollary 12.3.4) with `sorry` in the main theorems (complete, partly with changed hypotheses, on
  `book/optimization-lean432`); nothing
  is adapted. Reviewed by Claude and by Gemini (Google): no wrong Lean statement; both checked the counterexample by
  hand. Acted on: the Theorem 18.4
  finding narrowed to the Newton–KKT iteration and the QP form proved under Assumptions 18.2; the Theorem 18.2 remark
  recalibrated (margin version proved, LICQ and symmetry added to the counterexample, the `δ`-family); Theorem 18.5
  weakened from strict to plain differentiability, unused hypotheses dropped from the necessity direction; Newton's
  method for equations moved to `NewtonLineSearch.lean` with a derivative within the ball; `ProperSpace` for finite
  dimension; the Theorem 18.6 documentation corrected; a non-degenerate witness for Theorem 18.5.
- [x] P. nonlinear equations: Broyden's method and its local superlinear convergence, merit functions and
  globalization [NW, Chapter 11]. `NonlinearEquations.lean`: the superlinear part (11.8) of Theorem 11.2
  (`isLittleO_newtonMap_sub`, `exists_forall_newtonSeq_superlinear`; the quadratic part is
  `exists_forall_newtonSeq_quadratic` of M17-I) and Theorem 11.3 for inexact Newton methods with
  `‖r k + J k p k‖ ≤ η k ‖r k‖`: (i) Q-linear convergence with any factor `q > κ (J x⋆) η`
  (`inexactNewton_exists_ball`, `inexactNewton_tendsto`), (ii) superlinear for `η k → 0` (`inexactNewton_isLittleO`),
  (iii) quadratic for eventually `η k ≤ C ‖r k‖` along convergent runs (`inexactNewton_quadratic`) and in NW's local
  form (`inexactNewton_quadratic_of_lt_one`), all for `r : E → E` on a Banach space, with `r` differentiable at
  `x⋆` and `J` continuous at `x⋆` in (i), (ii) (NW: `r` continuously differentiable on a convex open set; classical,
  Ortega–Rheinboldt 10.2.1), and for (iii) `J` the derivative on a ball and Lipschitz at `x⋆`; Q-linear convergence
  for every `η < 1` in the norm `‖J x⋆ ·‖` (Dembo–Eisenstat–Steihaug 1982; `inexactNewton_exists_ball_norm_apply_le`,
  `inexactNewton_tendsto_of_lt_one`). Merit function `‖r‖² / 2` for `r : E → F` between Hilbert spaces: Newton
  descent (11.38), inexact descent `⟪J† r, p⟫ ≤ (η - 1) ‖r‖²` by Cauchy–Schwarz (NW: `(η² - 1) / 2 ‖r‖²`), the step
  bound and the angle bound `cos θ ≥ (1 - η) / ((1 + η) κ)` (`inexactNewton_angle`; NW: `(1 - η) / (2 κ)`, and
  `1 / κ` at `η = 0`); Zoutendijk's condition, Theorem
  11.6 (`summable_inner_adjoint_apply_sq_div_of_wolfeConditions`), with `J` the derivative, bounded and Lipschitz
  on a set containing a uniform neighbourhood `S (R₀)` of the level set (as for `levenbergMarquardt_tendsto_gradient`; no bound on `r`), via
  the new `exists_lipschitz_adjoint_apply_thickening` (factored out of `levenbergMarquardt_aux`); and global
  convergence of line search Newton and inexact Newton methods with Wolfe steps, `η < 1` and uniformly invertible
  `J (x k)`: `∑ ‖r (x k)‖² < ∞`, `r (x k) → 0` (`inexactNewton_summable_and_tendsto_of_wolfeConditions`).
  `Broyden.lean`: Broyden's update `goodBroydenUpdate` (11.28) with rank-one maps, the secant equation (11.27),
  Lemma 11.4 in the operator norm (`norm_goodBroydenUpdate_sub_le`, any inner product spaces) with non-uniqueness
  on `ℝ²` (`exists_ne_goodBroydenUpdate_of_norm_sub_eq`) and unique minimality in the Frobenius norm
  (`frobeniusNorm_goodBroydenUpdate_sub_lt`); a small Frobenius norm API for maps on a finite-dimensional space
  (`frobeniusNorm`, basis independence, triangle inequality, `‖T‖ ≤ ‖T‖_F ≤ √n ‖T‖`, rank-one norms, the
  Pythagorean identity `frobeniusNorm_sq_eq_comp_add`); Theorem 11.5 with explicit constants for a modulus of
  continuity `ω` of `J` at `x⋆` (`broyden_superlinear_of_modulus`: `10 β ε ≤ 1`, `δ < ρ`,
  `∑_{j<n} ω (2⁻ʲ δ) ≤ ε`, `‖x 0 - x⋆‖ ≤ δ`, `‖B 0 - J x⋆‖_F ≤ ε`; the error halves, `‖B k - J x⋆‖_F ≤ 2 ε`,
  superlinear by bounded deterioration and `isLittleO_sub_of_dennisMore`), its Lipschitz case
  (`broyden_superlinear`, `2 |L| δ ≤ ε`), and in NW's form (11.32) with the operator norm under the Dini condition
  `∑ ω (2⁻ʲ ρ) < ∞` (`broyden_exists_superlinear_of_summable`) and for Lipschitz `J` at `x⋆`
  (`broyden_exists_superlinear`); the run `broydenSeq`. NW state Theorem 11.5 under "the assumptions of Theorem
  11.2" without proof; the cited proofs assume a Lipschitz Jacobian; `C¹` suffices in one dimension (the secant
  method), for `n ≥ 2` it is open to us. Moved: `isInvertible_and_norm_inverse_le` (new, perturbation of
  invertible maps) and `norm_sub_sub_apply_le_of_norm_sub_le` (from `QuasiNewtonSuperlinear.lean`, generalized to
  `E → G`, now the Lipschitz case of the new `norm_sub_sub_apply_le_of_monotoneOn`) to `Kantorovich.lean`;
  `norm_sq_div_two_le_iff` is public. Theorem 11.7 is covered by
  `levenbergMarquardt_tendsto_gradient` and `levenbergMarquardt_frequently_norm_lt` (M17-L) for Algorithm 4.1 with
  `B = J†J`; NW's Algorithm 11.5 shrinks the radius to `‖p k‖ / 4` instead of `Δ k / 4` (formalized in M18-B as
  `IsEquationTrustRegionRun`, for the local theory only).
  Findings (in `FINDINGS.md`): weaker hypotheses for Theorems 11.2 (11.8) and 11.3 (classical, Ortega–Rheinboldt
  10.2.1); a slip in the proof of Theorem 11.3 (the bracket in (11.22) is at most `3/4`, not `1/2`); Theorem 11.5
  stated without proof and proved here under a Dini condition, with the misprint "Kelley [177, Chapter 6]" (Broyden
  is Chapter 7); the omitted proofs of Theorems 11.6 and 11.7 claim `∇f` Lipschitz on an arbitrary neighbourhood
  `D` of the level set, false for unbounded level sets (a reviewer's example on `ℝ²`, not formalized), harmless for
  bounded level sets in `ℝⁿ`. Witnesses in `verify/NonVacuity.lean`: a Broyden (secant) run on `x + x³ = 0` from
  `1/40` with `B₀ = J 0` (`broyden_superlinear` with `β = 1`, `L = 3/2`, `ε = 1/10`, `δ = 1/30`), a Broyden run on
  `ℝ²` for `(u + v², v) = 0` from `(0, 1/50)` with `B₀ = [[1, 1/20], [1/20, 1]] ≠ J 0` (`L = 2`, `δ = 1/40`), Newton
  and inexact Newton with `η = 1/4`, `η = 1/2` (local quadratic form) and `η = 3/4` for `x + x³ = 0`,
  Dembo–Eisenstat–Steihaug for `diag (1, 4)` with `η = 1/2` (`κ η = 2`, outside the Euclidean theorem), an inexact
  Newton run `x k = (1/2)^(2^k)` for `r = id` with `η k = ‖r k‖` (superlinear and quadratic), and damped Newton
  steps `x k = 2⁻ᵏ` with Wolfe steps `α = 1/2` for the merit theorem. Reviewed by Claude and by Gemini (Google): no
  wrong Lean statement. Acted on: the FINDINGS entries split and recalibrated (Theorems 11.6, 11.7 true for bounded
  level sets in `ℝⁿ`; NW's `η = 1 / (8 ‖J‖ β)`), Theorem 11.5 generalized from Lipschitz to a Dini modulus at `x⋆`,
  the Q-linear one-step bounds in the conclusions of Theorem 11.3 (i) and of Dembo–Eisenstat–Steihaug, the sharper
  descent and angle bounds, an eventual forcing hypothesis in Theorem 11.3 (iii) and its local form, `≤ δ` in
  (11.32), corrected documentation of the `η < 1 / κ` threshold, Kelley's book in the bibliography, and the
  2-D and Dembo–Eisenstat–Steihaug witnesses.
  Left out: Theorem 11.8 (local quadratic convergence of the trust-region method; it would need eventual
  acceptance of exact Newton steps and an eventual form of Theorem 11.3 (iii); done in M18-B through [NW, Theorem
  4.9], `IsEquationTrustRegionRun.convergesQQuadratically_of_isMinOn`), Algorithm 11.5's radius rule (M18-B, for the
  local theory only), the
  regularized directions of Algorithm 11.4, Broyden's second update and globalized Broyden methods, tensor methods,
  and continuation methods with Theorem 11.9 (Section 11.3; probability-one homotopy theory, out of scope). Mathlib
  has Newton's method only for polynomials, no inexact Newton or Broyden method, no Frobenius norm of operators; the
  open PR #41477 (Hilbert–Schmidt inner product and norm) would provide the latter and is listed in `DESIGN.md`
  (searched 2026-12-03 for Broyden, inexact Newton, secant method, nonlinear equations, bounded deterioration,
  forcing term, Frobenius norm, quasi-Newton). optlib has no methods for nonlinear equations; ReasBook has inexact
  Newton methods ([Sun–Yuan, Section 3.6]); no Broyden method for equations was found (text search of its version
  branches, 2026-12-26).
- [x] Q. Nesterov's lower bound for strongly convex problems and his constant-step schemes [Nesterov, Sections 2.1,
  2.2]. `EstimateSequences.lean`: estimating sequences (`IsEstimatingSequence`, Definition 2.2.1) and Lemma 2.2.1
  for every `z` (`sub_le_of_le_estimate`); the recursion (2.2.4) (`estimateSeq`) with Lemma 2.2.2 for any `φ₀`,
  any `μ` and `α k ∈ [0, 1]` with `∑ α k = ∞` (`estimateSeq_le`, `isEstimatingSequence_estimateSeq`,
  `tendsto_prod_one_sub`); the canonical form, Lemma 2.2.3 (`estimateSeq_eq`), from a one-step identity
  (`estimate_step_eq`); the general scheme (2.2.7) as a predicate with multiplied-out equations
  (`IsOptimalMethodRun`, step (c) as `f (x (k + 1)) ≤ f (y k) - ‖f' (y k)‖² / (2 L)`), Theorem 2.2.1 for every `z`
  (`IsOptimalMethodRun.sub_le`, via the invariant `le_estimateSeq`; it assumes no Lipschitz gradient, a modest
  gain, since step (c) forces `f (y k) - inf f ≥ ‖f' (y k)‖² / (2 L)` and runs are constructed only for Lipschitz
  gradients); Lemma 2.2.4 in Nesterov's hyperbolic form (2.2.9) by his induction (`prod_le_div_sinh_sq`, with
  `sinh_sub_sinh_le`, `le_of_sub_sqrt_le`), and two incomparable further bounds, `(1 - √(μ / L))ᵏ` for `γ 0 ≥ μ`
  (`prod_le_pow`) and `4 L / (2 √L + k √(γ 0))²` for every `γ 0 > 0`, `μ ≥ 0` (`prod_le_four_mul_div`); Theorem
  2.2.2, (2.2.13) in both forms (`sub_le_div_sinh_sq`, `sub_le_div_sq`; `sub_le_of_isMinOn`), the corrected display
  after it (`sub_le_mul_exp_div`) and the iteration statements (`sub_le_of_lt_mul_log`, and (2.2.17) itself,
  `sub_le_of_lt_mul_log_add`); existence of runs with `x (k + 1) = y k - f' (y k) / L` for every `γ 0 > 0`
  (constant step scheme I, `exists_isOptimalMethodRun`, `optimalMethodRoot`); the constant step scheme III
  (2.2.22) as a run with `γ k = μ`, `α k = √(μ / L)` (`isOptimalMethodRun_of_constantStep`) and its rate
  `f (x k) - f z ≤ (1 - √(μ / L))ᵏ (f (x 0) - f z + μ / 2 ‖x 0 - z‖²)` (`constantStep_sub_le`,
  `constantStep_sub_le_of_isMinOn`), sharper than (2.2.23). For `μ = 0` the general scheme is the three-sequence
  form of `AcceleratedVariants.lean` (`θ k = α k`, `z k = v k`); the case `μ > 0` is new.
  `StronglyConvexLowerBound.lean`: Theorem 2.1.13 in any real Hilbert space with a linear isometry `R` and a unit
  vector `e ⊥ range R` (`LowerBound.exists_le_sub_of_mem_span_of_isometry`): Nesterov's `f_{μ,Q}` as
  `(L - μ) / 8 (‖x - R x‖² - 2 ⟪e, x⟫) + μ / 2 ‖x‖²` (`strongWorstFunction`, gradient `strongWorstGradient`, strongly
  convex, `L`-Lipschitz gradient), the Krylov subspaces of `ConjugateGradient.lean` as Nesterov's `ℝ^{k,∞}`
  (`strongWorstGradient_mem_krylovSubspace`, with the general Krylov argument `span_le_of_forall_mem`, now in
  `SmoothLowerBound.lean`, from which `span_le_coordSubspace` follows), the minimizer `x* = ∑ qⁱ⁺¹ Rⁱ e`
  (`strongWorstPoint`) and the tail bound (`le_norm_sub_strongWorstPoint_sq`); the bounds (2.1.34), (2.1.35) for
  every point of `x0 + span {f' (x 0), …, f' (x (k - 1))}` with the span condition of `SmoothLowerBound.lean`, a
  unique minimizer `x* ≠ x0`; on `ℓ²` with the right shift `lpRightShift` (`LowerBound.exists_le_sub_of_mem_span_lp`);
  and scheme III on the worst function, `μ / 2 q²ᵏ ‖x0 - x*‖² ≤ f (x k) - f* ≤ (1 - √(μ / L))ᵏ (L + μ) / 2 ‖x0 - x*‖²`
  (`LowerBound.exists_le_sub_le_of_constantStep`): the iteration counts agree up to a factor of about `4` and an
  additive `√Q ln (Q + 1)` independent of `ε`. Finding (in `FINDINGS.md`): a slip in the display after Theorem 2.2.2,
  which drops a factor `E / (E - 1)` of (2.2.13) and is false at `k = 0` (`not_sub_le_ten_mul_div_of_quadratic`); the
  corrected display, the guarantee drawn from it and (2.2.17) are proved for every `q ∈ (0, 1]`. Witnesses in
  `verify/NonVacuity.lean`: scheme III on `x²` with `μ = 2`, `L = 8`; a scheme I run with `γ 0 = 3 L + μ`, Theorem
  2.2.2 and (2.2.17) with `ε = 1/2`, `k = 8`; `IsEstimatingSequence` for (2.2.4) with `α k = 1/2`; the lower bound on
  `ℓ²` (`μ = 1`, `L = 4`) applied to gradient descent; a scheme III run on the worst function on `ℓ²` with the
  two-sided bound. Reviewed by Claude and by Gemini (Google): no wrong Lean statement. Acted on: the FINDINGS entry
  recalibrated (a slip in a display, with the correction and a proof that (2.2.17) holds for all `q`), the
  hyperbolic Lemma 2.2.4 and Theorem 2.2.2 with the corrected display and (2.2.17) formalized, the optimality
  statements made precise (factor `4`, additive term independent of `ε`), the weaker-hypothesis remark on Theorem
  2.2.1 tempered, the ReasBook remark corrected, the unused monotonicity hypothesis of `span_le_of_forall_mem`
  dropped and the lemma shared with `SmoothLowerBound.lean`, the relation to `AcceleratedVariants.lean`, and two
  witnesses. Not done: the reviewers asked to cite a first-edition (2004) form of Lemma 2.2.4 for the bounds
  `prod_le_pow`, `prod_le_four_mul_div`; without the 2004 text at hand this attribution could not be checked, so the
  library makes none. Left out: scheme II (2.2.20) with the elimination of `v k` and `γ k` (Theorem 2.2.3; its runs
  are covered as runs of the general scheme, the explicit `α`-recursion is not); Theorem 2.2.4 (bounds on `v k`,
  `x k` for `μ = 0`); the lower-bound iteration count (2.2.16) as a statement; the rest of Section 2.2 (Sections
  2.2.2–2.2.5); and a finite-dimensional lower bound (a linear isometry of a finite-dimensional space is onto, so the
  abstract theorem needs infinite dimension; Nesterov calls the finite-dimensional construction more complicated).
  Mathlib has no estimating sequences, accelerated methods, lower complexity bounds or shift on `lp` (searched
  2026-12-03 for Nesterov, accelerated gradient, estimate sequence, estimating sequence, fast gradient, momentum,
  heavy ball, strongly convex, lower complexity bound, oracle complexity, unilateral shift, worst function: no pull
  request). optlib's Nesterov files treat `μ = 0` only (covered by `FistaConvergence.lean`,
  `AcceleratedVariants.lean`) and have no lower bounds; ReasBook (its book directory is named after the 2004
  edition) formalizes Section 2.2.1 with the hyperbolic bound of Lemma 2.2.4 (`weight_bounds`, via `arsinh`) and the
  lower bound on `ℓ²` (its Theorem 2.14); nothing is adapted.

Logistic regression:
- [x] W. L2-penalised logistic regression with an unpenalised intercept and damped Newton, with the objective of
  scikit-learn's `newton-cholesky` solver and its Armijo parameters. `DampedNewton.lean`: integrated Hessian bounds
  on a real Hilbert space (`sub_le_inner_sub_of_le_hessian`, with the constant case
  `mul_norm_sub_sq_le_inner_of_hessian`, the exponentially decaying case `mul_one_sub_exp_le_inner_of_hessian` and
  the strict case `inner_sub_pos_of_hessian`), strong and strict convexity from the Hessian
  (`strongConvexOn_of_hessian`, `strictConvexOn_of_hessian`), the error bound `‖z - z⋆‖ ≤ ‖∇f z‖ / μ`
  (`norm_sub_le_of_hessian`); damped Newton [BV, Algorithms 9.2, 9.5] as a predicate (`IsDampedNewtonRun`,
  backtracking from `1` by `backtrack` of `AcceleratedVariants.lean`) with runs `dampedNewtonSeq` for invertible
  Hessians (`isDampedNewtonRun_dampedNewtonSeq`), the damped phase (9.32), (9.38) (`dampedNewton_le_sub`), the unit
  step and the quadratic phase (9.33) with the Lipschitz bound on the segment only (`dampedNewton_step_eq_one`,
  `dampedNewton_norm_le`), the two phases with (9.34) applied recursively and (9.35)
  (`IsDampedNewtonRun.exists_quadratic`), the iteration bound (9.36) (`IsDampedNewtonRun.sub_iInf_le`, with
  `log₂ (max 1 (log₂ (ε₀ / ε)))`, which is BV's double logarithm for `ε ≤ ε₀ / 2` and `0` beyond), and the
  invariance of runs under a positive factor on `f` (`isDampedNewtonRun_const_mul_iff`). BV assume all bounds on the
  initial sublevel set; their argument stays within it by continuity. As a simplification the theorems here assume
  the gradient and the Hessian globally Lipschitz and the lower bound `m` on a convex set containing the initial
  sublevel set, which covers logistic regression (whose lower bound is genuinely local: the curvature in the intercept
  direction tends to `0` as `|b| → ∞`); the unit step is shown admissible from `‖p‖ ≤ ‖∇f‖ / m` directly.
  `LogisticRegression.lean`: the loss `l (y, η) = log (1 + e^η) - y η` with `l' = σ - y` (`deriv_logisticLoss`),
  `l'' = σ (1 - σ) ∈ (0, 1/4]` (Mathlib's `deriv Real.sigmoid`), `|l'''| ≤ l''`, `|l'''| ≤ √3 / 18 = 1 / (6 √3)`,
  `e^{-|t|} l'' (η) ≤ l'' (η + t)`, strict convexity; the objective `C ∑ sᵢ l (yᵢ, ⟪aᵢ, z⟫) + ⟪Q z, z⟫ / 2` on any real
  inner product space with its gradient and Hessian, global bounds and the Hessian Lipschitz constant
  `C √3 / 18 ∑ sᵢ ‖aᵢ‖³`, the exponential Hessian comparison `e^{-R ‖w‖} H z ⪯ H (z + w)` for `‖aᵢ‖ ≤ R` (the lower
  half of [Bach2010, Proposition 1 (6)]) and the computable error bounds `‖z - z⋆‖ ≤ -log (1 - R ‖∇f z‖ / μ) / R`
  and `≤ 2 ‖∇f z‖ / μ` (a Euclidean analogue of Bach's Proposition 2 (7), which has the constant `4`, local norms and
  also gives the existence of `z⋆`; here `z⋆` is assumed and `μ` is a lower Hessian bound at the current point);
  the intercept as `WithLp 2 (E × ℝ)` with `aᵢ = (xᵢ, 1)`, `Q (w, b) = (w, 0)`: `H ⪰ blockdiag (I, 0)`, an explicit
  lower eigenvalue bound `min (1/2) (D / (2 (K + 1)))`, `H ≻ 0` iff `∑ sᵢ > 0`, invertibility of the Hessian,
  strict convexity, bounded sublevel sets and coercivity if both classes have positive weight, existence and
  uniqueness of the minimiser, no minimiser if one class is missing, and the characterisations
  `exists_isMinOn_logisticObjective_intercept_iff` (both classes, or all weights zero) and
  `existsUnique_isMinOn_logisticObjective_intercept_iff` (both classes); the mean form `f / (C ∑ sᵢ)` minimised by
  scikit-learn and the translation `‖∇f‖ = C ∑ sᵢ ‖∇f̄‖` of its tolerance; Newton's method: local quadratic
  convergence from [NW, Theorem 3.5] (`norm_newtonSeq_logistic_succ_sub_le`, `β = μ⁻¹` for `μ I ⪯ H z⋆`) and damped
  Newton with any `0 < α < 1/2`, `0 < β < 1` (scikit-learn: `α = 2⁻¹¹`, `β = 1/2`): a damped phase of
  `k₀ ≤ (f z₀ - p⋆) / γ` steps, then unit steps and quadratic convergence
  (`IsDampedNewtonRun.exists_quadratic_logistic_intercept`, with `γ` and `c` described in its docstring; the radius
  of the initial sublevel set is not explicit), also in `f̄` for runs on the mean form. scikit-learn is described
  only from its public source and cited as Pedregosa et al. 2011. Witnesses in `verify/NonVacuity.lean`: the toy
  data `x = (0, 1)`, `y = (0, 1)` with `C = 6 log 2` (separable, minimiser `z⋆ = (2 log 2, -log 2)` with sigmoid
  values `1/3`, `2/3`, non-diagonal Hessian `⪰ I / 2`): existence and uniqueness, `∇f z⋆ = 0`, local Newton from
  `‖z₀ - z⋆‖ ≤ 1/20`, the error bound at `z = (2 log 2 + log (21/20), -log 2) ≠ z⋆`, damped Newton runs with
  `α = 2⁻¹¹`, `β = 1/2` from any starting point, for `f` and for the mean form; the one-point missing-class
  counterexample; the iteration bound (9.36) for `x²` with `ε = 1/16` (`k = 4`). Left out: BV's setting with all
  bounds on the sublevel set only (a follow-up, needed for losses without a globally Lipschitz gradient such as
  Poisson regression with the log link); the Newton-decrement form of Bach's local analysis (Proposition 2 (7)–(9),
  in the local Hessian norm) and the Newton methods for generalised self-concordant functions of Sun–Tran-Dinh 2019,
  which measure distances in local norms (the Euclidean error bounds above are proved instead); the further
  acceptance tests of scikit-learn's line search (at the first trial the unit step without the Armijo condition if
  the Armijo term and `max |∇f̄|` at the new point are below `tol`; near machine precision the approximate Armijo
  condition of Hager and Zhang), its cap of 21 trials and its fallback to L-BFGS (failed line search, non-descent
  direction, singular or ill-conditioned Hessian); floating point and the backward error of the symmetric indefinite
  solve (Higham 2002, Chapter 11); statistical properties (Firth 1993, Jeffreys prior). Not done from the review:
  the inline proofs that `x + t (y - x)` lies on `[x, y]` in `ClarkeDeriv.lean`, `Kantorovich.lean` and
  `CubicNewton.lean` are kept (a shared lemma would have to move to a base file; churn for three lines);
  convergence of the iterates `z k → z⋆` is not stated. No finding about the literature. Mathlib has `Real.sigmoid`
  but no logistic loss, logistic regression, self-concordance or Newton method for optimisation, and no damped Newton
  (searched 2026-12-03 for logistic, sigmoid, concordant, Newton, damped Newton, softplus, log-sum-exp, cross
  entropy, backtracking: only pull requests on Newton polygons and the Newton–Maclaurin inequalities). optlib has no
  logistic regression, self-concordance or damped Newton; ReasBook has self-concordance and damped Newton after
  [Nesterov, Chapter 5], but no logistic regression was found (text search of its version branches, 2026-12-26); nothing
  is adapted. Reviewed by
  Claude and by Gemini (Google): no wrong statement. Acted on: the junk value in (9.36) (now
  `log₂ (max 1 (log₂ (ε₀ / ε)))`), the description of the global bounds as a simplification of BV, segment
  hypotheses in the quadratic phase, the damped-phase bound and the mean-form conclusion, the uniqueness
  characterisation, redundant hypotheses `0 ≤ C`, the scikit-learn line search, run existence moved into the
  library, names (`mul_norm_sq_le_neg_inner_of_apply_eq_neg`, `le_of_mul_norm_sq_le_inner_of_lipschitz`,
  `backtrack_eq_self`, `deriv_logisticLoss`), docstrings, and non-degenerate witnesses.

Linear and quadratic programming (Nocedal–Wright):
- [x] R. linear programming: basic feasible solutions and vertices, the fundamental theorem, LP duality and
  complementary slackness, the simplex method with finite termination under Bland's rule [NW, Chapter 13]. Done
  in `BasicFeasible.lean` and `SimplexMethod.lean`, for `A : Matrix m n ℝ` on finite types. `BasicFeasible.lean`:
  linear independence of columns in terms of `A v = 0` (`linearIndepOn_col_iff`); the vertices of
  `{x | 0 ≤ x ∧ A x = b}` are the feasible points with linearly independent support columns, for every `A`
  (`mem_extremePoints_lp_iff`), finitely many (`finite_extremePoints_lp`); Theorem 13.2 (i), (ii) for vertices
  from Carathéodory's theorem for cones (`exists_mem_extremePoints_lp`) and, since M20, from the theorem on concave functions on closed
  convex sets without lines (`exists_mem_extremePoints_isMinOn_lp`); the solutions are an extreme subset (`isExtreme_setOf_isMinOn_lp`, derived from
  `ConcaveOn.isExtreme_setOf_isMinOn` of `ConcaveMinimization.lean`); bases `IsLPBasis A B` (`Finset`, `m`
  linearly independent columns) and `basicPoint A b B` with its characterization (`IsLPBasis.eq_basicPoint`);
  bases exist iff `A.rank = card m` (`IsLPBasis.rank_eq`, `exists_isLPBasis_superset`); under full row rank
  Theorem 13.3 (`mem_extremePoints_lp_iff_exists_isLPBasis`) and Theorem 13.2 (i), (ii)
  (`exists_isLPBasis_nonneg`, `exists_isLPBasis_isMinOn`). NW assume full row rank (13.12) for the whole section,
  and without it no basis exists while vertices may, so the vertex forms are the general statements; `m < n` is not
  assumed. Theorem 13.2 (iii), Theorem 13.1 and complementary slackness were already in `LinearProgramming.lean`
  (`exists_isMinOn_lp`, `exists_lp_strong_duality`, `lp_complementary_slackness`) and are mapped in the docstring.
  `SimplexMethod.lean`: simplex multipliers (13.20), reduced costs (13.21), the edge direction `w` (NW's
  `d = B⁻¹ A_q` is `-w` on `B`) with characterizations (`IsLPBasis.eq_simplexMultiplier`, `IsLPBasis.reducedCost_eq`,
  `IsLPBasis.eq_edgeDir`), `c ⬝ᵥ x = b ⬝ᵥ λ` at every basis (13.5), the slope `(c - yᵀ A) ⬝ᵥ w = s q` (13.24); the
  optimality test with the dual solution `λ` (`IsLPBasis.isMinOn_of_reducedCost_nonneg`, via
  `lp_isMinOn_and_isMaxOn_of_eq`) and the unboundedness test with the feasible ray `x + t w`
  (`IsLPBasis.add_smul_edgeDir_mem`) and dual infeasibility; Procedure 13.1 as the
  predicate `IsSimplexPivot A b c B q p` (any `q` with `s q < 0`, any minimizer `p` of the ratio test) with the
  relation `IsSimplexStep`, and Bland's rule as `IsBlandPivot`, `IsBlandStep` (deterministic:
  `IsBlandPivot.unique`, `IsBlandStep.unique`); one step: the new set is a basis, the
  new basic point is `x + t w` (13.22), feasible, objective `c ⬝ᵥ x + t s q` (13.24), strictly smaller if
  `x p > 0`; existence of (Bland) pivots when neither test applies; Theorem 13.4: no infinite run with any pivot
  rule if every feasible basis is nondegenerate (`not_exists_isSimplexStep_seq`), and every run that cannot be
  continued ends at a basic optimal point if the program is bounded below (`simplex_terminates`), and some run
  from a feasible basis reaches one (`exists_reflTransGen_isSimplexStep`, through the general
  `exists_reflTransGen_of_not_exists_seq` for relations without infinite chains); **Bland's
  theorem** [Bland1977]: no infinite run of Bland steps, for every program (`not_exists_isBlandStep_seq`, the
  classic argument with the largest index entering and leaving during a cycle, after reducing an infinite run to a
  periodic one), so Bland's rule reaches the optimality test or the unboundedness test for its own entering
  index (the least with `s q < 0`) from every feasible basis and stops there (`exists_reflTransGen_isBlandStep`,
  `not_isBlandStep_of_test`, `bland_terminates`); existence of an optimal basis under full row rank
  (`exists_isLPBasis_reducedCost_nonneg`, NW's simplex proof of Theorem 13.2 (iii)); Phase I (13.40), (13.41):
  the artificial basis and its basic point, and Bland's rule on the Phase-I program ends at a solution whose value
  is `0` iff the program is feasible, with `s ≥ 0` there and a feasible point then (`phaseOne`). Not done: NW's postprocessing
  that drives artificial variables out of the final Phase-I basis (with full row rank a feasible basis follows from
  the feasible point by `exists_isLPBasis_nonneg`), the LU updates (Section 13.4), pricing strategies and the
  perturbation and lexicographic rules (Section 13.5; NW do not mention Bland's rule), the dual simplex method and
  presolving (Sections 13.6, 13.7), and a cycling example without an anti-cycling rule (Beale's). Finding (in
  `FINDINGS.md`): errors in the worked numbers of Example 13.1 (the printed multipliers, reduced costs and values
  are those of the objective `-3 x₁ - 2 x₂`; `d` at the second iteration and the printed `s₄ = 7/3` at the third
  are wrong for both objectives, `s₄` is `2/3` for `-3 x₁ - 2 x₂` and `4/3` for the stated `-4 x₁ - 2 x₂`); the
  pivots and points are right, and the stated example is a valid run of Bland's rule. Theorems
  13.2–13.4 are correct as stated under (13.12); NW's nondegeneracy (Definition 13.1) is read for feasible bases.
  Witnesses in `verify/NonVacuity.lean`: Example 13.1 with its stated objective as a run of Bland's rule (both
  pivots, the optimality test, value `-52/3`), the optimal point as a vertex, a proof that the example is
  nondegenerate and `simplex_terminates`, `bland_terminates`, `exists_isLPBasis_isMinOn`,
  `exists_isLPBasis_reducedCost_nonneg`; a degenerate Bland pivot with step length `0` and `bland_terminates` on
  that program; an unbounded program with both forms of the unboundedness test and Bland's rule stopping there.
  Reviews (Claude, Gemini): no critical findings; acted on: the Bland-minimal entering index in the unbounded
  case of `exists_reflTransGen_isBlandStep` and the stop of Bland's rule, `s ≥ 0` in `phaseOne`, the
  uniqueness lemmas, the reaching form of Theorem 13.4, the public generic lemma and the ray lemma for package S,
  docstring fixes, the unbounded and degenerate witnesses, the extreme subset via `ConcaveMinimization.lean`,
  and `IsBlandStep.isSimplexStep` for any `DecidableEq` instance. Declined: merging `mulVec_eq_sum_smul_col`
  with the private `sum_smul_col` of `LinearProgramming.lean` (a different statement, on pairs) or Mathlib's
  `Matrix.mulVec_eq_sum` (stated with `MulOpposite.op`, so a wrapper would remain); `edgeDir` via `Pi.single`
  (needs `DecidableEq n` in the definition and changes every lemma for no gain); a note on NW's errata page
  (it does not list Example 13.1, and `FINDINGS.md` has no such remarks). Mathlib has no linear
  programs, bases or simplex method (its `Linarith` oracle runs a simplex algorithm on rational matrices without
  proofs about it); closed, unmerged pull requests #7386, #9693, #10026, #10159 defined linear programs, and the open
  #42647 defines polytopes in convex spaces (searched 2026-12-03 for linear programming, LinearProgram, basic
  feasible, simplex method, simplex algorithm, Bland, cycling, pivot, extreme point polyhedron, extremePoints,
  vertex polytope, polyhedron). optlib has only Farkas' lemma; ReasBook (v4.30.0) has basic feasible solutions and the
  vertices of `{x | A x ≤ b}` (Conforti–Cornuéjols–Zambelli, *Integer Programming*), but no simplex method was found
  (text search of its version branches, 2026-12-26); nothing is adapted.
- [x] S. quadratic programming: equality-constrained QP and the KKT system, the active-set method for convex QP
  and its finite termination [NW, Chapter 16]. Done in `QuadraticProgramming.lean` and `ActiveSetMethod.lean`, for
  `q = quadraticModel 0 c G` with symmetric `G : H →L[ℝ] H` on a real inner product space, constraints
  `⟪a i, x⟫ = b i` (`i ∈ E : Set ι`) and `⟪a i, x⟫ ≥ b i` (otherwise), working sets `Finset ι`.
  `QuadraticProgramming.lean`: the feasible set (`qpFeasibleSet`, convex) and the KKT conditions (16.37) as
  `IsQPKKTPoint` (multipliers on all indices with complementarity; `isQPKKTPoint_iff_isKKTPoint` relates them to
  `IsKKTPoint`); Theorem 16.4 for positive semidefinite `G` (`IsQPKKTPoint.isMinOn`, via (16.38)) and uniqueness
  for positive definite `G` (`IsQPKKTPoint.eq_of_quadraticModel_le`); necessity for every symmetric `G` without
  LICQ (`IsLocalMinOn.exists_isQPKKTPoint`, through the linear constraint qualification of
  `NonlinearProgramming.lean`) and `isMinOn_qpFeasibleSet_iff`; the duality gap
  `quadraticModel_sub_le_sum_mul` (`q x - q y ≤ ∑ i, λ i (⟪a i, x⟫ - b i)` under stationarity and dual
  feasibility). The subproblem (16.39) as `IsEQPSolution G c a W x p`
  (a global minimizer on `workingNullSpace a W`), characterized by multipliers and positive semidefiniteness on the
  null space (`isEQPSolution_iff`, `isEQPSolution_of_sum_eq`, `isMinOn_quadraticModel_submodule_iff`); `0` solves it
  iff `x` minimizes `q` on the working affine set (`isEQPSolution_zero_iff`); existence and uniqueness in finite
  dimension for linearly independent normals and `G` positive definite on the null space (`exists_isEQPSolution`
  through Lemma 16.1 and Theorem 16.2 of `SQP.lean`, `IsEQPSolution.unique`). Theorem 16.5: `⟪a j, p⟫ ≥ 0` for any
  solution `p` of (16.43), without linear independence (`inner_nonneg_of_isEQPSolution_erase`, (16.46) as
  `inner_self_eq_of_isEQPSolution_erase`), and `⟪a j, p⟫ > 0`, descent and a negative model value for any solution
  under linear independence, without NW's second-order sufficient condition (`inner_pos_of_isEQPSolution_erase`);
  Theorem 16.6 as `IsEQPSolution.strictAntiOn` (`q` strictly decreasing on `x + t p`, `t ∈ [0, 1]`, when `0` does
  not solve (16.39)) and in NW's form `IsEQPSolution.strictAntiOn_of_pos`. The step length (16.41) as
  `IsQPStepLength` with blocking constraints `IsBlockingConstraint` (existence, uniqueness, feasibility of
  `x + α p`, the largest feasible `t ∈ [0, 1]`: `exists_isQPStepLength`, `IsQPStepLength.unique`,
  `IsQPStepLength.add_smul_mem`, `IsQPStepLength.isGreatest`) and Exercise 16.18 (`IsBlockingConstraint.notMem_span`,
  `IsBlockingConstraint.linearIndepOn_insert`). `ActiveSetMethod.lean`: Algorithm 16.3 as the relation
  `IsActiveSetStep` on `H × Finset ι`, built from `IsActiveSetDrop` (at a state where `0` solves (16.39), any
  inequality constraint with a negative multiplier may be dropped) and `IsActiveSetMove` (any solution `p` of (16.39)
  that `0` does not solve, the step length (16.41), a blocking constraint added whenever there is one, as in
  Algorithm 16.3); the invariant `IsActiveSetState` (feasible, `E ⊆ W`, working constraints active, normals linearly
  independent) is preserved (`IsActiveSetStep.isActiveSetState`, `IsActiveSetState.of_reflTransGen`), `q` does not
  increase and decreases strictly on moves with `α > 0`; no infinite run in which every move has `α > 0`, for every
  symmetric `G` (`not_exists_isActiveSetStep_seq`, with the lexicographic potential `(q x, card W)`: no working set
  is dropped from twice and between drops at most `card ι` constraints are added); the stopping test gives a KKT
  point and stops the method (`IsActiveSetState.isQPKKTPoint`, `not_isActiveSetStep_of_nonneg`), and conversely a
  state without a step at which (16.39) is solvable is a KKT point and, for positive semidefinite `G`, a global
  solution (`IsActiveSetState.exists_isQPKKTPoint`, `IsActiveSetState.isMinOn`); finite termination in NW's form
  with the reaching form, for positive definite `G` in finite dimension (`activeSet_terminates`: no infinite run,
  every run that cannot be continued ends at the unique solution, some run reaches it), for a single run along
  which every move has `α > 0` (`activeSet_run_terminates`), and for positive semidefinite `G` when the subproblems
  at reachable states are solvable (`activeSet_terminates_of_exists_isEQPSolution`). NW's
  assumption "`α k > 0` whenever `p k ≠ 0`" stays a hypothesis, on one run or on the reachable states: no clean
  condition on the data was found, and a step with `α = 0` occurs already for the data of Example 16.4 from `x₀ = (0, 1)`,
  `W₀ = {4}`. The test of the method is "`0` solves (16.39)", not "`p k = 0`" (for positive semidefinite `G`
  solutions are not unique). Findings (in `FINDINGS.md`): Theorem 16.5 holds for every solution of (16.43), without
  the second-order sufficient condition (NW use it only for `pᵀ G p > 0`, which follows from linear independence,
  since `0` does not solve (16.43)), strict descent along a solution of (16.39) holds on all of `[0, 1]`, and with
  the test "`0` solves (16.39)" the absence of infinite runs needs neither global (semi)definiteness nor linear
  independence; and a gap: Section 16.5 treats positive semidefinite `G` and assumes `q` bounded on the feasible
  set, but solves (16.39) "since `G` is positive definite", while for `min x` s.t. `x ≥ 0` from `x₀ = 1` (where
  `W₀ = ∅` is forced), and for `min x` s.t. `0 ≤ x ≤ 1` after the drop from the vertex `1`, (16.39) is unbounded
  and Algorithm 16.3 is not defined (`exists_not_isMinOn_of_forall_not_isActiveSetStep`,
  `exists_isActiveSetStep_not_isMinOn`); read charitably, NW assume positive definiteness there, and their
  Section 16.8 remedy for indefinite `G` (a non-ascent direction of negative curvature to the next blocking
  constraint) adapts to zero curvature, so the specification is incomplete, not wrong. Witnesses in `verify/NonVacuity.lean`: the run of
  Example 16.4 from `W₀ = {3, 5}` to `(7/5, 17/10)` with both drops, the blocked move, the stopping test with
  `λ̂₁ = 4/5` and the solution; Theorem 16.5 and the maximal step at `x⁰`; the first steps from the alternative
  starts `W₀ = {3}` (to `(11/5, 1/10)`) and `W₀ = ∅` (to `(4/3, 5/3)`, blocked by constraint 1); a degenerate move
  with `α = 0` from the state `((0, 1), {4})`; the solution as a state with `E = {1}`, with
  `isMinOn_qpFeasibleSet_iff` and `IsLocalMinOn.exists_isQPKKTPoint`; Theorem 16.5 on `ℝ²` with the singular
  `G = diag (1, 0)`, where NW's second-order condition fails; `activeSet_terminates` and `activeSet_run_terminates`
  for `min x² + 2 x` s.t. `x ≥ 0` from `x₀ = 1`. Not done: Theorem 16.3 (inertia of the KKT matrix), the Schur-complement and null-space methods of
  Section 16.2, the projected CG method of Section 16.3, Phase I for QP (the feasibility LP and the big-M problem
  (16.47) of Section 16.5), the zero-curvature step for positive semidefinite `G` (above), the gradient projection
  method (Section 16.7), and anti-cycling rules; interior-point
  methods for QP (Section 16.6) belong to package T. Lemma 16.1 and Theorem 16.2 were already in `SQP.lean` and
  are mapped in the docstring. Mathlib has no quadratic programming, active-set method or KKT theory, and no open
  pull request covers them (searched 2026-12-04 for quadratic programming, quadratic program, active set,
  active-set, QP, working set, KKT, Karush, KKT quadratic, Lagrange multiplier(s), convex quadratic, quadratic
  minimization, positive semidefinite quadratic, Frank-Wolfe theorem, inertia, Sylvester law of inertia; the only
  KKT hit, #39168, is about subgradients of `|·|` and `ℓ¹`). optlib has no quadratic programming (its active set
  appears only in the optimality conditions); ReasBook's Chapter 9 of Sun–Yuan (branch v4.30.0) states the active-set
  algorithm and its termination with `sorry` (complete, partly with changed hypotheses, on `book/optimization-lean432`);
  nothing is adapted.
  Reviews (Claude, Gemini): statements, definitions, the termination proof and all numbers of Example 16.4
  confirmed. Acted on: the move relation now adds a blocking constraint whenever there is one, as in Algorithm
  16.3 (the earlier option to keep `W` at `α = 1` let `hpos` fail on runs where Algorithm 16.3 has no zero step);
  the per-run form `activeSet_run_terminates`; the reaching conjuncts include the state (and uniqueness for
  positive definite `G`); the rename `activeSet_terminates_of_exists_isEQPSolution` with its limits for `G = 0`;
  the stronger gap witness (no solution of (16.39), `W = ∅` forced) and the vertex witness
  `exists_isActiveSetStep_not_isMinOn`; the FINDINGS entries (charitable reading with NW, Section 16.8; the
  assumption `α k > 0`; the test "`0` solves (16.39)" and what "only symmetric `G`" means; Theorem 16.6 reframed
  around descent on all of `[0, 1]`); the duality-gap lemma `quadraticModel_sub_le_sum_mul` (Theorem 16.4 now
  follows from it); witnesses for the failing second-order condition, a nonempty `E` and the necessity of the KKT
  conditions; docstrings, citations, golfs and the rename `IsActiveSetMove.not_isActiveSetMove_of_eq_one`; Section
  16.6 added to item T. Declined: dropping `hGs` from `not_isEQPSolution_zero_erase` (symmetry is a standing
  hypothesis, and the proof goes through `isEQPSolution_iff`); dropping linear independence from
  `exists_isEQPSolution` (true, but the KKT-matrix proof needs it; said in the docstring); deriving
  `isMinOn_univ_quadraticModel_iff` of `TrustRegion.lean` from `isMinOn_quadraticModel_submodule_iff` (different
  shape, `B p = -g`, and `TrustRegion.lean` comes first in the import order) and sharing a lemma between
  `workingNullSpace` and `SQP.lean`'s `nullSpaceProj` (a projection onto the null space of all constraints, not of
  a working subset; no common lemma would shorten either); formalizing the zero-curvature step (listed above).
- [x] T. interior-point methods for linear programming: the central path, primal–dual path-following methods and
  their polynomial complexity [NW, Chapter 14]; interior-point methods for convex QP [NW, Section 16.6] (the duality
  gap lemma `quadraticModel_sub_le_sum_mul` of `QuadraticProgramming.lean` is there for it); then barrier methods
  for nonlinear programs [NW, Chapter 19]
  - T1 done in `InteriorPointLP.lean` (LP, [NW, Sections 14.1, 14.3]), in the matrix form of `LinearProgramming.lean`:
    triples `LPTriple m n = (n → ℝ) × (m → ℝ) × (n → ℝ)` with dual feasibility `λ ᵥ* A + s = c`, the duality measure
    `dualityMeasure x s = xᵀ s / n` (14.6), the feasible and strictly feasible sets `lpPrimalDualSet`,
    `lpStrictPrimalDualSet` (14.12), the neighborhoods `lpTwoNormNbhd` (N₂(θ), 14.17) and `lpWideNbhd` (N₋∞(γ),
    14.18). Basics: the gap `c ⬝ᵥ x - b ⬝ᵥ λ = xᵀ s = n μ` and the bounds on the primal and dual suboptimality
    (`lp_gap_eq_card_mul_dualityMeasure`, `lp_le_add_card_mul_dualityMeasure`,
    `lp_isMinOn_and_isMaxOn_of_dualityMeasure_eq_zero`). The step equations (14.16) with zero residuals as
    `IsPrimalDualDirection A σ p d`: `Δxᵀ Δs = 0` (14.23), feasibility of `p + α d`, `μ(α) = (1 - α (1 - σ)) μ`;
    solvability at every triple with `x, s > 0` for every `A`, uniqueness in `(Δx, Δs)` for every `A` and in `Δλ`
    under full row rank (`A.rank = card m`); nonsingularity of (14.10) iff full row rank (`existsUnique_lpNewton`,
    `existsUnique_lpNewton_iff`, Exercise 14.8). Lemma 14.1 (`sqrt_sum_mul_sq_le`), Lemma 14.2 (and a sharper form
    with `1 - 2σ + σ²/γ`), stated for vectors with `uᵀ v ≥ 0` (`sqrt_sum_mul_sq_le_of_forall_le_mul`, for T2) with the
    LP forms as corollaries. Algorithm 14.2 as two step relations: `IsLongStep` (any `σ ∈ [σmin, σmax]`, any solution
    of (14.16), any `α ∈ [ᾱ, 1]` with ᾱ NW's bound (14.27) that keeps the triple in N₋∞(γ)) and the literal rule
    `IsLongStepMax` (the largest `α ∈ [0, 1]`), whose steps exist (`exists_isLongStepMax`, `exists_seq_isLongStepMax`)
    and are `IsLongStep` steps; (14.26) with the strict positivity NW leave to the reader (`add_smul_mem_lpWideNbhd`);
    `σmin > 0` is needed for the largest step to exist (witness with `σ = 0`). Theorem 14.3
    (`IsLongStep.dualityMeasure_le`, `IsLongStepMax.dualityMeasure_le`, NW's `δ` as `longStepDelta`, for `γ ∈ [0, 1]`,
    `σmax ≤ 1`), `μ k ≤ (1 - δ/n)ᵏ μ 0`, Theorem 14.4 (`longStep_dualityMeasure_le`, `longStepMax_dualityMeasure_le`,
    `k ≥ (n / δ) log (1/ε)` for `γ ∈ (0, 1)`, `0 < σmin ≤ σmax < 1`), runs of NW's rule are runs of `IsLongStep`
    (`longStepMax_isLongStep`), `μ k → 0`, the gap and the primal and dual suboptimality at most `n μ 0 (1 - δ/n)ᵏ`
    (`longStep_value_le`). Limit points: `(x k, s k)` stays in a box (`longStep_mem_Icc`, from `(x - x̂)ᵀ (s - ŝ) = 0`
    with the strictly feasible `p 0`, `mul_add_mul_le_of_mem_lpPrimalDualSet`), so it has cluster points
    (`longStep_exists_mapClusterPt`), and each gives a primal solution and a dual solution
    (`longStep_isMinOn_of_mapClusterPt_fst_snd`), for every `A`; under full row rank the triples have cluster points
    (`longStep_exists_mapClusterPt_of_rank_eq`) and each is a primal–dual solution
    (`longStep_isMinOn_of_mapClusterPt`); without it `λ k` can drift along the null space of `Aᵀ`. The central path
    `IsCentralPathPoint` (14.13): exists for `τ > 0` iff `F°` is nonempty (`exists_isCentralPathPoint_iff`, by
    minimizing the log barrier `lpBarrier` (14.14) on a compact slice), unique in `(x, s)`, and unique under full row
    rank (`existsUnique_isCentralPathPoint_iff`, NW's "defined uniquely iff `F°` is nonempty"); equivalent to the
    barrier problem (`isMinOn_lpBarrier_iff`), whose minimizer is unique (`eq_of_isMinOn_lpBarrier`); Exercises 14.2
    and 14.5. The short-step method `IsShortStep` (unit steps in N₂(θ)): steps stay in N₂(θ) under `2^(-3/2) (θ² + n
    (1 - σ)²) ≤ σ θ (1 - θ)`, `μ k = σᵏ μ 0`, and with `θ = 2/5`, `σ = 1 - 2/(5 √n)` the bound `μ k ≤ ε μ 0` for `k ≥
    (5 √n / 2) log (1/ε)` (`shortStep_dualityMeasure_le`; NW state the order `√n log 1/ε` without proof, the proof
    here is from Lemma 14.1). NW's statements were checked: Lemmas 14.1, 14.2, (14.26), (14.27), `δ` of Theorem 14.3
    and Theorem 14.4 are correct as stated. Full row rank is used only for the uniqueness of `λ` and the
    nonsingularity of (14.10); NW remark after (14.1) that dependent rows can be removed beforehand, which changes
    none of the statements in `(x, s)`, so this is not recorded in `FINDINGS.md`. Witnesses in
    `verify/NonVacuity.lean` on `min x₁ + 2 x₂` s.t. `x₁ + x₂ = 1`: the central point `((2/3, 1/3), 0, (1, 2))`, an
    explicit step of Algorithm 14.2 (`σ = 1/2`, direction checked, unit step maximal) with Theorem 14.3 and Lemma
    14.2, a step with `γ = 3/4`, `σ = 1/4` where the neighborhood binds at the largest step `5/6`, Theorem 14.4 for
    NW's rule on a run with `σ ∈ [1/4, 3/4]` and its cluster points (in `(x, s)` and, by full row rank, of the
    triples), the failure of the largest step for `σ = 0`, the short-step run, the central path under full row rank,
    and an optimal triple with `μ = 0`. Not done: Mehrotra's predictor–corrector (Algorithm 14.3, no convergence
    theorem in NW), infeasible methods and starting points, the practical details of Section 14.2 (step lengths,
    normal equations and other linear algebra), the Mizuno–Todd–Ye predictor–corrector and potential-reduction methods
    (14.46). Mathlib has no interior-point methods, central paths or barrier methods, and no open pull request covers
    them (searched 2026-12-04 for interior point, interior-point, central path, barrier, barrier method, log barrier,
    logarithmic barrier, path following, duality gap, primal-dual, centering, linear programming; closed LP pull
    requests only). optlib has none; ReasBook (branch v4.30.0) has self-concordant barriers (Nesterov, Chapter 5) and,
    from Sun–Yuan, Section 9.7, the central path for injective `Aᵀ` by the same barrier argument and the framework of
    their Algorithm 9.7.1 without convergence theorems; nothing is adapted. Reviews (Claude, Gemini): no wrong
    statement, all constants confirmed. Acted on: cluster points (the old theorem on triples was vacuous without full
    row rank; now boundedness, existence and optimality of cluster points of `(x k, s k)` for every `A`, and existence
    for triples under full row rank); the FINDINGS entry on full row rank removed (NW's preprocessing remark; kept as
    an implementation note); Theorems 14.3, 14.4 and the run lemma for NW's rule; the remark that `σmin > 0` is needed
    for the largest step, with a witness; `[Nonempty n]` dropped from `shortStep_dualityMeasure_le`; citations
    (Exercise 14.8, (14.6), Theorem 14.3); Lemma 14.2 for vectors with `uᵀ v ≥ 0` and the public helpers
    `eq_zero_of_mul_add_mul_eq_zero` (for `uᵀ v ≥ 0`), `pos_of_forall_mul_pos`, `min_le_mul_one_sub`, `sub_mul_log_ge`
    for T2 and T3; uniqueness of the barrier minimizer, `existsUnique_isCentralPathPoint_iff`, Exercise 14.2 (i); a
    binding-step witness and a non-singleton `σ` interval; shared helpers for the coordinate bound, `1 - δ / n ≥ 0`,
    the iteration count `(1 - q)ᵏ ≤ ε` and the orthogonality of null space and row space, and a shorter
    `vecMul_injective_of_rank_eq`. Declined: nothing.
  - T2 done in `InteriorPointQP.lean` (convex QP, [NW, Section 16.6]), in the matrix form of T1 (`G : Matrix n n ℝ`
    positive semidefinite, `A : Matrix m n ℝ`, constraints `A x ≥ b`) rather than the inner-product form of
    `QuadraticProgramming.lean`: the gap identity and the KKT facts are short in matrix form, so no bridge to package
    S. Triples `QPTriple m n = (n → ℝ) × (m → ℝ) × (m → ℝ)` (`x`, slack `y`, multiplier `λ`), residuals
    `qpDualResidual`, `qpPrimalResidual` (16.59), `qpPrimalDualSet`, `qpStrictPrimalDualSet`, `qpWideNbhd` (N₋∞(γ)
    with `μ = yᵀ λ / m`, (16.56), as T1's `dualityMeasure`). KKT and gap: (16.55) characterizes the solutions for
    PSD `G` (`qp_isMinOn_iff`; necessity for local minimizers and symmetric `G` by a first-order condition and Farkas,
    `IsLocalMinOn.exists_qp_kkt`); the Wolfe dual `qpWolfeDual`, the gap `q x - W(x, λ) = yᵀ λ = m μ`
    (`qp_gap_eq_card_mul_dualityMeasure`), `m μ`-optimality of `x` and of `(x, λ)` for the Wolfe dual
    (`qp_le_add_card_mul_dualityMeasure`), optimality at `μ = 0`. Newton system (16.58) as `IsQPDirection G A r_d r_p
    σ p d` with the residuals as data; the step (16.64) `qpStep p d αp αd`; the residual relations (16.65)
    (`qpResidual_qpStep_eq`, and linear decrease for equal steps); `μ(α) = (1 - α (1 - σ)) μ + α² Δyᵀ Δλ / m` and
    `Δyᵀ Δλ = Δxᵀ G Δx ≥ 0` in the feasible case. Solvability for `y, λ > 0` through `G + Aᵀ Y⁻¹ Λ A` (16.62): solvable
    iff the first right-hand side is orthogonal to `ker G ∩ ker A` (`exists_qpNewton_iff`), uniquely for all
    right-hand sides iff `ker G ∩ ker A = 0` (`existsUnique_qpNewton_iff`); `(Δy, Δλ)`, `G Δx`, `A Δx` always unique
    (`qpNewton_unique`); the feasible system is always solvable, the infeasible one iff `c ⊥ ker G ∩ ker A`.
    Long-step method (the library's own adaptation of [NW, Theorems 14.3, 14.4]; no source states it with constants):
    `|Δyᵢ Δλᵢ| ≤ 2^(-3/2) (1 + 1/γ) m μ` from T1's vector Lemma 14.2 and `Δyᵀ Δλ / m ≤ (1 + 1/γ) μ / 4`
    (`dualityMeasure_le_of_forall_le_mul`); steps `α ≤ longStepBound γ σ (m + 1)` stay in N₋∞(γ)
    (`add_smul_mem_qpWideNbhd`), steps `α ≤ 2γ(1 - σ)/(1 + γ)` give `μ(α) ≤ (1 - α (1 - σ)/2) μ`
    (`dualityMeasure_add_smul_le`), and `ᾱ = qpLongStepBound γ σ m = 2√2 γ (1 - γ)/(1 + γ) · σ (1 - σ)/(m + 1)`
    satisfies both. Step relations `IsQPLongStep` (any `α ∈ [0, 1]` in N₋∞(γ) with `μ(α) ≤ (1 - ᾱ (1 - σ)/2) μ`),
    `IsQPLongStepMax` (the largest `α` in N₋∞(γ) with `μ(α) ≤ (1 - α (1 - σ)/2) μ`) and `IsQPLongStepMin` (the `α`
    minimizing `μ(α)` in N₋∞(γ)); both rules exist (`exists_seq_isQPLongStepMax`, `exists_seq_isQPLongStepMin`) and
    are instances (`qpLongStepMax_isQPLongStep`, `qpLongStepMin_isQPLongStep`). `μ⁺ ≤ (1 - δ'/m) μ` with `δ' = qpLongStepDelta = 2√2 γ (1 - γ)/(1 + γ) · σmin (1 -
    σmax)²/4` (independent of `m`), `k ≥ (m/δ') log (1/ε)` gives `μ k ≤ ε μ 0` (`qpLongStep_dualityMeasure_le`,
    `qpLongStepMax_dualityMeasure_le`), `μ k → 0`, gap and primal/Wolfe-dual suboptimality (`qpLongStep_value_le`).
    NW give no step rule for QP ((16.60): `α` "is chosen to retain `(y⁺, λ⁺) > 0` and possibly to satisfy various other
    conditions"); the rule (14.20) of Algorithm 14.2, transferred literally (largest `α` with the triple in N₋∞(γ)),
    can increase `μ` (`exists_qpWideNbhd_dualityMeasure_lt`: `G = A = 1`, `b = c = 0` on `ℝ²`, `γ = 1/10`, `σ = 3/4`, `μ` from `17/8`
    to `87737/32768`), unlike in LP where `μ(α)` is affine. Limit points: `(y k, λ k)` lies in a box
    (`qpLongStep_mem_Icc`, from `(y - ŷ)ᵀ (λ - λ̂) = (x - x̂)ᵀ G (x - x̂) ≥ 0`), its cluster points come with an `x⋆`
    solving the QP and the Wolfe dual (`qpLongStep_isMinOn_of_mapClusterPt_snd`, via the closed range of `x ↦ (A x,
    G x)`); `x k` need not be bounded, but if `ker G ∩ ker A = 0` the triples have cluster points
    (`qpLongStep_exists_mapClusterPt_of_ker`) and each is a solution (`qpLongStep_isMinOn_of_mapClusterPt`).
    Fraction to the boundary (16.66): `fractionToBoundarySet`, the largest step exists for `τ > 0`, `y > 0`
    (`exists_isGreatest_fractionToBoundarySet`), the allowed steps form `(0, α_τ]`, and `y⁺, λ⁺ ≥ (1 - τ)(y, λ) > 0`
    also with `min αp αd` (`qpStep_pos_of_mem_fractionToBoundarySet`). Central path `IsQPCentralPathPoint` ((16.57)
    with `σμ = τ`): unique in `(y, λ)`, `G x`, `A x` (`snd_eq_and_mulVec_eq`), unique under `ker G ∩ ker A = 0`
    (`IsQPCentralPathPoint.eq`), minimizes the barrier `qpBarrier` (`isMinOn_qpBarrier`), and N₋∞(1) is the central
    path (`mem_qpWideNbhd_one_iff`); it exists for every `τ > 0` iff `F°` is nonempty (`exists_isQPCentralPathPoint_iff`,
    `existsUnique_isQPCentralPathPoint_iff`, by minimizing the primal–dual potential `qpPotential` over the pairs of
    strictly feasible triples), and the barrier problem is equivalent to it (`exists_isMinOn_qpBarrier`,
    `isMinOn_qpBarrier_iff`). T1 gained the public `sum_sq_div_mul_le` (the sum in its sharper Lemma 14.2)
    and made `abs_le_sqrt_sum_sq`, `one_sub_div_card_nonneg`, `one_sub_pow_le` public. Witnesses in
    `verify/NonVacuity.lean` on `min ½ x₁² + x₂` s.t. `x ≥ 0` with the singular `G = diag (1, 0)`: a step from the
    central point `((1, 1), (1, 1), (1, 1))` with `Δyᵀ Δλ = 1/16 > 0` and `μ(α) = 1 - α/2 + α²/32`, an
    `IsQPLongStepMax`/`IsQPLongStep` step with `γ = σ = 1/2`, the complexity bound and a solving cluster point on a run
    with `σ ∈ [1/4, 3/4]`, `r_d = (-1/4, 0) ≠ 0` after the step with `αp = 1`, `αd = 0`, the fraction-to-the-boundary
    rule, the unique central point and the KKT form at the solution `x = 0`. Not done: the short-step method in N₂(θ) and equality constraints (optional in the brief), infeasible methods,
    Algorithm 16.4 (no theorem in NW), the starting-point heuristic and the step choice by minimizing the optimality
    measure. NW's optimality measure after (16.66) writes `(y⁺)ᵀ z⁺`, probably a misprint for `(y⁺)ᵀ λ⁺`. Mathlib has
    no interior-point methods, central paths, barrier methods or quadratic programs, and no open pull request covers
    them (searched 2026-12-04 for interior point, interior-point, quadratic program, quadratic programming, central
    path, barrier, complementarity, Wolfe dual, linear complementarity, path following, duality gap, positive
    semidefinite quadratic; only the unrelated #46209 and #39168). optlib has no interior-point methods; ReasBook's
    (Sun–Yuan, Section 9.7) are for LP, with a definition of the framework for convex QP (Exercise 9.16); nothing is
    adapted. Not a FINDINGS entry (NW state no theorem in Section 16.6).
    Reviews (Claude, Gemini): no wrong statement; constants re-derived and the counterexample confirmed exactly; both
    agree on no FINDINGS entry. Acted on: existence of the central path (route of the Claude review, via the
    primal–dual potential; the old docstring's claim that a Cauchy–Schwarz bound is needed is gone) with the iff, unique
    existence, the barrier problem and its first-order condition (`isQPCentralPathPoint_of_isMinOn_qpBarrier`); the
    step relation `IsQPLongStep` now measures the decrease at the guaranteed step `ᾱ`, so that both rules are instances,
    with the new rule `IsQPLongStepMin` and the remark that the decrease condition of `IsQPLongStepMax` is
    `α ≤ (1 - σ) μ / (2 μ_d)` and reduces to (14.20) for `G = 0`; the docstring of `IsQPLongStep.dualityMeasure_le`
    says where the content lies; wording ("transferred literally", no QP step rule in NW); weaker hypotheses
    (`dualityMeasure_add_smul_le` without PSD and for any residuals, `IsQPDirection.dualityMeasure_le` for any
    residuals, the sharp `dualityMeasure_le_of_forall_le_mul'`, `qpLongStepDelta_le_one` for
    `σmin, σmax ∈ [0, 1]` without `σmin ≤ σmax`), `qpWideNbhd_anti`; witnesses for `ker G ∩ ker A ≠ 0` (cluster points of
    `(y, λ)`, the failing Newton system with residuals), a binding `IsQPLongStepMax` step at `α = 512/2089`, a binding
    fraction-to-the-boundary step, `qpLongStep_value_le`, `existsUnique_qpNewton_iff` and both directions of the KKT
    form; citations (`qpWolfeDual` as (12.95), the feasible Newton system for `Δyᵀ Δλ = Δxᵀ G Δx`, symmetry needed for
    the Wolfe identity and not the gap identity, the unboundedness remark marked as not formalized); shared helpers in
    `InteriorPointLP.lean` (`sqrt_two_le_two` public, `dualityMeasure_eq_of_forall_mul_eq`,
    `mul_eq_dualityMeasure_of_forall_le`, `mul_mul_log_sub_log_le`, the run helper `exists_seq_of_forall_exists`, used
    by T1 and T2), `isClosed_setOf_exists_mem_qpPrimalDualSet` factored out, the PSD helpers renamed to
    `Matrix.PosSemidef.dotProduct_mulVec_self_nonneg` and `Matrix.PosSemidef.mulVec_eq_zero_iff` (Mathlib has only
    the `star` forms), proof simplifications, and the lower bound `mem_fractionToBoundarySet` and
    `one_mem_fractionToBoundarySet` for T3. Declined: the better `δ'` from `ᾱ = min (longStepBound γ σ (m + 1))
    (2γ (1 - σ)/(1 + γ))` (about 11 times larger; it would change the closed form of `qpLongStepBound` and every bound
    lemma, for a constant only); a bridge from `IsLocalMinOn.exists_qp_kkt` to package S's
    `IsLocalMinOn.exists_isQPKKTPoint` (inner-product form with `G : H →L[ℝ] H` and constraint vectors; the transfer
    through `EuclideanSpace` and `Matrix.toEuclideanLin` would be longer than the direct Farkas proof; for the docking
    list); shared lemmas for the vector-level `μ(α)` identity (the LP version has `Δxᵀ Δs = 0` built in, the QP one the
    quadratic term), for the box bound from `0 ≤ (y - ŷ)ᵀ (λ - λ̂)` (LP has the identity `= 0` with different
    variables) and a generic closedness argument for the largest step (the sets differ: the QP one needs `μ_d ≥ 0` and
    the decrease condition), since none would shorten both files.
  - T3 done in `InteriorPointNLP.lean` and `BarrierMethods.lean` (NLP, [NW, Chapter 19] and
    [Nesterov, Section 1.3.3]), in the setting of `NonlinearProgramming.lean` (`E`, `f`, `c` on a Hilbert space; one
    multiplier vector `λ`, one slack vector `s` whose entries for `i ∈ E` are unused; the error function (19.10) is the
    maximum of the norms of the three residual blocks, sup norms on `ι → ℝ`). Theorem 19.1 for iterates obtained by any
    means with equality constraints (Exercise 19.2 (a)–(c)), along a filter: feasibility of limit points and
    convergence of the slacks (`mem_feasibleSet_of_ipError_le`), cluster points of the multipliers are KKT
    multipliers without a CQ (`isKKTPoint_of_mapClusterPt_of_ipError_le`), LICQ with converging multipliers
    (`LICQAt.exists_isKKTPoint_of_ipError_le`), MFCQ with bounded multipliers
    (`MFCQAt.exists_eventually_norm_le_of_ipError_le`, `MFCQAt.exists_isKKTPoint_of_ipError_le`), and the
    cluster-point form (`exists_isKKTPoint_of_mapClusterPt_of_ipError_le`); constraints and gradients continuous at
    `x̂` only. Algorithm 19.1 as a step relation: `IsIPDirection` (19.6) with the matrix `W` as data and NW's
    `lagrangianHessian`, `ipStep` (19.8), `IsIPStep` with T2's `fractionToBoundarySet` (19.9), `IPInnerStopTest`,
    `IsBasicIPStep` on states `(v, μ)`; facts `IsIPStep.pos`, `exists_isIPStep`, `IsIPDirection.linearization`,
    `neg_div_add_eq_zero_iff` ((19.5b)·S = (19.2b)), `ipError_zero_eq_zero_iff` (Exercise 19.1 (a), (b)), and for runs
    `basicIP_pos`, `basicIP_frequently_innerStopTest`, `basicIP_exists_isKKTPoint` (Theorem 19.1 for the cluster points
    of the outer iterates). `exists_basicIP_mapClusterPt_notMem_feasibleSet`: a run on `ℝ²` (`min 0` s.t.
    `x₀ + x₁² = 0`, exact Hessian `0`, singular but solvable (19.6)) whose inner iterates have the infeasible limit
    point `(1, 0)`, so Theorem 19.1 holds only for the outer iterates (which the proof and Exercise 19.2 (b) use).
    Example 19.2: `waechterBiegler_step`, `waechterBiegler_lt_neg_one` (any linearized steps),
    `IsIPStep.waechterBiegler`, `basicIP_waechterBiegler` (every run from `x < 0`, `x² - s₁ - 1 ≥ 0` stays at `x < -1`,
    never feasible, error `> 3/2`, `μ ↛ 0`), and `waechterBiegler_feasible_mem_region` (the region (19.54) as written
    contains the right branch and the feasible point `(2, 3, 3/2)`; a docstring remark, not a finding). Primal barrier
    (Section 19.6):
    `strictFeasibleSet`, `logBarrier` (19.44), `hasGradientAt_logBarrier`/`gradient_logBarrier` (19.46),
    `gradient_logBarrier_eq_zero_iff` ((19.47), (19.50)), `ipError_logBarrier`, Framework 19.5 under LICQ and MFCQ
    (`exists_isKKTPoint_of_norm_gradient_logBarrier_le`), the convex gap bound
    `le_add_card_mul_add_norm_gradient_logBarrier` and its corollaries for `∇P = 0` and for barrier minimizers
    ([BV, Section 11.2.2], `m / t`, checked against the book), existence of barrier minimizers on a compact feasible set
    with a strictly feasible point (`exists_isMinOn_logBarrier`). Nesterov's Theorem 1.3.4 is false as stated
    (`not_tendsto_iInf_nesterovBarrier`: `f₀ = -x`, `f₁ = x (x + 1) (x - 1)²`, feasible set `[-1, 0] ∪ {1}`,
    `Ψ*_k → 0 ≠ f* = -1`); corrected forms `tendsto_iInf_add_div` (limit `inf_{F₀} f₀`, no topology),
    `tendsto_iInf_add_div_of_subset_closure` (`= f*` if `F ⊆ closure F₀`), `isMinOn_of_mapClusterPt_barrier`
    (cluster points of global barrier minimizers are solutions). Nesterov's Theorem 1.3.3 (`tendsto_penaltyMethod`,
    proof correct; any proper metric space, `t k → ∞` not necessarily increasing, the sublevel set bounded within `Q`).
    FINDINGS: Nesterov 1.3.4 (false as stated), Theorem 19.1 for all iterates (gaps and slips), the MFCQ and weak
    smoothness version of Theorem 19.1 (weaker hypotheses). Witnesses in `verify/NonVacuity.lean` on `min x` s.t.
    `x ≥ 0` (central path `x = s = μ`, `z = 1`; an `IsIPStep` with `W = 0`, `τ = 9/10` and unit steps; a run of
    Algorithm 19.1 with `σ = 1/2`; the barrier `x - μ log x` with minimizer `μ`, Framework 19.5, the gap bound, sharp at
    `0`), on `[0, 1]` (existence), a Wächter–Biegler run built with `exists_seq_of_forall_exists` and matrices for which
    `pₓ = 1` solves (19.6), the barrier `1 / x` on `(0, ∞)` (Theorem 1.3.4 corrected, cluster points) and the penalty
    `(x - 1)²` for `min x²` s.t. `x = 1` (Theorem 1.3.3). Not done: the trust-region method of Section 19.5
    (Algorithm 19.4) and Theorem 19.2 (proved in NW's reference, not in NW); the superlinear rate of Section 19.8 (no
    theorem in NW); the linear algebra (19.12)–(19.17), the inertia correction (19.24), (19.25) and Algorithm B.1; the
    barrier-update heuristics (19.19)–(19.22); quasi-Newton variants and filters; the adaptive variant of Algorithm
    19.1 (only the `μ` rule differs); NW's claim that the limit points `(-β, 0, 0)` of Example 19.2 are not stationary
    for a feasibility measure; the optional item 5 (nonsingularity of (19.6) under LICQ, strict complementarity and
    second-order sufficiency, the local central path by the implicit function theorem, descent of the merit function
    (19.26)), left for a later package because items 1–4 took the time; whether Theorem 19.1 fails for all iterates
    also when every primal–dual matrix is nonsingular; self-concordant barriers (M18). Mathlib (master, 2026-12-04) has
    no interior-point, barrier or penalty methods, central paths or constraint qualifications, and no open pull request
    covers them (searched for barrier, interior point, central path, Mangasarian, constraint qualification, KKT,
    penalty function, log barrier; only the unrelated #46209 and #39168). optlib has none; ReasBook formalizes
    Nesterov's Theorems 1.3.3 and 1.3.4 (its Theorems 1.10.22, 1.10.23, the latter with the optimal value on `F₀`) and
    Sun–Yuan's interior-point penalty functions (its Section 10.3) in its own framework; nothing is adapted.
    Review (Claude): no wrong statement. Acted on: the MFCQ entry in `FINDINGS.md` now says that the result is known
    (sequential optimality conditions, `AndreaniMartinezSvaiter2010`, `AndreaniHaeserMartinez2011`, `Gauvin1977`,
    checked at Crossref) and records only that NW assume LICQ and C¹; why one solution of a singular but consistent
    (19.6) is a legitimate run ("Solve (19.6)"; NW, Section 19.3, on singularity), also in the Main statements; the
    counterexample `not_tendsto_iInf_nesterovBarrier` now states `¬ Tendsto … (𝓝 (-1))` and the attainment of the
    auxiliary minima; the docs say that (1.3.11) asks for `x̄ ∈ ℝⁿ`, not `x̄ ∈ Q` (so `F₀` may be empty), that
    Nesterov's `F` excludes `Q`, and that `tendsto_iInf_add_div` assumes `f₀` bounded below on `F₀`; the density
    condition in the convex case (`inter_subset_closure_inter_interior`); `IsIPDirection` fixes the slack directions
    of the equality indices (`slack`); the `IsBasicIPStep` docstring on the duplicate state at the `μ` update (limit
    points unaffected); the two barrier conventions (NW's `μ`, Nesterov's `1 / t`); NW's "(19.8)" for the
    fraction-to-the-boundary rule in Example 19.2; the Mathlib search hits made consistent. Declined: the Hessian of
    the barrier (19.51) and weakening `ConvexOn ℝ univ` and global continuity to convex domains (to be decided with
    the self-concordance package of M18); the other proof simplifications.
    Review (Gemini, of the state before the Claude fixes): no wrong statement. Acted on: the inner-product form of the
    convex gap bound `add_inner_gradient_logBarrier_le` (for the local norms of M18), from which the norm form follows;
    the docstring on Framework 19.5 (NW state no theorem there; the library's hypotheses compared with Theorem 19.1);
    (19.51), (19.52) named correctly in "Left out"; the smoothness clause dropped from the MFCQ entry in `FINDINGS.md`
    (with the total `gradient` it is partly formal; the docstrings state the hypotheses); (19.54) has `s₁ ≥ 0`;
    singular verbs for Nesterov; a shorter proof of `inf_{(-1, 0)} (-x) = 0` through `iInf_eq_iInf_of_subset_closure`.
    The indexing remark on `IsBasicIPStep` and the attained auxiliary minima were already done. Declined: a
    `MapClusterPt` wrapper for Framework 19.5 (the filter parameter covers cluster points); the convex-domain
    weakenings, as above; shortening `hE` in `ipError_zero_eq_zero_iff`.

Interval methods and qualification conditions:
- [x] U. interval linear systems: Oettli–Prager, Beeck, M- and H-matrices, interval Gauss elimination (Neumaier,
  Chapters 3, 4)
  - U1 done in `IntervalLinearSystems.lean` and `MMatrices.lean` ([Neumaier, Chapter 3]). Interval matrices are
    `Matrix m n (NonemptyInterval ℝ)` (definitionally the functions of `HansenSengupta.lean`) with the set `matrixBox
    M`, entrywise `mid`, `rad`, `mag`; matrix inequalities as `∀ i k`, vectors with the `Pi` order and `|·|`, `u > 0`
    as `∀ i, 0 < u i`. Section 3.1 as far as used: `mulVec` (interval matrix times interval vector), `matMul`,
    inclusion and monotonicity, exactness for real vectors (`box_mulVec_pure`: the box of `M x` is `{A x | A ∈ M}`;
    `mid_mulVec_pure`, `rad_mulVec_pure`, Proposition 3.1.12), midpoint/radius calculus, and `mid`/`rad` of products
    with thin matrices (for preconditioning in U2). Section 3.4: `solutionSet M b` for rectangular `M`, Beeck 3.4.3
    (`mem_solutionSet_iff_inter_nonempty`, `mem_solutionSet_iff_zero_mem`), Oettli–Prager 3.4.4
    (`mem_solutionSet_iff_abs_sub_le`), closedness, the polyhedron in each closed orthant
    (`solutionSet_inter_orthant`, `convex_solutionSet_inter_orthant`; not stated by Neumaier, a corollary of
    Oettli–Prager), the butterfly of Example 3.4.1 (`solutionSet_butterfly`, `not_convex_solutionSet_butterfly`),
    `IsRegular` with Corollary 3.4.5 (`isRegular_iff_zero_mem_mulVec`, `isRegular_iff_abs_mulVec_le`), compactness of
    the solution set of a regular (also rectangular) `M`, `boxHull` and `hull M b h` (= `Mᴴ b`) with attained
    endpoints, minimality and monotonicity (`hull_mono`). Section 3.6: real Z- and M-matrices (`IsZMatrix`,
    `IsMMatrix`: `A u > 0` for some `u > 0`), the minimum principle, Proposition 3.6.3 (i), (ii) and (iii) in
    `u`-form (`IsMMatrix.sub_iff`), Corollary 3.6.4 (`IsZMatrix.isMMatrix_iff_inv_nonneg`,
    `isMMatrix_iff_forall_eq_zero`, (iii) ⇒ (i) by a theorem of the alternative `exists_nonneg_vecMul_pos` and a
    perturbation lemma instead of Perron–Frobenius), interval M-matrices (`IntervalArith.IsMMatrix` by endpoints,
    equivalent to Neumaier's definition and to all members being M-matrices; Theorem 3.6.5 with `(sup M)⁻¹ ≤ A⁻¹ ≤
    (inf M)⁻¹`), inverse positive matrices with Kuttler's 3.6.6 (`isInversePositive_iff`), Theorem 3.6.7 (`signMatrix
    M x` = `A(x)`; existence of the least and greatest solutions by the sign-pattern iteration, `exists_isLeast`,
    `exists_isGreatest`, `fst_hull`, `snd_hull`, and the cases (5) for `b ≥ 0`, `0 ∈ b`, `b ≤ 0`). Section 3.7:
    `comparison M` (`⟨M⟩`), Proposition 3.7.1 (1), (2) with the exact equality condition (`comparison_eq_iff`), (5)
    with `A = I`, `B = M` (`one_sub_mag_le_comparison`), (6) for vectors (`comparison_mulVec_abs_le`, stronger), (7);
    `IsHMatrix` (`⟨M⟩ u > 0`), `IsStrictlyDiagDominant`, `scaledNorm`, `matrixScaledNorm`, Proposition 3.7.2,
    Proposition 3.7.3 (both equivalences), Corollary 3.7.4 (lower and upper triangular, via a well-founded nonzero
    pattern), Theorem 3.7.5 ((i), (ii) in `u`-form with (14), (iii): `IsHMatrix.isRegular`, `IsHMatrix.abs_inv_le`
    and the vector form `abs_le_inv_mulVec`, equality for M-matrices), Theorem 3.7.7 (17), (18), the Krawczyk inverse
    3.7.8 (`krawczykInverse`, `IsHMatrix.solutionSet_subset_box_krawczykInverse`), and `IsHMatrix.isUnit_of_map_pure`
    (real H-matrices are invertible, extending Mathlib's Levy–Desplanques theorem). Spectral-radius conditions `ρ(P)
    < 1` are stated as `P u < u` for some `u > 0` throughout (Perron–Frobenius is not in Mathlib). Left out:
    sublinear mappings (Section 3.5; U2 can state its results for the concrete maps hull, Krawczyk inverse and Gauss
    inverse), the distance `q` and Schröder's theorem (Section 3.3, for U2 if needed), least squares (3.4.1a),
    (3.4.5a), Examples 3.4.6 and 3.7.6, Theorem 3.6.8, Proposition 3.7.1 (3), (4) for general `B`, sublinearity of
    the Krawczyk inverse, the connection to `HansenSengupta.lean` (item 6 of the brief), Example 3.6.2 for general
    `n` (checked for `n = 3`), subdistributivity and associativity of `matMul` (U2 if needed). API for U2:
    `IntervalArith.IsRegular` is protected (the root namespace has Mathlib's `IsRegular`; DESIGN §5), preconditioning
    (`mid_mulVec_map_pure`, `rad_mulVec_map_pure`, `solutionSet_subset_solutionSet_matMul`,
    `IsRegular.of_matMul_map_pure`), `matMul_mono`, simp lemmas for thin matrices (`map_mid_map_pure`, ...),
    `IsMMatrix.transpose`, `IsMMatrix.submatrix`, `comparison_transpose`, `comparison_submatrix`,
    `IsHMatrix.transpose`, `IsHMatrix.submatrix`, `IsHMatrix.hull_le_krawczykInverse`. Findings (in `FINDINGS.md`,
    under gaps and slips; the statements stand under natural readings): Proposition 3.1.11 (31) needs the open
    interior `(inf, sup)` of `Mᵢᵢ`, as in the scalar rule Proposition 1.6.2 (10), where "int" seems dropped
    (`comparison_eq_iff`; counterexample `[0, 2]` in `comparison_eq_mid_sub_rad_zero_two`); the vector `A u` of
    Example 3.6.2 is wrong in its last entry for `n ≥ 2`, the conclusion stands (`tridiagonal_mulVec_three`);
    "M-matrix" after (9) in Section 3.7 is a misprint for "H-matrix" (`not_isMMatrix_butterfly`). Note for U2: the
    `u`-form of Theorem 4.1.1 (iv) follows from `isMMatrix_one_sub_iff` and `IsZMatrix.isMMatrix_iff_forall_eq_zero`
    without Perron–Frobenius; Mathlib PR #43691 (Gaussian elimination) is worth a look. Mathlib (master, 2026-12-04)
    has no M-, H-, comparison, inverse positive or interval matrices and no open pull request on them (searched for
    M-matrix, H-matrix, comparison matrix, diagonally dominant, inverse positive, Oettli, Prager, interval matrix,
    spectral radius matrix, Levy-Desplanques); Perron–Frobenius is in the open PRs #39914, #39919, #39920, #39921,
    #39922, #39923, #39925; Levy–Desplanques is `Matrix.det_ne_zero_of_sum_row_lt_diag`. optlib has nothing on the
    topic; in ReasBook only the invertibility of diagonally dominant matrices was found (text search of its version
    branches, 2026-12-26). Witnesses in `verify/NonVacuity.lean` on Examples 3.4.1 and 3.4.2 (Oettli–Prager, interval
    M-matrix with inverse bounds and hull, H-matrix not M-matrix, Krawczyk inverse), a regular thin matrix that is
    not an H-matrix, Proposition 3.7.2, Example 3.6.2 for `n = 3`, the hull endpoints of Example 3.4.2, an inverse
    positive matrix that is not a Z-matrix (Kuttler, Theorem 3.6.7 (5)), `isHMatrix_iff_mid`, `IsMMatrix.sub_iff`,
    and Corollary 3.7.4 on a lower triangular interval matrix. Review (Claude) and review (Gemini), acted on in one
    fix round: no wrong Lean statement. Acted on: the three findings recalibrated as slips with charitable readings;
    citations (3.7.1 (5) with `A = I`, `B = M`; Section 3.1 (16); Theorem 3.6.8; Section 3.2 (1), (2) for the scaled
    norms; Proposition 1.6.2 (9), (10) for the midpoint-radius identities; 3.1.4 (10) for `box_mulVec_pure`); the
    non-vacuity witnesses above; the API for U2 above; `exists_nonneg_vecMul_pos` derived from Farkas
    (`exists_nonneg_mulVec_le_iff`); the StdSimplex import dropped; `map_pure_one` through `Matrix.map_one`;
    docstring fixes; the Krawczyk remark (first summand `b`, not its midpoint) moved to the implementation notes.
    Declined: a junk-value `hull` without the regularity argument (the argument keeps the hull honest); linking
    `mid`/`rad` to `Ball.ofInterval` (no use yet); replacing `mul_apply_mem_sum_mul_pure` and
    `mulVec_apply_mem_sum_mul_pure` of `HansenSengupta.lean` (docking pass); norm axioms and submultiplicativity for
    `scaledNorm`, `hull_neg`, `hull_add_le`, subdistributivity and associativity (U2 if needed); `IsUnit.det` helpers
    (each use is one rewrite).
  - U2 done in `IntervalPreconditioning.lean` and `IntervalGaussElimination.lean` ([Neumaier, Sections 4.1, 4.2,
    4.5]). Section 4.1: `IsStronglyRegular M` (`Ǎ` invertible and `Ǎ⁻¹ M` regular; Neumaier presupposes the
    invertible midpoint), Proposition 4.1.1 (i), (ii), (iii), (iv) in `u`-form, (v), (vi)
    (`isStronglyRegular_iff_exists`, `_iff_exists_matrixScaledNorm`, `_iff_isHMatrix`, `_transpose_iff`), Theorem
    4.1.2 with (2), (3) (`IsHMatrix.isStronglyRegular_of_matMul_matMul`, `exists_mem_solutionSet_matMul_matMul`,
    `hull_le_mulVec_hull`), Corollary 4.1.3, Theorem 4.1.5 with the equality case (`hull_le_hull_matMul`,
    `hull_eq_hull_matMul_of_isMMatrix`), Corollary 4.1.6, Proposition 4.1.7, Example 4.1.8 (the 2 × 2 matrix:
    regular, not strongly regular), Proposition 4.1.9, Theorem 4.1.10 (`IsStronglyRegular.mag_hull_le`,
    `inv_mulVec_le`: the midpoint inverse is the optimal preconditioner for (6)), Theorem 4.1.11, Theorem 4.1.12
    (Krawczyk: (i) for a given `u ≥ 0`, (ii), (iii), for interval right-hand sides `b` as in the book;
    `abs_inv_mulVec_le_of_le`, `inv_one_sub_le_of_le`). Section 4.2: Lemma 4.2.1 and (3) (`hull_le_add_hull_sub`,
    `hull_le_add_symmInterval`), the iteration (5) (`krawczykStep`, `krawczykIter`, intersection `inter` with a junk
    value for empty intersections, which never arises from an enclosure of the hull), (6) (`hull_le_krawczykIter`),
    nested iterates and their limit `krawczykLimit` (endpoints converge), Theorem 4.2.4
    (`scaledNorm_rad_krawczykLimit`, the factor `(1 + β) / (1 - β)`, proved without the distance `q`), Corollary
    4.2.5 (`scaledNorm_rad_hull_matMul`), Theorem 4.2.6 with (16), the equality case and (17)
    (`IsStronglyRegular.krawczykLimit_le_krawczykInverse`, `krawczykLimit_eq_krawczykInverse_iff`,
    `scaledNorm_rad_krawczykInverse`), proved through the fixed point inclusion of the limit, which gives (16') for
    every `C` (`krawczykLimit_le_of_isMMatrix`). Section 4.5: `schur` (real and interval Schur complement of the
    `(0, 0)` entry on `Fin (n + 1)`), interval `div`, `HasTriangularDecomp` and `gaussInv` defined recursively by
    Proposition 4.5.2, (13), (14) (a total function, `0` for a quotient by an interval containing `0`), Theorem
    4.5.1 (i) (`HasTriangularDecomp.mono`), (ii) (`solutionSet_subset`, `isRegular`, `hull_le`), (iv) for thin
    right-hand sides (`gaussInv_map_pure`), Proposition 4.5.4 (`hasTriangularDecomp_fin_two_iff`), Lemma 4.5.6 (i),
    (iii) with `Σ(A) = [Σ(inf A), Σ(sup A)]`, (iv), and (ii) corrected (`comparison_schur_eq_iff`: for `0 ∉ A₀₀` and
    `⟨A⟩ = inf A`, `⟨Σ(A)⟩ = Σ(inf A)` iff `Σ(inf A)` has a nonnegative diagonal; `IsHMatrix.comparison_schur_eq`;
    the counterexample `comparison_schur_ne_fin_two` to (ii) as stated), Alefeld's Theorem 4.5.7
    (`IsHMatrix.hasTriangularDecomp`, (17) as `|Aᴳ b| ≤ ⟨A⟩⁻¹ |b|`, `IsHMatrix.mag_gaussInv_le`), the Barth–Nuding
    Theorem 4.5.8 (`IsMMatrix.hull_le_gaussInv_le` with the interval inverse `IsInversePositive.invMatrix = [(sup
    A)⁻¹, (inf A)⁻¹]`; equality `hull_eq_gaussInv_of_nonneg`, `_of_zero_mem`, `_of_nonpos`), proved by a direct
    induction through the Schur complement (`IsMMatrix.le_fst_gaussInv`) and `Aᴳ (-b) = -Aᴳ b` instead of Neumaier's
    `L R` factorization and Theorem 4.4.8; the equality cases are stated for `b ≥ 0`, `b ≤ 0` (Neumaier writes `0 <
    b`, `0 > b`; his proof rests on Theorem 3.6.7 (5), which has `≥`, `≤`). Left out: the triangular factors `L`,
    `R` and with them (9), Theorem 4.5.1 (iii) (sublinear mappings, `Aᴳ = Rᶠ Lᶠ`), `L' ⊆ L`, `R' ⊆ R` in 4.5.1 (i),
    Corollary 4.5.3, (16) of Theorem 4.5.7; the equality clause of Theorem 4.5.7 (if `⟨A⟩ = inf A`, (16) and (17)
    hold with equality; (16) needs `L`, `R`, (17) the magnitude of the sublinear map `Aᴳ`); Examples 4.1.4 (numbers;
    Corollary 4.1.6 is applied to Example 3.4.2 instead), the 3 × 3 matrix of 4.1.8 (needs Example 3.4.6), 4.2.7,
    4.5.5, 4.5.9; the residual Krawczyk iteration and the quadratic approximation property of Section 4.2; the
    results 4.2.2 and 4.2.3 (Theorem 4.2.3 by the chapter remarks; pages 126–127 are missing from the scan); the
    preconditioned elimination, Lemma 4.5.10 and Theorems 4.5.11–4.5.13 (they need Theorems 4.4.9–4.4.11); Lemma
    4.5.14 and Theorem 4.5.15 (perturbation of the triangular decomposition; they need `L`, `R`, the distance `q`
    and `|Aᴳ|`); Sections 4.3 (Gauss–Seidel; one Hansen–Sengupta sweep is in `HansenSengupta.lean`) and 4.4. Mathlib
    (master, 2026-12-04) has no interval matrices, preconditioning, Krawczyk method or interval Gauss elimination,
    and no open pull request on them (searched for interval matrix, Krawczyk, preconditioning, strongly regular,
    Gaussian elimination, LU decomposition, Schur complement); it has block determinants with Schur complements
    (`SchurComplement.lean`) and the transvection reduction (`Transvection.lean`); PR #43691 (Gaussian elimination
    to triangular form with row exchanges, an existence statement) does not compute the elimination recursively and
    is not reusable here. optlib has nothing on the topic; in ReasBook nothing was found (text search of its version
    branches, 2026-12-26). Witnesses in `verify/NonVacuity.lean`: a
    strongly regular matrix that is not an H-matrix (with Theorems 4.1.11, 4.1.12 and 4.2.6 (17), and Theorem 4.1.2
    with `C' ≠ I`), Example 4.1.8, Corollary 4.1.6 on Example 3.4.2, the Krawczyk iterates there; triangular
    decompositions of the H-matrix of Example 3.4.1 (not an M-matrix) and of a 3 × 3 interval M-matrix with
    Alefeld's bound and concrete solutions in the Gauss inverse, Barth–Nuding with its three equality cases, Lemma
    4.5.6 (ii) (corrected) on an H-matrix that is not an M-matrix, Proposition 4.5.4 with a regular thin matrix
    without decomposition, and Theorem 4.5.1 (iv) on Example 3.6.2. Finding (in `FINDINGS.md`, found by the Gemini
    review): Lemma 4.5.6 (ii) is false as stated (thin `A = (1, -1; -1, 1/2)`: `⟨A⟩ = inf A`, `⟨Σ(A)⟩ = 1/2 ≠ -1/2 =
    Σ(inf A)`; the proof's "holds with equality" fails on the diagonal); Neumaier uses it only for H-matrices, where
    it holds. The other statements checked against the page images hold as stated (natural readings: strong
    regularity presupposes `Ǎ` invertible; `0 < b` in 4.5.8 as `0 ≤ b`). Notes, not formalized: the equality clause
    of Theorem 4.5.7 says "if `⟨A⟩ = inf A` (and in particular if `Ǎ` is diagonal)"; the "in particular" fails for
    an H-matrix with a negative diagonal entry (`1 × 1`, `A = [-2, -1]`: `Ǎ` diagonal, `⟨A⟩ = 1 ≠ inf A = -2`),
    while the equality conclusion still holds for diagonal `Ǎ` (row sign changes commute with elimination); recorded
    here only, since the equality clause is not formalized (it needs Lemma 4.5.6 (ii), now in its corrected form,
    and an exact version of Alefeld's induction). Typos in proofs, below the threshold of `FINDINGS.md`: the proof
    of Proposition 4.1.1 labels its first step "(iii) ⇒ (vi)" but proves (iii) ⇒ (iv), and writes `rad(B)` for
    `rad(B₀)`; the proof of Lemma 4.5.6 (iii) has reversed endpoints that cancel in the next line; the proof of
    Theorem 4.1.5 refers to "the proof of Theorem 3.6.5" for the matrices `A(x)` of the proof of Theorem 3.6.7; the
    proof of Theorem 4.5.1 (iii) calls (7) and (8) the fixed point equations of the forward and backward
    substitutions, which are (6) and (7). Review (Claude), acted on in one fix round: no wrong statement or
    definition. Acted on: the "Left out" lists (equality clause of 4.5.7; results 4.2.2, 4.2.3); the citation of
    `IsMMatrix.one_sub_mul_comm` (Proposition 3.2.4 (9)); the docstring of `IsMMatrix.hull_le_gaussInv_le` (the
    decomposition comes from `IsHMatrix.hasTriangularDecomp`); the 4.1.12 wording above; generic interval lemmas
    moved to `IntervalArithmetic.lean` (`mul_one_*`, `mul_zero_*`, `mul_pure_pure`, `mul_neg_*`, the endpoint
    formulas of `mul`, `sub_mono`, `mag_le_of_forall`, `mag_sub_le`, `mag_mul_le`, `div` with its lemmas,
    `exists_eq_sum_of_mem_sum`, `sum_mono`, `mag_sum_le`) and `IntervalLinearSystems.lean` (`rad_le_rad`,
    `le_mig_of_forall`, `mig_sub_mag_le`, which need `mid`, `rad` and `exists_mem_abs_eq_mig`); `coe_inter` (`inter
    X Y = X ⊓ Y` in Mathlib's `Interval ℝ` when they meet, the intersection of `HansenSengupta.lean`);
    `IsMMatrix.isMMatrix_matMul_inv` split from `IsMMatrix.hull_eq_hull_matMul_inv`; shared lemmas
    `max_fst_le_min_snd` (for `le_inter`, `inter_le_left`) and `IsMMatrix.schur_signs` (for `schur_map_fst`,
    `schur_map_snd`); witnesses for Theorem 4.1.12 with a proper interval `N ⊂ M`, and for Theorem 4.2.4 and (16')
    with `C = I ≠ Ǎ⁻¹`. Declined: abbreviations for `Ǎ⁻¹ M` and `r(M) = |Ǎ⁻¹| rad M` (churn in many statements for
    little gain); `sub_mono` and `rad_le_rad` kept with their direct three-line proofs; the three Barth–Nuding
    equality proofs already share `IsMMatrix.hull_eq_gaussInv_of_isLeast_isGreatest` and differ only in the sign
    rewriting; Gauss elimination on a general `Fintype` with a reindexing lemma, and the triangular factors `L`, `R`
    (later work, listed as left out above). Review (Gemini): no wrong Lean statement or definition. Acted on: Lemma
    4.5.6 (ii) is false as stated (counterexample, corrected statement and `FINDINGS.md` entry above); Theorem
    4.1.12 generalized from real to interval right-hand sides, as Neumaier states it (through
    `mag_mulVec_map_pure_le`); the redundant `IsUnit (M.map mid)` dropped from
    `IsRegular.isStronglyRegular_of_inv_nonneg` (regularity gives it); the Theorem 4.1.12 witness now uses a
    concrete interval `b` with `hb` discharged, applies (ii), and a submatrix `N ⊂ M` with a different midpoint; new
    witnesses for the Barth–Nuding case `b ≤ 0` and for Theorem 4.1.2 with `C' ≠ I`; Lemma 4.5.14 and Theorem 4.5.15
    added to the "Left out" lists; result kinds (Theorem 4.2.3, Lemma 4.5.10); the broken link to
    `ConvexAnalysis.hansenSenguptaStep`; `HasTriangularDecomp.solutionSet_subset` reuses `schur` and
    `schur_mulVec_tail`; `mag_mulVec_map_pure_le` shortened through `exists_mulVec_eq_of_mem`;
    `fst_pure_mul_of_nonneg`, `snd_pure_mul_of_nonneg`, `abs_mid_sub_mid_le` and `mag_mulVec_le` (now for
    rectangular matrices) moved to `IntervalLinearSystems.lean`; two proof-reference typos (Theorems 4.1.5, 4.5.1
    (iii)) recorded above, after checking them. Declined: the equality clause of Theorem 4.5.7, even with Lemma
    4.5.6 (ii) corrected (it needs `L`, `R` or an exact version of Alefeld's induction for symmetric right-hand
    sides, not short); equality forms of `mag_mul_le` and `mag_div_le` (no use yet; with that clause); dropping
    `IsStronglyRegular M` from `IsStronglyRegular.inv_mulVec_le` (it follows from the other hypothesis by Theorem
    4.1.2, but keeps dot notation); starting the Theorem 4.2.4 witness at the Krawczyk inverse instead of the hull
    (the hypotheses are jointly satisfied as is; the `ilsM` witness already runs a non-constant iteration);
    witnesses for Proposition 4.1.9 (ii) and (3) of Section 4.2.
- [x] V. the `sri` qualification [BC, Theorem 15.3, Corollary 16.48 (i)] and relative interiors in finite dimension
  [R, Section 6]
  - V1 done in `RelativeInterior.lean` and `GeneralizedInteriors.lean` ([R, Section 6], [BC, Section 6.2]).
    `RelativeInterior.lean` (finite-dimensional real normed spaces, Mathlib's `intrinsicInterior` as `ri`): the
    prolongation criterion [R, Theorem 6.4] (`Convex.mem_intrinsicInterior_iff`, and Rockafellar's `μ > 1` form for
    nonempty `C`), with the helpers `eventually_add_smul_mem_of_mem_intrinsicInterior` and
    `exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior` in any real topological vector space; Theorem 6.1 with
    the closure; Theorem 6.3 (`closure_intrinsicInterior`, `intrinsicInterior_closure`), Corollaries 6.3.1, 6.3.2;
    Theorem 6.5 (`intrinsicInterior_iInter` for finite families, `closure_iInter_eq` for any family, the inclusion
    `ri (⋂ Cᵢ) ⊆ ⋂ ri Cᵢ` in any topological vector space, and the two-set forms, [BC, Fact 6.14 (v)]); Theorem 6.6
    (`intrinsicInterior_image_linearMap`, [BC, Corollary 6.15 (i)]); Corollary 6.6.2 and [BC, Corollary 6.15 (ii)]
    (`intrinsicInterior_add`, `intrinsicInterior_sub`); Theorem 6.7 (`intrinsicInterior_preimage_linearMap`,
    `closure_preimage_linearMap`). The proofs go through the prolongation criterion and Mathlib's Theorem 6.1
    instead of direct sums and Theorem 6.8. `GeneralizedInteriors.lean`: `conicalHull D = ⋃ t > 0, t • D` and the
    four interiors of [BC, Definition 6.9] (`core`, `strongRelativeInterior`, `algebraicRelativeInterior` for BC's
    `ri`, `quasiRelativeInterior`), literally as defined, with membership lemmas in the form `x + t • z ∈ C`; the
    chain (6.11); the algebraic prolongation criterion for BC's `ri` of a convex set; Example 6.10 (i), (ii);
    Example 6.11 (ii); Proposition 6.12 (i), (ii) (Baire, Banach spaces), (iii); Fact 6.14 (i) (`ri = sri = qri =
    intrinsicInterior` in finite dimension, nonempty) and (iii) (`int C ≠ ∅` makes all of them `int C`); the bridge
    `zero_mem_strongRelativeInterior_iff_exists_submodule` (the form of `add_of_submodule`); Proposition 6.19 (i),
    (ii) (a), (b), (c), (iii), (iv) corrected, (v), (vi), (vii), (viii), (x) for real normed spaces and
    `L : E →L[ℝ] F`, with the sharp form of (iv) (`Convex.zero_mem_strongRelativeInterior_sub_self_iff`:
    `0 ∈ sri (C - C)` iff `span (C - C)` is closed, for nonempty convex `C`) and (vii) for `L = id`
    (`_sub_of_mem_interior_left`, `_right`); Proposition 6.21 (i) for any sets
    (`zero_mem_strongRelativeInterior_sub_image_iff_prod_sub_graph`); Proposition 15.5 (iv) (any `f`, `g`: `f`
    continuous at a point `x ∈ dom g` with `f x < ⊤`) and (v) (finite dimension, convex `f`, `g`); (ii), (iii) are
    the chain lemmas `zero_mem_strongRelativeInterior_of_mem_core`, `_of_mem_interior`; Proposition 15.24 (vii)
    with `L` (`_effectiveDomain_sub_image_of_continuousAt`, and `_of_eventually_le` for the condition of the
    Fenchel–Rockafellar theorem). API for V2: `zero_mem_core_iff`, the translation
    `mem_strongRelativeInterior_iff_zero_mem_sub_singleton` and `sub_singleton_sub_sub_singleton`, the flip
    `zero_mem_strongRelativeInterior_sub_comm`, `inter_nonempty_of_zero_mem_strongRelativeInterior_sub`, the
    constructor `zero_mem_strongRelativeInterior_of_forall`, the restriction to `V = cl span D`
    (`zero_mem_strongRelativeInterior_iff_zero_mem_core`), `isClosed_span_of_zero_mem_strongRelativeInterior`,
    `mem_interior_effectiveDomain_of_continuousAt`, `_of_eventually_le`, `algebraicRelativeInterior_submodule`.
    `MonotoneSum.lean`: `IsMaximalMonotone.add_of_zero_mem_strongRelativeInterior` ([BC, Corollary 25.5 (v)]; the
    convexity of the domains there comes only from [BC, Definition 6.9] being stated for convex sets, and
    [BC, Corollary 25.4] has the condition without it) and `add_of_zero_mem_core`. Findings (in `FINDINGS.md`): [BC, Proposition 6.19 (iv)] is false as stated. Its proof uses
    `span (D - D) = span D`; for a discontinuous linear functional `φ`, `D = {φ = 1}` is nonempty and convex with
    `span D = H`, but `D - D = ker φ` is dense and proper, so `0 ∉ sri (D - D)`
    (`zero_notMem_strongRelativeInterior_sub_of_not_continuous`; discontinuous functionals exist on every
    infinite-dimensional normed space, `exists_not_continuous_of_not_finiteDimensional`, and on `ℓ²` in
    `verify/NonVacuity.lean`); the corrected statement asks `span (D - D)` closed and `C ≠ ∅`
    (`zero_mem_strongRelativeInterior_image_sub_image`). It does not propagate: [BC] never cites (iv), and
    Proposition 15.24 has no analogue of it. Under gaps: in (ii) (b), (c) the finite-codimensional subspace must be
    closed (as in Fact 2.28, which the proof cites; the natural reading): `ker φ` has codimension one
    (`finrank_quotient_ker`) and `0 ∉ sri (ker φ)` (`zero_notMem_strongRelativeInterior_ker`); the closed versions
    are proved without closedness of the other subspace. Left out (no result needs them yet): Proposition 6.19 (ix)
    and Fact 6.14 (ii), (iv) (Borwein–Lewis on `qri`, separable spaces); Example 6.11 (i) (it refers to Example
    8.42 (iii)), (iii)–(v) (the `ℓ²` model of (iii) needs summable sequences with `|ξₙ| ≤ 4⁻ⁿ`, not cheap);
    Propositions 6.16, 6.17, Example 6.18, Fact 6.13, Proposition 6.20 (several sets), Proposition 6.21 (ii); [R]
    Corollaries 6.3.3, 6.5.1, 6.5.2 (the last two done in M20-E), 6.6.1, 6.8.1, Theorems 6.8 and 6.9 (6.9 is the relative interior of
    `conv (C₁ ∪ … ∪ Cₘ)`, not of a sum; the sum is Corollary 6.6.2), and the inclusions `A (cl C) ⊆ cl (A C)`,
    `cl C + cl D ⊆ cl (C + D)` of Theorem 6.6 and Corollary 6.6.2 (true for any continuous map). Mathlib (master, 2026-12-04) has
    `intrinsicInterior` with images, products, nonemptiness and Theorem 6.1, no conical hull of a set, no core and
    no generalized relative interiors. Open PR #46264 (extreme subsets and intrinsic interiors, not reviewed yet)
    proves the prolongation criterion; our names and statements of the criterion and its two helpers follow it
    (searched for intrinsic interior, relative interior, algebraic interior, strong relative interior, conical hull,
    core convex). ReasBook formalizes [R, Section 6] on `Fin n → ℝ` on an old Mathlib; not used. Witnesses: the
    segment `[0, 1] × {0}` (empty interior and core, `(1/2, 0)` in `ri`, `sri`, `qri` by the prolongation
    criterion), both examples of [BC, Remark 15.6], Proposition 6.19 (vii) for intervals, Example 6.11 (ii) for the
    axis, `conicalHull`, Theorems 6.5 and 6.7 for intervals, the sum theorem through `sri`, the `ℓ²` counterexample,
    `0 ∈ core [-1, 1]`, Proposition 6.19 (iii) for `[0, ∞) - {1}`, Proposition 15.5 (iv), (v) through `‖·‖` and
    indicator functions, and `0 ∈ ri (ker φ) \ sri (ker φ)` on `ℓ²` with `ker φ` of codimension one.
    Review (Claude, Gemini): no wrong statement; both confirmed the two findings. Fixed: FINDINGS calibration
    (6.19 (iv) stays false as stated, with the note that it does not propagate and the sharp form; (ii) (b), (c)
    moved to gaps; the "weaker hypotheses" entry for the sum theorem and 15.5 (iv) dropped, the `MonotoneSum`
    docstring corrected); the V2 API listed above; 6.21 (i); docstrings (`strongRelativeInterior_submodule`,
    `f x < ⊤`, the `¬ FiniteDimensional` corollary for the existence of discontinuous functionals, the `ℓ²`
    witness); consistent left-out lists; README prolongation criterion with `z ∈ C`; `{ι : Sort*}` in
    `intrinsicInterior_iInter`; the duplicated `Bool` boilerplate factored out; the finite-dimensionality
    arguments of the four (ii) (b), (c) variants are now all instances, as in Mathlib's
    `Submodule.isClosed_sup_finiteDimensional`; the new witnesses. Declined: restating `MonotoneSum`'s hypotheses
    through `core` (kept stable, `add_of_zero_mem_core` added instead); `qri` of a subspace through a Mathlib
    lemma (Mathlib has no `intrinsicInterior` lemma for affine subspaces).
  - V2 done in `SriQualification.lean` ([BC, Sections 15.1, 15.3, 16.4]), for convex lower semicontinuous
    `f : H → EReal`, `g : K → EReal` on Hilbert spaces and `A : H →L[ℝ] K`, without properness (lower
    semicontinuity and a primal value above `⊥` exclude the value `⊥`): strong Fenchel–Rockafellar duality under
    `0 ∈ sri (dom g - A (dom f))` [BC, Theorem 15.23] with dual attainment and zero gap
    (`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior`,
    `iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior`)
    and its core case [BC, Proposition 15.22], Fenchel duality [BC, Proposition 15.13] and its cone form
    [BC, Corollary 15.14]; the conjugate of `f + g ∘ A` with attainment and as an infimum [BC, Theorem 15.27 (i)]
    and of `g ∘ A`, with attainment for `u ∈ range A†` [BC, Corollary 15.28 (i)]; Attouch–Brézis
    `(f + g)* = f* □ g*` with an exact infimal convolution [BC, Theorem 15.3] and its core case
    [BC, Proposition 15.2], both with attainment; `f □ g = (f* + g*)*` and exactness under
    `0 ∈ sri (dom f* - dom g*)` [BC, Proposition 15.7 (i)]; the sum rule with a linear map
    [BC, Theorem 16.47 (i)] and the optimality condition `isMinOn_add_comp_iff_of_zero_mem_strongRelativeInterior`,
    the sum rules [BC, Corollary 16.48 (i)] and, in finite dimension, (iv) (`ri dom f ∩ ri dom g ≠ ∅`, via V1's
    Proposition 15.5 (v)), the `m`-fold sum rules [BC, Corollary 16.50 (i)] (condition 16.42 with
    `⋂_{j<i} dom f_j`) and (v) (finite dimension, `⋂ ri dom f_i ≠ ∅`), the chain rule [BC, Corollary 16.53 (i)],
    `sri dom f ⊆ dom ∂f` [BC, Corollary 16.49]; the counterexample of [BC, Remark 15.4 (i)] on `ℝ²`
    (`f = -√(ξ₁ ξ₂) + ι` of the quadrant, `g = ι_{ξ₁ = 0}`: the conical hull of `dom f - dom g` is closed,
    `0 ∉ sri`, `(f + g)* 0 = 0` but `(f* □ g*) 0 = ⊤`) and of Remark 15.4 (iii) on every infinite-dimensional
    Hilbert space (a discontinuous linear functional `f` and `g = ι_{0}`: `0 ∈ core`, `(f + g)* ≡ 0`,
    `f* □ g* ≡ ⊤`). No properness is assumed (lower semicontinuity and a finite value exclude `⊥`). Moved and
    shared: a Baire lemma for increasing closed convex sets (`exists_zero_mem_interior_of_monotone`, extending
    [BC, Proposition 6.12 (ii)] to increasing sequences) is in `GeneralizedInteriors.lean`, where
    `Convex.core_eq_interior_of_isClosed` now follows from it; convexity of marginal functions
    [BC, Proposition 8.35] (`ConvexFun.iInf_prodMk`) is in `InfimalConvolution.lean`, where
    `ConvexFun.infimalConvolution` now follows from it; the tilt lemmas `ConvexFun.add_inner`,
    `LowerSemicontinuous.add_inner`, `effectiveDomain_add_inner` are in `ConjugateCalculus.lean`. The proof differs
    from [BC]:
    the value function `v y = inf_x f x + g (A x + y)` is convex and `⊤` outside `V = cl span (dom g - A (dom f))`,
    Baire's theorem in `V` (closed sets by weak compactness of balls) bounds `v` above near `0` in `V`, and a
    subgradient of `v` at `0` solves the dual; no translation, restriction or Proposition 13.23 is needed, and the
    core case is not proved first. `ConjugateCalculus.lean`: the steps from duality to the conjugate of `f + g ∘ A`
    and from there to `g ∘ A` are now shared (`exists_fenchelConjugate_add_comp_eq_add_of_exists_dual`,
    `exists_fenchelConjugate_comp_eq_of_exists_add`, `fenchelConjugate_comp_eq_iInf_of_exists_add`). The docstrings
    say how the families relate:
    the new theorems need lower semicontinuity and have the weaker qualification (Proposition 15.24 (vii) bridges
    them), the continuity forms need none. Left out: the polyhedral cases (ii), (iii) of Theorems 15.27 and 16.47 and
    Fact 15.25 (they need polyhedral theory); the rest of Proposition 15.7 and Corollary 15.8; Corollary 16.50
    (ii)–(iv) ((ii), (iii) with closed subspaces; (iv) follows from `subdifferential_sum` with
    `ConvexFun.continuousAt_of_lowerSemicontinuous`, and in finite dimension is
    `subdifferential_sum_of_mem_interior`); Remark 15.4 (ii) (closed subspaces with a non-closed sum); the `sri`
    form of the optimality condition with a normal cone; the finite-dimensional results without lower
    semicontinuity [R, Theorems 16.4, 23.8] (16.4 shows that Remark 15.4 (iii) needs infinite dimension); a
    condition list for Proposition 15.24 beyond V1 (its items are the cases of Proposition 6.19 there). No finding:
    the statements checked on the page images are correct. Mathlib
    (master, 2026-12-05) has no conjugates, infimal convolutions or subdifferentials of extended-valued functions;
    `gh search prs` for Attouch Brezis, Fenchel Rockafellar, subdifferential sum rule, infimal convolution,
    conjugate sum, strong relative interior, Fenchel conjugate found nothing relevant. Witnesses (Remark 15.6): on
    the segment `[0, 1] × {0}` of the Euclidean plane, with empty interiors and `0 ∉ core`, Attouch–Brézis, the sum
    rules 16.48 (i), (iv), 16.50 (i), (v) with three functions and 16.49 at `(1/2, 0)` for `ι + ⟪a, ·⟫`, 16.48 (i)
    for the different segments `[0, 1] × {0}` and `[-1/2, 1/2] × {0}` with arbitrary tilts, 15.7 (i) for
    `ι_segE □ ι_segE`, 15.14 with the (degenerate) cone `ℝ²`; the chain rule and Fenchel–Rockafellar duality with
    the non-surjective `t ↦ (t, 0)`; Remark 15.4 (iii) on `ℓ²`.
    Review (Claude, Gemini): no wrong statement and no error in BC; both found the false claim that 16.50 (v) was
    covered by the continuity forms, the missing attainment form of 15.28 (i) claimed in the docstring and README,
    the redundant hypotheses `f, g ≠ ⊥` in 15.7 (i) and `⊥ <` in 16.50 (i), the wrong "cover a neighborhood"
    in the implementation note, "proper" in docstrings where only `⊥ <` is assumed, and the missing 15.7 (i)
    witness. Fixed: 16.50 (v) proved (`subdifferential_sum_range_of_intrinsicInterior`) with a witness, the
    left-out list reworded; `exists_fenchelConjugate_comp_eq_of_zero_mem_strongRelativeInterior`, sharing the step
    with the continuity form; the redundant hypotheses dropped (`subdifferential_sum_eq_empty_of_eq_bot` in
    `FiniteSum.lean` made public), 15.7 (i) split into the equality and the attainment; the common point in
    `exists_fenchelConjugate_add_comp_eq_add_of_exists_dual` replaced by nonempty domains; new 15.13, 15.14, the
    core attainment form and the `sri` optimality condition; Remark 15.4 (iii) formalized; the documentation
    points (implementation note, "proper", `iInf_prodMk` more general than 8.35, references, the attainment form
    in the main statements, the chain-rule witness's docstring, the 102-character line, the M14 note); the
    duplications (Baire lemma, marginal functions, tilt lemmas) removed as described above; witnesses for 15.7 (i)
    and for distinct domains. Declined: the `sri` form of the normal-cone optimality condition (it needs an `sri`
    version of `subdifferential_add_convexIndicator`; left out above).

Not selected (from the survey): lower bounds for nonsmooth problems [Nesterov, Theorem 3.2.1] (done in M19-D), V-FISTA
[Beck, Theorem 10.42], the ergodic ADMM rate (both done in M21), KL rates under a Łojasiewicz exponent (done in M27-A), Clarke's
normal cones with the multiplier rule, mirror descent (done in M19-F) and the other first-order methods of Beck, the rest of [RW],
monotone operator theory beyond item D (local boundedness, parallel sums, Spingarn), Borsuk–Ulam.
- [x] checked: the citation of Dykstra for `m` sets, von Neumann–Halperin and POCS in M14 ("[BC, Theorem 5.23,
  Corollaries 5.24, 5.30]") lumped three results together: Dykstra's algorithm for `m` sets is [BC, Theorem 30.7],
  von Neumann–Halperin for `m` closed affine subspaces [BC, Corollary 5.30], and POCS [BC, Corollary 5.24], the
  case of projections of [BC, Theorem 5.23] on compositions of averaged maps. M14 now cites each separately (done
  with M17-F); the module docstrings already cited them correctly (`BestApproximation.lean`: Dykstra for two sets
  [BC, Theorem 30.7], von Neumann for two subspaces [BC, Corollary 5.30]).

## Plan after M17

The author's decision (2026-12-05): all of the following, in this order. Steps 1–4 come before M18; the milestones
after M19 take up the directions of the coverage section, one milestone each, optimization first. Each milestone is
written out in packages (as M18 and M19 below) when the one before it is done; the order of M20–M30 is a proposal.

1. **Docking pass after M17** (`.claude/skills/mathlib-sync/SKILL.md`): update Mathlib, replace our lemmas and
   proofs by Mathlib's, and remove duplication among the 23 packages of M17 and with the older files (interval
   matrices and the interval files of M11, the LP/QP/NLP files, relative interiors and the sum rules). Together with
   it, the **unused-hypothesis scan**: run Batteries' `unusedArguments` linter over `ConvexAnalysis`; for each hit,
   drop the hypothesis (the theorem gets stronger) or record why it stays (a uniform API, a hypothesis needed only
   for the statement to make sense). A dropped hypothesis that the source assumes goes into `FINDINGS.md` under
   weaker hypotheses. The linter finds only hypotheses the proof never mentions; a second, optional pass removes the
   hypotheses of the main theorems one at a time and recompiles. Done on 2026-12-05 (Mathlib `07be4be`; see
   Reviews).
2. **Write out M18 and M19** (the sections below) as package briefs: each package checked against the library after
   the docking (much of the ground exists: `TrustRegion.lean`, `CubicNewton.lean`, `DampedNewton.lean`,
   `NonlinearEquations.lean` with inexact Newton for equations, `BranchAndBound.lean`, `IntervalBranchAndBound.lean`,
   `HansenSengupta.lean`, `OuterApproximation.lean`, `ConcavityCuts.lean`), against Mathlib and open Mathlib PRs,
   optlib and ReasBook, and every theorem number against the book.
3. **The collected corrections note** (`notes/`, on a branch; the item under Paper): for each item a thorough search
   first (errata, earlier editions, the original papers, later uses), then the Lean counterexample, how the
   formalization found it, and the corrected statement, sharp where we have it (Neumaier, Lemma 4.5.6 (ii): iff the
   diagonal of `Σ(A̲)` is nonnegative; BC, Proposition 6.19 (iv): iff `span (D - D)` is closed). Reviewed by two model
   families; published only after the author's decision.
4. **Paper v1.3** after the docking: statistics; the M17 topics (LP, QP and NLP, global optimization, interval
   matrices, generalized interiors and the `sri` qualification); the findings of M17; the value-function proof of the
   `sri` theorems; a section on what the formalization shows about the literature (errors sit in "obvious" steps,
   sharp forms come cheaply once a counterexample exists, results under weaker hypotheses, the unused-hypothesis
   scan); the docking. Reviewed by Claude and Gemini; tag `paper-v1.3`, a new aiXiv version.
5. **The parts left out in M17** are placed below: [NW, Theorem 4.9] opens M18 (with the local results of items L
   and P); Neumaier's Sections 4.3, 4.4 and the end of 4.5 go with interval branch and bound (M18-F); the polyhedral
   cases of [BC, Theorems 15.27, 16.47], `qri` and the finite-dimensional theorems without lower semicontinuity go to
   M20; the survey's packages not selected for M17 go to M19 (Nesterov's nonsmooth lower bounds), M21 (V-FISTA, the
   ergodic ADMM rate, Beck's other first-order methods), M23 (monotone operators), M24–M26 ([RW], Clarke's normal
   cones), M27 (KL rates under a Łojasiewicz exponent) and M29 (Borsuk–Ulam).

Later milestones (each written out when it is next; for the order see the plan after M19):
- M20. Polyhedral theory and relative interiors: faces and Minkowski–Weyl ([R, Sections 18, 19], with Mathlib's
  partial results), the polyhedral cases of [BC, Theorems 15.27, 16.47] and [BC, Fact 15.25], the finite-dimensional
  theorems without lower semicontinuity ([R, Theorems 16.4, 23.8], [R, Section 31]), closedness criteria
  ([R, Section 9]), `qri` (Borwein–Lewis).
- M21. Bregman distances and Legendre functions ([R, Section 26]) and the rest of Beck: non-Euclidean proximal
  gradient and V-FISTA (10.7, 10.9), dual-based proximal gradient (Chapter 12), alternating minimization
  (Chapter 14), spectral functions (Chapter 7), incremental and dual projected subgradient methods (8.4, 8.5), the
  ergodic ADMM rate (15.4).
- M22. Saddle functions, minimax theorems and bifunctions ([R, Sections 33–39]).
- M23. Monotone operators beyond M17-D: local boundedness and Rockafellar–Veselý, Debrunner–Flor, parallel sums and
  compositions, partial inverses and Spingarn's method, parallel splitting ([BC, Chapters 20, 21, 25, 26, 28]), and
  the other gaps of the [BC] row (proximal average, Toland–Singer, Pasch–Hausdorff envelopes, subgradient
  projectors).
- M24. Set-valued analysis I ([RW, Chapters 4–8]): set convergence, variational geometry, epi-convergence, horizon
  and regular subderivatives. First names for Fréchet and limiting normals (now subgradients of the indicator) and their
  product rule; what M26 leaves for it is listed at the end of the section M26.
- M25. Set-valued analysis II ([RW, Chapters 9–13]): Aubin property and metric regularity, the Robinson–Ursescu theorem
  ([Clarke, Theorem 6.3.2], from M26-C; for the definitions compare TauCeti, `MetricallyRegularAt`, `HasAubinPropertyAt` and
  `LinearlyOpenAt` in `Topology/MetricSpace/MetricRegularity.lean`, commit 4deea3d), the calculus of limiting
  subdifferentials, piecewise linear-quadratic functions, graphical convergence, prox-regularity.
- M26. Clarke's calculus for sets and vector maps: tangent and normal cones, generalized Jacobians, the multiplier
  rule, calmness and value functions (Clarke, Chapters 2, 6); planned below in the section M26.
- M27. O-minimal geometry: semialgebraic and tame functions have the KL property, so that M16's KL theorems apply to
  concrete problems; KL rates under a Łojasiewicz exponent.
- M28. Interior-point methods in Nesterov's general form beyond M18, conic duality, the excessive gap technique
  ([Nesterov, Section 6.2]) and [Nesterov, Chapter 7].
- M29. Degree theory and continuation (Ortega–Rheinboldt, Chapter 6; Granas–Dugundji) with Borsuk–Ulam and Hadamard's
  theorem; secant and continuation methods (Ortega–Rheinboldt, 7.2–7.5).
- M30. Verified linear algebra beyond item U: hull computation (Neumaier, Chapter 6), Rump's methods, and the rest of
  Neumaier (2.4, 3.3, 3.5).

After every milestone or two: a docking pass and a paper update, as in `AGENTS.md`.

## M18. Global optimization and Newton-type methods

The author's choice (2026-12-04): global optimization continued, and Newton-type methods. Package briefs are written
after the docking pass (plan, step 2); the scope below is preliminary.

Shared ground:
- [x] A. rates of convergence: a common API for Q- and R-linear, superlinear and quadratic convergence
  (Ortega–Rheinboldt, Chapter 9), with bridges from the existing local theorems; used by B, J–N and M19. (Krylov
  subspaces and the Chebyshev bound of conjugate gradients exist already, in `ConjugateGradient.lean`.)
  `ConvergenceRates.lean` (imports only Mathlib): predicates on `x : ℕ → E`, `E` a seminormed group,
  `ConvergesQLinearly q`, `ConvergesQSuperlinearly` (by definition the library's `=o` form, so the existing
  superlinear theorems are already in the vocabulary), `ConvergesWithQOrder p` (real `p`, with `x k → x⋆`),
  `ConvergesQQuadratically`, `ConvergesRLinearly q`, `ConvergesRSuperlinearly` (Ortega–Rheinboldt's `R₁ = 0`, as
  a bound `C q ^ k` for every `q > 0`; Nocedal–Wright's domination form implies it, the converse is noted but not
  formalized) and `ConvergesRQuadratically`. All are upper bounds (`Q₁ ≤ max q 0`, `Q_p < ∞`, `R₁ ≤ max q 0`,
`R₂ < 1`; `Q_p < ∞` implies Q-order `≥ p` but is stronger, e.g. for `e (k + 1) = e k² |log e k|`), as
  convergence theorems state rates; OR's "Q-linear" (`0 < Q₁ < 1`) would exclude superlinear convergence. Relations:
  Q-linear ⇒ R-linear with the same factor (the predicate form of OR 9.3.1), Q-superlinear ⇔ Q-linear with every
  `q ∈ (0, 1)`, Q-order `p > 1` ⇒ Q-superlinear, order `p` ⇒ order `p' ∈ [0, p]`, Q-quadratic ⇔ order `2` ⇒
  R-quadratic (first step of OR 9.3.2) ⇒ R-superlinear, Q-superlinear ⇒ R-superlinear ⇒ R-linear with every factor,
  `tendsto` for all, `of_norm_le_mul` (domination) lemmas; `‖x (k + 1) - x k‖ ~ ‖x k - x⋆‖` and the ratio `→ 1`
  along Q-superlinear sequences (the library had only the inline step `x k - x⋆ = O(p k)` in
  `dennisMore_of_isLittleO_sub`, left as it is); norm independence: R-rates preserved by continuous linear maps,
  Q-superlinear and Q-orders by continuous linear equivalences (OR 9.1.6, 9.2.2); counterexamples
  `exists_convergesRLinearly_not_convergesQLinearly` (`2⁻ᵏ` / `4⁻ᵏ` alternating) and
  `exists_convergesQLinearly_not_convergesQLinearly_map` (`ℝ × ℝ` with the max norm and `(a, b) ↦ (a, 4 b)`);
  constructors from the bound alone, `convergesQQuadratically_of_forall_le` and `convergesWithQOrder_of_forall_le`
  (`p ≥ 1`; from `‖x (k + 1) - x⋆‖ ≤ C ‖x k - x⋆‖ ^ p` for `k ≥ K` and `C ‖x K - x⋆‖ ^ (p - 1) < 1`, any sign of
  `C`), with the induction of Q-quadratic ⇒ R-quadratic extracted as `convergesRQuadratically_of_forall_le_mul_sq`;
  index shifts `converges*_comp_add_iff` for all seven predicates (`x (k + n)` against `x k`, OR E 9.1-4; the R-forms
  rescale `C` by `q ^ n`, or `q` by `2 ^ n`-th powers and roots) and `congr'` under `x =ᶠ[atTop] y`, for M18-B
  (from some index on, a run is Newton's method).
  `ConvergenceRateBridges.lean`: corollaries, without changing the original statements, for
  `norm_newtonSeq_succ_sub_le_mul_sq` (Q-quadratic) and `norm_apply_newtonSeq_succ_le` (gradients Q-quadratic),
  `exists_forall_newtonSeq_quadratic`, `exists_forall_newtonSeq_superlinear`, `newton_kantorovich` (R-linear with
  factor `1/2`; R-quadratic for `β L η < 1/2`), `norm_newtonSeq_succ_sub_le_of_mem_closedBall` (Q-quadratic),
  `inexactNewton_tendsto` (Q-linear), `inexactNewton_isLittleO`, `inexactNewton_quadratic`,
  `inexactNewton_tendsto_of_lt_one` (Q-linear in `‖J x⋆ ·‖`, R-linear in `‖·‖`), `broyden_exists_superlinear`,
  `bfgs_isLittleO_sub`, `sqp_quadratic` (Q-quadratic in the primal–dual pair), `IsDampedNewtonRun.exists_quadratic`
  (gradients, values `f (x k) - ⨅ f` and iterates, the latter to a critical point in `S` via
  `norm_sub_le_of_hessian`, all R-quadratic), `IsCGRun.apply_eq_of_finrank_le` (R-linear with factor `0` in the
  `A`-norm: CG terminates in finite dimension, so a Chebyshev-factor bridge would say less than termination; the
  dimension-free content stays in the explicit `IsCGRun.inner_sub_le_chebyshev`), `intervalNewton_diam_succ_le`/`intervalNewton_tendsto_diam`
  (diameters Q-quadratic, points of the boxes R-quadratic), `steepestDescent_exact_eventually_sub_le` (values
  Q-linear with factor `r²`). Not bridged, as their shapes already are the vocabulary or do not fit: the other
  `=o` theorems (`isLittleO_sub_of_newton`, `isLittleO_sub_iff_dennisMore`, `broyden_superlinear`, the BFGS variants,
  `sqp_isLittleO_sub_iff_nullSpaceProj`), the one-step statement `isLittleO_newtonMap_sub`, the global linear rates
  of steepest descent under Polyak–Łojasiewicz (explicit `∀ N` bounds on values, R-linear by inspection) and
  `IsKKTPoint.sqp_quadratic` (same rate as `sqp_quadratic`). Left out: the factors `Q_p`, `R_p` themselves (in
  `ℝ≥0∞`; 9.3.1 is stated in predicate form), R-orders other than `2`, the equivalence of the two R-superlinear
  forms, and the sublinear vocabulary `O(1 / k)`, `O(1 / k²)` for first-order methods (item 4 of the brief; their
  content is the explicit constant, which the existing theorems state). Mathlib (master `07be4be`) has no rate
  vocabulary and no open PR proposes one (searched: rate of convergence, Q-linear, superlinear convergence,
  quadratic convergence, order of convergence, linear convergence); optlib has none; ReasBook's Sun–Yuan book
  (Section 1.5, branch `book/sun-yuan-optimization-theory-methods-v4.30.0`) defines Q-orders by limits of
  quotients and R-factors by `limsup`, with majorant characterizations; nothing adapted. Kept as they are: R-linear
  allows every `q < 1` (negative factors force the errors to vanish, `ConvergesRLinearly.max_zero`) while R-quadratic
  asks for `q ∈ [0, 1)`, since `q ^ 2 ^ k` with `q < 0` is `|q| ^ 2 ^ k` and nothing would be gained; the hypothesis
  `0 ≤ r` of `steepestDescent_exact_convergesQLinearly`. Citations checked against OR (9.1.1, 9.1.6, 9.1.8, 9.2.2,
  9.3.1, 9.3.2, E 9.1-2, E 9.1-4, 12.6.2) and NW (Appendix A.2, Theorems 3.4, 3.5, 6.6, 11.2, 11.3, 11.5, 18.4,
  (5.36)); the Dennis–Moré step–error lemma is cited without a number. Review: an independent review of the package
  was done and acted on (the CG bridge replaced, index shifts, eventual equality and constructors added, the
  Q-order docstrings corrected, the damped Newton bridges extended, citations checked).

Newton-type methods, local:
- [x] B. local superlinear and quadratic convergence of the trust-region Newton method [NW, Theorem 4.9] and the
  local results it unlocks: the local convergence of Levenberg–Marquardt (left out in item L) and of the trust-region
  method for nonlinear equations (left out in item P). Done in `TrustRegionLocal.lean`, in real Hilbert spaces, with
  the predicates of item A, for local trust-region runs `IsLocalTrustRegionRun`: the properties the proofs use, all
  eventually (radii `≥ 0`, `> 0` where `∇f (x k) ≠ 0`; step taken iff `ρ k > η`; if `ρ k ≥ 1/4`, radius not reduced
  and kept unless `‖p k‖ = Δ k`), so the shrink rule does not matter. Runs `IsTrustRegionRun` of Algorithm 4.1 are
  local runs (`IsTrustRegionRun.isLocalTrustRegionRun`), and so are runs `IsEquationTrustRegionRun` of NW's Algorithm
  11.5 (shrink to `‖p k‖ / 4`) that converge to a zero of `r` with steps in the trust region
  (`IsEquationTrustRegionRun.isLocalTrustRegionRun`; a zero radius stops the run). General theorems with model
  Hessians `B k → A`, `A` the strict derivative of the gradient at `x⋆` (the model error is then `o(‖p‖²)` along
  arbitrary steps `p → 0`, `eventually_abs_sub_quadraticModel_le`, through Mathlib's
  `HasStrictFDerivAt.approximates_deriv_on_nhds`), `A` coercive (`μ ‖z‖² ≤ ⟪A z, z⟫`), (4.20) with any `β > 0`, `‖p
  k‖ ≤ γ Δ k`, Newton steps given implicitly by `B k p_kᴺ = -∇f (x k)`:
  `IsLocalTrustRegionRun.eventually_radius_inactive` with a fixed `θ < 1` in `‖p k - p_kᴺ‖ ≤ θ ‖p_kᴺ‖` (eventually
  `‖p_kᴺ‖ ≤ Δ k / 2`, every step taken, `p k = 0` at a zero gradient, `‖p k‖ < Δ k` and radius kept while `∇f (x k) ≠
  0`), `IsLocalTrustRegionRun.convergesQLinearly` (every factor in `(θ, 1)`),
  `IsLocalTrustRegionRun.convergesQSuperlinearly` ((4.53) as "for every `ε > 0`, eventually `‖p_kᴺ‖ ≤ Δ k / 2 → ‖p k
  - p_kᴺ‖ ≤ ε ‖p_kᴺ‖`"), `IsLocalTrustRegionRun.convergesQQuadratically` (`‖B k - A‖ = O(‖x k - x⋆‖)`, `‖∇f (y) - A
  (y - x⋆)‖ = O(‖y - x⋆‖²)`, steps equal to Newton steps whenever `‖p_kᴺ‖ ≤ Δ k / 2`); and for item J,
  `eventually_norm_sub_le_of_norm_apply_add_le` and `forall_eventually_norm_sub_le_of_norm_apply_add_le` (the
  residual condition `‖B k p k + ∇f (x k)‖ ≤ η_k ‖∇f (x k)‖` gives `‖p k - p_kᴺ‖ ≤ 2 (‖A‖ + 1) / μ · η_k ‖p_kᴺ‖`, and
  (4.53) if `η_k → 0`). Theorem 4.9 itself is `IsLocalTrustRegionRun.convergesQSuperlinearly_of_hessian` (`B k = ∇²f
  (x k)` eventually, the Hessian only continuous at `x⋆`), the quadratic remark after it
  `IsLocalTrustRegionRun.convergesQQuadratically_of_hessian` (Hessian Lipschitz at `x⋆` on a ball). Dogleg and exact
  steps: `IsDoglegStep.eq_of_norm_le`, `eq_of_isMinOn_closedBall`, `eq_of_quadraticModel_le` (for positive definite
  `B`, a step with model value at most that of the Newton step is the Newton step), and
  `IsLocalTrustRegionRun.convergesQQuadratically_of_isDoglegStep`,
  `IsLocalTrustRegionRun.convergesQQuadratically_of_isMinOn` (eventually Newton steps, Q-quadratic). The theorems for
  Algorithm 4.1 keep their names in the namespace `IsTrustRegionRun`
  (`IsTrustRegionRun.convergesQSuperlinearly_of_hessian` etc.) as corollaries. Least squares and equations:
  `hasStrictFDerivAt_adjoint_apply_of_eq_zero` (at a zero residual with `J` Lipschitz near `x⋆`, `J† r` has the
  strict derivative `J (x⋆)† J (x⋆)`; no second derivative of `r`), `levenbergMarquardt_convergesQQuadratically`
  (zero residual, `J x⋆` of full rank, steps with (10.42) and `‖p k‖ ≤ γ Δ k` that are the Gauss–Newton steps
  whenever these satisfy `‖p_kᴳᴺ‖ ≤ Δ k / 2`, Q-quadratic), `levenbergMarquardt_convergesQSuperlinearly` (steps close
  to the Gauss–Newton steps in the sense of (4.53), Q-superlinear),
  `levenbergMarquardt_convergesQQuadratically_of_isMinOn` (exact steps), and Theorem 11.8 as
  `IsEquationTrustRegionRun.convergesQQuadratically_of_isMinOn` for runs of Algorithm 11.5 and
  `nonlinearEquations_convergesQQuadratically_of_isMinOn` for local runs (`r : E → E`, `J x⋆` invertible; eventually
  Newton steps `J (x k) p k = -r (x k)`). Not needed of NW's hypotheses: the Lipschitz Hessian for the superlinear
  rate, Lipschitz continuity near `x⋆` for the quadratic rate (at `x⋆` suffices), steps inside the trust region, `η <
  1/4`, `‖B k‖` in (4.20), symmetry of `B k` (general theorems), `p k = p_kᴺ` for all large `k` (follows), `ℝⁿ`.
  Slips recorded (module docstring, `FINDINGS.md`): NW's proof of Theorem 4.9 (p. 94) writes the Taylor remainder as
  `½ ∫₀¹ pᵀ ∇²f (x + t p) p dt` (the weight is `1 - t`; the bound `L/4 ‖p‖³` still holds) and cites (3.33) for `o(‖x
  k - x⋆‖²)` where (3.33) gives `O`; the proof of Theorem 11.8 (pp. 294–295) has `‖r k‖ = f (x k)^{1/2}` in (11.57)
  (it is `(2 f)^{1/2}`) and "will not be increased" for "decreased". The proofs here go through the ratios `→ 1`
  (`IsLocalTrustRegionRun.eventually_of_abs_sub_quadraticModel_le`) and need no Taylor formula. Design limits: the
  general theorems assume `B k → A`, which covers Newton and Gauss–Newton models but not SR1 trust-region methods in
  general (their matrices need not converge to the Hessian); the ratio lemmas are tied to `quadraticModel` and
  `reductionRatio`. Witnesses in `verify/NonVacuity.lean`: the trust-region Newton run from `1` for `y² / 2 + y⁴ / 4`
  (radius `2`, ratios `≥ 3/4`) in Theorem 4.9 and, as dogleg and as exact steps, in the two quadratic theorems; a run
  of Algorithm 11.5 for `r (y) = y + y³` from `1` with the Newton steps (ratios `≥ 3/4`, never at the root) in all
  three Levenberg–Marquardt theorems and in Theorem 11.8. Left out: Theorem 4.8 (NW refer to Moré–Sorensen), the
  two-dimensional subspace minimization (no local theorem of its own in NW; its steps are covered when they satisfy
  (4.20) and (4.53)), the rate (10.30) for nonzero residuals, Exercise 11.9 (`x⋆` a limit point only), and the global
  theory of Algorithm 11.5 (Theorem 11.7 is covered for Algorithm 4.1 only, item M17-P). Mathlib has no trust-region,
  Gauss–Newton or Levenberg–Marquardt methods; no open PR (searched 2026-12-09 for trust region, trust-region,
  superlinear convergence, Levenberg Marquardt, Newton method local convergence); optlib has no trust-region methods;
  ReasBook's Sun–Yuan Chapter 6 (branch v4.30.0) has only global convergence theorems (complete on
  `book/optimization-lean432`), plus the double dogleg step
  and Steihaug-CG (see item J). Nothing adapted. Review: an independent review found no wrong statement and was acted
  on (the local-run interface and Algorithm 11.5 with literal Theorem 11.8, the fixed-`θ`, Q-linear and
  residual-condition lemmas for item J, the superlinear Levenberg–Marquardt theorem, genuine witnesses, renames,
  Mathlib's `approximates_deriv_on_nhds`, and the factored Levenberg–Marquardt bounds).

Global optimization:
- [x] C. Lipschitz optimization: the Piyavskii–Shubert method ([HT, Section XI.1]): the saw-tooth lower envelope,
  convergence of the values and of the cluster points, finite `ε`-termination, as an instance of
  `BranchAndBound.lean` where that fits. Done in `LipschitzOptimization.lean`, for `f : ℝ → ℝ` Lipschitz on `[a, b]`
  with a constant `K : ℝ≥0` and the method's constant `L ≥ K` (points indexed from `0`, so `sawtooth f L x k` is HT's
  `F_{k+1}`; the incumbent of `BranchAndBound.lean`). Saw-tooth covers `sawtooth f L x k`: minorant (`sawtooth_le`),
  interpolation (`sawtooth_apply_eq`), the least `L`-Lipschitz function with the data (`sawtooth_le_of_eq`),
  `L`-Lipschitz and continuous for every `f`, monotone in `k`; the teeth `toothPoint`, `toothValue` (HT (8), (9)), the
  cover on a tooth as the larger of two cones (`sawtooth_eq_max`), a minimizer with data on both sides is the downward
  peak of its tooth with the tooth value (`exists_eq_toothPoint_of_isMinOn`, (15), (16)) and the minimum is the least
  tooth value (`sawtooth_le_toothValue_of_isMinOn`), the shrinking factor `(1 + K/L)/2` of (33) (`toothPoint_sub_le`).
  Runs `IsPiyavskiiRun f L a b x` (any start in `[a, b]`, no stop, arbitrary ties), which exist for every `f` and `L`
  (`exists_isPiyavskiiRun`). The key inequality `incumbent_sub_sawtooth_le` (gap `≤ L ·` distance of the new point to
  each earlier one) gives **an iteration bound** (`exists_incumbent_sub_bound_le`: the stopping test of Algorithm XI.3
  holds at some `k ≤ ⌊L (b - a) / ε⌋₊`, with no Lipschitz condition; that the test holds eventually also follows from
  Proposition XI.2, but HT give no bound), and from it Proposition XI.2: `monotone_bound`, `tendsto_bound`,
  `tendsto_incumbent`, `exists_isMinOn_and_tendsto`, `isMinOn_of_mapClusterPt_of_incumbent` (HT's statement, for the
  incumbent points (24)) and the stronger `isMinOn_of_mapClusterPt` for all evaluation points; for `L > K` every
  global minimizer is a cluster point (`mapClusterPt_of_isMinOn`, not stated by HT, whose remark after Proposition
  XI.2 uses `L' > L` only for exhaustiveness; no novelty claimed), and `exists_isPiyavskiiRun_not_mapClusterPt` shows
  that `L > K` is needed for runs that continue after the gap has closed (the run `1/2, 0, 0, …` for `min t (1 - t)`,
  `L = K = 1`). **Branch and bound route not taken**: an instance of `BranchAndBound.IsRun` would need
  the teeth as a fixed tree of list nodes, a root split at the start, finite partitions and a consistency proof, and
  would give neither the iteration bound nor the converse for `L > K`; the direct proofs are a few lines each from the
  key inequality. Proposition XI.1 (one-step optimality) **omits the standing assumption** of the paragraph before it
  (p. 614: `a` and `b` are among the points), which its proof (pp. 615–616) uses; without it the statement fails at the
  third point of HT's own Algorithm XI.3 (`not_oneStepOptimal_third_point`): for the `1`-Lipschitz `f t = |t - 1/2|`
  on `[0, 1]`, `L = 1`, after `x¹ = 1/2`, `x² = 0` the cover has the unique minimizer `1`, where the worst-case error
  (17), (18) is `1/4`, while at `5/6` it is at most `1/6`. Known in substance from Sukharev (1992, Chapter 4, Subsection
  4.2, pp. 172–173), whose one-step optimal rule takes `5/6` here and coincides from the third step on with the
  polygonal method started at the endpoint `x₁ = 0` (his (4.11)), not with Piyavskii's rule as such.
  Under the assumption the statement holds (`exists_error_le_of_isMinOn`, in the supremum-free form "every error
  `φ ∈ Φ`, `t` causes after evaluating at `p` is matched by some `ψ ∈ Φ`, `s` after evaluating at `y`", the class
  `lipschitzInterpolants`, with no Lipschitz condition on `f` itself; `IsPiyavskiiRun.exists_error_le` along a run
  once `a` and `b` are evaluated, i.e. from HT's fourth point on). Theorem XI.1 is
  `ZeroOrder.exists_lipschitzWith_lt_output` (a fixed number of evaluations, the resisting function seen as the zero
  function) and `ZeroOrder.exists_lipschitzWith_lt_output_find` (a number chosen by a stopping rule from the values
  seen, as HT's "finite number of evaluations" allows), both in `GlobalComplexity.lean`, from its resisting oracle, on
  `[0, 1]ⁿ` (`n = 1` is HT's case for `[0, 1]`; general `[a, b]` by an affine change of variables, not carried out);
  HT's proof (p. 605) uses the left neighbour `xʲ < x*` of the answer and the condition `f (x*) > f (xʲ) - L (xʲ - x*)`,
  which can never hold (`x* - xʲ` is meant), and the intended condition fails when `f` falls with slope `L` from `xʲ`
  to `x*`, so the proof needs a suitable `f`. Left out: a computable version on sorted lists (real arithmetic is not executable; the predicate covers all
  tie-breaking), the reference cover and Evtushenko's method (Algorithms XI.1, XI.2; no theorems in HT), Strongin's
  estimates of `L`, the second point of Proposition XI.1 (all choices tie), and the multivariate extension (13'), (14')
  (HT do not pursue it; the box method of `BranchAndBound.lean` covers dimension `n`). Mathlib (master, searched
  2026-12-10 for Piyavskii, Shubert, saw-tooth, sawtooth, Lipschitz global optimization) has nothing and no open PR;
  optlib has nothing; in ReasBook only the uniform grid method with its lower bound was found (in its Nesterov
  formalization; text search of its version branches, 2026-12-26).
  Citations checked against HT (pp. 604–621: Theorem XI.1, (4), (6)–(9), Algorithm XI.3, (15)–(18), Propositions
  XI.1, XI.2, (22)–(26), (33), (34)). The paragraph of `BranchAndBound.lean` on Piyavskii–Shubert now points here.
  Review: an independent review (HT checked on the page images) found no wrong Lean statement, and a literature
  search found Sukharev's one-step optimal rule and no erratum of HT. Changes: Proposition XI.1 moved from "false as
  stated" to "gaps and slips" in `FINDINGS.md` (the omitted standing assumption, Sukharev's prior analysis, the
  optimal point `5/6`); Proposition XI.2 attributed for the incumbent points, with the corollary
  `isMinOn_of_mapClusterPt_of_incumbent`; Theorem XI.1 moved to `GlobalComplexity.lean` with the history equality and
  the stopping-rule version; `L > 0` dropped as a finding (HT's definition (1) has it); termination credited to
  Proposition XI.2, only the bound is new; redundant hypotheses dropped (`hf` in the one-step results, `0 ≤ L` in the
  iteration bound); `lipschitzOnWith_comp_neg_Icc` renamed; `Sukharev1992` added to the bibliography.
- [x] D. bilinear problems and McCormick relaxations: the McCormick envelope is the convex and concave envelope of
  `x y` on a box (Al-Khayyal–Falk), its gap bound, and convergence of spatial branch and bound with it. Done in
  `McCormick.lean`, with the library's real-valued `convexEnvelope` (the concave envelope written as
  `-convexEnvelope D (-f)`, as the library has no concave envelope). The estimators `mcCormickLower l₁ u₁ l₂ u₂ x y`
  and `mcCormickUpper` (bounds, convexity and concavity for linear functionals, the reflection `y ↦ -y` between
  them); **the envelopes** of `x y` on `Icc l₁ u₁ ×ˢ Icc l₂ u₂ ⊆ ℝ × ℝ`, `convexEnvelope_fst_mul_snd` and
  `convexEnvelope_neg_fst_mul_snd` ([HT, Proposition X.17]), and of `x i * x j`, `i ≠ j`, on a box in `ι → ℝ`
  (`convexEnvelope_apply_mul_apply`, `convexEnvelope_neg_apply_mul_apply`), all from one private lemma (every point
  is a convex combination of the corners of one of the two triangles of the diagonal from `(l₁, u₂)` to `(u₁, l₂)`,
  for points `p + (c₁ - x) • e₁ + (c₂ - y) • e₂` of any convex set; degenerate rectangles allowed); **the gap** `≤ (u₁
  - l₁) (u₂ - l₂) / 4` for both envelopes, attained at the center (`mul_sub_convexEnvelope_le`,
  `isMaxOn_mul_sub_convexEnvelope`, `mul_sub_convexEnvelope_center`, `neg_convexEnvelope_neg_sub_mul_le`,
  `neg_convexEnvelope_neg_sub_mul_center`). **Factorable relaxation**: `mcCormickTerm a …` (`a` times the under- or
  overestimator by the sign of `a`) and `mcCormickRelaxation g A l u` for `g x + ∑ i, ∑ j, A i j * (x i * x j)` (any
  square matrix, diagonal terms allowed): convex on the box for convex `g`, a minorant, gap `≤ ∑ |A i j| (u i - l i)
  (u j - l j) / 4` (`sub_mcCormickRelaxation_le`), below the convex envelope, which has the same gap
  (`sub_convexEnvelope_le_of_bilinear`); `exists_mcCormickRelaxation_lt_convexEnvelope`: the relaxation depends on
  the representation and is not the envelope of the sum (`x₀ x₁ - x₁ x₀ = 0` has relaxation `-1/2` at the center
  of the unit square). **Spatial branch and bound**: `mcCormickBound D g A a b p`, the infimum over the feasible part
  of the box of node `p` of its relaxation, on the longest-edge bisection tree of `BranchAndBound.lean`; valid and
  consistent for `g` continuous on the box (`isLowerBound_mcCormickBound`, `isConsistent_mcCormickBound`, gap `≤ (∑
  |A i j|) / 4 · diam²`), so `exists_isMinOn_and_tendsto_mcCormick`, `isMinOn_of_mapClusterPt_mcCormick` and
  `exists_incumbent_sub_bound_le_mcCormick` follow from `IsRun.exists_isMinOn_and_tendsto` etc. for every closed
  `D` in the box, and `isRun_mcCormick` gives runs (best-first, pruned). This is [HT, Proposition X.18] (problem
  (SBC), `f (x) + x y + g (y)` with `f`, `g` convex on an open set containing the box and a closed convex `K`) under
  weaker hypotheses (`FINDINGS.md`): only continuity of `g`, any closed feasible subset, any products. Added to
  `BranchAndBound.lean` for this and for item E: `IsLowerBound.isConsistent_of_uniformContinuousOn` (bounds within
  `ω (diam)` of the infimum of a uniformly continuous `f` on the node are consistent; the infimum enters through its
  lower bounds, so it need not be attained) and `IsSubdivision.mono`. **Bilinear programs**:
  `exists_isMinOn_convexHull_prod` (`c x + B x y + d y`, `B` bilinear, over `conv s × conv t`, `s`, `t` finite, is
  minimized at a point of `s × t`; [HT, Proposition IX.1] for bounded polyhedra, by the minimum principle in each
  variable). Witnesses in `verify/NonVacuity.lean`: the envelopes of `x y` on `[0, 1]²` at `(3/4, 1/2)` (values `1/4`
  and `1/2`) and in `Fin 2 → ℝ`, the gap `1/4` at the center, `min x y` over `[-1, 1]²`, and the run for `x₀ + x₀
  x₁` on `[-1, 1]²` (centers evaluated) in the three convergence theorems. Left out: the equality of the relaxation with
  the envelope of the sum for disjoint pairs ([HT, Proposition X.16]; it would follow from Falk's
  `convexEnvelope_pi_sum` after a change of coordinates), McCormick's general factorable composition rules
  (products of functions with bounds, other univariate envelopes), the Al-Khayyal–Falk splitting rule through the
  iteration point and the choice of the iteration point as the minimizer of the relaxation, the cutting plane and
  polyhedral annexation methods of [HT, Section IX.1], and Proposition
  X.15 (biconcave minima on the boundary). McCormick (1976) and Al-Khayyal–Falk (1983) are paywalled; they are cited
  for the results without theorem numbers, and the numbers cited are [HT]'s, checked on the page images (Section
  X.4.3, pp. 592–601; Section IX.1.1, p. 449). The cross-references inside [HT, Section X.4.3] are shifted (Algorithm
  X.6 cites Propositions X.19 (i), X.20 for X.16 (i), X.17; Proposition X.18 speaks of Algorithm X.5 and problem (91)
  and calls itself Proposition X.21; the remark on p. 600 again names Algorithm X.5), recorded in the module docstring
  and `FINDINGS.md`. Mathlib (master `07be4be`,
  searched 2026-12-15 for McCormick, bilinear program, convex envelope, convex underestimator, bilinear relaxation)
  has nothing and no open PR; optlib has nothing; in ReasBook nothing was found (text search of its version branches,
  2026-12-26). Nothing adapted. After the review (Claude; no false or vacuous statement found): **relaxation bounds on
  boxes** proved once in
  `BranchAndBound.lean` for item E and later: `IsBoxRelaxation f a b R ω` (a relaxation `R B` below `f` on every
  subbox `Icc B.1 B.2` of `Icc a b`, gap `≤ ω ‖B.2 - B.1‖`), `relaxationBoxBound D R B` (the infimum of `R B` over the
  feasible part), `isLowerBound_relaxationBoxBound` and `isConsistent_relaxationBoxBound` on every tree of boxes in
  `Icc a b`, and on the bisection tree `isRun_relaxationBoxBound`, `exists_isMinOn_and_tendsto_relaxationBoxBound`,
  `isMinOn_of_mapClusterPt_relaxationBoxBound`, `isMinOn_of_mapClusterPt_of_le_incumbent_relaxationBoxBound`,
  `exists_incumbent_sub_bound_le_relaxationBoxBound`; McCormick is the instance `isBoxRelaxation_mcCormick` (gap
  `(∑ |A i j|) / 4 · t²`), `mcCormickBound` is defined through `relaxationBoxBound`, and the McCormick theorems keep
  their names (`isConsistent_mcCormickBound` lost its unused hypothesis `D ⊆ Icc a b`). HT's Proposition X.18 form for
  the incumbent points: `IsRun.isMinOn_of_mapClusterPt_of_le_incumbent` and
  `isMinOn_of_mapClusterPt_of_le_incumbent_mcCormick` (cluster points exist and are minimizers).
  `IsLowerBound.isConsistent_of_uniformContinuousOn` takes a set `E` containing the feasible parts of the nodes on
  which `f` is uniformly continuous, and `Simplicial.isConsistent_minBound` is now derived from it (the private lemma
  stays for the vertex bound, which is not a lower bound for nonconcave `f`). `convexEnvelope_const_mul` (`c ≥ 0`) in
  `ConcaveMinimization.lean`, with `convexEnvelope_mul_fst_mul_snd` and `convexEnvelope_mul_apply_mul_apply` (the
  McCormick term is the convex envelope of `a x y` for every sign of `a`);
  `sum_sum_mul_mul_eq_dotProduct_mulVec` (the objective is `x ⬝ᵥ A *ᵥ x`);
  `exists_convexOn_mcCormickRelaxation_lt_convexEnvelope` (`(x₀ - x₁)²` with `A = !![1, -2; 0, 1]` has relaxation `-1`
  at the center of the unit square, where it and its envelope are `0`: the relaxation is not the envelope even of a
  convex function, and the gap bound is sharp), with the advice to put convex parts into `g`;
  `exists_isMinOn_convexHull_prod_of_concaveOn` (functions concave in each variable; the bilinear theorem is now a
  corollary), `convexHull_extremePoints_convexHull` and `exists_mem_extremePoints_isMinOn_convexHull_prod` (a pair of
  extreme points, by Krein–Milman). Docstrings: the junk value on infeasible nodes, linked citations of McCormick and
  Al-Khayyal–Falk, [HT, Proposition X.16] (ii) from Theorem IV.9 (`convexEnvelope_add_affineMap`); FINDINGS: the
  cross-reference slips moved to "Gaps and slips", the fairness remark on Proposition X.18. The bibliographic data of
  `McCormick1976` and `AlKhayyalFalk1983` were rechecked at Crossref.
  After the Gemini review (no false or vacuous statement found): `convexEnvelope_neg_apply_mul_apply` holds for
  `i = j` as well (the secant of `x i ^ 2`), so `convexEnvelope_mul_apply_mul_apply` needs `i ≠ j` only for `a > 0`;
  `convexEnvelope_const_mul` lost the hypothesis that `D` is convex (implied by a convex minorant), and
  `convexEnvelope_const_mul_of_nonpos` shortens the scaled envelope proofs; box relaxations got
  `IsBoxRelaxation.sub_le_diam`, `IsBoxRelaxation.bddBelow_image` and the monotonicity
  `relaxationBoxBound_le_relaxationBoxBound` (bounds increase from a box to a subbox when the relaxations do);
  `sub_le_relaxationBoxBound` needs the lower bound `c` on the feasible part only;
  `IsRun.isMinOn_of_mapClusterPt_of_le_incumbent_of_isConsistentOnPaths` for the weaker consistency;
  `isMaxOn_neg_convexEnvelope_neg_sub_mul`; `sub_mcCormickRelaxation_le_norm` without `l ≤ u`. Deferred: the
  monotonicity of the McCormick relaxation itself under refinement (true term by term, `x y - (x - l₁) (y - l₂)`
  increases with `l₁`, `l₂`, and similarly for the other estimators; it would give the monotone form of the stopping
  test, which the convergence theorems do not need), to be done with αBB in item E, where both instances can use
  `relaxationBoxBound_le_relaxationBoxBound`. Kept: `a ≤ b` in the box theorems (implied by `D ⊆ Icc a b` and a
  feasible point, but kept for uniform signatures with `isLowerBound_mcCormickBound`). Out of scope of
  `relaxationBoxBound`: relaxed nonconvex constraints whose relaxed feasible set depends on the box (αBB for
  constrained problems); the bound minimizes over the exact feasible part `Icc B.1 B.2 ∩ D`.
- [x] E. αBB underestimators (Androulakis–Maranas–Floudas): validity for `α` above the negative part of the
  Hessian's spectrum on a box, the maximal gap `α ∑ (uᵢ - lᵢ)² / 4`, consistency for branch and bound. Done in
  `AlphaBB.lean`, on `ι → ℝ` with the sup norm like the boxes of `BranchAndBound.lean`, with nonuniform parameters
  `α : ι → ℝ` throughout (uniform αBB is a constant `α`). **The underestimator** `alphaBB f α l u x = f x + ∑ α i (l i
  - x i) (u i - x i)`: below `f` on the box for `α ≥ 0` (`alphaBB_le`), equal at the vertices
  (`alphaBB_eq_of_forall_eq_or_eq`), the separation `f - L = ∑ α i (x i - l i) (u i - x i)` (`sub_alphaBB`, independent
  of `f`), **the maximal separation** `∑ α i (u i - l i)² / 4` as a bound at every point, its value at the center and
  `isMaxOn_sub_alphaBB` (Maranas–Floudas), the diameter form `(∑ α i) / 4 · ‖u - l‖²` (`sum_mul_sq_div_four_le`),
  `alphaBB_zero`, and the monotonicity `alphaBB_le_alphaBB` on subboxes for parameters that do not increase.
  **Convexity**: the general criterion `convexOn_of_hasFDerivWithinAt2_nonneg` (a function with a second Fréchet
  derivative within a convex set of a real normed space that is positive semidefinite in the directions `z - y` of
  the set is convex there; Mathlib has only the one-dimensional case, which it reduces to along segments), the
  interior form `convexOn_of_hasFDerivAt2_nonneg_interior` (derivatives only on the interior, `f` continuous on
  `s ⊆ closure (interior s)`, through `ConvexOn.of_interior`, extension of convexity from the interior by
  continuity), `convexOn_alphaBB` (`0 ≤ f'' x v v + 2 ∑ α i v i²` on `s`, i.e. `∇²f + 2 diag α ⪰ 0`),
  `convexOn_alphaBB_of_le_hessian` (`m ∑ v i² ≤ f'' x v v` and `α i ≥ -m / 2`, the quadratic-form version of
  `α ≥ max (0, -λ_min / 2)`), `alphaBB_le_convexEnvelope` (a convex αBB underestimator lies below the convex
  envelope) and `isDC_of_convexOn_alphaBB` (it gives a d.c. decomposition, `DCFunctions.lean`). **Rigorous
  parameters** (Adjiman–Dallwig–Floudas–Neumaier): the scaled Gerschgorin bound for quadratic forms
  `sum_mul_sq_le_sum_sum_mul_mul` (symmetric `H`, `d > 0`), its interval forms `sum_mul_sq_le_of_mem_matrixIcc`
  (symmetric `H` in `matrixIcc H₁ H₂` of `IntervalNewton.lean`) and `sum_mul_sq_le_of_mem_matrixIcc_of_isSymm` (any
  `H` in `[H₁, H₂]` with symmetric bounds, through the symmetric part `(H + Hᵀ) / 2`), the eigenvalue form
  `le_of_hasEigenvalue_of_mem_matrixIcc` from Mathlib's `eigenvalue_mem_ball` (no symmetry needed),
  `apply_apply_eq_sum_sum` (a bilinear form in coordinates, from Mathlib's `pi_eq_sum_univ'`),
  `gerschgorinAlpha H₁ H₂ d` (`max (0, -(H₁ i i - ∑ j ≠ i, max |H₁ i j| |H₂ i j| d j / d i) / 2)`) with
  `convexOn_alphaBB_of_mem_matrixIcc` (Hessian matrices `(f'' x eᵢ eⱼ)` in `[H₁, H₂]` with symmetric bounds, no
  symmetry of `f''`, `α ≥ gerschgorinAlpha H₁ H₂ d`), its `C²` form `convexOn_alphaBB_of_contDiffOn` on a box with
  `l < u` (derivatives `fderivWithin`), the convexity test `convexOn_of_mem_matrixIcc` (parameters `0`), the uniform
  `convexOn_alphaBB_of_mem_matrixIcc_of_le`, the monotonicity `gerschgorinAlpha_le_gerschgorinAlpha` under inclusion
  of interval matrices, and `gerschgorinAlpha_mul_sq_div_four_le` (with the scaling by the box widths `w`, the
  separation `gerschgorinAlpha G₁ G₂ w i · w i² / 4` is at most `c i / 8 · ‖w‖²` for `G₁, G₂ ∈ [H₁, H₂]`, although the
  parameters are unbounded on thin boxes). **Branch and bound** as the second instance of the box-relaxation API of
  item D: `isBoxRelaxation_alphaBB` (parameters `α B ≥ 0` whose maximal separation is at most `ω (diam)`; convexity
  is not needed for convergence), `isBoxRelaxation_alphaBB_of_le` (bounded parameters `0 ≤ α B ≤ A`, gap
  `(∑ A i) / 4 · t²`), `isBoxRelaxation_alphaBB_gerschgorinAlpha` (the scaled Gerschgorin parameters with a fixed
  scaling of interval Hessians on the boxes that lie in the root's) and `isBoxRelaxation_alphaBB_gerschgorinAlpha_sub`
  (the scaling `d = B.2 - B.1` of Adjiman et al. by the edge lengths of each box, gap `(∑ c i) / 8 · t²`),
  `bddBelow_image_alphaBB`, `alphaBBBound` (defined through `relaxationBoxBound`), `isLowerBound_alphaBBBound` and
  `isRun_alphaBB` (only `α ≥ 0` on the nodes), `isConsistent_alphaBBBound`, `alphaBBBound_le_cons` and
  `monotone_alphaBBBound` (bounds increase from a node to a child with a feasible point when the parameters do not
  increase), `exists_isMinOn_and_tendsto_alphaBB`, `isMinOn_of_mapClusterPt_alphaBB`,
  `isMinOn_of_mapClusterPt_of_le_incumbent_alphaBB`, `exists_incumbent_sub_bound_le_alphaBB` (each for a box
  relaxation of the αBB underestimators with gap `ω t → 0`, one-line instances of the generic theorems, for `f`
  continuous on the box and any closed feasible subset), and the combined **rigorous αBB** theorem
  `convexOn_and_exists_isMinOn_and_tendsto_alphaBB` (interval Hessians with symmetric bounds on the nodes, scalings
  `d > 0` on the nodes: every node relaxation is a convex underestimator on its box, and the bounds and incumbents
  converge). In `BranchAndBound.lean`: `halveLongest_pos`, `halveLongest_iterate_pos`, `bisectionTree_fst_lt_snd`
  (positive edge lengths on the tree of a box with `a < b`, so `d = B.2 - B.1 > 0` there). **Comparison with
  McCormick** (item 4 of the brief): `convexOn_alphaBB_mul` (uniform αBB of `x i * x j`, `i ≠ j`, with the least
  parameter `α = 1/2` is convex) and `alphaBB_mul_le_convexEnvelope` (it lies below the convex envelope, which is
  McCormick's underestimator by `convexEnvelope_apply_mul_apply`; a case of `alphaBB_le_convexEnvelope`; strictly at
  `(0, 1/2)` on `[0, 1]²` in `verify/NonVacuity.lean`). Witnesses in `verify/NonVacuity.lean`: `x³ - x` on `Fin 1 → ℝ`
  with explicit first and second derivatives, convex αBB underestimators on every box with the scaled Gerschgorin
  parameter of the interval Hessian `[6 l, 6 u]`, the uniform `α = 3` on `[-1, 1]` from the Gerschgorin bound `-6`,
  the separation `3` at the center, the run with box-dependent Gerschgorin parameters (centers evaluated) in
  `exists_isMinOn_and_tendsto_alphaBB` and `exists_incumbent_sub_bound_le_alphaBB`, the combined theorem with the
  scaling by the box widths, and `monotone_alphaBBBound`; `x₀ x₁` on `Fin 2 → ℝ` with the interval Hessian
  `!![0, 1; 1, 0]` and `d = (1, 2)` (parameters `(1, 1/4)`, off-diagonal terms and the scaling exercised), its
  eigenvalue bound, and the relaxation with the scaling by the box widths. Left out: the "only if" direction of the
  convexity criterion (only sufficient conditions are formalized), the other methods of Adjiman et al. for `α`
  (E-matrix, Mori–Kokame, Kharitonov, Hertz, lower bounding Hessian, H-matrix), the relaxation of nonconvex
  constraints by αBB underestimators (the feasible set of the relaxed problem then depends on the box; out of scope
  of `relaxationBoxBound`, as recorded for item D), and the αBB variants with exponential or spline underestimators.
  Deferred again from item D: the monotonicity of the McCormick relaxation under refinement (αBB does not need it;
  the convergence theorems do not either). The three papers are not freely accessible (no preprint on the authors'
  pages; checked 2026-12-15); they are cited for the results without theorem or equation numbers, and the statements
  are proved from first principles; no published statement was found false. The bibliographic data were checked at
  Crossref. Mathlib (master `07be4be`, searched 2026-12-15 for alphaBB, Gershgorin, convex underestimator, Hessian
  eigenvalue, second derivative convex, convexOn fderiv) has the Gershgorin circle theorem (used) and nothing else on
  the topic, and no open PR; optlib has nothing; in ReasBook only Gershgorin's bounds for matrices were found (text
  search of its version branches, 2026-12-26). Nothing adapted.
  Review (Claude and Gemini; neither found a false or vacuous statement): the separation hypothesis replaces the
  uniform bound `A` in the box relaxation, which covers the scaling by the box widths; the B&B wrappers take the
  box relaxation, and lower bounds, runs and monotonicity need only `α ≥ 0`; symmetric interval bounds replace the
  symmetry of `f''`; the combined theorem, the interior criterion, the directional PSD hypothesis, the `C²` form,
  the convexity test, `alphaBB_le_convexEnvelope`, the d.c. corollary, `monotone_alphaBBBound` and the `Fin 2`
  witnesses were added; the McCormick comparison is now a corollary. Deferred: a bridge from eigenvalues of a
  symmetric matrix to the quadratic-form hypothesis of `convexOn_alphaBB_of_le_hessian` (its docstring now says
  "quadratic-form version"; the bridge needs the spectral theorem for `Matrix.IsHermitian` and is not used by any
  method here), the scaled eigenvalue bound for `d ≠ 1` (through the similar matrix `D⁻¹ H D`; the convexity
  theorems use the quadratic-form bound, which is scaled), and proving `strongConvexOn_of_hessian` of
  `DampedNewton.lean` from the new criterion (a later docking pass; the two are cross-referenced, and DESIGN.md
  records the second-derivative convention for spaces without an inner product).
- F. interval branch and bound and Neumaier's Sections 4.3–4.5, in two parts:
- [x] F1. interval branch and bound with a convergence theorem (Moore–Skelboe, Ichida–Fujii) on top of item U and
  `IntervalBranchAndBound.lean`: inclusion functions of convergence order `α`, the enclosure of the global minimum
  converges, and the accepted boxes shrink to the global minimizers. Done in `IntervalGlobalOptimization.lean`, with
  generic lemmas in `BranchAndBound.lean`. **Generic** (`BranchAndBound.lean`): `exists_lt_two_pow_le_length` is
  public (among `2 ^ d` distinct nodes of the binary tree one has depth `≥ d`); the **iteration bound**
  `IsRun.exists_lt_two_pow_incumbent_sub_bound_le` for a gap `f (x k) - β (sel k) ≤ ω (diam)` with `ω` monotone on
  `[0, ∞)` (stopping test at some `k < 2 ^ (n m)` if `ω (‖b - a‖ / 2 ^ m) ≤ ε`) and its explicit form
  `IsRun.exists_lt_incumbent_sub_bound_le_rpow` for `ω t = C t ^ α`, any `α > 0`
  (`k < max 1 (2 ^ n (C ‖b - a‖ ^ α / ε) ^ (n / α))`); the two Lipschitz iteration bounds are re-derived from them
  with unchanged statements; the **rate of the lower bounds** `IsRun.sub_bound_le` (bounds that do not decrease to
  feasible children, a feasible `y` with `f y - β p ≤ ω (diam)` in every feasible node:
  `m - β (sel k) ≤ ω (‖b - a‖ / 2 ^ ⌊⌊log₂ (k + 1)⌋ / n⌋)`) and `IsRun.sub_bound_le_rpow`
  (`≤ C (2 ‖b - a‖) ^ α (k + 1) ^ (-α / n)`). `IsExhaustive.tendsto_ediam_of_tendsto_length`,
  `IsConsistent.exists_forall_sub_lt` (uniform consistency on an exhaustive subdivision), the level set lemma
  `exists_pos_forall_infDist_lt` (compact `D`, lsc `f`: points of value `≤ min + δ` are within `ε` of the set `M` of
  minimizers; not in Mathlib) and **`IsRun.eventually_forall_infDist_lt`** (the selected sets converge to `M`).
  `isConsistent_neg_comp` (values at points as upper bounds, for `f` uniformly continuous),
  `IsRun.bound_eq_of_eventually_mem` (a node that stays in every partition from some step on and is never cut off
  has bound exactly `min`). **Cut-off lists** (Moore–Kearfott–Cloud, Algorithm 11.1, Section 11.2.1): the predicate
  `IsCutoffList D f S β U L` (`L 0 = {[]}`, every node of `L (k + 1)` a child of a node of `L k` with `β q ≤ U (k + 1)`,
  and every child that contains a feasible global minimizer and passes the test is kept) with
  `IsCutoffList.subset_iUnion` (no minimizer is lost if `U k ≥ min`, as stated by MKC on p. 161),
  `IsCutoffList.eventually_forall_infDist_lt`, **`IsCutoffList.tendsto_hausdorffDist`** (`U k → min`: the union of
  the feasible parts `S p ∩ D` of the listed sets tends to `M` in the Hausdorff distance),
  `IsCutoffList.tendsto_hausdorffDist_of_nonempty` (the same for the whole sets `S p` when every listed node is
  feasible, for example when infeasible nodes are deleted) and `IsCutoffList.diam_le` (`‖b - a‖ / 2 ^ ⌊k / n⌋` on the
  bisection tree). Instances: `cutoffList β U` (fixed upper bounds, `isCutoffList_cutoffList`,
  `exists_mem_cutoffList`) and the breadth-first method `cutoffNodes D S β u` with its upper bounds
  `cutoffUpper D S β u` (the least `u q` of the feasible nodes generated so far, updated once per generation;
  infeasible children are deleted), with `isCutoffList_cutoffNodes`, `antitone_cutoffUpper`, `le_cutoffUpper`,
  `tendsto_cutoffUpper`, `nonempty_of_mem_cutoffNodes` and `exists_isMinOn_and_tendsto_cutoffUpper` (for `u`
  consistent from above). FIFO processing of the list visits the nodes generation by generation on any tree; MKC's
  box-by-box update of `UF*` is covered by the predicate with `U (k + 1)` the value of `UF*` before generation `k`.
  **Inclusion functions** (`IntervalGlobalOptimization.lean`, boxes as pairs of corners with the sup norm), all four
  predicates structures: `IsInclusionFunction f a b F` (the conclusion of MKC Theorem 5.1),
  `IsInclusionIsotone F a b` (MKC Definition 5.4), `HasInclusionModulus f a b F ω` (endpoint form with a general
  modulus `ω`; the endpoint form is the distance (6.3) of MKC Section 6.1 between `F B` and the range when `f` attains
  its extrema on `B`; excess width (MKC Definition 6.4) and this distance agree up to the factor `2`) and its special
  case `HasInclusionOrder f a b F C α` (`ω t = C t ^ α`, an abbreviation), `HasWidthModulus F a b ω` and
  `HasWidthOrder F a b C α` (width form, a Lipschitz interval extension of MKC Definition 6.1 for `α = 1`) with
  `HasWidthModulus.hasInclusionModulus`; bridges to interval vectors `IsInclusionFunction.mem_of_le`,
  `isInclusionFunction_of_box`, `isInclusionIsotone_of_box`; `inclusionBound`, `inclusionUpperBound` on the bisection
  tree, `isLowerBound_inclusionBound`, `inclusionBound_le_cons`, `inclusionUpperBound_cons_le`,
  `isConsistent_inclusionBound`, `isConsistent_neg_inclusionUpperBound` (any modulus `ω → 0`, `f` continuous on the
  box), the bridges `IsInclusionFunction.isBoxRelaxation` (gap `ω t + ω' t`) and `HasWidthModulus.isBoxRelaxation`
  (gap `ω t`) with `relaxationBoxBound_const`. **Moore–Skelboe with an inclusion function** (MKC Algorithm 6.1,
  Section 6.4), any modulus `ω → 0`: `exists_isMinOn_and_tendsto_inclusion` (any run with these bounds, closed
  `D ⊆ Icc a b`: lower endpoints, upper endpoints of the leading boxes, the least upper endpoint so far and the
  incumbent tend to `min`, with the enclosure), `eventually_forall_infDist_lt_inclusion` (the leading boxes converge
  to `M`); for order `α`: `sub_inclusionBound_le` (rate in the endpoint form, isotone `F`, `D = Icc a b`, since a
  point of the endpoint form may lie outside a smaller `D`), `sub_inclusionBound_le_of_hasWidthOrder` (rate in the
  width form, any `D ⊆ Icc a b`) and `exists_lt_incumbent_sub_inclusionBound_le` (iteration bound, width form).
  **Counterexample** `exists_isRun_not_tendsto_hausdorffDist` (checked in Lean): `f y = y 0` (continuous) on
  `[0, 1]`, `F B = [B.1 0 - w, B.2 0]` (isotone, order `1` in the endpoint form, width order `C = 2`), the best-first
  run `bestFirstPrunedPartition` with the centers, whose deletion keeps `q` iff `β q ≤ incumbent`: the boxes
  `[0, 2⁻ᵏ]` are selected one after the other, `[1/2, 1]` stays in every partition and is never selected, its bound
  is exactly `0 = min`, and the Hausdorff distance to `M = {0}` stays `≥ 1`. **Breadth-first** `inclusionCutoffUpper`
  and `inclusionCutoffList` (instances of `cutoffUpper`, `cutoffNodes`) with
  `exists_isMinOn_and_tendsto_inclusionCutoffList` (closed nonempty `D`, any modulus `ω → 0`; upper bounds from the
  upper endpoints; decreasing upper bounds; Hausdorff convergence of the whole listed boxes). **Instances**:
  `naturalInclusion e` (`isInclusionFunction_`, `isInclusionIsotone_`, `exists_hasWidthModulus_naturalInclusion`
  from `exists_length_intervalEval_le_modulus`, `exists_hasWidthOrder_naturalInclusion` with order `1` under
  `SqrtArgPos`; `inclusionBound_naturalInclusion`: the bounds equal `intervalBound`, `intervalUpperBound` as
  functions, without hypotheses), `exists_isMinOn_and_tendsto_intervalCutoffList` (now a corollary of the inclusion
  version through the modulus), `meanValueInclusion f G` (`isInclusionFunction_`,
  `hasInclusionOrder_meanValueInclusion` with order `2` and constant `n L`, **`isInclusionIsotone_meanValueInclusion`**
  for derivative enclosures `G` monotone on subboxes, proved from first principles: the endpoints are
  `f c ∓ ∑ |G i| r i`, and `|f c' - f c| ≤ ∑ |G i| |c' i - c i|` with `|c' i - c i| + r' i ≤ r i`;
  `inclusionBound_meanValueInclusion` = `meanValueBound` by `rfl`; `sub_meanValueBound_le`: rate
  `O(k ^ (-2 / n))` of best-first with the mean value form). Witnesses in `verify/NonVacuity.lean`: `x * x - x` on
  `[0, 2]` (width order `C = 5`, hence an endpoint modulus; rate `20 / (k + 1)`, iteration bound for `ε = 1/10`),
  `(x * x - 1)²` on `[-2, 2]` (both minimizers `±1` in every list, decreasing upper bounds, Hausdorff convergence to
  `{-1, 1}`; `cutoffList` and `inclusionCutoffList` are cut-off lists) and `x²` on `[0, 1]` with `G X = X + X`
  (mean value form isotone, order `2`, rate `8 / (k + 1)²`). **Reviews** (Claude and Gemini) acted on: general
  modulus (`HasInclusionModulus`, the natural extension as an instance without duplicated proofs), `IsCutoffList`
  with the corollary for the whole boxes, isotonicity of the mean value form with the order-`2` rate, the width-form
  relaxation and rate on any `D`, `inclusionBound_naturalInclusion` without hypotheses, the counterexample with
  continuity and the width form and the exact bound of the surviving box, `antitone_cutoffUpper`, structures for the
  predicates with bridges to interval vectors, MKC citations checked on the pages (Definitions 5.3, 5.4, 6.1, 6.4,
  Theorem 5.1, (6.3), Sections 6.1, 6.4, 11.2.1), docstring fixes. Removed: `intervalCutoffUpper`,
  `intervalCutoffList`, `isConsistent_neg_intervalUpperBound` (instances of the inclusion versions),
  `subset_iUnion_cutoffList`, `eventually_forall_infDist_lt_cutoffList`, `tendsto_hausdorffDist_cutoffList`,
  `diam_le_of_mem_cutoffList`, `length_of_mem_cutoffList`, `cutoffList_cutoffUpper` (now `IsCutoffList` lemmas).
  Not followed: no iteration bound in the endpoint form or for the mean value form (the stopping test compares with
  the incumbent values at evaluated points, which the endpoint form does not control; the rate holds); the source of
  the isotonicity of the mean value form (a reviewer named Caprani–Madsen 1980) is not cited, since it could not be
  checked here; the deletion of boxes without a global minimizer (item 5) stays left out, but `IsRun.bound_le`
  survives it when `f` attains its minimum (a box that contains a minimizer is never deleted, so the minimizer stays
  in a box of the partition), as noted in `BranchAndBound.lean`. The citation of `IntervalBranchAndBound.lean` was
  corrected (Algorithm 11.1 is the breadth-first list of Section 11.2.1; best-first is Algorithm 6.1 of Section 6.4);
  MKC test 2 defines `UF*` from enclosures of point values, while the algorithm updates it with `UF X₁` for a feasible
  center, both valid upper bounds (not a finding; `cutoffUpper` allows any upper bounds of the feasible nodes).
  Ratschek–Rokne 1984/1988 and Ichida–Fujii 1979 (new in `references.bib`, checked at Crossref) are not available
  here; they are cited for the topic without theorem numbers, and all statements are proved from first principles.
  Left out: item 5 of the brief (deletion of boxes without a global minimizer: a run predicate with a weaker deletion
  rule, the monotonicity test, the Newton test on interior boxes; the implementation note "Interval Newton" of
  `BranchAndBound.lean` is unchanged), the Ichida–Fujii selection details, Hansen's algorithm, feasibility tests for
  interval constraints (only a closed feasible subset of the box), computable (dyadic) versions, and an explicit
  box-by-box update of `UF*` (generation-wise here; covered by `IsCutoffList`). Mathlib (searched 2026-12-16; PRs of
  any state for inclusion function, interval branch and bound, Moore Skelboe, Hausdorff distance, branch and bound,
  global optimization, interval arithmetic) has `Metric.infDist`, `Metric.hausdorffDist`, `NonemptyInterval` and the
  `inclusion` tactic for numerical goals, and nothing on inclusion functions as objects, their order, or interval
  global optimization; no relevant open PR. optlib has nothing; in ReasBook nothing on interval methods was found (text
  search of its version branches, 2026-12-26). Nothing adapted.
- [x] F2. Neumaier's interval Gauss–Seidel and fixed point forms for linear systems (Sections 4.3, 4.4) and the
  Gauss inverse versus the fixed point inverse (Section 4.5). Done in `IntervalGaussSeidel.lean`. **Scalar operator**
  `gaussSeidelHull a b x = Γ(a, b, x)`, defined as the hull (`intervalHull`) of the truncated solution set (Neumaier's
  (4)), with values in Mathlib's `Interval ℝ`; the formulas (5) (`gaussSeidelHull_of_zero_notMem`, the cases
  `0 ∈ a`), Propositions 4.3.1, 4.3.2, (7) to (14) (`mem_gaussSeidelHull`, `gaussSeidelHull_le`,
  `zero_notMem_and_eq_div_of_gaussSeidelHull_eq`, `le_div_of_le_gaussSeidelHull`, `gaussSeidelHull_one`,
  `gaussSeidelHull_eq_bot_iff`, `gaussSeidelHull_mono`, `gaussSeidelHull_eq_of_eq`, `gaussSeidelHull_le_sub` for
  `a ⊆ a' + a''`) and Lemma 4.5.10 (`le_div_sub_mul`). **Vector operator** `gaussSeidelOp A b l X` (15), rows in the
  order of a list, `Option`-valued; Proposition 4.3.4 (16) to (20) (`gaussSeidelOp_le`,
  `exists_gaussSeidelOp_eq_some_of_mem_solutionSet`, `gaussSeidelOp_one_apply`, `gaussSeidelOp_eq_none_of_inf_eq_bot`,
  `gaussSeidelOp_mono`, `gaussSeidelOp_le_splitting`); **Theorem 4.3.5** (`gaussSeidelIter_le_splittingIter`,
  `gaussSeidelIter_le_krawczykIter`); Proposition 4.3.7 (`exists_gaussSeidelOp_zero_eq_self`), 4.3.11
  (`comparison_mulVec_mag_le`), Corollary 4.3.12 (`IsHMatrix.mag_le_of_gaussSeidelOp_eq_self`). **Bridge**:
  `hansenSengupta_zero_eq_gaussSeidelOp` (the Hansen–Sengupta operator at `x₀ = 0` is `Γ(G, -b, ·)` when no `Gᵢᵢ`
  contains `0`); the docstrings of `HansenSengupta.lean` and `isUnit_of_hansenSengupta` point to it. **Fixed point
  inverse** `fixedPointInv A b h` for H-matrices, the unique fixed point of the Jacobi operator `jacobiOp`: existence
  (`IsHMatrix.exists_jacobiOp_eq_self`, nested Jacobi iteration from `⟨A⟩⁻¹ |b| [-1, 1]` with a sup/inf limit; the
  limit is a fixed point because `J` contracts the `excess`), uniqueness (`IsHMatrix.eq_fixedPointInv_iff`), the
  implications (8) of Theorem 4.4.1 for the Jacobi splitting (`IsHMatrix.fixedPointInv_le`,
  `IsHMatrix.le_fixedPointInv`), Theorem 4.4.4 (ii) for vectors (`mag_fixedPointInv_le`, equality for symmetric `b`:
  `fixedPointInv_symmInterval`), (iii) (`IsHMatrix.fixedPointInv_mono`, `IsHMatrix.hull_le_fixedPointInv`), (iv) for
  thin `b` (`fixedPointInv_map_pure`); Theorem 4.4.5 (i) (18) to (20); **Barth–Nuding** 4.4.8
  (`IsMMatrix.fixedPointInv_eq_hull`); **Theorem 4.4.9** (21) (`hull_le_fixedPointInv_matMul`, with the key estimate
  (23) `mig_mul_mag_sub_mid_le`; `A` regular follows from `C A` H-matrix) and (22) (`rad_fixedPointInv_matMul_le`,
  with an upper bound `r` of the radii in place of the maximum norm). **Theorem 4.5.11** (20)
  (`IsHMatrix.gaussInv_le_fixedPointInv`, by induction through the Schur complement in the form `Aᴳ b ⊆ J(Aᴳ b)`;
  Neumaier's induction compares with the formulas of 4.4.10 instead).
  **Finding: Theorem 4.5.12 is false as stated** (`not_forall_rad_gaussInv_le`): for `C = I`,
  `A = ([2, 3], 1; 1, 2)` (strictly diagonally dominant, `β = 1/2`), `b = (1, 2)` the solution set is `{(0, 1)}`
  (`hull_counterexample_le`), but `Aᴳ b = ([-1/18, 1/20], [9/10, 10/9])` (`gaussInv_counterexample`, exact rational
  arithmetic); the negated statement carries all hypotheses (`CA` H-matrix and strictly diagonally dominant, `C`
  invertible, `0 ≤ β < 1`),
  so (23) fails; `Aᶠ b` is thin there, as 4.4.9 says. The proof applies 4.4.9 to the matrix `B` with off-diagonal
  entries `[-1, 1] (CA)ᵢₖ`, which bounds `Bᶠ (Cb)` by the hull of `Σ(B, Cb)`, not of `Σ(A, b)`. Corrected:
  `rad_gaussInv_le_of_mid_eq_zero` adds that `mid (C A)` is diagonal. The "in particular" clause (24), `C = Ǎ⁻¹` with
  `‖|Ǎ⁻¹| rad A‖∞ ≤ β < 1`, is correct as printed: `rad_gaussInv_le_of_inv_mid` (via `map_mid_matMul_inv`,
  `map_rad_matMul_inv`, `isStrictlyDiagDominant_matMul_inv`, `sum_mag_div_mig_le_of_map_mid_eq_one`). Theorem 4.5.13
  (not formalized) uses the same passage to `B` but survives it (4.4.11 for `B` involves only `rad (Cb)` and
  `‖B - I‖ = ‖CA - I‖`). Literature search (Neumaier's publication page, errata, citing works on preconditioned
  interval Gauss elimination; Mayer's 2017 book was not consulted): no correction found. In `FINDINGS.md`.
  **Finding: Corollary 4.4.7 is false as printed** (`A` where `CA` is meant):
  `not_forall_fixedPointInv_le_of_krawczyk` ((i), `C = 0`) and `not_forall_isHMatrix_of_krawczyk_lt` ((ii), thin
  `A = (1, 2; 2, 1)`, `C = A⁻¹`); in `FINDINGS.md`. Non-vacuity: both halves
  of Example 4.3.6 (Gauss–Seidel and Krawczyk with `C = 1`), Example 4.3.3 (ii), the thin H-matrix `fpH` that is not
  an M-matrix, Barth–Nuding on the M-matrix `geT` with `b ∋ 0` not symmetric, 4.4.9 on the counterexample (`Aᶠ b`
  thin), the corrected 4.5.12 on the diagonal-midpoint matrix `gdA`, and case (24) on the counterexample
  preconditioned with `Ǎ⁻¹ = (1/2, -1/4; -1/4, 5/8)` (`β = 1/4`, `(C A)ᴳ (C b)` thin). Left out: Examples 4.3.3 (i),
  (iii);
  Lemma 4.3.8, Theorem 4.3.9, Corollary 4.3.10 and Theorem 4.4.5 (ii) (a limit argument for the Gauss–Seidel
  iteration on arbitrary boxes; so `isUnit_of_hansenSengupta` still does not conclude the H-property);
  Proposition 4.3.13 and Corollaries 4.3.14, 4.3.15 (`r*(A)`, radius estimates of products); Corollary 4.4.6 (limit
  of the iteration) and 4.4.7 with `CA`, `Cb`; Theorem 4.4.10 (used in Neumaier's proof of 4.5.11, not needed here),
  4.4.11, Thiel's 4.4.12, Corollary 4.4.13,
  the equality (21) of 4.5.11, Theorems 4.5.13 to 4.5.15; sublinear maps (Theorems 4.4.1 to 4.4.3); the translation
  `H(x₀, X) = x₀ + Γ(G, -b, X - x₀)` for general `x₀`. Mathlib (searched 2026-12-16; PRs of any state for
  Gauss-Seidel, Gauss-Seidel interval, Jacobi iteration, fixed point inverse, H-matrix, interval matrix, Schur
  complement, inclusion function, interval branch and bound, Moore Skelboe, Hausdorff distance): no interval
  matrices, no interval Gauss–Seidel or Jacobi iteration, no H-matrices; no relevant open PR. Nothing adapted.
  **Reviews** (Claude, Gemini; acted on in "M18-F2: act on the reviews"): the negated 4.5.12 carries all hypotheses;
  corollary for case (24) with a non-vacuity example; `isRegular_of_isHMatrix_matMul` dropped for
  `IsRegular.of_matMul_map_pure`; docstrings of 4.4.9, 4.5.11 and two citation links fixed. Generic helpers moved:
  `intervalHull` and the facts about points of interval operations (`IntervalArith.mul_comm`, formerly `mul_swap`,
  `exists_eq_sub_of_mem_sub`, `exists_eq_sum_mul_of_mem`, the endpoint lemmas `exists_*_eq_of_*`, `le_add_sub`,
  `pure_le_iff_mem`, `le_pure_of_forall`, `mig_eq_zero_of_zero_mem`, `abs_mag`) to `IntervalArithmetic.lean`;
  `mag_div_eq`, `rad_le_mag_sub_pure` and the thin-preconditioner lemmas `exists_eq_sum_of_mem_matMul_map_pure`,
  `exists_eq_sum_of_mem_mulVec_map_pure` to `IntervalLinearSystems.lean`; the `symmInterval` algebra,
  `one_mem_matrixBox_one` and `IsMMatrix.le_inv_mulVec` (formerly `le_inv_mulVec_of_isMMatrix`) to `MMatrices.lean`;
  `add_le_mag_add_symmInterval` in `IntervalPreconditioning.lean` now follows from `mag_sub_symmInterval`. Left in
  place, being specific to this file: `excess`, `update_le_update`, `mulVec_of_ite_apply`,
  `div_sub_sum_eq_of_mulVec_eq`, `sum_erase_succ_eq`, `sum_erase_zero_eq`. Not done (optional review items, for a
  later package): the Hansen–Sengupta bridge for general `x₀`; a `boxLimit` shared with `krawczykLimit` and the lemma
  that `gaussSeidelIter` stays `some` when `Σ ∩ x ≠ ∅`; Corollary 4.4.6 (convergence of the Gauss–Seidel iteration from
  `Aᶠ b ≤ X₀` via the excess). Each needs new infrastructure (a translation lemma for `Γ`, a limit construction
  for `Option`-valued nested iterations) beyond the scope of the review fixes.
- [x] G. cutting and successive approximation methods for concave minimization ([HT, Chapters V, VI]). Done in
  `ConcaveCuttingPlanes.lean` and `ConcaveSuccessiveApproximation.lean`. **Chapter V**: finiteness of the cutting
  algorithm with bounded cuts (Theorem V.2; for bounded `D` in a proper space) and its stopping test; the sufficient
  condition for optimality (Theorem V.1, in `ConcavityCuts.lean`);
  active constraints, faces and extreme faces relative to a set (Definition V.2, Proposition V.2), facial cuts and what
  they keep (Proposition V.4), finiteness of the facial cut algorithm (Theorem V.3); the generating function
  `inf_v F x v` (Propositions V.6, V.7), the deeper cut (Theorem V.4, Corollary V.1), Konno's quadratic case
  (Propositions V.8, V.9); finiteness of cut and split (Proposition V.5), whose published proof has a gap, repaired
  here. **Chapter VI**: Proposition VI.1 in any real vector space, Corollary VI.1 for `conv V + cone U`; outer
  approximation with `m` linear constraints ends after at most `m` steps (Theorems VI.1, VI.4); outer approximation of
  an unbounded convex set (Lemmas VI.1–VI.3, Theorem VI.2; the hypothesis there admits constant functions, for which it
  fails, see `FINDINGS.md`); polyhedral annexation (Proposition VI.4, the polar of an annexed polytope, Phase II of Theorem VI.3); the
  Falk–Hoffman relaxation as a linear program and its stop (Proposition VI.7, Algorithm VI.4); the concave interpolant
  (Proposition VI.10) and finiteness of polyhedral underestimation (Theorem VI.5). Left out: results on how
  to compute the objects by linear programs (Procedure I, Propositions V.3, V.10; bilinear programming cuts V.4.3); the
  extension of concave functions (V.1); the bounded convergence principle for general cuts (Lemma III.2); minima over
  general closed convex sets (Proposition VI.2); updates of vertex sets, facet–vertex duality (VI.5, Corollary VI.2), the restarts of annexation, constraint dropping (VI.3),
  the error estimate VI.6; Rosen's algorithm (Section VI.3.3); the facets of trunks, the dual form VI.13 and the
  separable case VI.14 (Sections VI.4.2–VI.4.6). Mathlib search of 2026-12-22 ("cutting
  plane", "concave minimization", "extreme point polyhedron", "outer approximation", "recession cone"): nothing
  in master or open PRs.
- [x] H1. normal subdivisions and the normal rectangular algorithm ([HT, Sections VII.1, VII.4]). Done in a new
  section of `BranchAndBound.lean` and in `RectangularBranchAndBound.lean`. **Normal subdivisions**
  (`BranchAndBound.lean`): the predicate `IsNormal D f S β pt` (along every nested sequence of nodes with feasible
  points, `f (pt (p n)) - β (p n) < ε` frequently, for every `ε > 0`: the one-sided form of the `lim inf |·|`
  of [HT, Definitions VII.4, VII.7], equal to it for lower bounds; that the cone condition of Definition VII.1
  implies it is left to H2), `IsNormal.of_tendsto`;
  **`IsRun.isConsistentRun_of_isNormal_of_incumbent_le`** (lower bounds that do not decrease to children with a
  feasible point, a normal subdivision and an incumbent at most `f (pt (sel k))` give a run consistent in the sense
  of Horst and Tuy, so all convergence theorems of HT's form apply; the step from normality to convergence in
  Theorems VII.8 and VII.11) and its form `IsRun.isConsistentRun_of_isNormal` for evaluated points at least as good
  as `pt (sel k)`, with `IsRun.strictMono_of_nested` (a child is selected after its parent);
  `IsRun.exists_isMinOn_and_tendsto_of_isConsistentRun` (compact `D`, lower semicontinuous `f`, bounds that
  increase to children); `IsConsistentOnPaths.isNormal`, `IsConsistent.isNormal` (exhaustive implies normal,
  Corollary VII.5 (1); the conical Corollary VII.1 (1) is for H2, as cones do not shrink); witness
  `isNormal_lipschitzBound`. The API takes any tree `List ι → Set X` and any evaluation points,
  so the conical and simplicial algorithms of H2 can use it. **Rectangular algorithm**
  (`RectangularBranchAndBound.lean`): `secant g r s t` through Mathlib's `slope` (no junk on degenerate intervals),
  `ConcaveOn.secant_le`, `ConcaveOn.secant_le_secant` (secants on subintervals lie above), `sub_secant_le_add` (the
  gap of a secant near an endpoint, for a modulus of continuity), `exists_modulus_of_continuousOn_Icc`; boxes cut by
  hyperplanes `Box.cut B j w c` (cut value clamped into the edge), the tree `Box.cutTree rule a b` for any rule
  `rule B = (j, w)`, `Box.cutSet`, `isSubdivision_cutSet`, `Box.antitone_cutTree_snd_sub_fst`, and longest-edge
  bisection as an instance (`Box.bisectionRule`, `Box.bisectionTree_eq_cutTree`). The **Falk–Soland relaxation**
  `falkSolandRelax f B` (sum of the secants), `falkSolandBound D f B` (its infimum over the feasible part, an
  instance of `relaxationBoxBound`), `falkSolandGap`; `falkSolandRelax_eq_convexEnvelope` ([HT, (37)], from
  `convexEnvelope_pi_sum`, also on boxes with degenerate edges), `falkSolandBound_le`,
  `falkSolandBound_le_falkSolandBound`,
  `exists_isBoxRelaxation_falkSolandRelax`. The **ω-subdivision**: `IsFalkSolandPoint D f pt` (feasible minimizers
  of the relaxation, HT's `ω(M)`, any minimizer), `IsFalkSolandRule D f pt rule` (rule (i) of Proposition VII.17),
  instances `falkSolandPoint`, `falkSolandRule` for closed `D`; **`isNormal_falkSoland`** (Proposition VII.17 (i),
  one-sided, for summands only continuous on the edges); `isRun_falkSoland` (the best-first run with deletion on
  any cut tree); for every cut tree that is normal for the minimizers: `isConsistentRun_falkSolandBound`,
  `exists_isMinOn_and_tendsto_falkSolandBound`, `isMinOn_of_mapClusterPt_of_le_incumbent_falkSolandBound`,
  `eventually_incumbent_sub_bound_le_falkSolandBound`, `exists_incumbent_sub_bound_le_falkSolandBound`; for rule (i):
  `isConsistentRun_falkSoland`, **`exists_isMinOn_and_tendsto_falkSoland`** (Theorem VII.11 with Corollary VII.9:
  a minimizer exists, the selected bounds increase and the incumbent values decrease to `min F`),
  `isMinOn_of_mapClusterPt_of_le_incumbent_falkSoland` (cluster points of the incumbent points are global
  minimizers, HT's statement), `eventually_incumbent_sub_bound_le_falkSoland`,
  `exists_incumbent_sub_bound_le_falkSoland` (HT's "infinite only if `ε = 0`"). **Rule (ii)**:
  `IsMidpointRule D f pt σ rule`, `midpointRule σ`,
  `isNormal_falkSoland_of_isMidpointRule` (Proposition VII.17 (ii), from (40) alone),
  `isConsistentRun_falkSoland_of_isMidpointRule`, `exists_isMinOn_and_tendsto_falkSoland_of_isMidpointRule`,
  `isMinOn_of_mapClusterPt_of_le_incumbent_falkSoland_of_isMidpointRule`,
  `exists_incumbent_sub_bound_le_falkSoland_of_isMidpointRule`. **Longest-edge bisection**:
  `exists_isMinOn_and_tendsto_falkSoland_bisection`, a corollary of the box relaxation theorems; it cuts like
  rule (ii) with `σ_j = s_j - r_j`, but these need not bound the gaps as (40) asks (the brief's "it is rule (ii)"
  holds only for such summands; `√t` on `[0, s]` has gap `√s / 4 > s` at `s / 4`), so its convergence comes from
  exhaustiveness. **Proposition VII.18** (Kalantari–Rosen) for summands `q j t - c j / 2 t²`, `c ≥ 0`:
  `concaveOn_quadratic`, `secant_quadratic`, `falkSolandRelax_quadratic_eq_alphaBB` (the relaxation is
  `alphaBB` with `α = c / 2`, (45)), `alphaBB_quadratic_eq_convexEnvelope` (Proposition VII.18 (1)),
  `sub_falkSolandRelax_quadratic` ((48)), `sub_falkSolandRelax_quadratic_le`
  ((46)), `sub_falkSolandRelax_quadratic_midpoint`, `isMaxOn_sub_falkSolandRelax_quadratic` (the maximum
  `∑ c j (s j - r j)² / 8` at the center); `falkSolandGap_quadratic_le`, `isMidpointRule_quadratic`,
  `tendsto_kalantariRosen` (the estimates (49) satisfy (40)) and **`exists_isMinOn_and_tendsto_kalantariRosen`**
  (Algorithm VII.7 in separated coordinates, for every rule (ii) with these estimates, any tie-breaking).
  **Weaker hypotheses** than HT (in `FINDINGS.md`): Theorem VII.11 and Corollary VII.9 for any closed `D` (HT: a
  polytope) and any feasible minimizer of the relaxation (HT: a basic optimal solution); the one-sided normality
  needs only continuity of the summands for rule (i) and only (40) for rule (ii). Without concavity the gaps can be
  negative and HT's absolute form can fail (`f₀ = 0`, `f₁ t = (t - 1/2)²` on `[0, 1]²`, `D = [0, 1] × {1/2}`: the
  gap stays `-1/4`). HT's proof of Proposition VII.17 (i) (p. 370; `c₁`, `d₁` there are the root edge of (SCP), not
  defined in the proof) takes the previous term `ω₁ʰ⁻¹` of a convergent subsequence as an endpoint of the current
  edge, true only for consecutive cuts of that edge (also in the case `ω̄₁ = c₁`); the step is easily repaired, as
  by nestedness `ω₁ʰ⁻¹` lies outside the open edge and `|ω₁ʰ - ω₁ʰ⁻¹| → 0` along the subsequence (so a reviewer's
  objection that cut points may alternate between the ends does not apply). Its Lipschitz argument on compact
  subintervals of `(c₁, d₁)` misses edges with `r₁ʰ = c₁`, a minor point (the limit edge is then nondegenerate).
  The proof here needs no subsequence (decrements of the edge lengths tend to `0`, uniform continuity). **Book
  check** (page images, pp. 298, 344, 366–380): the
  `lim inf` in Definitions VII.1, VII.4, VII.7 confirmed; p. 371 swaps the names of rules (i) and (ii) (p. 374 is
  right, p. 377 runs rule (ii) as "bisection", p. 379 introduces the ω-subdivision run by "applying rule (ii)");
  p. 374 cites "Corollary VII.8" for Corollary VII.9; Algorithm VII.6 subdivides in Step 4, not "Step 5"
  (pp. 368, 371); on p. 374 the maximal product `(t - r_j)(s_j - t)` is `(s_j - r_j)² / 4`, printed `½ (s_j - r_j)²`
  ((46) is right). New: in the ω-subdivision run of Example VII.2 (p. 379), `M₁` is cut at `ω¹ = (7, 3)` along
  `j₁ = 1`, but the gaps there are `7` and `12`, so rule (i) cuts along `j = 2` (checked in Lean: every
  `IsFalkSolandRule` for the example cuts along the second coordinate); `j₁ = 1` fits the tie `16 = 16` of the
  estimates (49) of rule (ii), which however cuts at the midpoint. Slips in the text, recorded in the module
  docstring only. Non-vacuity: `isNormal_lipschitzBound` for `‖x‖` on the unit square; Example VII.2 (`-x₁² - 4x₂²`
  on the pentagon in `[0, 8] × [0, 4]`): first bound `-104` at `(7, 3)` (certificate `6 (x₁ + x₂ ≤ 10) +
  2 (x₁ + 5 x₂ ≤ 22)`), `(7, 3)` the unique minimizer of the relaxation, the minimum `-85` (by `nlinarith`), gaps
  `7`, `12` and the forced index, the maximal gap `32` at the center, `exists_isMinOn_and_tendsto_falkSoland` for
  `isRun_falkSoland` with `falkSolandRule`, `exists_isMinOn_and_tendsto_kalantariRosen` for `isRun_falkSoland` with
  `midpointRule` and `isMidpointRule_quadratic`. Left out (H1 part): the reduction of a concave quadratic to
  separable form by `C`-conjugate
  directions (Algorithm VII.7's change of variables); the finite "complete" algorithm of Falk and Soland
  (Section VI.4.6); HT's deletion `β(M) ≥ f(xᵏ) - ε` (the strict rule of `IsRun`, with the stopping test, covers
  it); incumbent updates from all new boxes (only lowers the incumbent earlier); pieces of uncertain feasibility.
  New references (checked at Crossref): `FalkSoland1969`, `KalantariRosen1987`. Mathlib (searched 2026-12-17; PRs of
  any state for Falk Soland, branch and bound, exhaustive subdivision, conical subdivision, simplicial cone, normal
  subdivision, rectangular subdivision, concave minimization, separable concave): `slope` and slope monotonicity
  (`ConvexOn.secant_mono`), no secant lower bound in this form, no subdivisions, normality or branch and bound; the
  only hits are #32355 (simplicial pointed cones, merged) and #46658 (tensor products of simplicial cones), both
  unrelated. optlib has nothing; in ReasBook branch and bound was found only for mixed integer linear programs (a
  definition; text search of its version branches, 2026-12-26). Nothing adapted. **Reviews** (Claude, Gemini; both
  confirmed the book claims and found no false or
  vacuous statement), acted on: one-sided normality documented (`IsNormal`, module docstring, `FINDINGS.md`, here);
  the docstring of `Box.bisectionRule` no longer calls it rule (ii); `falkSolandRelax_eq_convexEnvelope` for every
  box with `B.1 ≤ B.2`, with `alphaBB_quadratic_eq_convexEnvelope`; the conditions of `IsFalkSolandRule`,
  `IsMidpointRule` and the hypothesis (40) only on boxes with a feasible point (so `σ` may be the gap itself);
  endpoint cuts noted (HT ask for the open edge); `isRun_falkSoland` from `IsFalkSolandPoint` for any rule; the
  Kalantari–Rosen theorem for every rule (ii) with the estimates (49); the generic `…_falkSolandBound` theorems for
  normal cut trees, with the rule (i) and rule (ii) theorems as corollaries (rule (ii) companions added);
  `isConsistentRun_of_isNormal_of_incumbent_le`, `IsNormal.of_tendsto`,
  `IsRun.exists_isMinOn_and_tendsto_of_isConsistentRun` for H2; citations of Corollaries VII.1 (1), VII.5 (1) and
  of Definition VII.1 corrected; "not exhaustive in general", rules depend only on the box (hybrid processes would
  need node-dependent rules), the p. 370 remarks reworded after checking the page, the incumbent update (Step 5
  of Algorithm VII.6, Step 2 of Algorithm VII.7), the monotonicity lemmas named in the convergence docstrings,
  NonVacuity notation `M₁`, `ω¹`; the shared setup of the two normality proofs is the private
  `exists_frequently_cut`; `slope_mul_sub` is private. Checked and unchanged: "Section VI.4.6" (p. 371 says
  "see VI.4.6", Section VI.4.6 "Separable Problems"). Not done (optional simplifications): `ConcaveOn.secant_le`
  from `ConvexOn.secant_mono` and `concaveOn_quadratic` from `Even.convexOn_pow` (the direct proofs are short and
  self-contained), `exists_modulus_of_continuousOn_Icc` for any compact set (no use for it yet).
- [x] H2. conical and simplicial partition methods ([HT, Sections IV.3, VII.1–VII.3]), on top of H1. Done in two new
  files. `SimplicialSubdivision.lean`: radial subdivision (`convexHull_subset_iUnion_update`, Proposition IV.1);
  `edgeMax` (`δ(i, Z)`), `farSet` (`I(Z)`), `IsNestedSeq`; **Proposition VII.4 with a rate**
  (`IsNestedSeq.diam_le_of_card_le`: `n` steps that replace an endpoint of a longest edge by a point with (4) shrink
  the diameter by `ρ`; `IsNestedSeq.tendsto_diam`, `exists_tendsto_of_tendsto_diam`), in any real normed space, with
  any replaced endpoint of a longest edge (more than Remarks VII.1 (i)); **Corollary VII.3** for simplices
  (`IsNestedSeq.tendsto_diam_of_isBisectionStep`, rate with `max ρ (√3 / 2)`; the Apollonius bound of Lemma VII.1 is
  public as `dist_midpoint_le_sqrt_three_div_two_mul`, `dist_midpoint_longestEdge_le` in
  `SimplicialBranchAndBound.lean`); **Utkin's class**: Lemmas VII.3, VII.4, VII.6 (`IsNestedSeq.edgeMax_succ_le`,
  `IsNestedSeq.diam_succ_lt_or_card_farSet_lt`, `IsNestedSeq.diam_add_le`: the factor `ρ` within `(n + 1) n / 2`
  steps; Lemma VII.5 is the private `exists_card_lt`), `IsUtkinPoint` (conditions (11), (12)), **Proposition VII.6**
  (`IsNestedSeq.tendsto_diam_of_isUtkinPoint`), Example VII.2 (`farCentroid`, `isUtkinPoint_farCentroid`); the
  `D`-bisection of the exact simplicial algorithm: `IsTrivial` (Definition VII.6), `IsTestIndex`, `IsDBisection`,
  **Proposition VII.10** (`IsTrivial.convexHull_inter_eq`), **the finding on Proposition VII.11**
  (`exists_htPotential_lt`: HT's `ρ(M)` drops from `3` to `2` for both children of a `D`-bisection of a simplex in
  `ℝ³₊`; the proof treats only an unchanged test index; corrected: `IsDBisection.lt_or_eq_and_lt`, the pair (test
  index, zeros) increases lexicographically), Corollaries VII.6, VII.7 (`length_le_of_isDBisection`: at most `n m`
  steps, `not_forall_isDBisection`, `exists_finset_isTrivial`). `ConicalBranchAndBound.lean`: `coneSet T p` (=
  `PointedCone.hull ℝ (range (T p))`), `IsSectionTree ℓ T` (section simplices in `ℓ = 1`), `mem_coneSet_iff`,
  `isSubdivision_coneSet`, `coneHeight` (HT's `μ(Q)`), `coneRegion`, `conicalBound` (the bound of the branch and bound
  variant of Section VII.1.8, plus `f 0`), `isLowerBound_conicalBound`, `conicalBound_le_cons`; `IsConeNormal`
  (Definition VII.1 for a fixed section hyperplane), **`isConeNormal_of_isExhaustive`** (Corollary VII.1 (1)),
  `IsConeNormal.isNormal` (the cone condition implies `IsNormal`), `isNormal_conicalBound`; `coneMaxPoint` (HT's
  `ω(Q)`), `conicalPoint`, `isRun_conical`; **convergence** (Theorem VII.3 in branch and bound form):
  `exists_isMinOn_and_tendsto_conical`, `isMinOn_of_mapClusterPt_of_le_incumbent_conical`,
  `exists_incumbent_sub_bound_le_conical`, and **the Thoai–Tuy algorithm** with conical bisection
  (`exists_isMinOn_and_tendsto_thoaiTuy`), for any compact `D` with `0 ∈ D` in a real normed space. NonVacuity: the
  process of Example VII.2 on a triangle (Propositions VII.4, VII.6, Lemma VII.6), a `D`-bisection with the corrected
  Proposition VII.11, and the Thoai–Tuy run and normality for `-‖x‖²` on a triangle. **Book checks** (recorded in the
  module docstrings and `FINDINGS.md`): Proposition VII.11 false as stated (literature: no erratum or later discussion
  found; Tuy–Horst 1988 only as abstract, Ban 1983/1986 not available); "(21)" for (28) on p. 354; Lemma VII.4 proof
  (p. 332) `ρ δ(i, Z_s) > δ(Z_s)` for `δ(i, Z_s) > ρ δ(Z_s)`; Example VII.2 (p. 335) bounds `‖vʲ - vⁱ‖` by `ρ δ(Z)`
  without justification (the claim holds); Example VII.2 is numbered twice (pp. 335, 377); p. 320 `β(Q) > α` should be
  `≥`; Step 2 of Algorithms VII.1* (p. 322) and VII.2 (p. 325) `≥` for `<`; rule (*) (p. 314) and the paragraph after
  it disagree on when to use ω-subdivision (Tuy 1991 not checked); the proof of Proposition VII.5 (p. 308) read, minor
  slips (see the Reviews below); Remark VII.5 (Jung's theorem, called "Young inequality") not formalized. **Left
  out**: the (DG) procedure and gauge form; HT's algorithms with generators on the level surface `f = γ` (Algorithms
  VII.1, VII.1*, VII.2 with phases and restarts, Theorems VII.1, VII.2, VII.4–VII.6): the theorems here are the branch
  and bound form with a fixed section hyperplane; normal but not exhaustive rules (ω-subdivision with the normality
  test, the basic NCS process, Proposition VII.5) and the hybrid processes of item 6 of the brief (Propositions VII.5,
  VII.9, Theorem VII.8, Lemma VII.2), which need node-dependent rules; Remark VII.5; unbounded domains, END processes,
  Algorithm VII.4 and Theorem VII.9; the ES branch and bound procedure (Proposition VII.12), the modified ES algorithm
  and Theorem VII.10. **Mathlib** (searched again 2026-12-17: conical subdivision, simplicial cone, exhaustive
  subdivision, Falk Soland, branch and bound, bisection simplex, radial subdivision, concave minimization, longest
  edge): no open PR; Mathlib has `PointedCone.IsSimplicial` (merged #32355; our cones need not have independent
  generators), and #46658 (tensor products of simplicial cones) is unrelated. optlib (`ClosedCone.lean`: finite unions
  of cones, for Farkas) has no subdivision or branch and bound code; in ReasBook no subdivision was found (text search
  of its version branches, 2026-12-26). Nothing adapted. New references:
  `TuyHorst1988`, `ThoaiTuy1980` (checked at Crossref). **Reviews** (Claude, Gemini; both found no false or vacuous
  statement and confirmed the finding on Proposition VII.11 and the other book claims), acted on in "M18-H2: act on
  the reviews": the potential is `n s + zeros` (`IsTestIndex.zeroCount_add_two_le`: at most `n - 1` zeros), so chains
  have at most `n m` steps, `(r - 1) m` for HT's `r` vertices next to the `m + r` of HT's argument, and
  `exists_dBisection_chain` attains it (`8` steps for `r = 3`, `m = 4`; in `FINDINGS.md`); "cover" instead of
  "partition" or "split" (disjoint relative interiors are not proved: nothing uses them);
  `exists_tendsto_of_tendsto_diam` without `CompleteSpace`, `IsBisectionStep` and its diameter bound in a normed
  space, the hypothesis (4) of `diam_le_of_card_le` only for `t ≤ s < t'`; a single cone layer `cone V` (=
  `PointedCone.hull`, any `AddCommGroup`) with coordinates, `cone_smul`, `cone_subset_iUnion_update`,
  `apply_eq_zero_iff_of_mem_cone`, `smul_mem_cone`, `mem_cone_iff_of_apply_eq_one`,
  `linearIndependent_of_affineIndependent` and the concavity-cut characterization
  `sum_smul_mem_convexHull_insert_zero_iff` (`←` from `Convex.add_sum_smul_mem` of `ConcavityCuts.lean`), with
  `coneSet T p = cone (T p)` and the tree lemmas derived from it; the convergence theorems take `IsConeNormal` and any
  feasible `w p` with the weak incumbent condition `incumbent ≤ f 0` and `≤ f (w (sel k))`, with
  `exists_isMinOn_and_tendsto_conical_of_isExhaustive` as the exhaustive corollary, and `isRun_conical` takes
  `D.Nonempty` and `pt` only on feasible cones; `radialTree` with `isSubdivision_radialTree`,
  `isExhaustive_radialTree` (Utkin's conditions on every simplex; children of weight `0` are points) and
  `isExhaustive_radialTree_utkinWeights` (Example VII.2); dedup: the radial, `edgeMax` and nested-sequence core moved
  to `SimplicialBranchAndBound.lean`, `convexHull_update_subset` for any index type, the bisection lemmas and the rate
  `diam_bisectionTree_le_of_length` derived from it and from `IsNestedSeq.diam_le_of_card_le` with `ρ = √3 / 2`
  (`diam_le_or_exists` removed), `affineMap_sum_smul` from `Finset.map_affineCombination`, unused hypotheses and
  variables removed; documentation: Proposition VII.5 (p. 308, rechecked: the eccentricity is written with `w` where
  the subdivision point `u` is meant, and "`w*` must be a vertex" uses the strict convexity of the Euclidean norm),
  rule (*) of p. 314 in the module docstring of `ConicalBranchAndBound.lean`, "in general `ρ ≥ √3 / 2`", the
  `FINDINGS.md` entry on conical branch and bound (weaker: any compact `D` in a normed space, `0 ∈ D` not needed, any
  feasible `w`; stronger: a fixed section hyperplane and `IsConeNormal`), Lemma VII.5 is the private `exists_card_lt`
  (said in the module docstring), the "face" in `IsTrivial.convexHull_inter_eq` needs affine independence, the `[HT]`
  links of two headings. NonVacuity: the radial tree of Example VII.2 on the triangle, the chain of `8`
  `D`-bisections, and the cone layer on the cone over the triangle. Not done: `exists_htPotential_lt` does not state
  that the polytope is nonempty and compact, since its constraints `g` omit `x ≥ 0` (the vertices are stated to lie in
  `ℝ³₊`); a separate lemma that nested paths of `radialTree` are `IsNestedSeq` (it is a step in the proof of
  `isExhaustive_radialTree`).
- [x] I. decomposition and special problem classes ([HT, Chapters VIII, IX]). Done in `PolyhedronVertices.lean`,
  `SpecialConcaveProblems.lean` and `Decomposition.lean`. **Vertices of polyhedra**: the vertices of
  `{x | ∀ k, a k x ≤ β k}` through active constraints, their finiteness, and the minimum of a concave function that is
  bounded below on a polyhedron without lines [R, Corollary 32.3.4], with the forms `A x = b`, `A x ≤ b`, `x ≥ 0`;
  bounded linear functionals and the recession cone; extreme points on closed convex sets with compact sublevel sets
  of a linear functional (for [R, Corollary 32.3.1]). **Chapter IX**: bilinear programs on unbounded polyhedra
  (Proposition IX.1), local minimizers (Proposition IX.2, also for unbounded `Y`), Konno's alternating method stops
  (p. 450), boundedness on halflines (Proposition IX.4 with the missing hypothesis, and a counterexample without it);
  complementarity (Theorem I.5, Propositions IX.5, IX.6, IX.8); linear programs with a reverse convex constraint
  (Definition IX.1, Propositions IX.9, IX.11, IX.13, Theorems IX.4, IX.5). **Chapter VIII**: projection (Proposition
  VIII.1, convexity; Propositions VIII.2, VIII.3); Benders cuts with the finite description of the constraint set and
  the finiteness of the decomposition algorithm (Propositions VIII.4–VIII.7, Corollary VIII.3, Theorem VIII.4), without
  Minkowski–Weyl; the Pardalos–Rosen bound (Lemma VIII.1, Theorem VIII.3, Corollaries VIII.1, VIII.2); branch and
  bound in the nonlinear variables with the ω-subdivision for separable concave functions (Theorem VIII.2; its core
  `frequently_sum_falkSolandGap_lt` is shared with `RectangularBranchAndBound.lean`), and with bisection for any box
  relaxation. Left out: network flows and the single-source problem (Section VIII.5; they need
  flows on directed graphs, for which a Mathlib pull request, #43017, is open);
  the simplicial variant (Theorem VIII.1) and the conical and polyhedral ones (Sections VIII.2.3, VIII.3.1), the
  mixed integer form of the interpolated problem (VIII.3.2), the decomposition by outer approximation (VIII.4.5:
  Algorithm VIII.7, Theorem VIII.5); the polyhedron `conv (D \ int G)` (Proposition
  IX.10, Corollary IX.3; Minkowski–Weyl); the algorithms of Chapter IX with cuts, cone splitting and edge search
  (Theorems IX.1–IX.3, IX.6–IX.8, Propositions IX.3, IX.7, IX.14, IX.15). Book: Proposition IX.4 is false as stated;
  gaps and slips in `FINDINGS.md`. Mathlib search of 2026-12-22 (Benders, linear complementarity, bilinear program,
  extreme points polyhedron, Minkowski–Weyl, concave minimization, decomposition optimization, polyhedron vertices,
  transportation problem): nothing in master or open PRs. **Reviews** (Claude, Gemini; both found no false or vacuous
  statement and confirmed the counterexample to Proposition IX.4) acted on: the real Theorem VIII.2 (before, bisection
  only); the misprint in (19), p. 395; the corrected remarks on the book in `FINDINGS.md`; superfluous hypotheses removed
  (no lines and `ProperSpace` in `eventually_forall_le_polyhedron`, `k ≠ 0` in Corollary VIII.2, a lower bound on the
  whole set in `ConcaveOn.le_apply_add_smul_of_forall_le`, continuity of `g`, compactness of `Ω` for the existence of
  runs); `lcp_inv_smul_of_mip`; the common step `ConcaveOn.exists_ssubset_active_apply_le`; an example for Corollary
  VIII.2. For a later docking pass: `concaveOn_generatingInf` is a special case of `concaveOn_sInf_image`, but neither
  file imports the other.

Newton-type methods, large-scale and complexity:
- [x] J. inexact Newton methods for optimization: line-search Newton–CG and Steihaug's CG in the trust region ([NW,
  Section 7.1]). Done in `NewtonCG.lean`, on `ConjugateGradient.lean`, whose algebra (orthogonal residuals, conjugate
  directions, increasing iterates) now needs only positive curvature along the directions used (`IsCGRun.…_of_pos`).
  `IsSteihaugStep` (Algorithm 7.2): `IsCGRun.strictMonoOn_norm` and `norm_le` (Theorem 7.3),
  `quadraticModel_le_cauchyPoint`, `decrease`, `apply_add_eq_zero_or_norm_lt` (an inexact Newton step if the Newton step
  is inside the region), `exists_isSteihaugStep`; global convergence `tendsto_gradient_of_isSteihaugStep`, existence of
  runs (`exists_isTrustRegionRun` in `TrustRegion.lean` for any step rule), local superlinear and quadratic convergence
  `convergesQSuperlinearly_of_isSteihaugStep`, `convergesQQuadratically_of_isSteihaugStep`. `IsNewtonCGDirection`
  (Algorithm 7.1): descent for every symmetric `B` (`inner_neg`), the angle condition (`angle`), global convergence with
  Wolfe steps for directions `-∇f` or of uniformly positive curvature, existence of runs, local rates with unit steps,
  which the line search eventually accepts. Theorems 7.1, 7.2: `inexactNewton_gradient_…`, from `NonlinearEquations.lean`. **Left out**:
  preconditioning (7.13), the trust-region Newton–Lanczos method, Yuan's bound (at least half the optimal decrease for
  positive definite `B`, cited in NW), the double dogleg step of Sun–Yuan. **Mathlib** (conjugate gradient, trust
  region, Steihaug, inexact Newton, Krylov): nothing in master or open PRs. ReasBook's Sun–Yuan, Chapter 6, has the
  preconditioned method with matrices, without the Cauchy comparison and convergence; nothing is adapted.
- [x] K. limited-memory BFGS ([NW, Section 7.2]): the two-loop recursion computes the L-BFGS matrix, the compact
  representation, positive definiteness, and R-linear convergence for strongly convex functions (Liu–Nocedal). Done in
  `LimitedMemoryBFGS.lean`: `lbfgsInv` (7.19) for a list of pairs, `lbfgsTwoLoop_eq` (Algorithm 7.4),
  `inner_lbfgsInv_apply_self_pos`, the inverse `lbfgsMatrix`; the bounds `le_inner_bfgsInvUpdate`,
  `inner_bfgsInvUpdate_le` for one update and `lbfgsInv_bounds` for at most `n` updates, by direct estimates instead of
  Liu–Nocedal's trace and determinant, hence without finite dimension; `WolfeConditions.sub_le_mul_of_inner_bounds` (one
  Wolfe step of any quasi-Newton method with bounded matrices); `IsLBFGSRun` (Algorithm 7.5, any choice of at most `n`
  previous pairs), `convergesRLinearly` (Liu–Nocedal, Theorem 6.1) with the explicit factor `lbfgsFactor`, and
  `convergesRLinearly_of_scaling` for (7.20); `convergesRLinearly_of_hessian` with Liu and Nocedal's own hypotheses, from
  the cocoercivity `norm_sub_sq_le_mul_inner_of_hessian` on a convex set (in `DampedNewton.lean`), and
  `convergesRLinearly_of_lipschitz` for a Lipschitz gradient; existence of runs
  (`exists_isLBFGSRun`, `exists_isLBFGSRun_scaling`); `lbfgsInv_lbfgsPairs_eq` (L-BFGS is BFGS for `k ≤ n`);
  `neg_lbfgsInv_one_eq_hestenesStiefel` (7.23); `bfgs_apply_eq_compact` (Theorem 7.4), `lbfgsMatrix_apply_eq_compact`
  (7.29) and `det_bfgsMiddleMatrix_ne_zero`. **Left out**: the compact form of the inverse matrices, the SR1 compact
  form (7.30), the unrolled formulas (7.31)–(7.33), memoryless BFGS as the conjugate gradient method on quadratics,
  backtracking line searches. **Mathlib** (BFGS,
  quasi-Newton, limited memory): nothing in master or open PRs. ReasBook's Sun–Yuan, Section 5.7, has the definitions
  and states the rate with `sorry` (complete on `book/optimization-lean432`); nothing is adapted.
- [x] L. self-concordant functions ([Nesterov, Section 5.1]): the local norm and the Dikin ellipsoid, the bounds on
  the Hessian along segments, the damped Newton method with its complexity and its region of quadratic convergence.
  Done in three files, in real Hilbert spaces. `SymmetricTrilinear.lean`: `abs_trilinear_le` (Lemma 5.1.2, unproved in
  the book), `abs_apply_le_of_abs_apply_self_le` for bilinear forms. `SelfConcordant.lean`: `IsSelfConcordantOn D M f f'
  A T` (Definition 5.1.1, the bound squared, closedness as `f → ∞` at the boundary), `localNorm`, `scOmega`, `scOmegaStar`
  (Lemmas 5.1.4, 5.1.5); `localNorm_le_mul_one_add` ((5.1.9), (5.1.10)), `mem_of_localNorm_lt` (Dikin ellipsoid),
  `add_smul_mem_of_inner_eq_zero` (Theorem 5.1.6), `hessian_comparison` (Theorem 5.1.7) with dual forms
  `dual_localNorm_le_div`, `mul_dual_localNorm_le`, `exists_hessian_le_mul` and `exists_coercive` (coercivity at one point
  spreads to the domain), (5.1.13)–(5.1.16), `abs_inner_gradient_sub_le` (the role of the averaged Hessian of Corollary
  5.1.5, without integrals); closure rules `add`, `sum`, `const_mul`, `add_inner`, `add_quadratic`, `comp_affine`, `neg_log_sub`,
  `congr` (Theorems 5.1.1, 5.1.2, 5.1.4), Example 5.1.1 (1)–(4), (6). `SelfConcordantNewton.lean`: Theorems 5.1.12–5.1.16,
  5.2.1, 5.2.2 (methods A, B, C), Lemma 5.2.1, and `newton_two_stages`, `newton_complexity` ((5.2.9), (5.2.10) with an
  explicit second stage, for a threshold `β ≤ 1/2`), `newton_two_stages_half`, `newton_complexity_half` (Nesterov's
  threshold `1/2`: the sharp form of (5.2.8) gives `M λ ≤ 25/56` after one more step). Newton directions are given by `A x p = f' x`, no inverses. Left out: Example 5.1.1 (5),
  Example 5.1.2, the converse of Lemma 5.1.2, Theorems 5.1.10 (characterization) and 5.1.11 (partial minimization), Fenchel duality (Lemma 5.1.6, Theorem 5.1.17,
  Lemma 5.1.7), Sections 5.2.2 (path-following for general self-concordant functions) and 5.2.3. Mathlib: nothing, no
  open PR (searched 2026-12-25 for self-concordant, interior point); ReasBook has Section 5.1 in a different setting,
  nothing adapted.
- [x] M. self-concordant barriers and path-following ([Nesterov, Sections 5.2, 5.3]): the barrier parameter, the
  central path, the complexity `O(√ν log (ν / ε))` of the short-step method, the logarithmic barrier of a polyhedron
  with `ν = m`. Done in `SelfConcordantBarrier.lean`, in real Hilbert spaces, without inverse Hessians:
  `IsSelfConcordantBarrier` (Definition 5.3.2 in the form (5.3.6); (5.3.4) by `isSelfConcordantBarrier_iff`),
  `isSelfConcordantOn_add_inner`, `add`, `sum`, `const_mul`, `comp_affine`, `isSelfConcordantBarrier_neg_log_sub` (Theorems 5.3.1–5.3.4), Example 5.3.1 (3),
  (4), `isSelfConcordantBarrier_polyhedron`; Lemma 5.3.1 and Theorem 5.3.7 with their converses, Corollaries 5.3.2–5.3.4,
  Theorems 5.3.8–5.3.10, Lemma 5.3.2; `IsPathFollowingRun` with the three variants of the Newton step
  (`IsCenteringStep`), `centered`, `le_t_succ`, `complexity`, `complexity_center`
  (Theorem 5.3.11 with an explicit bound), the existence of runs, also for the standard Newton step from a centered point
  (`exists_isPathFollowingRun_of_centered`), and `exists_pathFollowing_of_localNorm_le`, `exists_pathFollowing`
  (parameters (5.3.28), from an approximately centered point or the analytic center). In `SelfConcordantNewton.lean`:
  `existsUnique_isMinOn_of_isBounded`. Left out: Example 5.3.1 (1), (2), epigraph barriers (Theorem 5.3.5, Corollary
  5.3.1), Theorem 5.3.6 (implicit barriers), Section 5.3.5 (finding the analytic center; it would remove the assumption
  on the starting point and can reuse `IsSelfConcordantBarrier.centered_step`, which allows `γ < 0`), Section 5.2.2. Mathlib:
  nothing, no open PR (searched 2026-12-25); ReasBook has parts, with Theorem 5.3.11 complete on
  `book/optimization-lean432` only; nothing adapted.
- [x] N. accelerated cubic regularization ([Nesterov, Section 4.2]) with the rate `O(1 / k³)`, on top of
  `CubicNewton.lean`. Done in `AcceleratedCubicNewton.lean`: `norm_pow_three_add_le` (uniform convexity of `‖·‖³`,
  Lemma 4.2.3 for `p = 3`); `IsCubicNewtonStep.two_mul_norm_gradient_pow_three_le` (Lemma 4.2.5),
  `apply_add_le_sub_inner` (4.2.28), `sq_mul_norm_gradient_pow_three_le` (4.2.29); the estimating functions
  `cubicEstimate` with their minimizers in closed form and the growth (4.2.42); `IsAcceleratedCubicNewtonRun` with
  general scaling parameters, its rate `mul_sub_le` under (4.2.43) and existence in finite dimension;
  `mul_sub_le_fourteen` (Theorem 4.2.3 with the constant `14` instead of `8`); `forall_cubicWeight_condition_iff` and
  `not_cubicWeight_condition` (the choice (4.2.45) violates (4.2.43); the original paper has the correct one;
  FINDINGS.md); the restarts `acceleratedCubicNewton_restart`, `_restart_exp` (Lemma 4.2.7) and
  `_restart_of_strongConvex` (after Theorem 4.2.4); `exists_isCubicNewtonStep_norm_lt` (a cubic step can increase the
  distance to the minimizer, so the induction in the proof of Theorem 4.2.4 fails at its start; FINDINGS.md);
  `cubicNewton_linear_rate` (4.2.52); quadratic convergence of cubic steps for strongly convex functions ((4.2.59),
  and (4.2.61) with a constant four times smaller). **Left out**: general `p` in Lemmas 4.2.1–4.2.3, Lemma 4.2.4, the
  count of stages in Theorem 4.2.4, 4.2.7–4.2.9, Section 4.3. **Mathlib** (cubic regularization, Newton method,
  uniformly convex): nothing in master or open PRs. ReasBook has Lemma 4.2.5; its branch `book/optimization-lean432`
  proves that the bound of the book is false for its parameters (`printed_counterexample`, commit of 2026-12-19) and has
  the rate with the constant `14` for `C = 12 L` (seen on 2026-12-26; an earlier record knew only the statement with
  `sorry` on v4.30.0); nothing is adapted. **Open for the author**: the error in Theorem 4.2.3 (the counterexample is
  ReasBook's and must be credited) and the start of Theorem 4.2.4 could become items of a next version of the collected
  corrections note. Possible extras: the restarts
  and the quadratic convergence in the rate vocabulary (`ConvergenceRateBridges.lean`).

After the packages (2026-12-25; A–N are done), in this order as in the plan after M17:
- [x] a docking pass onto current Mathlib for the files of M18, with the unused-hypothesis scan (see Reviews, fourth run
  of the skill).
- [x] paper v1.4: statistics, the topics and findings of M18 (see Paper).
- [x] the author's decision on a next version of the collected corrections note: later (see the plan after M19).

## M19. Constrained globalization, nonsmooth and derivative-free methods

The author's choice (2026-12-04); briefs in `research/m19/`. All packages, A to G, are done (2026-12-26).

- [x] A. merit functions for constrained optimization ([NW, Chapter 15]): exactness of the `ℓ₁` merit function, its
  directional derivative along the SQP step, the Maratos effect and the second-order correction, a line-search SQP
  method with global convergence (on top of `SQP.lean`).
  Done in two files. `MeritFunctions.lean` (equality constraints; `ℓ₁` exactness also with inequality constraints):
  exact merit functions (Definition 15.1): the `ℓ₁` and `ℓ₂` functions, if at every local solution LICQ holds and
  there is a KKT multiplier with a common bound, and an example (`sin x = 0`) in which LICQ at every feasible point
  gives no common threshold; the Maratos effect (Example 15.4) in any real inner product space, for every merit
  function `f + μ h(c)` with `h ≥ 0`, `h 0 = 0`, `μ ≥ 0`; second-order corrections `q` with
  `⟪∇c i x, q⟫ = -c i (x + p)` and `‖q‖ = O(‖p‖²)`: violation `O(‖p‖³)` for Lipschitz constraint gradients, and
  acceptance of the corrected full step with `η < 1/2`, `μ > ‖λ⋆‖∞` near a solution with LICQ and the second-order
  sufficient conditions, in finite dimension, for model Hessians near `∇²ₓₓL⋆` and constraint gradients that are
  Lipschitz near `x⋆` (`exists_forall_l1Penalty_add_lt`); instances are (15.36) and the re-solved subproblem of
  Section 18.3; an example that the order `O(‖x - x⋆‖³)` needs a bound on `p`, and the bound `‖p‖ = O(‖x - x⋆‖)` for
  SQP steps near such a solution; Fletcher's augmented Lagrangian (15.26): stationary at KKT points with LICQ and
  continuous gradients, and under LICQ and the second-order sufficient conditions in finite dimension a strict local
  minimizer with quadratic growth for all large `μ`. `LineSearchSQP.lean` (equality and inequality constraints):
  `IsSQPStep` (the KKT conditions of (18.11), with bridges to `IsQPKKTPoint` and `IsKKTPoint`), the model `q_μ`
  (18.49) and its decrease, the infeasibility along steps that satisfy the linearized constraints
  (`l1Infeasibility_le_of_linearized`, for package B), the directional derivative and (18.30) with inequality
  constraints, `IsLineSearchSQPRun`; Theorem 18.3 (`IsLineSearchSQPRun.exists_isKKTPoint_of_mapClusterPt`): limit
  points are KKT points if `x k` and `x k + p k` stay in a compact convex set on which `f`, `c i` have continuous
  gradients, `B k` is symmetric, positive semidefinite and bounded, `μ` is fixed with `‖λ k‖∞ + ρ ≤ μ`, `ρ > 0`, and
  the backtracking factors are at least `τ > 0`; existence of runs, with Hessians that may depend on the history, if
  the subproblems have KKT points with `‖λ k‖∞ ≤ μ`, `⟪B k p k, p k⟫ > 0` for `p k ≠ 0`, and `f`, `c i` are
  differentiable at the iterates; and an example that the conclusion of Theorem 18.3 fails for the rule printed in
  Algorithm 18.3, which lacks the lower bound on the backtracking factors that NW require in Section 3.1
  (FINDINGS.md). **Left out**: the acceptance test of Algorithm 18.3 with the directional derivative (it implies the
  test used here for `⟪B k p k, p k⟫ ≥ 0`, but the convergence proof does not carry over with inequality
  constraints), the watchdog strategy (Algorithm 15.3), the second-order correction for inequality constraints (its
  working set needs the active-set identification, which package C has since provided; the correction is still
  open), the choice of `μ` during the iteration (18.36),
  infeasible subproblems (elastic mode), quasi-Newton updates of `B k` (Theorem 18.6) and trust-region SQP; each
  needs an analysis of its own. **Mathlib** (merit function, Maratos, exact penalty, second-order correction,
  sequential quadratic, augmented Lagrangian, line search): nothing in master or open PRs. optlib has
  none. ReasBook's formalization of Sun–Yuan, on its version branches (searched on 2026-12-26; an earlier record that
  it has none was wrong), has exact penalty functions (Section 10.6), the Maratos example, Lagrange–Newton,
  Wilson–Han–Powell, second-order corrections and the watchdog technique (Chapter 12); nothing adapted. **Reviewed**
  by Claude (`research/m19/review-A-claude.md`) and by Gemini (`research/gemini-reviews/review-M19A.md`): no false or
  vacuous Lean statement. Acted on: the entry on Theorem 18.3 corrected (NW do bound the backtracking factors, in
  Section 3.1; only the printed rule of Algorithm 18.3 lacks the bound) and the wording on Section 15.6 softened; the
  acceptance theorem generalized from (15.36) to all corrections of this kind, with the one of Section 18.3; the
  bridges, the infeasibility bound, the history-dependent runs and the comparison of the two acceptance tests added;
  weaker hypotheses for Fletcher's function (stationarity without second derivatives) and for exactness (smoothness
  only at feasible points); no `DecidableEq` in the signatures; duplicates removed or moved to `PenaltyMethods.lean`
  and `AcceleratedVariants.lean`; the run in `verify/NonVacuity.lean` now rejects a unit step; missing hypotheses
  added in README and here. Not acted on: existence of runs still asks for `⟪B k p k, p k⟫ > 0` (for semidefinite
  `B k` one would have to choose `p = 0` at KKT points). **Open for the author**: the missing bound in the printed
  rule of Algorithm 18.3 could become a small item of a next version of the collected corrections note; the remark
  on Section 15.6 is only a missing condition in an explanatory sentence.
- [x] B. filter methods ([NW, Chapter 15]): a filter SQP or trust-region filter method with a global convergence
  theorem from the literature, chosen in the brief.
  Done in three files, after Gonzaga, Karas, Vanti (SIAM J. Optim. 14, 2004; read and cited in the authors' public
  preprint). `FilterMethods.lean`: acceptability, filters and the filter update ([NW, Definition 15.2]), the envelope
  (15.33) and its slanting variant, the shifted pairs of the paper; the filter rejects the Maratos step of Example
  15.4; **the key lemma**: if `h k ≥ 0`, `f` is bounded below and every pair satisfies one of the envelope conditions
  against all earlier pairs, then `h k → 0` for the whole sequence, without an upper bound on `h`; it fails without
  the envelope and for `f` unbounded below. If the condition is checked only against the current filter, after the
  removal of dominated pairs, the slanting variant still gives `h k → 0`, but (15.33) does not (counterexample; NW's
  Algorithm 15.1 is a framework without a convergence claim, so this is no error of the book).
  `FilterGlobalConvergence.lean`: `IsFilterRun`, runs of the algorithm with a feasibility and an optimality phase and
  a margin `θ` in the rule for filter entries; from efficiency conditions on the phases, some cluster point is
  feasible and stationary (Theorem 2.7), the objective values converge (Theorem 4.3) and, for the modified rule, every
  cluster point is feasible and stationary (Theorem 4.5). `TrustRegionFilter.lean`: the trust-region optimality phase
  (Algorithm 3.2) for equality and inequality constraints with the `ℓ₁` infeasibility, `IsTrustRegionFilterRun`; the
  efficiency conditions are proved (Lemma 3.5), so **some cluster point is a KKT point, and for the modified rule every
  cluster point is one**, if the iterates and the points of the feasibility phase stay in a compact set, the gradients
  are Lipschitz on an open set containing it, `‖B k‖ ≤ β`, MFCQ holds at the feasible cluster points (for the second
  statement only at the given one), and the feasibility phase succeeds in every iteration with
  `‖z k - x k‖ ≤ C h (x k)` (a hypothesis, as in the paper). Runs are infinite sequences, as the paper assumes; its
  stopping rule is not modelled. One optimality phase can be completed from every result of the feasibility phase whose
  projected gradient direction `p` is not `0` (`IsProjectedGradientStep.exists_optimalityPhase`: trial steps by the
  generalized Cauchy point, termination of the inner loop); for `p = 0` at an infeasible point the loop need not
  terminate with the paper's strict test (counterexample). Lemmas 3.3 and 4.6 of the paper are false as stated
  (counterexamples; the upper bound, which the proof uses, holds for the `ℓ₁` norm), and the argument for termination
  has a gap at feasible iterates (FINDINGS.md). The run in `verify/NonVacuity.lean` has an equality and an inequality
  constraint, the latter active at the limit, an infeasible start, an `h`-iteration and a rejected trial step in every
  iteration. **Left out**: the trust-region SQP-filter algorithm of
  Fletcher, Gould, Leyffer, Toint and Wächter (one convergence theory was enough for the package); a concrete feasibility
  phase and with it the existence of runs in general (it can fail near infeasible stationary points of `h`); the
  simplified tangential step (Section 4.3 of the paper); other norms for `h`; local superlinear convergence and
  interior-point filters (not in the brief). **Mathlib** (filter method, filter SQP, feasibility restoration, Pareto
  filter, Mangasarian, nonlinear programming; Maratos and trust region in the sources): nothing in master or in pull
  requests. A code search of optlib found no Lean file on filter methods. **Reviewed** by Claude
  (`research/m19/review-B-claude.md`) and by Gemini (`research/gemini-reviews/review-M19B.md`): no false or vacuous
  Lean statement. Acted on: `p ≠ 0` stated wherever termination is claimed, with the counterexample for `p = 0`; the
  counterexamples to Lemma 3.3 made local and, for arbitrary norms, moved to a feasible problem on `ℝ²`; Lemma 4.6
  added; MFCQ removed from the weaker hypotheses and then required only at the given cluster point; the first theorem
  for topological spaces; the key lemma for a set `J` of indices with conditions on `J` only, also for the slanting
  envelope; the theorem on one optimality phase and the bridge from runs to its hypothesis on the filter; the slack is
  unchanged by the removal of dominated pairs; the inequality constraint in the example. Not acted on:
  `IsTrustRegionFilterRun` inherits `optimality_le`, which follows from its other fields for `η, ξ, β ≥ 0`; it is kept,
  since the structure extends `IsFilterRun`. Uniqueness of the projected gradient direction is not added, as nothing
  uses it.
- [x] C. local theory: Robinson's active-set identification [NW, Theorem 18.1] and [NW, Theorem 17.6].
  Done in two files. `ActiveSetIdentification.lean` (equality and inequality constraints, finite dimension for the
  existence results): `IsNondegenerateSQPStep`, KKT points of (18.11) with a given active set, strict
  complementarity, LICQ and a Hessian that is positive definite on the null space, and their stability under
  continuous changes of the data (parameter in any topological space); **Theorem 18.1**: at a KKT point with LICQ,
  strict complementarity and the second-order sufficient conditions, for `(x, λ)` near `(x⋆, λ⋆)` the subproblem has
  exactly one KKT point in a fixed neighborhood of `0`; it has the active set `A(x⋆)`, is a strict local solution, and
  tends to `(0, λ⋆)`; also for any symmetric Hessian near `∇²ₓₓL⋆` (without symmetry: existence and uniqueness of
  the KKT point); **local quadratic convergence** of the method whose steps stay within a fixed `δ`, or lead to the
  KKT point of the subproblem nearest to `0`, with existence of runs and the right active set in every step (the
  inactive multipliers need not vanish at the start, and `∇²f y - ∇²f x⋆ = O(‖y - x⋆‖)` replaces Lipschitz second
  derivatives near `x⋆`); **identification by convergence** under strict complementarity, without LICQ or second-order
  conditions, and the two inclusions without strict complementarity; convergence of the multipliers under LICQ; the
  projected Dennis–Moré characterization of superlinear convergence for quasi-Newton versions, for iterates `x k → x⋆`
  with `B k (x (k + 1) - x k) → 0` (for example bounded `B k`) or with `λ k → λ⋆`. Examples: `min x²/2 + x³/3` s.t. `x
  ≥ 0`, where the exact method converges and the active constraint is inactive in every subproblem; `min x - 2x²` on
  `[0, 1]`, where the subproblem at `(x⋆, λ⋆)` has its global solution far away with another active set, and the run
  that takes it stays at the wrong KKT point.
  `MultiplierMethodLocal.lean` (equality constraints): the Hessian of the augmented Lagrangian and (17.41);
  **Theorem 17.6** for a given `μ̄` with a positive definite Hessian of `L_A(·, λ⋆; μ̄)`, and at a KKT point with LICQ
  and the second-order sufficient conditions for some `μ̄`: the minimizer over the ball is unique, interior and the
  only stationary point there, with (17.45), (17.46) and claim (c). The proof uses uniform invertibility of the
  perturbed KKT matrices for `1 / μ ∈ [0, 1 / μ̄]`, after the idea of Bertsekas' proof (1982, Proposition 2.4), but
  no implicit function theorem. **Convergence of the method of multipliers** with exact local minimizers: Q-linear
  for `λ k`, R-linear for `x k` with factor `q` if `M ≤ q μ k`, superlinear if `μ k → ∞`, for `‖λ₀ - λ⋆‖ ≤ μ k δ`, so
  from every `λ₀` for large `μ k`. With `μ̄` as in the statement of Theorem 17.5 only, the bounds fail, at `μ = μ̄` and
  also on `μ > μ̄` (`-y²/2 + y⁴`, `y = 0`, `μ̄ = 1`), but hold for `μ ≥ μ₁` with every fixed `μ₁ > μ̄` (FINDINGS.md,
  statements that need their context). **Left out**: problems without LICQ (stabilized SQP) and global convergence, as
  in the brief; approximate minimizers in the method of multipliers (Framework 17.3) and inequality constraints
  there; differentiability of the minimizer in `(λ, μ)`, which Bertsekas also proves; the second-order correction with
  inequality constraints, which package A deferred to this one and which stays open. **Mathlib** (Robinson, active set,
  strict complementarity, strong regularity, sequential quadratic, augmented Lagrangian, method of multipliers):
  nothing in master or in pull requests. optlib has none. ReasBook's version branches (searched on 2026-12-26; an
  earlier record that it has none was wrong) have the global convergence of the augmented Lagrangian method (Sun–Yuan,
  Theorems 10.4.2, 10.4.3) and the identification of the active set by gradient projection on the orthant (Vogel,
  Theorem 9.17), but no local theory of the method of multipliers was found; nothing adapted. **Reviewed** by Claude
  (`research/m19/review-C-claude.md`) and by Gemini (`research/gemini-reviews/review-M19C.md`); no statement was
  false. Acted on: all findings of the first review; of the second all except one: the strict local optimality of
  nondegenerate steps (`IsNondegenerateSQPStep.eventually_lt`) is still stated in finite dimension. By an argument on
  paper it holds in any real inner product space, but this needs a separate proof instead of the second-order
  sufficient conditions, and all its uses are in finite dimension.
- [x] D. lower complexity bounds for nonsmooth convex problems [Nesterov, Theorem 3.2.1], cutting planes and the
  ellipsoid method with its complexity ([Nesterov, Section 3.2]).
  Done in five files. `NonsmoothLowerBound.lean`: Nesterov's bad function for an orthonormal family of `k + 1` vectors
  in any real inner product space, its subdifferential (in Hilbert spaces) and minimizer, the resisting oracle;
  **Theorem 3.2.1** (`NonsmoothLowerBound.exists_forall_le_sub_of_orthonormal`;
  `NonsmoothLowerBound.exists_forall_le_sub` on `ℝⁿ`, `k + 1 ≤ n`) and **Theorem 3.2.5** for strongly convex
  functions, for all test points up to `x k` of methods that stay in `x0` plus the span of the past subgradients, with
  one function and one selection of subgradients for all methods; the function is `M`-Lipschitz on `B(x0, 2R)`, so the
  bounds also apply to `Q = B(x0, R)` (for E); **Theorem 3.2.2** for projected steps on convex `Q` with `f` Lipschitz
  on a ball only, and the two-sided bound for the subgradient method on the bad function (ratio at most `6`).
  `CuttingPlaneSchemes.lean`: `v_f`, `ω_f`, Lemmas 3.2.1 and 3.2.2, localization sets, **Theorem 3.2.9**, the scheme
  (3.2.52) as `IsCuttingPlaneRun`, Lemma 3.2.5; the rate `V (vol S / vol Q)^{1/n}` for `f - f* ≤ V` on `Q` without a
  condition outside `Q` (well known, not from the book), a version with a Lipschitz condition on a small ball around
  `x*` (Corollary 3.2.4), and the rate `V θ^{k/n}` for cuts that keep at most the fraction `θ` of the volume.
  `EllipsoidMethod.lean` (dimension `n ≥ 2`): **Lemma 3.2.7** with the exact volume factor, the method (3.2.53) as
  `IsEllipsoidRun`, existence of runs, the rate with the constant `V`, the number of steps to a feasible test point
  and to accuracy `ε`; runs with a vanishing subgradient are included. `EllipsoidMethodCounterexample.lean`: **Theorem
  3.2.11 is false as printed** (in early steps the Lipschitz condition on `B(x*, R)` gives no bound), and `M R` is too
  small for the best of the first `k` test points for `k = 1`; the corrected bound has `2 M R` and `f` `M`-Lipschitz
  on `Q`; the printed form holds for large `k` once the volume term is at most `1` (FINDINGS.md).
  `FeasibilityLowerBound.lean`: **Theorem 3.2.7** for every deterministic method, with `log₂` in place of `ln` and an
  oracle that is a fixed function of the point. The positive square root of a positive operator in finite dimension
  moved from `EquilibriumNetwork.lean` to `QuasiNewton.lean` (`exists_isPositive_comp_self_eq`); a separation lemma
  for complete convex sets is in `Prox.lean` (`exists_ne_zero_forall_inner_sub_nonneg`). **Open**: whether the
  constant `M R` holds with the book's index (the next feasible point counted) for small `k`; for large `k` it
  does with `f` Lipschitz on `Q` (`k ≥ 10` in the plane, in Lean), and numerics suggest it for all `k` in the plane
  with `f` Lipschitz on `B(x*, 2R)`. **Left out**: Grünbaum's theorem (Lemma 3.2.6, stated without proof in the book;
  it needs the Brunn–Minkowski inequality, open Mathlib PR #44928; ReasBook has a complete proof on
  `book/optimization-lean432`), so the rate of the method of centers of gravity has `θ` as a hypothesis; Theorem 3.2.8
  (no proof in the book); that the next ellipsoid has the least volume; the exercise on functional constraints with a
  Slater point; Sections 3.2.4 and 3.2.5; inscribed ellipsoids and analytic centers. **Mathlib** (ellipsoid, cutting
  plane, Grünbaum, center of gravity, complexity lower bound, localization): nothing in master or in open pull
  requests, except the Brunn–Minkowski inequality (#44928, open). optlib has none. ReasBook's formalization
  of Nesterov, on its version branches (searched on 2026-12-26; an earlier record that it has none was wrong), has
  Theorems 3.2.1, 3.2.5, 3.2.7 (with the natural logarithm), 3.2.8–3.2.10 and Lemmas 3.2.6 and 3.2.7, and Theorem
  3.2.11 only with the distance bound as a hypothesis; nothing adapted.
  Reviewed by a Claude agent (`research/m19/review-D-claude.md`) and by Gemini
  (`research/gemini-reviews/review-M19D.md`); no statement was false. Acted on: all findings, among them the rate
  without a Lipschitz condition outside `Q` as the main theorem, the conditions under which the printed Theorem 3.2.11
  holds, a counterexample with a unique minimizer and with the feasible test points in its statement, the Lipschitz
  condition on `B(x0, 2R)` in the lower bounds, and the counting of queries in the feasibility problem. In one point
  differently: the separation lemma follows from the projection theorem of the library, not from Mathlib's Hahn–Banach
  theorem, which would need a complete space and a closed set instead of a complete set.
- [x] E. Kelley's method and its slow worst case, and the level method with its complexity ([Nesterov,
  Section 3.3]).
  Done in three files; `g i` are subgradients of `f + ι_Q` at the test points. `CuttingPlaneModel.lean` (any real inner
  product space): the model of **Definition 3.3.1** with the cuts of `OuterApproximation.lean`, its infimum over `Q`, the
  record value and the gap: the model is below `f` on `Q`, exact at the test points, convex, Lipschitz and increasing
  with `k`; the gap decreases and bounds the error of the record value if the model is bounded below on `Q`; minimizers
  on compact sets, and on bounded closed convex sets of Hilbert spaces. **Kelley's method** (3.3.2) as `IsKelleyRun`:
  existence of runs on compact `Q` and on bounded closed convex `Q` in Hilbert spaces; for `‖g i‖ ≤ M`, a gap of at most `2 M r` once `k + 1` balls of radius `r` cover `Q`,
  hence convergence of the gap to `0` and of the record values to `inf f` on totally bounded `Q` (the book has no
  convergence proof); for any `Q` and bounded `g i`, `f z ≤ f y` on `Q` for every cluster point `z` at which `f` is lower
  semicontinuous within `Q` (a minimizer, if `Q` is closed); finite termination if the first `N + 1` cuts belong to a set
  of `N` functions (`Q` need not be polyhedral).
  `KelleyLowerBound.lean`: **Example 3.3.1** on the unit ball of `ℝ × E`, `dim E = n ≥ 1`: for one choice of the
  minimizers a run with record values at least `(1/4)^(k (√3/2)^n)` (the book has `n - 1`), and the number of iterations
  for accuracy `ε`; with `N` unit vectors at pairwise angles of at least `60°` the record values are exactly
  `(1/4)^⌊(k - 2)/N⌋`, and `N ≥ (2/√3)^n` by a comparison of volumes of balls instead of surfaces; a run that reaches the
  minimizer with its third test point; for `E` with an infinite orthonormal family a run whose record values stay `1`,
  so boundedness of `Q` is not enough for convergence. `LevelMethod.lean` (bounded convex `Q` in any real inner product
  space, `‖g i‖ ≤ M`, distances in `Q` at most `D`, `0 < α < 1`): the method (3.3.3) as `IsLevelRun`, existence of runs on
  complete `Q`, **Lemmas 3.3.1–3.3.3**, the rate `(k + 1) α (1 - α)² (2 - α) (gap k)² ≤ M² D²`, **Theorem 3.3.1**, the best
  `α = 1/(2 + √2)` with a gap of at most `2 M D / √(k + 1)`, convergence of the gap, the record values and the minimal
  values of the models; the test points stay in the span of the
  subgradients if `Q` is a ball around `x 0`, so the lower bound of D applies, and on its function the gap is
  at most `8 + 16/√(k + 1) ≤ 24` times the error of the record value (`NonsmoothLowerBound.exists_forall_isLevelRun`, `k + 1` orthonormal vectors).
  Slips in the proofs of the book are in FINDINGS.md; no statement is false. **Left out**: Section 3.3.4 (constrained
  level method), bundle and proximal bundle methods (not in the brief); a lower bound for Kelley's method that holds for
  every choice of the minimizers (the book has none). The helper for sequences that depend on all previous terms
  (`exists_seq_of_forall_exists_of_congr`) also gives the runs in `exists_isPiyavskiiRun` (since the docking pass).
  **Mathlib** (Kelley, cutting plane, level method, bundle method, sphere packing, cap): nothing in master or in open
  pull requests. optlib has none. ReasBook (version branches, searched on 2026-12-26) has the level method with
  Lemmas 3.3.1–3.3.3 and Theorem 3.3.1 with the block estimate as a hypothesis, and Kelley's method as a definition with
  the worst-case example for some sequence, not for a run of the method; nothing adapted.
  Reviewed by a Claude agent (`research/m19/review-E-claude.md`) and by Gemini
  (`research/gemini-reviews/review-M19E.md`); no statement was false or vacuous. Acted on: one definition of the best
  value found so far (`bestValue` in the new file `BestValue.lean`) in place of the `incumbent` of branch and bound, the
  record value of this package and the written-out minimum in `ProjectedSubgradient.lean` (theorem names of branch and
  bound with `incumbent`, and names with `inf'`, are kept); no separate boundedness hypothesis where the distances in `Q`
  are bounded, and only a model that is bounded below in Lemma 3.3.2; Theorem 3.3.1 for `k + 1 ≥ B` and with the index
  `⌈B⌉ - 1`; runs of Kelley's method in Hilbert spaces; the bracket of `inf f` without a run; convergence of the
  values for the level method; a finite horizon in the finite termination; the sharper factor above; docstrings and
  FINDINGS.md. Not changed: `levelConstant_le` and `levelConstant_eq` keep their names without a definition
  `levelConstant`, since the constant occurs only in this file. **Docking** (done): the construction in
  `exists_isPiyavskiiRun`, and `linearizationCut_le` of `OuterApproximation.lean` as the case `Q = univ` of
  `linearizationCut_le_of_mem`, which moved there.
- [x] F. mirror descent ([Beck, Chapter 9]): Bregman distances, the three-point lemma, the `O(1 / √k)` rate, the
  entropic setup on the simplex with the `log n` factor.

  Done in four files. `BregmanDistance.lean` (real normed spaces): `B(x, y) = w x - w y - w' y (x - y)` with an explicit
  `w'`; the three-points identity (**Lemma 9.11**); the lower bound `σ/2 ‖x - y‖²` for `w` `σ`-strongly convex on `C`
  with a derivative within `C` at `y` (**Lemma 9.4**); the Euclidean case. `BregmanProx.lean`: the step as a variational
  inequality (`IsMirrorStep`), with a function `h` that is kept in the step; for `h`, `w` convex on `C`, `t ≥ 0` and a
  derivative within `C` at the new point it is equivalent to the minimization of `t (g y + h y) + B(y, x)` over `C`
  (**Theorem 9.12** with its converse); one minimizer on nonempty closed sets of Banach spaces for `w` strongly convex and
  `w`, `h` lower semicontinuous on `C`; runs, if `w` has derivatives within `C` at all points of `C`; the Euclidean step is the projected or
  proximal subgradient step. **Lemma 9.7, Theorems 9.8, 9.12 and 9.24 are false as stated** in the claim that the
  minimizer lies in `dom ∂ω` (counterexample `x log x`, `C = {0}`); in finite dimension it holds if and only if `dom ψ`
  meets the interior of `dom ω` (`mem_interior_iff_of_isMinOn_add`), in Hilbert spaces if `ω` is continuous at a common
  point. The corrected **Theorems 9.8 and 9.24** in finite-dimensional normed spaces, for closed convex `g` whose domain
  need not be closed: exactly one mirror step in `dom g ∩ int dom ω`, and runs that stay there
  (`exists_forall_isMirrorStep_mem_interior`); without the claim on `dom ∂ω` in Banach spaces.
  `MirrorDescent.lean` (real normed spaces; `w` `σ`-strongly convex on `C`, `σ > 0`, with derivatives within `C` at the
  iterates; every comparison point `u ∈ C`): the fundamental inequality (**Lemma 9.13**) and its sum, a regret bound; for
  subgradients of norm at most `L`: **Lemma 9.14**, the best constant steps (**Lemma 9.15**), the rates with constant
  steps for a fixed horizon (**Theorem 9.16**) and with dynamic steps (**Theorem 9.18 (b)**), each for the best value and, for
  `f` convex on `C`, for the weighted average; the best value converges to the infimum of `f` on `C`, if it is finite
  and `∑ t k² / ∑ t k → 0` (**Theorem 9.18 (a)**); the composite method (**Lemma 9.25, Theorems 9.26 and 9.27**) for the best value, with
  nonincreasing steps. `EntropicMirrorDescent.lean`: Pinsker's inequality for finite distributions; the negative entropy
  is `1`-strongly convex on the whole simplex for the `ℓ₁` norm (**Example 5.27**); the multiplicative update is the
  unique solution of the step from a positive vector (**Example 9.10**); from the uniform vector, for subgradients with
  entries at most `L` in absolute value, `√(2 log n) L / √(N + 1)` for the best value and, for
  convex `f`, for the mean, and a rate with dynamic steps; runs with positive iterates on every closed convex part of the
  simplex with a positive point (`exists_forall_isMirrorStep_negEntropy`); the Euclidean bound (**Example 9.17**); the regret of
  multiplicative weights, `log n / η + η N L² / 2` and `L √(2 N log n)`.
  Helpers in older files: `bestValue_sub_le_div` (`BestValue.lean`), minimizers of strongly convex functions on closed
  sets of Banach spaces (`StrongConvexOn.existsUnique_isMinOn`, `UniformConvexFun.lean`), where
  `strongConvexOn_half_norm_sq` moved from `Smoothing.lean`; `ConvexOn.sum_mul_sub_le_of_centerMass` for vector spaces.
  **Left out**: uniqueness of the best constant steps in Lemma 9.15; the ratio of the two bounds in Example 9.17 as a
  theorem; Examples 9.19, 9.28 and 9.29; the better constant for losses in `[0, 1]` (Hoeffding's lemma); strongly convex
  objectives and stochastic subgradients (not in the brief); Legendre functions and the non-Euclidean proximal gradient
  method (M21; `IsMirrorStep` has the form its step needs, and its steps are well defined by
  `existsUnique_isMirrorStep_mem_interior`). `ProjectedSubgradient.lean` is not derived from mirror descent:
  the proofs would not become shorter, and it covers strongly convex objectives.
  **Mathlib** (Bregman, mirror descent, proximal, Pinsker, relative entropy, total variation, multiplicative weights,
  Legendre function): nothing in master; #36637 (Pinsker for finite distributions) was closed without a merge. optlib
  has none. ReasBook's formalization of Beck (branch v4.30.0, Chapter 9, no `sorry`; searched on 2026-12-26, an earlier
  record that it has none was wrong) has Bregman distances, Lemmas 9.13–9.15 and 9.25 and Theorems 9.16, 9.18, 9.26 and
  9.27, and states Lemma 9.7 and Theorems 9.8, 9.12 and 9.24 with an added condition on relative interiors, but no
  counterexample to the printed form was found there; nothing adapted.
  Reviewed by a Claude agent (`research/m19/review-F-claude.md`) and by Gemini
  (`research/gemini-reviews/review-M19F.md`); no statement was false or vacuous. Acted on: all findings. Theorem 9.24 was
  added to the false statements, with the converse of the corrected lemma; the steps that stay where `ω` is differentiable
  and the version for domains that are not closed are new; the plain method no longer assumes a step after the last
  iterate (the composite one does, so the index ranges differ by one); no `L > 0`, `Θ > 0` or `n ≥ 2` in the rates for the mean
  with constant steps, which are now called `average` in both files; three small facts on Bregman distances for M21; lighter
  imports; text corrections. Of the two later texts that the review names for the missing condition, only Vandenberghe's
  notes state it for the general step; the survey arXiv:2101.00935 refers to other literature there. The coverage percentage
  of Beck is unchanged until the next survey. **Docking** (done): softmax as a proximity operator, in
  `EntropicMirrorDescent.lean` (`prox_negEntropy_sub_half_norm_sq`, `isProxActivation_softmax_sub`), from the
  variational identity behind `isMinOn_iff_eq_entropicStep` and Pinsker's inequality.
- [x] G. derivative-free methods ([NW, Chapter 9]): positive spanning sets, the convergence theory of pattern and
  coordinate search (`liminf ‖∇f (x k)‖ = 0`), the error of the simplex gradient.

  Done in five files. `PositiveSpanning.lean`: for any subset `D` of a finite-dimensional inner product space,
  `PointedCone.hull ℝ D = ⊤` if and only if every `v ≠ 0` has a positive inner product with some `p ∈ D`, and if and only
  if the cosine measure (9.21) is at least some `δ > 0` (`CosineMeasureGe D δ`, a predicate); the cosine measure of
  `{±eᵢ}` is `1 / √n` (**Exercise 9.8**), that of `{p, -p}` is `0` in dimension at least `2` (**Exercise 9.9**); the
  `n + 1` directions (9.24) span the space positively. `PatternSearch.lean` (real Hilbert spaces): **Algorithm 9.2**
  without the stopping test as `IsPatternSearchRun`, existence of runs; after an unsuccessful poll
  `‖∇f x‖ ≤ (ρ γ / (γ βmin) + L γ βmax / 2) / δ` for a gradient that is `L`-Lipschitz on the ball of radius `γ βmax`
  around `x`; **`liminf ‖∇f (x k)‖ = 0`** for a uniformly continuous gradient, `f` bounded below along the iterates, `ρ`
  monotone and positive on `(0, ∞)` with `ρ t / t → 0`, directions with (9.21) and (9.22) uniformly in `k`, contraction
  factors at most `θ < 1`, and one of two rules: expansion factors bounded above (then `γ k → 0`, and the gradients tend
  to `0` along all unsuccessful polls), or contraction factors bounded below by a positive constant. **Algorithm 9.2 as
  printed has neither bound**, and then the conclusion fails for the infinite run, without the stopping test: a run for
  `y² / 2` on `ℝ` with `D = {1, -1}` whose iterates stay above `1/4` (`exists_isPatternSearchRun_quarter_le`). NW state no theorem here, so this is a remark
  on the algorithm and not an entry in FINDINGS.md. With a compact level set and a continuous gradient, under the same
  rules, a stationary accumulation point, and `f (x k) → min f` for convex `f`; coordinate search with all `2 n`
  directions. `SimplexGradient.lean`: linear interpolation at `n = dim H` points has exactly one solution if and only if
  the vectors `s i` are linearly independent; the error of the simplex gradient, `√n / 2 · (Δ ‖S⁻¹‖) · L Δ` for `‖s i‖ ≤ Δ` and
  a gradient that is `L`-Lipschitz at `x` along the segments `[x, x + s i]`; forward differences as the case `s i = h eᵢ`.
  `ImplicitFiltering.lean`: **Lemma 9.1** with the constant `L / 6` in place of `L`, for each coordinate and in the
  Euclidean norm, for `h` twice differentiable on the segments `[x - ε eᵢ, x + ε eᵢ]` only; **Exercise 9.13 is false as stated**: the noise term of forward differences is `2 η / ε`
  (FINDINGS.md); **Theorem 9.2** in the stronger form `∇h (x k) → 0`, for every sequence with `ε k > 0`, `ε k → 0`,
  noise `o(ε k)` and difference gradients at most `ε k` for all large `k`, and an `L`-Lipschitz Hessian of `h` on a set
  that contains the segments used. `ConjugateDirectionSearch.lean`: the **parallel subspace
  property** (9.26) for symmetric `A` and any subspace; **Algorithm 9.3** as `IsConjugateDirectionSearch`, conjugacy of the last
  `k + 1` directions after `k` outer iterations (**Exercise 9.5**), and termination after `n - 1` outer iterations, the
  number in NW's text, for positive definite `A`, if none of the `n` directions present then is `0`, or, for linearly
  independent initial directions, if the first line search of each of these iterations makes a nonzero step (the second
  half of Exercise 9.5 asks for nonzero steps in all line searches and up to `n` iterations); a run in `ℝ³` that stays at
  a point that is not the solution (`exists_isConjugateDirectionSearch_map_ne`).
  **Left out**: the value of `δ` for (9.24) (rest of Exercise 9.10); for pattern search, `∇f (x k) → 0` with complete
  polling, complexity bounds and simple decrease (`ρ = 0`) on a lattice; that the inner loops of Algorithm 9.6 end with
  the gradient test; Procedure 9.4; quadratic interpolation models, Algorithm 9.1 and Nelder–Mead (not in the brief).
  In `CubicNewton.lean` the cubic Taylor bound `abs_sub_sub_le_of_lipschitz_hessian` now needs the gradient and the
  Hessian only on the segment.
  **Mathlib** (positive spanning, cosine measure, pattern search, direct search, derivative-free, simplex gradient,
  finite difference gradient, conjugate direction, implicit filtering): nothing in master or in open pull requests;
  #44900 is a conic Carathéodory theorem. **optlib and ReasBook** (2026-12-26, the same topics, a text search of the Lean
  files of optlib's default branch and of ReasBook's version branches v4.26.0 to v4.32.2 and `book/optimization-lean432`;
  ReasBook's default branch has only link pages, so GitHub's code search does not find its books): nothing on
  positive spanning, pattern search, simplex gradients, noise or methods with conjugate directions without derivatives.
  ReasBook's Sun–Yuan (v4.30.0) has the error of forward difference Jacobians and Hessians (Theorems 3.4.1, 3.4.3), the finite
  difference Newton method (3.4.4) and the conjugate direction method with gradients (4.1.3). A text search misses other
  wordings.
  Reviewed by a Claude agent (`research/m19/review-G-claude.md`) and by Gemini
  (`research/gemini-reviews/review-M19G.md`); no statement was false or vacuous. Acted on: all findings except one: the
  instance `CompleteSpace H` stays in the theorems with a finite basis, because Mathlib's `HasGradientAt` needs it to state
  them. `abs_sub_sub_inner_le_of_lipschitz` moved to `Algorithms.lean`, with the Lipschitz condition only relative to `x`;
  `Convex.descent_lemma` and `abs_le_of_lipschitz_gradient` follow from it.
  **Docking** (done): `Convex.descent_lemma` and `abs_le_of_lipschitz_gradient` also need the Lipschitz condition only
  relative to one point, and `abs_sub_sub_inner_le_of_lipschitz` is the case `A = 0` of the second-order bound
  `abs_sub_sub_inner_sub_le`, which moved from `LineSearchRates.lean` to `Algorithms.lean`.

## Plan after M19

The author's decision (2026-12-25), in this order. It replaces the order of M20–M30 proposed in the plan after M17; the
numbers and the scopes there stay.

1. **Docking pass** after M19: done on 2026-12-26 (Reviews, fifth run), with the Lean lines over 100 characters wrapped
   and their length checked by `verify/check_sources.sh`. Then **paper v1.5** with M19 (tag; the next aiXiv version comes after the milestones of item 3, author's decision of 2026-12-26).
2. **A usability round**, so that others can start with the library. Proposed scope, written out as a brief when it is
   next: worked examples in a directory of their own, checked by CI (a small problem from the model through its KKT
   conditions to the convergence of a method, for a linear program, a lasso problem, a smooth nonlinear program and a
   global optimization problem); a page for Lean users (how to add the dependency, imports, the setting `EReal` and
   Hilbert spaces, how to pass between `ConvexFun` and Mathlib's `ConvexOn`); an index from textbook results to Lean
   names, generated from the citations in the docstrings; a shorter README with the file tables on a page of their
   own; entry points by topic in the declaration map, which exists on the website.
   - [x] **U1, worked examples and a page for Lean users** (2026-12-26). `Examples/` has six files (first steps with
     convex functions, a linear program, a convex program with constraints, a lasso problem, a nonlinear program,
     global optimization). It is a library of
     its own in `lakefile.toml`; CI builds it with warnings as errors and checks its axioms (`verify/examples.sh`).
     [`GETTING_STARTED.md`](GETTING_STARTED.md) covers the dependency (tried in a separate project), imports, the
     setting, the bridges to `ConvexOn`, the search for theorems and citing; `verify/check_sources.sh` checks that its
     Lean blocks occur in the examples. Lemmas the examples needed, now in the library: `lp_le_weak_duality`,
     `lp_le_isMaxOn_and_isMinOn_of_eq` (linear programs `A x ≤ b`, `x ≥ 0`), `hasSubgradientAt_mul_sum_abs_iff`,
     `isMinOn_lasso_iff`, `adjoint_toEuclideanLin_apply`, `norm_toEuclideanLin_sq_le` (lasso),
     `hasGradientAt_of_hasFDerivAt`, `IsKKTPoint.eventually_lt_of_hasGradientAt` (second-order condition with gradients
     and Hessians). Mathlib search (2026-12-26): the bound by the Frobenius norm is Mathlib's
     `Matrix.l2_opNorm_le_frobenius_norm`, on which `norm_toEuclideanLin_sq_le` now rests; the open PR #39168 on
     subgradients of `|·|` and `ℓ¹` overlaps.
     **After the review** by Claude as a newcomer (`research/usability/review-U1-claude.md`): a table of goals and
     theorems in `GETTING_STARTED.md`, whose Lean names `verify/examples.sh` checks; the example on a convex program,
     with a rate of gradient descent; strong duality for `A x ≤ b`, `x ≥ 0` (`exists_lp_le_strong_duality`) and the
     certificate for `A x ≥ b`, `x ≥ 0` (`lp_ge_isMinOn_and_isMaxOn_of_eq`); the KKT conditions without equality
     constraints (`isMinOn_of_kkt_of_forall_le`, `isMinOn_of_kkt_of_hasGradientAt`); convergence of SQP with the
     second-order condition in terms of Hessians (`IsKKTPoint.sqp_quadratic_of_hasGradientAt`); `isProper_coe`,
     `lowerSemicontinuous_coe_iff`, `Continuous.lowerSemicontinuous_coe`. The source checks now reject `+native` and
     `trustEvalAsAxioms`. Strong duality for `A x ≤ b` with `x` free is
     renamed to `exists_lp_free_strong_duality`; the old name is a deprecated alias.
   - [x] **U2, index, README and website** (2026-12-26).
     - *Index of cited results* (`book-index.html` on the website): from results in books and papers to the Lean names
       whose docstrings cite them, made in the website build by `site/book_index.py` from the docstrings of the compiled
       library (`tools/Docstrings.lean`). It separates citations in the first sentence of a docstring from later ones,
       tags a relation only where the words next to the citation state it (special case, step, corrected, counterexample,
       for comparison, ...), and links the entries of `FINDINGS.md` on the result. Without a tag it promises
       nothing about how close the Lean statement is to the printed one, and the page says so. `site/test_book_index.py`
       checks known pairs.
     - *README* of 147 lines; the file tables are in [`CONTENTS.md`](CONTENTS.md), the description of the checks and of
       the website build in [`CHECKS.md`](CHECKS.md). A table of topics links main theorems in the declaration map.
     - *Website*: navigation with Getting started, Examples, Contents and Book index; Roadmap, Design and Build and checks are in the
       footer. List items with several paragraphs are now rendered as on GitHub (two entries of `FINDINGS.md` had lost
       their place in the list).
     - *Links*: `site/check_links.py` checks the Markdown files and the built site, in CI through `verify/check_site.sh`
       (with stand-ins for the API documentation and the map) and in the website build with the real parts.
     - Left out: sections, chapters and pages are not in the index, since docstrings cite them only where no single result
       fits; the stored reviews in `research/` are not checked for links, because they describe older versions.
     - *Review* (`research/usability/review-U2-claude.md`, 13 findings, all acted on). 41 citations in docstrings had a
       space or a line break between their brackets and were read neither by the index nor by doc-gen4; they are joined,
       and `verify/check_sources.sh` rejects new ones. The tag "caveat", which reacted to any "fails", is replaced by
       "counterexample", set only by fixed phrases next to the citation (listed in `AGENTS.md`); "converse" and "step" are
       new, and about 60 passages were reworded to these phrases or cite the result itself (`[NW, Theorem 17.3][NW]`
       and not "Theorem 17.3 of [NW]"). The index marks definitions, folds long rows, has an anchor for every row and a
       filter box, and begins with what an entry does not promise. The test requires a minimum size and accounts for
       every entry of `FINDINGS.md`; the links into the declaration map are checked against the data of the map. No tag
       is required in docstrings: an entry without one still says nothing about its agreement with the book.
3. **M21** (Bregman distances, Legendre functions, the rest of Beck; continues M19-F), **M27** (semialgebraic functions
   and the KL property), **M20** (polyhedral theory and relative interiors), **M26** (Clarke's calculus for sets and
   vector maps). After every milestone or two a docking pass and a paper update.
4. **The next version of the collected corrections note**, after these milestones and with what they find. In version 3,
   the literature paragraphs on [BC, Theorem 5.33 (iii) and Proposition 6.19 (iv)] should also mention the changed
   hypotheses in ReasBook, as `FINDINGS.md` does. Candidates so
   far: [HT, Proposition IX.4]; [Beck, Lemma 9.7, Theorems 9.8, 9.12 and 9.24]; [Beck, Theorem 14.3]
   (limit points of alternating minimization; with the remark on Tseng's Theorem 4.1 (c), and credit to Yu's lecture notes for the
   product domain); [Nesterov, Theorem 3.2.11]; the slip in (4.2.45) and the start of Theorem 4.2.4 in [Nesterov]; the small items on
   [NW, Algorithm 18.3] and [NW, Theorem 17.6], and [NW, Exercise 9.13] (small);
   [BST, Remark 3.4 (i)] (small: bounded level sets of `f` and `g` do not bound the iterates of PALM); the two lemmas of Gonzaga, Karas and Vanti only after a comparison with
   the journal version. The author decides on the publication.
   *Written on 2026-12-29* (five new items, four slips and the remark on PALM; without the two lemmas, since the journal
   version was not available), reviewed by an independent Claude agent (`research/corrections-note/review-v4-claude.md`) and by
   Gemini (`research/gemini-reviews/review-note2v4.md`): no mathematical error; corrected were credits (ReasBook, Tseng), the
   effects of Theorem 4.2.3 and wording.
5. Later, order open: M22 (saddle functions), M23 (monotone operators), M24 and M25 (set-valued analysis), M28
   (interior-point methods, conic duality), M29 (degree theory), M30 (verified linear algebra).

## M21. Legendre functions and the rest of Beck

Selected by the author on 2026-12-25 (plan after M19). One package after another, with the rules of
`research/m19/common-brief.md`; briefs in `research/m21/`, one review per package, a second model family for the larger ones.
Beck works in finite-dimensional spaces; the statements here are for Hilbert or normed spaces where the proof allows it.

- [x] A. Legendre functions ([R, Section 26]): essentially smooth and essentially strictly convex functions, their
  duality under conjugation, the gradient as a homeomorphism between the interiors of the domains, Bregman distances of
  conjugates. Done (2026-12-26), three files.
  `EssentiallySmooth.lean`: the two definitions (Rockafellar's three conditions, with the Fréchet derivative in normed
  spaces); **Theorem 26.1**, one half in every normed space and without lower semicontinuity, by an elementary bound of the
  gradients in place of Theorem 25.6; **Lemma 26.2**, for each boundary point and one interior point; essential strict
  convexity as "no two points have a common subgradient" in every inner product space; **Theorem 26.3** and
  **Corollaries 26.3.1–26.3.3**; in finite dimension the local bound of the subgradients, differentiability from a single
  subgradient (converse part of Theorem 25.1) and continuity of the gradient (part of Theorem 25.5).
  `LegendreFunction.lean`: `IsLegendre`; **Theorem 26.4** in Hilbert spaces and **Corollary 26.4.1**; **Theorem 26.5** with
  the gradient as an `OpenPartialHomeomorph`; co-finite functions (**Corollary 13.3.1**), **Theorem 26.6** and
  **Lemma 26.7**; for Bregman distances `B_f (x, y) = B_{f*} (∇f y, ∇f x)`, `B_f (x, y) = 0` only for `x = y`, and
  mirror steps that stay in the interior of the domain, with essential smoothness as the only condition on derivatives;
  for Legendre functions the step in closed form, `∇ω* (∇ω x - t a)`, and existence and uniqueness of the step without
  strong convexity, with a proper lower semicontinuous convex `g` (from bounded sublevel sets, from
  `∇ω x - t (a + b) ∈ int (dom ω*)` with `b ∈ dom g*`, or for co-finite `ω`).
  `LegendreExamples.lean`: `‖x‖² / 2`, separable sums (domain, subdifferential, gradient, conjugate), the negative
  entropy with its conjugate, also on the `ℓ₁` space of `EntropicMirrorDescent.lean`, the entropic
  mirror step on the orthant, the Burg entropy with its conjugate, `x² / 2` on `[0, ∞)`, which is not essentially smooth,
  and a Legendre function on `ℓ²` whose conjugate has a domain with empty interior.
  No printed statement was found false, also not for functions that are not proper (Theorem 26.5), in dimension `0` or for
  domains with empty interior. **Left out**: the two-dimensional examples of Section 26, its remarks on boundary limits of
  gradients after Corollary 26.4.1 and on powers of distance functions, and the notions of Bauschke, Borwein and
  Combettes (2001) for Banach spaces.
  **Mathlib** (Legendre transform, essentially smooth, convex or Fenchel conjugate, gradient of strictly convex
  functions): nothing in master or in open pull requests. ReasBook (branch `v4.26.0`, searched on 2026-12-26) proves the
  results of Section 26: Theorems 26.1–26.5 on `Fin n → ℝ`, with the unique subgradient as the gradient in the definition
  of essential smoothness and Theorem 26.5 for proper functions; Theorem 26.6 and Lemma 26.7 with Mathlib's gradient on
  `EuclideanSpace ℝ (Fin n)`. Nothing adapted.
  Reviewed by a Claude agent (`research/m21/review-A-claude.md`) and by Gemini
  (`research/gemini-reviews/review-M21A.md`); no statement was false or vacuous. Acted on: all findings. The relation to
  Bauschke, Borwein and Combettes (2001) is stated after reading the paper, and their results are credited in FINDINGS.md;
  properness is no longer assumed in Theorem 26.3 and three lemmas; the closed graph of `∂f` is a case of that of `∂_ε f`
  (moved from `DCProgramming.lean` to `EpsSubdifferential.lean`); separable sums of essentially smooth and of essentially
  strictly convex functions; the mirror steps for Legendre functions named above; Theorem 26.6 with a homeomorphism; the
  conjugate of the Burg entropy on the orthant; corrected docstrings. Corollary 26.3.2 was checked in the book: it is for
  two functions, as here. The coverage percentage of [R] is unchanged until the next survey.
- [x] B. non-Euclidean gradient and proximal gradient methods ([Beck, Section 10.9]), with relative smoothness, and
  V-FISTA for strongly convex objectives ([Beck, Section 10.7]). Done (2026-12-26), four files.
  `NonEuclideanGradient.lean` (normed spaces): primal counterparts of a functional with precision `ρ ≤ 1`, which exist
  for `ρ < 1` in every space; sufficient decrease and the bounds for constant steps, exact line search and backtracking
  (**Lemmas 10.65, 10.66**); **Theorem 10.67**; **Lemma 10.70 and Theorem 10.71** with `C / (k + 3)` in place of `C / k`
  and a comparison point that may depend on the point of the sublevel set; greedy coordinate descent (Example 10.73), for
  quadratic functions (Example 10.74), also with a singular matrix, with a radius for positive definite ones; the
  constants for `J + d I` (Example 10.76).
  `BregmanProxGradient.lean` (normed spaces): relative smoothness and relative strong convexity in the sense of Lu, Freund
  and Nesterov as inequalities between Bregman distances, equivalent to the convexity of `L w - f` and `f - μ w`;
  **Theorem 10.81** with variable steps, for every comparison point, backtracking (B5) with Beck's test and with the test
  of relative smoothness; the linear rates of [LuFreundNesterov2018, Theorem 3.1]; convergence of the iterates in finite
  dimension, for strongly convex `w`, a closed set `C` and `B(z, x k) → 0` along subsequences that converge to a minimizer
  `z` (automatic where `w` and `w'` are continuous); existence of runs for Legendre functions from package A.
  `BregmanProxGradientExamples.lean`: the exponentiated gradient method on the simplex, and mirror steps for the entropy
  on its convex parts; the Poisson loss with the Burg entropy [BauschkeBolteTeboulle2017, Lemma 7], whose gradient in
  general is not Lipschitz.
  `StronglyConvexFista.lean` (Hilbert spaces): **Theorem 10.42** for every comparison point and with the sufficient decrease
  condition, also for strongly convex `g` [ChambollePock2016, Remark B.2]; linear convergence of the iterates; the case of
  the LASSO (`vfista_rate_lasso` in `Lasso.lean`). For `g = 0` it is `constantStep_sub_le` of `EstimateSequences.lean`,
  which stays, since it is a case of Nesterov's general scheme there.
  The descent lemma and the first-order characterization of convexity are now proved in normed spaces
  (`descent_lemma_fderiv`, `convexOn_iff_forall_bregmanDist_nonneg`); the versions for gradients follow from them.
  The brief asked whether the claim of Section 10.9.2 that the method is well defined is false like Lemma 9.7: it is not,
  since it is made for points of `dom g ∩ dom ∂ω` (noted in FINDINGS.md).
  Left out: Example 10.64 (the `ℓ∞` norm), which the general theorems cover; steps up
  to `2 / L` for symmetric Bregman distances and convergence without strong convexity [BauschkeBolteTeboulle2017,
  Theorems 1, 2]; dual averaging [LuFreundNesterov2018]; block, stochastic and accelerated Bregman methods (not in the
  brief).
  **Mathlib** (Bregman, relative smoothness, proximal gradient, coordinate descent, accelerated gradient): nothing in master
  or in open pull requests; #43429 proposes the descent lemma. ReasBook (branch `v4.30.0`) has the results of Sections
  10.7 and 10.9 for minimizers and with Beck's constants, the proximal method in finite dimension, and no relative
  smoothness; in Theorem 10.71 it bounds the distance to the set of minimizers, as we do since the reviews. optlib has
  block coordinate descent and Nesterov's methods. Nothing adapted. The two bounds between the entries of a matrix and its
  Euclidean operator norm are Mathlib's (`Matrix.norm_apply_le_l2_opNorm`, `Matrix.l2_opNorm_le_sqrt_card_mul_norm`).
  **Reviews** (2026-12-26) by Claude (`research/m21/review-B-claude.md`) and Gemini
  (`research/gemini-reviews/review-M21B.md`); no statement was false or vacuous. Acted on: the comparison point in
  Theorem 10.71 depends on `z` (the old hypothesis excluded singular matrices); weaker hypotheses (precision `ρ` in the
  rate, `0 ≤ μ ≤ L` in the sublinear bound with `L - μ`, trial steps up to `s` only, proper spaces, no gradient in the
  quadratic growth); lemmas that users need (derivative and convexity of quadratic functions, runs and a radius for greedy
  descent, strong convexity of least squares, the entropy on parts of the simplex, continuity of the Bregman distance,
  runs under a boundedness condition); one induction for both backtracking theorems; two matrix lemmas dropped for
  Mathlib's; credit to Chambolle and Pock and the case of strongly convex `g`; citations and wording. Not changed:
  `constantStep_sub_le` keeps its own proof, since it is a case of Nesterov's general scheme.
- [x] C. incremental and dual projected subgradient methods ([Beck, Sections 8.4, 8.5]). Done (2026-12-26), three files and an
  addition to `ProjectedSubgradient.lean`.
  `ProjectedSubgradient.lean`: the `O(1 / √k)` rate of the best value on bounded sets (**Theorem 8.30**, from M17-B), with
  about half of the constant and for `k ≥ 1`, from a corrected Lemma 8.27 (b); the printed lemma lacks
  the condition `D ≥ 0`, which holds in all its uses (`FINDINGS.md`, gaps and slips; no candidate for the corrections note).
  `IncrementalSubgradient.lean`: runs as a predicate, with an order of the components that may change between the cycles and
  one constant for each component; **Lemma 8.39** for every point of the set, constant steps, **Theorem 8.40** (a) for the
  infimum and (b) with a sharper constant; runs exist.
  `LagrangeDual.lean`: the dual function on a set `X` with inequality constraints, its concavity and subgradients,
  **Theorem 8.42, Corollary 8.43** and a multiplier with this bound; **Theorem 3.60** with products in place of quotients and an
  equality residual, and its scalar form for package G; **Lemma 8.44**. `nlpDual` in `Sensitivity.lean` is a case, and its
  concavity is now derived from the general one.
  `DualSubgradient.lean`: runs as a predicate, shown to be runs of the projected subgradient method for `-q`; **Lemma 8.45**
  for all steps and ranges of iterates, constant steps, **Theorem 8.46, Lemma 8.47, Theorem 8.48, Corollary 8.49**, the best dual
  value; runs exist for compact `X` and continuous functions; **Example 8.50** and the network problem of **Section 8.5.4**.
  Witnesses in `verify/NonVacuity.lean`: an incremental run with alternating order, a projected run on `[-1, 1]`, the linear
  program (8.90) with its optimal value `3 / 2` and Slater point, a network with one link.
  Left out: the stochastic method ([Beck, Section 8.3]; expectations are in `StochasticGradient.lean`), a random order of the
  components, averages of the iterates of the incremental method, equality constraints and general cones in the dual method,
  numerical comparisons.
  Mathlib has no subgradient method and no Lagrangian dual function; no open PR (searched 2026-12-26 for incremental
  subgradient, subgradient method, dual subgradient, Lagrangian dual, Slater, dual function). optlib has the subgradient method for one
  function and weak duality. ReasBook (branch `v4.30.0`) has Lemma 8.27, Theorem 8.30, Lemma 8.39, Theorem 8.40 and Theorem 8.42 to
  Corollary 8.49, close to the book; we found no Example 8.50, no Section 8.5.4 and no Theorem 3.60 there. Nothing adapted.
  **Reviews** (2026-12-26) by Claude (`research/m21/review-C-claude.md`) and Gemini
  (`research/gemini-reviews/review-M21C.md`); no statement was false or vacuous. Acted on: the two bounds of the incremental
  method are needed along the run only, with sufficient conditions as lemmas (bounded subgradients of `f i + ι_{D i}`, which is
  Beck's Assumption 8.38 for functions with domain `D i`; Lipschitz on an open `D i ⊇ C`), and runs exist for such subgradients;
  two-sided bounds on the value in Theorem 3.60 and in all rates of the dual method, from one lemma; constant steps under
  Slater's condition; the basic bounds for every upper bound `p` of the dual values of the run, with corollaries for a feasible
  point and for the infimum; the radius of a bounded set measured from the comparison point; the `ℓ₁` bound of the multiplier;
  convexity of linear constraint functions; the projection onto the orthant from `Polar.lean`; the source of Lemma 8.39, the
  constant of Bertsekas' Proposition 3.1, citations, `FINDINGS.md` and `DESIGN.md`. Not changed: the joint bound
  `ρ₁ s₁ + ρ₂ s₂ ≤ 2 δ` (optional in the review) is not stated.
- [x] D. dual-based proximal gradient methods ([Beck, Chapter 12]). Done (2026-12-26), three files.
  `SeparableSum.lean`: domain, subdifferential, conjugate and prox of separable sums on `PiLp 2 E`; the versions for
  `EuclideanSpace ℝ ι` in `ProxActivation.lean` and `LegendreExamples.lean` are now cases of them.
  `DualProximalGradient.lean`: **Lemma 12.3, Lemma 12.5** (with the shift `b`), zero duality gap and primal attainment
  without a qualification condition, dual attainment under `sri` or `ri` conditions (**Theorem 12.2**), dual solutions as
  Kuhn–Tucker vectors, **Lemma 12.7**; both methods in primal form as predicates, shown to be ISTA and FISTA on the dual, runs
  exist; **Theorems 12.4, 12.8, 12.9, 12.10**, and convergence of the dual values and of the primal sequence without a dual
  solution; several terms with the step of each block (Algorithm 9, **Lemma 12.15**), dual blocks from the sum rule; the
  accelerated method for two terms (**Theorem 12.19, Remark 12.20**).
  `DualProximalGradientExamples.lean`: projection onto a polyhedron (Algorithms 1, 2) and onto an intersection (Algorithms
  3, 4), with dual solutions for every nonempty intersection of half-spaces (**Example 12.11**), `f + τ ‖D ·‖₁` for strongly
  convex `f` and the quadratic `f`, total variation on graphs and on a path (Algorithms 6, 7), **Example 12.22** with
  even and odd edges.
  Also `ConvexFun.prox_comp_of_comp_adjoint_eq_smul` ([BC, Proposition 24.14]) in `ProxCalculus.lean`, the sum rule over a
  finite type in `SriQualification.lean`; `const_mul_convexIndicator` moved to `Prox.lean`.
  Witnesses in `verify/NonVacuity.lean`: three runs for the signal `(3, 0, 0)`, two half-planes with both methods, two discs that
  touch, `z² - 3 z + |z|`, three terms on `ℝ`.
  Left out: the dual block methods with cyclic and random order (Theorems 12.17, 12.18), which need the block proximal
  gradient method of [Beck, Chapter 11], for a later package; backtracking and other weights (they follow from the bridge to
  `proxGradStep`); a dual solution for polyhedral `g` in general; the slow example 12.12 and all numerical comparisons;
  the explicit projections onto half-spaces in Algorithm 5; isotropic total variation in two dimensions (Algorithm 8, Example 12.23; the
  anisotropic one is the graph theorem with degree `4`).
  Mathlib has no proximal operators and no Fenchel duality; no open PR (searched 2026-12-26 for dual proximal gradient, proximal
  gradient, total variation denoising, Fenchel dual, separable sum, proximal). In optlib's file list we found no dual
  proximal gradient method. ReasBook (branch `v4.30.0`) has the chapter in finite dimension, by its file names Lemmas 12.3, 12.5, 12.7,
  12.15, Theorems 12.2 to 12.10, 12.17 and 12.19 and the algorithms, with one- and two-dimensional total variation. It
  also has Theorem 12.18, under another number: `Chap12/Theorem_12_14.lean` proves both bounds for the dual block method with
  random order, in expectation and with the integrability of the bounded quantities as a hypothesis (to compare with in the
  package on block methods), and `Definition_12_22.lean`, `Definition_12_23.lean` split the isotropic total variation into
  three terms (Example 12.23). We read only a few of the files. Nothing adapted.
  **Reviews** (2026-12-26) by Claude (`research/m21/review-D-claude.md`) and Gemini
  (`research/gemini-reviews/review-M21D.md`); no statement was false or vacuous. Acted on: bounds for the primal error of both
  methods with any dual point, from which the primal rates now follow; the duality gap `0` in the attainment theorems; dual
  solutions for intersections of half-spaces; the rates for `f + τ ‖D ·‖₁`, from which those for the total variation follow,
  with the dual solution and its size public, and the quadratic `f`; the unaccelerated rate for intersections
  (`projection_iInter_rate`; the fast one is now `projection_iInter_rate_fast`); the rates for several terms for every
  `L ≥ p / σ`; the polyhedron rates also say that the limit is the projection; the simplified dual steps; existence and
  uniqueness of the minimizer of the total variation problem and the norm of the difference map as lemmas; the subdifferential
  of a separable sum without a condition on the functions; `StrongConvexFun.add_convexFun` in normed spaces
  (`UniformConvexFun.lean`); a shorter proof of the proximal step for the conjugate; the gap in Section 12.4.1
  (`FINDINGS.md`), the comparison with Combettes, Dũng and Vũ, the record on ReasBook, a damaged docstring, citations. Not
  changed: the convergence theorems still go through the convergence of the dual values, which is a result of its own, not
  through the new bounds.
- [x] E. alternating minimization ([Beck, Chapter 14]). Done (2026-12-26), two files.
  `AlternatingMinimization.lean`: runs as a predicate on iterates, runs exist (**Lemma 14.1**), coordinate-wise minima
  (Definition 14.2). **Theorem 14.3 is false as printed**, also for convex functions (`FINDINGS.md`); proved under
  `HasBlockDecreaseAt`, which holds for functions continuous on a product domain, with uniqueness only at the limit point and
  not in two consecutive blocks. The composite model: **Lemma 14.7, Corollary 14.8, Theorem 14.9** (with `f + ∑ g j` lower
  semicontinuous as a hypothesis), not affected. The rates: **Theorem 14.11** for `p` blocks with `2 L p (p - 1) R² / (k + 2)`,
  **Theorem 14.15** for two blocks in normed spaces with `2 min (L₁ R₁²) (L₂ R₂²) / (k + 4)`, where `v 0` minimizes for `u 0` as
  in Beck (otherwise shift the run by one step); both for every comparison point. Runs for real functions over sets
  are runs for `f` plus indicators; two-block least squares over convex sets as a corollary.
  The recursions behind the rates ([Beck, Lemma 11.17]) are in `NonEuclideanGradient.lean`.
  `AlternatingMinimizationExamples.lean`: a convex counterexample to Theorem 14.3 (its only coordinate-wise minimum is `0`),
  one with scalar blocks, and a real-valued one for continuity on the sublevel set only; **Example 14.4** (Powell) with all
  iterates in closed form, **Example 14.5**; the rate of alternating projections.
  Witnesses in `verify/NonVacuity.lean`: `½ (a - b)² + ½ b²` with `a ≥ 0` for both rates and Theorem 14.9, three blocks for
  existence and the corrected Theorem 14.3, Corollary 14.8, least squares, alternating projections.
  Left out: Lemmas 14.13 and 14.14 as statements of their own (the proof of the rate for two blocks compares an exact step
  with a step towards the comparison point and needs no gradient mapping); the remarks on iteratively reweighted least
  squares; rates for strongly convex functions; block proximal gradient ([Beck, Chapter 11]) and block conditional gradient.
  A slip without effect: Assumptions 14.10 (C) and 14.12 (E) give `R_α` for `α > 0`, but the theorems use `α = F(x⁰)`, which can
  be negative or zero; a larger `α` does as well.
  Mathlib has no block coordinate descent; no open PR (searched 2026-12-26 for alternating minimization, coordinate descent,
  Gauss-Seidel). optlib has the proximal linearized method for two blocks (our `PALM.lean`), no exact minimization. ReasBook
  (branch `v4.30.0`) has the chapter in finite dimension, under partly different numbers, with Beck's constants, with an
  additional hypothesis in Theorem 14.3, and with the block minimizers of Powell's function but, as far as we saw, no run. We
  read the statements and not all proofs. Nothing adapted. Bertsekas' Proposition 2.7.1, the source of Theorem 14.3, is known
  to us only from a quotation; the paper of Grippo and Sciandrone was not accessible.
  Reviews: Claude (`research/m21/review-E-claude.md`) and Gemini (`research/gemini-reviews/review-M21E.md`) found no error in a
  Lean statement. Acted on: the constant for `p` blocks (it was `4 L (p - 1)² R²`), uniqueness and uniform decrease only
  where they are used, weaker instances, Corollary 14.8 as a theorem of its own, shifted runs, runs over sets, `C¹` and the limit
  points of Powell's function, the literature on Theorem 14.3. Not adopted, with reasons:
  - that the convex example contradicts parts (a) and (b) of Tseng's Theorem 4.1 (Claude, 1): it is not regular on the level
    set (`FINDINGS.md`);
  - continuity only on the sublevel set (Claude, 7): false, by the real-valued example; the theorem takes continuity within the
    domain at the points of the sublevel set;
  - that slices of a convex subset of `E₁ × ℝ` depend lower semicontinuously on the other block (Gemini): this fails for the
    scalar block over a parameter in `E₁`; for two scalar blocks it holds, and the docstring of the examples has the argument.
- [x] F. spectral functions ([Beck, Chapter 7]): Fan's and von Neumann's trace inequalities, conjugates and proximal
  operators of spectral functions of symmetric matrices, then of singular values.
  - [x] symmetric matrices. Done (2026-12-26), three files; the choice of the matrix space is in `DESIGN.md`, section 5.
    `NormalDecomposition.lean`: the structure `IsNormalDecomposition` (after Lewis 1996), from which all results on `f ∘ γ`
    follow, and **Theorem 7.9** (conjugates under isometries).
    `SpectralFunction.lean`: **Theorem 7.14** (Fan's inequality with equality iff), Schur's theorem, the
    Hoffman–Wielandt inequality for symmetric matrices, **Theorem 7.15** (conjugate), **Theorem 7.17** (convex, lower
    semicontinuous and proper, each iff), subgradients, **Theorem 7.18** (proximal operator) for every diagonalization, also
    for proximal points of nonconvex functions, projections onto spectral sets.
    `SpectralFunctionExamples.lean`: the separable case, `-log det`, negative entropy, largest eigenvalue, trace norm, the
    projections onto the positive semidefinite cone (also a criterion without a diagonalization) and the spectahedron.
    Witnesses in `verify/NonVacuity.lean` with a non-diagonal orthogonal matrix, one for a nonconvex set.
    Left out: complex Hermitian matrices (the abstract part would apply; the library works over `ℝ`); differentiability of
    spectral functions; other entries of Beck's tables, which follow from the separable case or from
    `prox_convexIndicator_setOf_eigenvalueVector_mem` and a result on vectors.
    The chapter is correct as printed as far as formalized; one imprecise sentence before Theorem 7.14 is in `FINDINGS.md`,
    also a remark on Theorem 7.9. Slips without effect, checked on the pages: `f` for `g` in Definitions 7.12 and 7.22; the
    domain `𝔼` for `ℝⁿ` in Theorem 7.15 and for `ℝʳ` in Theorem 7.26; `Tr(XY)` for `Tr(XᵀY)` in the proof of Theorem 7.26;
    `C ⊆ ℝ^{m×n}` for `C ⊆ ℝʳ` before (7.11).
    Mathlib has the spectral theorem, Birkhoff's theorem and the rearrangement inequality, all used here, and the Frobenius norm
    without inner product; no trace inequality. Open PRs (searched 2026-12-26 for trace inequality, von Neumann, Schatten,
    nuclear norm, singular value, majorization, Hilbert-Schmidt): #41477 (Hilbert–Schmidt inner product), #33406
    (majorization), #32126 (singular values), #44525 (Schatten classes); none has Fan's or von Neumann's inequality. optlib has
    nothing on spectral functions. ReasBook (branch `v4.30.0`) has the chapter: Fan's and von Neumann's inequalities,
    conjugates, convexity, proximal operators for closed convex functions with ordered eigenvalues, and projections. We read
    its statements and not all proofs. Nothing adapted.
  - [x] singular values. Done (2026-12-26), two files.
    `SingularValueFunction.lean`: the thin singular value decomposition with Mathlib's singular values, **Theorem 7.25** (von
    Neumann's inequality with equality iff) through doubly substochastic matrices, the singular values are nonexpansive,
    **Theorem 7.26** (conjugate), **Theorem 7.28** (convex, lower semicontinuous and proper, each iff), subgradients,
    **Theorem 7.29** (proximal operator) for every factorization `U diag(v) Vᵀ` with orthonormal columns, also for proximal points
    of nonconvex functions, unitarily invariant seminorms.
    `SingularValueFunctionExamples.lean`: separable functions with any number of columns, the nuclear norm (a norm, conjugate,
    singular value thresholding, the rate of the proximal gradient method, matrix completion), the largest singular value as
    operator norm, the projection onto a spectral norm ball, the proximal operator of the spectral norm, the Eckart–Young theorem for the Frobenius norm.
    Witnesses in `verify/NonVacuity.lean` with a `2 × 3` matrix, its zero matrix and a matrix without columns.
    Left out: complex matrices; the Schatten and Ky Fan norms by name (Examples 7.23 and 7.24; they are seminorms by
    `exists_seminorm_singularValueVector` once the vector norm is one); the proximal operator of the Ky Fan norms and the
    projection onto the nuclear norm ball (Examples 7.30 and 7.31), which need the results on vectors first; the singular values of
    `Xᵀ`; differentiability.
  - Reviews: Claude (`research/m21/review-F-claude.md`) and Gemini (`research/gemini-reviews/review-M21F.md`) found no false or
    vacuous Lean statement. Acted on:
    - the operator norm of linear maps on matrices (Claude, 1): a norm structure over Mathlib's uniform structure, not the
      proposed topology instance, with which topological rings and completeness of the symmetric matrices are not found
      (`DESIGN.md`, section 5); with it matrix completion with step and rate;
    - all proximal points of proper functions, for eigenvalues and singular values; `FINDINGS.md` had claimed this for
      every diagonalization, which is false for repeated eigenvalues;
    - no lower semicontinuity or completeness for the proximal operator of `f ∘ λ`, `f ∘ σ`; no closedness for the
      projections. For the largest eigenvalue, the maximum norm and the spectral norm no sign condition on `α`, which follows
      from the equation for the level, and no nonempty index type;
    - existence of the level `μ ≥ 0`, named lemmas for the nuclear norm, `σ (-X) = σ X`, von Neumann's inequality with the
      absolute value, columns indexed by any type of the right size, `ProperSpace` for matrices, shorter proofs, and the
      corrections of the documentation, among them the list of slips above.

    Not adopted, with reasons:
    - lower semicontinuity stays in `prox_sum_eigenvalueVector` and `prox_sum_singularValueVector`: if `φ` has a proximal
      point at one `v i` but not at another, then the sum has none, and the two sides can differ;
    - one form for all multiples (Claude, 9): `logDetBarrier` has the value `⊤`; the largest eigenvalue now has the
      real form, and `DESIGN.md` states the rule;
    - von Neumann's paper of 1937 is not cited (Gemini, 9): zbMATH has two records that differ in the last page, and we have
      not seen the paper.
- [x] G. the ergodic `O(1 / N)` rate of ADMM ([Beck, Theorem 15.4]). Done (2026-12-26), two files.
    `ADMMErgodic.lean`: the proximal ADMM as the predicate `IsProxADMMRun` in Hilbert spaces for `EReal`-valued convex `f`,
    `g`; one step and the averages against an arbitrary comparison point and multiplier; **Theorem 15.4** at a Kuhn–Tucker
    point, with a lower bound for the value, and under Beck's assumptions; ADMM as the case `P = Q = 0`; a rate at feasible points
    for `min f x + g (A x - c)` with a Lipschitz `g`; existence of runs (coercive quadratic parts); the linearized method with
    its proximal steps, existence of runs and explicit constant; existence of a multiplier from a qualification condition
    (`sri` in Hilbert spaces, relative interiors in finite dimension, [Beck, Theorem 15.3]); Fejér monotonicity.
    `ADMMErgodicExamples.lean`: `min ‖T x - b‖² / 2 + τ ‖D x‖₁` without linear systems, and the low-rank plus sparse
    decomposition of a matrix with the nuclear norm, both with explicit steps and rates; since the reviews also
    ADMM for the LASSO and basis pursuit.
    `Cocoercive.lean`: Fermat's rule for a convex plus a differentiable function (`ConvexFun.hasSubgradientAt_neg_of_isMinOn_add`),
    from which the optimality condition of the ADMM steps now follows.
    The source: Theorem 15.4 and both constants are correct as printed; the averages are over the iterates `1, …, N + 1`. Slips
    without consequences: p. 431 writes `z ∈ dom h₁` for `z ∈ dom h₂`; the linearized method admits `α = 0` for `A = 0`;
    p. 433 pairs `f₁` with `z` and `f₂` with `w` in the function of the second block, the other way round than in the problem and
    in Algorithm 2; on p. 436 the minimum for `x` is written over `ℝᵐ` in place of `ℝⁿ`, and `wᵏ = xᵏ` is claimed for all `k`,
    which at `k = 0` needs `w⁰ = x⁰`.
    Witnesses in `verify/NonVacuity.lean`, among them a run with `P = Q = id`.
    Left out: convergence of the iterates of the proximal method (only Fejér monotonicity; the limit argument of `ADMMStep.lean`
    would have to be redone in the seminorms of `P`, `Q`); dual steps `τ ρ` in the ergodic rate; over-relaxation; rates of the
    last iterate; the remaining examples of Beck's Section 15.4, which are instances of the general steps.
    Searches (2026-12-26): Mathlib has no ADMM, and no open PR matches ADMM, alternating direction, method of multipliers,
    augmented Lagrangian or ergodic. optlib has convergence of ADMM and no rate file. ReasBook (branch `v4.30.0`) proves
    Theorem 15.3 and the upper value bound and the residual bound in finite dimension, and has the recursions of the
    examples. He–Yuan (2012) and Gao–Zhang (2017), read as preprints, have ergodic bounds of other forms. Nothing adapted.
  - Reviews: Claude (`research/m21/review-G-claude.md`) and Gemini (`research/gemini-reviews/review-M21G.md`) found no false or
    vacuous Lean statement and confirm Theorem 15.4 as printed. Acted on:
    - the value bound against every feasible point with `γ = 0`, the residual bound with the factor `γ - ‖ys‖`, and the main
      theorem derived from both;
    - **Theorem 15.3** as a statement of its own (`exists_isMaxOn_admmDual_of_intrinsicInterior`);
    - `isProxADMMRun_neg_id_iff` (the `z`-step for `B = -id` is a proximal step), the rate for `min f x` subject to `A x = b`
      without a second block, ADMM for the LASSO with its normal equation, basis pursuit, the Lipschitz constant of `τ ‖·‖₁`
      (`Lasso.lean`), the matrix iteration as a run of its own;
    - no duplicates: the lemma that a minimizer of the Lagrangian is a Kuhn–Tucker point moved from `ADMMStep.lean` to
      `ADMM.lean` and is public; the dual function is below the Lagrangian (`admmDual_le_add_inner`), which gives the converse of
      zero duality gap and from it the older lemma on zeros of the dual operators;
    - Jensen's inequality in real vector spaces with finite weights; coercivity from a trivial common kernel;
    - the explicit method for `‖T x - b‖² / 2 + τ ‖D x‖₁` is Algorithm 3.2 of Condat (checked in the author's version), whose
      convergence needs only half of `‖T‖²`; the sources of the method and of the proof from Beck's notes; the descriptions of
      Gao–Zhang and ReasBook; the list of slips above;
    - `verify/check_site.sh` checks that every name `ConvexAnalysis.…` in backticks in a library file exists. Besides the wrong name
      found by both reviewers there were two names of private lemmas.

    Not adopted, with reasons:
    - He–Yuan have no proximal term (Gemini, 2): the preprint has a semidefinite one in the first step, (1.5), and none in the second;
    - `ρ > 0` in `isProxADMMRun_linearizedProx_iff` (Gemini, 7, as an alternative): the statement is true without it, and the
      docstring now says what `ρ = 0` means;
    - consensus of several functions (Claude, 8 (c)): it needs the diagonal map with its adjoint and a statement for each
      function, which is not short.
- [x] the docking pass (sixth run, see Reviews) and a count of what the library has of Beck (see the coverage
  section).

## M27. Semialgebraic functions and rates under a Kurdyka–Łojasiewicz exponent

The survey of 2026-12-26 (`research/m27/survey.md`) compares four routes. Chosen: elementary classes with explicit exponents first,
then semialgebraic functions through the Tarski–Seidenberg theorem, adapted from the Apache-2.0 project `chrisflav/oka`; no
general o-minimal structures yet. PaperLib (`google-deepmind/formal-papers`) already has the KL property of semialgebraic
functions and the rates, so the results are not new; the aim is that the library's convergence theorems apply to concrete problems.
Briefs in `research/m27/`; one package after another, two reviews for each.

- [x] A. KL exponents and the three convergence regimes (finite, linear, sublinear), for descent sequences, the proximal
  point and proximal gradient methods and PALM. Done (2026-12-26), two files.
  `KLExponent.lean`: `HasKLExponentAtWith c f z θ` with the constant, `HasKLExponentAt` and `HasKLExponent` without it
  (Li–Pong, Definition 2.3), in any real inner product space; the forms with `infEDist` and with a desingularizing
  function; exponents can be enlarged; every `θ ≥ 0` at noncritical points (Li–Pong, Lemma 2.1); the Łojasiewicz gradient
  inequality for `C¹` functions; exponent `1/2` with the constant `1/√(2μ)` for strongly convex functions, and as an
  equivalent form of the Polyak–Łojasiewicz inequality; exponent `1 - 1/p` for convex functions with growth of order `p` and
  for `c ‖x‖^p`. The criteria that were in `KurdykaLojasiewicz.lean` (`hasKLPropertyAt_of_rpow_le`,
  `ConvexFun.hasKLPropertyAt_of_growth`, `isKLFunction_norm`, `isKLFunction_norm_sq`) moved here and follow from the exponent.
  `KLRates.lean`: the recursion `r (k + 1)^α ≤ C (r k - r (k + 1))` (`r k = 0` for `k ≥ C r 0` if `α = 0`; the linear factor
  `(1 + r 0^(α-1) / C)⁻¹` from the first step if `α ≤ 1`, without `r 0 ≤ 1`; the order `1/α`; the sublinear bound for
  `1 < α ≤ 2`); the remaining length bounded by the gap of the values, for a general desingularizing function (Frankel–
  Garrigos–Peypouquet, Theorem 3); the three regimes for values and iterates (their Theorem 4, for constant parameters and
  exact steps), and superlinear values and iterates of order `1/(2θ)` for `0 < θ < 1/2` (Bento et al. 2025 state superlinear
  convergence without an order). The bounds hold for every `k` from an index `N ≥ 1` on from which the iterates stay where
  the Łojasiewicz inequality holds; `N` depends on the run, and the constants contain the gap at `N`. If the inequality along
  the sequence is known from an index on (also `0`, if the starting value is finite), the versions `…_of_forall_ge` give the
  rates from there. `ConvergenceRateBridges.lean` restates the rates for `θ ≤ 1/2` as Q-linear, R-linear and Q-order.
  `IsDescentSeqTo f a b x z`
  bundles (H1)–(H3); the proximal point method, the proximal gradient method and PALM are instances with `a`, `b` given by the
  steps, each with its linear rate for `θ = 1/2` written out. Witnesses: `|x|` (two steps), `(x - 1)²/2 + |x|` (proximal
  gradient, factor `9/10`, and `1/2` from the start), `x⁴` (the sublinear order is attained),
  `|x|^(3/2)` (superlinear, not finite), `(x - y)²/2` for PALM, and `x²/2` without the exponent `1/4`.
  No printed statement was found false. **Left out**: parameters that vary with `k` and summable errors, the explicit relative
  error of their Theorem 5, the inertial method iPiano (Li–Pong,
  Theorem 5.1). The text of Attouch–Bolte 2009 was not available; the statements were compared with the later papers.
  **Mathlib**: no Łojasiewicz or KL inequality in the pinned version, and no open pull request (Lojasiewicz, Łojasiewicz,
  Kurdyka, linear and sublinear convergence). optlib has the KL property without exponents or rates.
  PaperLib has the exponent (`LojasiewiczExponent`), R-linear rates of the iterates with the subgradient at the new point
  (`LinearRate`), the three regimes of the iterates with the subgradient bounded by the next step (`DiscreteKLRate`), the rates
  without explicit constants, and calculus rules and classes that are missing here (`PointwiseMinKL`, `MoreauKL`,
  `PolyhedralQuadraticKL`, `AnalyticKL`). Here the constants are explicit; we did not find there rates for the values,
  the sublinear regime with the subgradient at the new point, superlinear orders, or the constants of the three methods.
  ReasBook (branch v4.32.2) has the KL property of real valued functions for one method, without exponents or rates. Nothing
  adapted.
  **Reviews** by Claude (`research/m27/review-A-claude.md`) and Gemini (`research/gemini-reviews/review-M27A.md`): no false or
  vacuous statement. Changed after them: the remaining length is bounded for a given desingularizing function; versions from a
  known index; superlinear iterates; the constant of strong convexity; `θ = 1/2` for all three methods; bounds for `x (N + k)`
  instead of `x (N + k + 1)`; hypotheses that follow from the others dropped (`f`, `g` never `⊥`, `0 ≤ L` where `L` is not in the
  conclusion), also in `proxGrad_tendsto_of_hasKLPropertyAt` and `palm_tendsto_of_hasKLPropertyAt`. Not changed: the growth
  criterion keeps `p > 0`, although `p < 1` occurs only at isolated points of the domain; the proximal gradient method keeps a
  global Lipschitz constant of the gradient, as in the sources.
- [x] B. Calculus of exponents (minimum, separable sum, composition), Hoffman's error bound, exponent 1/2 for convex quadratic
  plus polyhedral functions, local linear convergence for the lasso.
  **B1, calculus, done** (2026-12-27), two files. `LimitingCalculus.lean`: Fréchet and limiting subdifferentials of a finite
  minimum, of separable sums over finitely many blocks (`PiLp 2 E`), and the chain rule `∂(g ∘ F) x = F' x† ∂g (F x)` for `C¹`
  maps between Hilbert spaces with a surjective derivative. `KLCalculus.lean`: exponents of minima, separable sums and
  compositions (Li–Pong, Theorems 3.1–3.3, Corollary 3.1), with constants; lower semicontinuity at the point suffices where the
  paper asks for continuity on `dom ∂f` (for minima PaperLib had this already, without the constant in the statement); an error
  bound with a moderate desingularizing function gives the KL property of a convex function (Bolte–Nguyen–Peypouquet–Suter,
  Theorem 5 (ii)). `KLExponent.lean` has the version for exponents, from which the growth criterion now follows, and the
  reduction to Fréchet subgradients (`hasKLExponentAtWith_iff_frechet`), which is useful for package E. The suspicion about
  Corollary 6 (ii) was checked: the corollary does not introduce the number `r₀` in its condition on `φ`. With moderate behaviour on
  `(0, ∞)`, as the paper defines it, the corollary holds; with a fixed `r₀` it fails
  (`exists_errorBound_moderate_near_zero_and_deriv_mul_norm_lt`). It is recorded as a gap, not as a false statement
  (`FINDINGS.md`). **Left out**: Moreau envelopes and the potential functions of Li–Pong (PaperLib has them), the converse
  from the KL property to an error bound (it needs the subgradient flow). Mathlib has neither KL inequalities nor subdifferentials of
  nonconvex functions, in the pinned version or in open pull requests.
  **B2, exponent 1/2, done** (2026-12-27), four files. `HoffmanBound.lean`: Hoffman's bound for finitely many linear
  inequalities and equations with functionals on any real seminormed space, empty families and zero functionals included, and
  closedness of the set of consistent right sides. `PolyhedralFunction.lean`: polyhedral functions `IsPolyhedralFun` with the
  usual constructions, and existence of minimizers of `h (A x) + P x` for strongly convex `h`, if bounded below.
  `KLPolyhedral.lean`: the exponent `1/2` for `h (A x) + P x` with `h` locally strongly convex, `P` polyhedral and an `A` with
  finite-dimensional range, and for minima of finitely many such functions with `h` lower semicontinuous (Li–Pong,
  Corollary 5.1 (i), without smoothness and without continuity of the minimum), the special cases least squares and convex
  quadratics. `PolyhedralLinearRate.lean`: linear convergence of the proximal gradient method (`γ L < 2`) for `h (A x) + P x`,
  given a minimizer, and with hypotheses only on the data and the step for the lasso, nonnegative least squares and least squares
  on a nonempty polyhedron. The proof goes through the error bound and `ConvexFun.hasKLExponentAtWith_of_errorBound`, not through
  Luo–Tseng. **Left out**: nonconvex quadratics (Corollary 5.2; PaperLib has them on polyhedra), condition (ii) of
  Corollary 5.1, Theorems 3.4–3.7 and 4.1 of Li and Pong, explicit constants in the rate and in Hoffman's bound, existence of
  minimizers for `h` that is only locally strongly convex (it fails for the logistic loss alone). Mathlib has no Hoffman bound,
  polyhedral functions or error bounds, in the pinned version or in open pull requests. PaperLib has Hoffman's bound for
  inequalities in finite dimension, and for equations at points of the polyhedron (`exists_hoffman_bound_inter_affine`); its
  `IsPolyhedralConvexFun` is the notion here for proper functions; `RestartedFastGradient.lean` has quadratic growth of least
  squares on compact polyhedra and a linear rate of a restarted accelerated method. `PolyhedralQuadraticPGD.lean` (missed at
  first, found by a review of the paper) has linear rates of the values and iterates of the projected gradient method for convex
  quadratic functions on nonempty polyhedra in finite dimension, for `α ‖Q‖ < 2` and if a minimizer exists. New here are the
  terms `h (A x) + P x`, with the lasso, and the existence of minimizers for least squares. Nothing adapted.
  **Reviews** by Claude (`research/m27/review-B-claude.md`) and Gemini (`research/gemini-reviews/review-M27B.md`): no false or
  vacuous statement. Changed after them: a false remark on a constant in a docstring; the descriptions of PaperLib; existence of
  minimizers, so that nonnegative least squares needs no assumption on solutions; the rate for `h (A x) + P x`; more
  constructions for both predicates; the corrected global form of Corollary 6 (ii) as a theorem; values with `q^(2k)`; the exact
  constant for affine maps, sums of two blocks, and minima in finite dimension without subgradients (`HasKLExponent.iInf_of_nonneg`,
  useful for package E).
- [x] C. Semialgebraic sets and the Tarski–Seidenberg theorem. Done (2026-12-27), six files in `ConvexAnalysis/Semialgebraic/`, adapted
  in part from `chrisflav/oka` (commit 60e2b61, Apache-2.0, no NOTICE file; authors, source and changes in the file headers).
  **The port** was feasible: the files needed (sign diagrams, pseudo-division, semialgebraic sets, formulas; without the
  one-variable theory) compile unchanged against our Mathlib, with deprecation warnings only. Mathlib now has one of their lemmas
  (`Polynomial.sign_eval_eq_of_forall_ne_zero`); the evaluation lemma for `optionEquivLeft`, also in Mathlib now, is not needed here.
  `SignDiagram.lean`, `ParametricSignDiagram.lean`: Hörmander's step and the theorem that the signs of finitely many
  elements of the coefficient ring determine the sign diagram of a family of polynomials; statements and proofs of the source.
  `Basic.lean`: `IsSemialgebraic S` for sets in any real vector space, with polynomials in linear functionals in place of
  coordinates, so that one definition serves for `ℝ`, `ι → ℝ`, `EuclideanSpace ℝ ι`, matrices and products (the source has `ι → ℝ` and
  separate notions for `ℝ`); Boolean operations, products, polynomial preimages, projections along spaces of any dimension, linear
  images in finite dimension; equivalence with the usual definition in `ι → ℝ` for finite `ι`, and the form with polynomials in one variable for `ℝ`;
  invariance under a subspace of finite codimension, so that points are semialgebraic only in finite dimension; the integers are not semialgebraic.
  `Definable.lean`: rules for connectives and quantifiers, semialgebraic maps `IsSemialgebraicFun` with `fun_prop`, the tactic `semialg`;
  compositions, linear and polynomial maps, sums, products, definition by cases. What `semialg` does not support is listed there.
  `Functions.lean`: quotients, `√`, matrix operations, inner products, norms (class `SemialgebraicNorm`: Euclidean, supremum and Frobenius
  norms), infimum and supremum over a parameter, distance to a semialgebraic set (Attouch–Bolte–Svaiter, Lemma 2.3), closure and interior.
  `Examples.lean`: balls, spheres, vectors with at most `s` nonzero entries, matrices of rank at most `r`, the `ℓ¹` norm and its epigraph.
  `verify/NonVacuity.lean` tests the tactic on the ε-δ description of the Fréchet subgradients of one concrete real-valued function, written
  out by hand. The same for `frechetSubdifferential` of a function with values in `EReal` is not in the library; it is the first item of package E.
  **Left out**: extended-valued functions (package E), subsets of the line, monotonicity and choice (package D), rational powers, real closed
  fields other than `ℝ`, bounds on the number of polynomials.
  **Mathlib**: no semialgebraic sets and no Tarski–Seidenberg theorem in the pinned version or in open pull requests; #41112–#41116 on criteria
  for quantifier elimination are still open. PaperLib and TauCeti have semialgebraic sets; nothing adapted from them.
  **Reviews** by Claude (`research/m27/review-C-claude.md`) and Gemini (`research/gemini-reviews/review-M27C.md`): no false or
  vacuous statement, the definition confirmed. Changed after them: a false remark on infinite dimension; projections, quantifiers,
  compositions and infima without hypotheses on the dimension; rules for linear maps, matrices and further norms; products, closure,
  interior, suprema; more formulas for `semialg` and a clear error message; citations; shorter proofs.
- [x] D. Semialgebraic functions of one variable, semialgebraic choice. Done (2026-12-27), two files in `ConvexAnalysis/Semialgebraic/`.
  `OneVariable.lean` (adapted in part from `chrisflav/oka`, same commit as in package C; source and changes in the header): the
  semialgebraic subsets of the line are exactly the finite unions of intervals (order-connected sets); a semialgebraic property
  holds near an end or fails near it, for `t → a+`, `t → a-`, `t → ∞`, `t → -∞` in one theorem; the monotonicity theorem: continuous
  outside a finite set, and constant or strictly monotone on each interval that avoids it, for functions on `ℝ` and for functions
  with semialgebraic graph over a subset; limits in `[-∞, ∞]` at an end, convergence of bounded curves `ℝ → W`; the growth bound
  `|h t| ^ N ≤ t - a` if `h t → 0` for `t → a+`, and `‖γ t - q‖ ^ N ≤ t - a` for curves, with the forms for
  `t → a-`, `t → ∞` and `t → -∞`; `exists_norm_sub_le_sub`: a continuous `L` with `L t → 0`,
  `‖γ t - γ s‖ ≤ L t - L s` and `L t ^ N ≤ t - a`, the input of the curve lemma of package E.
  `Choice.lean` (not from oka, which has compact fibres over the line only): for semialgebraic `S ⊆ V × W` a semialgebraic `g : V → W` with
  `(v, g v) ∈ S` over the projection of `S`, without closedness or boundedness of the fibres; `g v` depends only on the fibre. `V` may have
  any dimension; `W` must have finite dimension, as every semialgebraic map has its values in such a space. Consequences: nearly minimal
  points of a function on the fibres, a continuous curve in `S` near an end point, the curve selection lemma with `γ 0 = x` and `γ` continuous on `[0, b)`.
  **Left out**: differentiability outside a finite set (Kurdyka, Lemma 2, has it; package E does without), so also the `C¹` form of curve
  selection; bounds for the exponent `N`; growth bounds from below and for functions that tend to infinity; cell decomposition;
  general o-minimal structures.
  **Mathlib and other projects**: Mathlib has no semialgebraic sets, no o-minimality, no monotonicity theorem and no definable choice, and no open
  pull request has them. TauCeti and PaperLib both have the monotonicity theorem in o-minimal structures on dense linear
  orders, and definable choice for general fibres and curve selection in such structures on ordered groups; PaperLib also has one-sided
  limits and polynomial bounds. Both work in coordinates. The results are therefore not new; nothing is adapted from these two.
  **Reviews** by Claude (`research/m27/review-D-claude.md`) and Gemini (`research/gemini-reviews/review-M27D.md`): no false or
  vacuous statement; the first proves the main theorem of package E from this package. Changed after them: the choice in a subset of
  the line that is not bounded below, which did not agree with its description; the descriptions of PaperLib and TauCeti; growth at the
  other ends; `L t → 0`; curve selection up to the end point; `eventually_of_frequently` for any end; a shorter proof.
- [x] E. Semialgebraic functions have the KL property, with concrete problems for the proximal gradient method and PALM. Done
  (2026-12-27), five files and two examples.
  `Semialgebraic/Extended.lean`: `IsSemialgebraicEReal f` for `f : V → EReal`, by the epigraph; equivalent to a semialgebraic graph for functions
  without the value `-∞`, with the general case; rules for `fun_prop` and `semialg`: sums, separable sums, multiples, compositions,
  indicators, constrained infima, Moreau envelopes, conjugates, infimal convolutions; the graphs of the Fréchet and the limiting
  subdifferential and the set of critical points are semialgebraic.
  `SemialgebraicKL.lean`: the KL inequality with an exponent `1 - 1/N` at every point, and with one exponent for all limiting
  subgradients on a bounded set at a fixed level;
  semialgebraic functions are KL functions. No lower semicontinuity, any finite-dimensional inner product space. The proof needs
  no derivatives of semialgebraic functions: the curve lemma `sub_le_mul_sub_of_hasFrechetSubgradientAt` replaces them.
  `SemialgebraicDescent.lean`: convergence with a polynomial rate for the proximal gradient method, the projected gradient method and PALM, for
  bounded iterates, their existence, and boundedness from bounded sublevel sets; the counterexample to [BST, Remark 3.4 (i)] and the corrected form.
  `SparseLeastSquares.lean`: least squares plus any function of the set of nonzero entries, with a linear rate and without boundedness; iterative
  hard thresholding, whose limit is a local minimizer, and a global one if it has fewer nonzero entries than allowed. This does not use the theorem on semialgebraic functions, which would give neither the rate nor convergence
  without boundedness.
  `BilinearLeastSquares.lean`: PALM for `f x + g y + ‖B x y - m‖² / 2`, all hypotheses on the data and the steps; the product of
  matrices with Frobenius norms.
  `Examples/SparseLeastSquares.lean`, `Examples/MatrixFactorization.lean`; `verify/NonVacuity.lean` has a run for each method.
  **Findings**: [BST, Remark 3.4 (i)], an explanatory remark, is false as stated; [ABS, Example 5.4 (a)] holds without boundedness, which Lu (2014) had shown (`FINDINGS.md`).
  **Left out**: numbers for the exponent (bounds from the degrees of the polynomials exist in the literature); one exponent for all points
  of an unbounded set; finitely many critical values; the inequality for the Clarke subdifferential, and the one for values below `f z`; products of functions with
  values in `EReal`; penalties `|x|^p` with rational `p` as a rule, and with irrational `p`, which are not semialgebraic [ABS, Example 5.4 (b)]; the
  feasibility problems and the inexact methods of [ABS]; nonnegative matrix factorization with unbounded
  constraint sets as in [BST, Section 4], where boundedness stays a hypothesis (it follows from `palm_exists_tendsto_of_isSemialgebraic`).
  **Mathlib and other projects**: no semialgebraic, o-minimal or KL results in Mathlib or its open pull requests, none on the semialgebraic case in optlib, and none
  found in ReasBook (a search of its default branch only). PaperLib has the KL property of semialgebraic functions on `Fin n → ℝ` with values
  above `-∞`, and of functions definable in an o-minimal structure, and the abstract descent theorem; so the main theorem is not
  new. For the proximal gradient method with a nonconvex term it has the decrease and stationarity bounds. We did not
  find there the convergence of its iterates, nor of PALM or of iterative hard thresholding. Nothing adapted.
  **Reviews** by Claude (`research/m27/review-E-claude.md`) and Gemini (`research/gemini-reviews/review-M27E.md`): no false statement. Changed after
  them: the limit of iterative hard thresholding (local minimizer always, fixed point, bounds for the entries with the penalty); the
  uniform inequality for limiting subgradients; PALM for bilinear least squares with any continuous step rules, so that Frobenius norms and
  two different constants are possible, with the rate of the values; the matrix example on `Matrix`; the matrices of rank at most `r` are closed,
  with a run under a rank constraint; `fun_prop` for the number of nonzero entries and for `Matrix.of`; the rules for functions with values
  in `EReal` without finite dimension; existence and boundedness of projected gradient iterates; the counterexample with both block moduli `1`; earlier
  work on hard thresholding (Beck and Eldar, Vu and Raich); the place of the remark of [BST] in `FINDINGS.md`.
- [x] the docking pass (seventh run, see Reviews).
- [x] the paper: version 1.7 (see Paper).

**Open after the packages of M27**: general o-minimal structures and definable functions (PaperLib has their KL property); the
exponential function; numbers for the exponents of semialgebraic functions; PALM with more than two blocks; the inexact and
the feasibility methods of [ABS]; the items left out in packages A–E.

Later: general o-minimal structures (after what Mathlib adopts), the real exponential function (logistic loss, entropy), KL implies
error bounds for convex functions, further calculus of Li and Pong, stratification for conservative fields.

## M20. Polyhedral theory and relative interiors

The survey of 2026-12-27 (`research/m20/survey.md`) compares the library with [R, Sections 6, 9, 16, 18–20, 23, 31], [BC, Chapters 6, 15, 16] and other
Lean projects. The order follows the use in optimization: first the calculus rules with polyhedral terms, which need only Farkas' lemma and proper
separation, then Minkowski–Weyl and its consequences. TauCeti, Mei, PaperLib and ReasBook have the Minkowski–Weyl theorem, and
ReasBook also has the mixed polyhedral rules in coordinates, so the results are not new; the aim is that the library's duality and subdifferential calculus covers
problems with linear constraints without interior points. Polyhedral sets are given by finitely many continuous inequalities (`IsPolyhedralSet`), as
in `IsPolyhedralFun`. Briefs in `research/m20/`; one package after another, two reviews for each.

- [x] A. Exact calculus with polyhedral terms: separation from a polyhedron ([R, Theorem 20.2]); Fenchel–Rockafellar duality, conjugates, sum and chain
  rules if one term is polyhedral ([BC, Fact 15.25, Theorems 15.27, 16.47]) or both are; the finite-dimensional rules with relative
  interiors without lower semicontinuity ([R, Theorems 16.3, 16.4, 23.8, 23.9, 31.1]).
  `PolyhedralSeparation.lean`: proper separation ([R, Theorem 11.3], as an equivalence), separation of a convex set from a polyhedron with the
  multipliers of the inequalities ([R, Theorem 20.2], also for an empty polyhedron, then without `w ≠ 0`), a supporting functional at a point outside the relative
  interior (for E), Farkas' lemma for infeasible systems, strong separation of disjoint polyhedra in every dimension ([R, Corollary 19.3.3], for B).
  `PolyhedralQualification.lean`: one multiplier theorem (since the docking run in `PolyhedralDuality.lean`) for finitely many affine constraints on a real vector space, for convex functions with values in
  `[-∞, ∞]` (more general than [R, Corollary 28.2.2]); from it one affine sandwich for each of the conditions (a) `g` polyhedral, `dom g ∩ ri A(dom f) ≠ ∅`,
  (b) both polyhedral, `dom g ∩ A(dom f) ≠ ∅`, (c) `K` finite-dimensional, `ri dom g ∩ ri A(dom f) ≠ ∅`, (d) `f` polyhedral, `K` finite-dimensional,
  `ri dom g ∩ A(dom f) ≠ ∅` (needed for the dual problem in C); then duality with attainment, zero gap, and Fenchel duality (`A = id`, [R, Theorem 31.1 (a)]).
  `PolyhedralCalculus.lean`: `(f + g ∘ A)*`, sum and chain rules and the optimality condition for (a)–(d), `(g ∘ A)*`, `(f + g)*` and `∂(f + g)` for (a)–(c), with the steps
  shared with the continuity and the `sri` form. In (a) and (b) `H` and `K` are arbitrary Hilbert spaces. Finite sums with polyhedral and other terms ([R, Theorems 20.1, 23.8]).
  `PolyhedralOptimality.lean`: optimality conditions with multipliers for a convex function under affine inequalities and equations without an interior
  point, strong Lagrangian duality, [R, Theorem 27.4], `∂(f + ι_P) = ∂f + N_P`, normal cones of intersections ([R, Corollary 23.8.1]), and a counterexample
  in `ℝ²` without the relative interior. For differentiable `φ` the subgradient of `φ + ι_C` at an interior point of `C` is the gradient (in `EssentiallySmooth.lean`).
  `Examples/AffineConstraints.lean`; witnesses in `verify/NonVacuity.lean`, one with a function that is not lower semicontinuous.
  Strengthened and moved from `SriQualification.lean` (no lower semicontinuity any more): `subdifferential_add_of_intrinsicInterior`,
  `ConvexFun.nonempty_subdifferential_of_mem_intrinsicInterior` ([Beck, Theorem 3.18], now in full; so are [Beck, Theorems 3.40, 4.15], and the count below is updated),
  `subdifferential_sum_range_of_intrinsicInterior`, `subdifferential_sum_univ_of_intrinsicInterior`; also `exists_dual_of_intrinsicInterior`.
  **Findings**: [BC, Fact 15.25] and the results that rest on it need neither finite dimension nor lower semicontinuity of `f` (`FINDINGS.md`). For finite-dimensional
  `K` the semicontinuity can already be dropped from the book's own proof, which goes through [R, Theorem 31.1 (a)]; the first version of the entry
  overlooked that proof, corrected after the review. The remark in
  [R, Theorem 31.1] that the closedness assumption in (b) is superfluous for a polyhedral function is right for that function and wrong if read for both; it is
  a matter of wording and only noted in the module docstring.
  **Left out**: the dual condition of [R, Theorem 31.1] with primal attainment (package C has the attained infimal convolutions); [R, Theorem 28.2] with
  nonlinear constraints and relative interiors; versions with `IsPolyhedralSet` (package B defines it); [BC, Corollary 16.50 (ii)–(iv)]; in (d) a linear `A` that is not
  continuous; the long names with `_of_isPolyhedralFun_of_isPolyhedralFun` stay, since they follow the scheme of the other qualifications.
  **Mathlib and other projects** (2026-12-27): neither proper separation nor polyhedral calculus in Mathlib or its open pull requests; #47864 (new, the
  Fenchel–Moreau theorem and subdifferentials) is added to section 7 of `DESIGN.md`. ReasBook has [R, Theorems 11.3, 20.1, 20.2, 31.1] for functions and sets on `Fin n → ℝ`,
  TauCeti the rules with relative interiors, PaperLib proper separation. Nothing adapted.
  Reviews: `research/m20/review-A-claude.md`, `research/gemini-reviews/review-M20A.md`.
- [x] B. Polyhedral sets and Minkowski–Weyl: cones, sets, images under linear maps, sums, strong separation of disjoint polyhedra ([R, Theorems 19.1, 19.3]).
  `MinkowskiWeyl.lean` (only Mathlib imports): over every linearly ordered field, a cone in a finite-dimensional space is finitely generated iff it is given by
  finitely many linear inequalities (`PointedCone.fg_iff_dualFG`), and solution sets of finitely many inequalities are the sets `conv V + cone U` with finite `V`, `U`.
  The proof is our own: two elimination steps, a half-space cutting a finitely generated cone and a ray added to a cone given by inequalities, both in every
  dimension. It uses neither closedness nor Farkas' lemma, and nothing had to be restricted to `ℝ`.
  `PolyhedralSet.lean`: `IsPolyhedralSet` with constructors for half-spaces, equations, boxes, orthants, simplices, affine subspaces, intersections, products,
  preimages, translates and multiples; the theorem ([R, Theorem 19.1 (a) ⇔ (c)]); bounded sets and cones; linear images, where only the target must have finite
  dimension ([R, Theorem 19.3]); sums ([R, Corollary 19.3.2]); recession cones of images and sums; attained minima of linear functionals; recession cones from the inequalities and
  from the generators ([R, Theorem 19.5]); closed convex hulls of unions, generated cones ([R, Theorems 19.6, 19.7, Corollary 19.7.1]). A point is polyhedral iff the
  space has finite dimension (`isPolyhedralSet_singleton_iff`), so finite dimension cannot be dropped from the theorem. The other results reduce to `ℝᵐ`
  (`exists_surjective_forall_eq_preimage`: finitely many polyhedral sets are preimages under one continuous linear map onto `ℝᵐ`) and hold in every dimension.
  Bridges to `IsPolyhedralFun` through indicator, epigraph, sublevel sets and domain (`PolyhedralFunction.lean`); separation of polyhedral sets ([R, Corollary 19.3.3,
  Theorem 20.2], `PolyhedralSeparation.lean`); optimality conditions, sum rule and normal cones from package A for `IsPolyhedralSet`
  (`PolyhedralOptimality.lean`); a function that is concave on a nonempty polyhedral set and bounded below on its half-lines
  attains its minimum there, in every dimension ([R, Corollary 32.3.3], `ConcaveSuccessiveApproximation.lean`); finitely many extreme points, those of `conv V + cone U` lie in `V` (`PolyhedronVertices.lean`).
  **Changed statements**: `genPolyhedron` is gone, `convexHull ℝ V + PointedCone.hull ℝ U` is the only form of a set given by generators
  (`ConcaveOn.exists_isMinOn_convexHull_add_hull_or` replaces `ConcaveOn.exists_isMinOn_genPolyhedron_or`; `convexHull_subset_genPolyhedron` is removed);
  `normalCone_biInter_of_isPolyhedralFun_or_mem_intrinsicInterior` is now `normalCone_biInter_of_isPolyhedralSet_or_mem_intrinsicInterior`, with the hypothesis on the set;
  that the consistent right sides of a linear system form a closed set is now part of `isPolyhedralSet_setOf_exists_forall_le`.
  **Left out**: the characterization by finitely many faces (done in package E); the formulas of [R, Theorems 19.6, 19.7] for the sets themselves; polars and functions (package C);
  [HT, Proposition IX.10, Corollary IX.3], which also need the extreme points of a polyhedron cut by a reverse convex constraint; facets, minimal descriptions,
  rational data and an executable elimination.
  **Findings**: Section 19 of [R] was read completely and no false statement was found. The library's versions of [R, Corollaries 19.3.2, 19.3.3] and of
  Theorems 19.6, 19.7 (nonempty sets) hold in every dimension; for sums, separation and generated cones this is known (Luan, Yao, Yen, arXiv:1705.06892), see `FINDINGS.md`.
  **Mathlib and other projects** (2026-12-27): Mathlib has `PointedCone.DualFG` and `Convexity.IsPolytope` (without a link to `convexHull`), but neither the theorem nor
  polyhedral sets, and no open pull request on them was found. TauCeti (`fg_iff_dualFG` over ordered fields, `IsConvexPolyhedron`), Mei, PaperLib and ReasBook ([R, Theorems
  19.1–19.7] on `Fin n → ℝ`) have the theorem, PaperLib for rational polyhedra. Nothing adapted: our proof is of similar length and rests on Mathlib alone; the
  statements were known from TauCeti and Mei and partly have the same form, which the module docstrings say.
  Reviews: Claude (`research/m20/review-B-claude.md`) and Gemini (`research/gemini-reviews/review-M20B.md`) found no false or vacuous statement. Acted on: concavity
  only on the set and every dimension for the concave minimum, now cited from [R]; the reduction to `ℝᵐ` as a lemma, and with it closed hulls of unions, generated cones and
  hulls of bounded sets in every dimension; intersections and double duals of finitely generated cones in every dimension; unused instances, and
  `recessionCone_convexHull_add_hull` without a topology; every multiple in finite dimension; the constructors for matrices, points, subspaces and `Set.pi`; recession cones of
  images and sums; extreme points; tags of the citations, notes on other libraries, direct examples in `verify/NonVacuity.lean`. The rows of the reviews for package C are
  noted there. The numbers of the results of [R] that Gemini could not check were compared with the book.
- [x] C. Polyhedral functions: images with attainment, conjugates, subdifferentials, attained infimal convolutions ([R, Theorems 19.2, 23.10,
  Corollaries 19.3.4, 20.1.1]); the value function of a linear program; strict complementarity (Goldman–Tucker).
  `PolyhedralImage.lean`: a polyhedral epigraph and one finite value exclude the value `⊥`, and all functions with a polyhedral epigraph
  (`isPolyhedralSet_epigraph_iff`); images under linear maps ([R, Corollary 19.3.1]), partial minimization and infimal convolution ([R, Corollary 19.3.4],
  `epi (f □ g) = epi f + epi g`), with attainment. Attainment, partial minimization and infimal convolution hold in every dimension, from the projections of
  polyhedral sets in a product (`IsPolyhedralSet.image_snd`, `image_fst`, new in `PolyhedralSet.lean`); for a general linear map the target must have finite dimension
  (`isPolyhedralFun_iInf_image_zero_iff`). Images may be `⊥`: the epigraph is polyhedral without a condition, the function if one value is finite or iff no value is `⊥`.
  `PolyhedralConjugate.lean`: generators of polyhedral functions, both directions ([R, Corollary 19.1.2]); conjugates ([R, Theorem 19.2]), support functions and polars
  ([R, Corollaries 19.2.1, 19.2.2]) in finite dimension, which is needed (`isPolyhedralFun_fenchelConjugate_zero_iff`); the support function of `conv V + cone U` for all sets;
  `∂P x` as convex hull of the active slopes plus cone of the active constraints in every inner product space, `P (x + y) = P x + σ_{∂P x} y` for all `y` near `0`, with the directional
  derivative polyhedral, in every Hilbert space, and polyhedral subdifferentials in finite dimension ([R, Theorem 23.10]).
  `PolyhedralDualQualification.lean`: `f □ g = (f* + g*)*` with attainment for a polyhedral `f`, for two polyhedral functions in every dimension, and for finitely many functions
  ([R, Corollary 20.1.1]); primal attainment and zero gap for `f + g ∘ A` ([R, Corollary 31.2.1 (b)] and the remark after it on polyhedral functions) in four cases, two polyhedral functions
  in every dimension through the value function, the others with `H` of finite dimension (needed; counterexample in `verify/NonVacuity.lean`) and any Hilbert space `K`;
  minimizers of `f + g` ([R, Theorem 31.1 (b)]). The term that is not polyhedral has to be lower semicontinuous (counterexample in `verify/NonVacuity.lean`).
  `LinearProgramValue.lean`: `lpValue A c b`, polyhedral iff the dual program is feasible; subgradients are the dual solutions; sensitivity in a direction; the exact value near `b` for a unique
  dual solution (shadow price); the values `⊤` and `⊥`.
  `StrictComplementarity.lean`: the theorem of Goldman and Tucker, by the LP duality theorem for `max x j` over the solutions; Tucker's complementarity
  theorem with unique supports ([R, Theorem 22.7]); the optimal faces of both programs from a strictly complementary pair.
  `Decomposition.lean`: the value function of a polyhedral problem is polyhedral (`IsValueFunction.isPolyhedralFun`, now all of [HT, Proposition VIII.1]). Section 5 of `Examples/LinearProgram.lean`.
  **Left out**: [HT, Theorem VIII.4] is in the library since M17 (`benders_length_le`) and needs nothing from here; a definition of the directional derivative, which nothing needed
  so far; optimal bases and ranges of the right-hand side; strict complementarity in inequality form; conjugates in infinite
  dimension in the wider sense of Luan, Yao and Yen; `f □ g` with relative interiors for two functions, which is the `sri` form of `SriQualification.lean` or the finite family with two members.
  **Findings**: the results of [R, Sections 19, 20.1, 22.7, 23.10, 29.1, 29.2, 31.2] used here are correct as printed. Several hold in every dimension, which is partly known
  (Luan, Yao, Yen, arXiv:1705.06892, Proposition 3.12, Theorems 3.9, 4.14), see `FINDINGS.md`.
  **Mathlib and other projects** (2026-12-27): no polyhedral functions, value functions or strict complementarity in Mathlib, and no open pull request on them found. PaperLib has strict
  complementarity over ordered fields with optimal faces, sensitivity bounds and polyhedral functions; ReasBook has results of [R, Sections 19, 20, 23] on `Fin n → ℝ`; TauCeti and optlib were
  not found to have these results. Nothing adapted.
  Reviews: Claude (`research/m20/review-C-claude.md`) and Gemini (`research/gemini-reviews/review-M20C.md`); what was done is in the section on reviews below.
- [x] D. Closedness of images, sums and infimal convolutions under recession conditions ([R, Theorems 9.1, 9.2, 20.3]) and existence of minimizers over
  closed and polyhedral sets ([R, Theorem 27.3]).
  `Closedness.lean`: one theorem, from which the results on images, sums and hulls follow: `A (P ∩ C)` is closed for polyhedral `P` and closed convex `C` in finite dimension, if every common direction of
  recession in the kernel of `A` is a lineality direction of `C`, and its recession cone is `A (rec P ∩ rec C)`. The proof divides by the lineality space of `C`; `P` is only mapped.
  From it: [R, Theorem 9.1], sums and differences ([R, Theorem 20.3, Corollaries 9.1.1, 9.1.2], finite families with some polyhedral members), strong separation
  ([R, Corollaries 11.4.1, 20.3.1]), closed convex hulls of finite unions with some polyhedral members ([R, Theorem 9.8, Corollary 9.8.1]). Not from it, in every locally convex space or
  dimension: strong separation iff `0` is not in the closure of the difference ([R, Theorem 11.4]); the cone over a closed convex set is closed ([R, Theorem 8.2]; that it is the closure
  of the cone generated by `{1} × C` is not stated), and polyhedral over a polyhedral set. [R, Corollary 9.8.2] is `isCompact_convexHull_iUnion` of `MaxRule.lean`. The target of a map is any Hausdorff topological vector space.
  `ClosednessFunctions.lean`: images of `f + g` with `f` closed and `g` polyhedral: lower semicontinuous, never `⊥`, attained, with the recession function; then
  [R, Theorem 9.2], partial minimization, infimal convolutions of a closed and a polyhedral, of two closed and of finitely many closed functions ([R, Corollary 9.2.1]; [R, Corollary 9.2.2] is the special case named in the docstring).
  `ExistenceMinimizers.lean`: `f + g`, the intersection of a polyhedral and a closed set, both parts of [R, Theorem 27.3], [R, Corollary 27.3.1], any number of
  convex constraints ([R, Corollary 27.3.3]), `f ∘ L` over a polyhedral set of any dimension; a bounded sublevel set instead of the condition, without convexity; for `ConvexOn` with conditions on the values, where convexity, lower semicontinuity and constancy are needed on the set only (through Hoffman's bound).
  `Recession.lean`: recession cones of preimages, products, intersections; the lineality space and division by it; recession functions of sums ([R, Theorem 9.3]).
  `ConvexFun.exists_isMinOn_of_recessionFunction_nonpos_imp` ([R, Theorem 27.1 (b)]) moved to `ExistenceMinimizers.lean`, now a corollary.
  The recession function of a partial minimum of a polyhedral function in every dimension (open since C) is `IsPolyhedralFun.recessionFunction_iInf_prodMk`.
  Example for readers: `Examples/ExistenceOfSolutions.lean`. Counterexamples in `verify/NonVacuity.lean`: `x > 0`, `x y ≥ 1` plus a line; `x` on that set, constant along its one direction
  of recession along which it does not increase, without a minimizer; on `ℓ²` an image that is not closed and a function without a minimizer.
  **Left out**: [R, Theorems 9.4–9.7, Corollary 9.8.3]; Helly's theorem, which the book uses for [R, Theorem 27.3] and the proofs here do not; the converse half of [R, Theorem 8.2] (density); that polynomial convex functions satisfy the hypothesis of
  [R, Corollary 27.3.1]. `IsPolyhedralFun.exists_isMinOn_quadratic_add` ([R, Corollary 27.3.1] for quadratic functions) keeps its proof, which is short.
  **Findings**: no false statement in [R, Sections 8, 9, 20, 27] as far as used; slightly weaker hypotheses, see `FINDINGS.md`.
  **Mathlib and other projects** (2026-12-27): no criterion for closed images or sums in Mathlib and no open pull request on it found (it has the asymptotic cone and the lineality space of a cone).
  PaperLib has the image theorem if no direction of recession lies in the kernel; ReasBook has [R, Theorems 9.1, 9.2, 9.3, 9.8, 20.3, 27.1–27.3] with corollaries on `Fin n → ℝ`, without the
  common statement; TauCeti and optlib were not found to have these results. Nothing adapted.
  Reviews: Claude (`research/m20/review-D-claude.md`) and Gemini (`research/gemini-reviews/review-M20D.md`); what was done is in the section on reviews below.
- [x] E. Minkowski's theorem in finite dimension, closed convex sets without lines ([R, Theorem 18.5]), finitely many faces of polyhedra, remaining results
  on relative interiors.
  `Faces.lean`: a face is a convex set `F` with `IsExtreme ℝ C F`, without a structure. Faces of `conv V + cone U` ([R, Theorem 18.3], in every vector space, any `V`, `U`), extreme
  directions (`extremeDirections`, with the relation to the recession cone, sets with lines, and cones), extreme points of such sets and, if no half-line in the direction in question contains
  an unbounded set of points of `V`, their extreme directions ([R, Corollary 18.3.1]); faces and relative interiors ([R, Theorem 18.1, Corollaries 18.1.1–18.1.3]; the survey left them to Mathlib pull request
  #46264, whose names are used, but they are short); the corners of a box; the nonempty faces of a polyhedron are the nonempty sets given by turning
  inequalities into equations, so they are exposed and polyhedral, and there are finitely many, in every dimension; [R, Corollary 19.1.1]; the link to `PointedCone.IsFaceOf`.
  `MinkowskiTheorem.lean`: a closed convex set without lines is `conv (ext C) + cone (extremeDirections C)`, the printed form of [R, Theorem 18.5], and
  `conv (ext C) + rec C`, which follows; an extreme point exists iff there is no line ([R, Corollary 18.5.3] with its converse); Minkowski's theorem, with affinely independent points;
  extreme rays of cones ([R, Corollary 18.5.2]). Only the affine hull must have finite dimension. The converse in [R, Theorem 19.1], finitely many
  faces imply polyhedral, needs finite dimension of the space (`{0}` has two faces and is polyhedral only there). It is short with these results and included, so that theorem is complete. Concave functions: [R, Theorem 32.3, Corollary 32.3.1]
  without semicontinuity, and `inf_K f = inf_{ext K} f` (left out in M17-G), also for unbounded sets.
  `RelativeInterior.lean`: [R, Corollaries 6.5.1, 6.5.2] and the relative interior of a polyhedron, also with equations. `StrictComplementarity.lean`: the relative interiors of the optimal faces of a linear
  program and its dual are the strictly complementary solutions.
  **Derived from the new results**: the finiteness of the extreme points and the extreme points of `conv V + cone U` (moved to `Faces.lean`); the minimum of a concave function at a vertex of
  a polyhedron ([R, Corollary 32.3.4], `PolyhedronVertices.lean`); the vertex solution of a complementarity problem (`SpecialConcaveProblems.lean`). No statement changed.
  Witnesses in `verify/NonVacuity.lean`: the disk, which has infinitely many extreme points and is not polyhedral; a concave function on it that is not lower semicontinuous; the half-strip; the
  region above a parabola, with a direction of recession but no extreme direction; `{0, 1}` in `[0, 1]`; faces, relative interiors, a cone, a strip with lines, the optimal faces of a linear program.
  **Left out**: [R, Theorem 18.2] (the relative interiors of the faces partition the set), [R, Theorem 18.4] (a relative interior point lies between two relative boundary points; the proof of [R, Theorem 18.5]
  here contains what it needs), [R, Theorems 18.6–18.8, Corollary 18.7.1], [R, Theorems 6.8, 6.9], [R, Corollary 32.3.2]; the lattice of faces, facets. In infinite dimension the failure of Minkowski's theorem is described by hand arguments only (`MinkowskiTheorem.lean`).
  **Findings**: [R, Section 18 up to Corollary 18.5.3, Section 19 up to Corollary 19.1.2, Section 32 on Theorem 32.3 and its corollaries] was read completely; no false statement was found. Weaker
  hypotheses, mostly the dimension, are in `FINDINGS.md`.
  **Mathlib and other projects** (2026-12-27): Mathlib has the Krein–Milman and Carathéodory theorems, but not Minkowski's, and nothing on faces of polyhedra. The pull requests #46264, #45046 and #44369
  are open, and nothing here depends on them. TauCeti has Minkowski's theorem, both forms of [R, Theorem 18.5] and the faces of polyhedra; PaperLib has Minkowski's theorem and the finite face
  lattice; ReasBook has [R, Section 18 up to Theorem 18.8 (18.7 and 18.8 for bounded sets), Theorem 19.1, Section 32] on `Fin n → ℝ`. Their statements were read, nothing was adapted;
  the proof of [R, Theorem 18.5] in TauCeti has the same structure as ours, see `MinkowskiTheorem.lean`.
  Reviews: Claude (`research/m20/review-E-claude.md`) and Gemini (`research/gemini-reviews/review-M20E.md`); what was done is in the section on reviews below.
- [x] the docking pass (eighth run, see Reviews), and a count of what the library has of [R] (see the coverage section).
- [x] the paper: version 1.8, reviewed by Claude and Gemini, released on 2026-12-27 (tag `paper-v1.8`, version 8 on aiXiv; see Paper).

**What the milestone has:** the exact calculus and duality with polyhedral terms (A), polyhedral sets with the theorem of Minkowski and Weyl (B), polyhedral functions, their conjugates and the
value function of a linear program, strict complementarity (C), closed images and sums and existence of minimizers from recession conditions (D), faces, extreme points and relative interiors (E). Together with these
[R, Theorem 19.1] is complete, (a) ⇔ (b) ⇔ (c). Of the numbered results in [R, Sections 18–20] these are missing: Theorems 18.2, 18.4, 18.6–18.8, Corollary 18.7.1; the formulas for the sets in
Theorems 19.6 and 19.7; Corollary 20.2.1 (a common point of a polyhedral set and `ri C₂` in terms of support functions), Theorem 20.4 (a polyhedral set between a compact convex set and the interior of a convex one),
Theorem 20.5 (polyhedral sets are locally simplicial).

**Open:** `qri` beyond the present results (Borwein–Lewis; in the first scope of M20, open until something needs it), Helly's theorem for families without a common direction of recession ([R, Section 21]; Mathlib has it for finite and for compact families), the lattice of faces, Straszewicz' theorem (Mathlib
pull requests #45046, #44369), [R, Theorems 6.8, 6.9, 9.4–9.7, 18.2, 18.4, 18.6–18.8, 20.4, 20.5, Corollaries 18.7.1, 20.2.1, 32.3.2], rational and integer polyhedra, the nonconvex theorem of Frank and Wolfe, and that the cone over a set without lines contains no line.

## M26. Clarke's calculus for sets and vector maps

The survey of 2026-12-27 (`research/m26/survey.md`) compares the library with [Clarke, Chapters 2, 6, Section 7.1] and other Lean projects.
The aim is first-order theory for nonsmooth problems with equalities, inequalities and a closed set. Tangent and normal cones, generalized
Jacobians and the inverse function theorem exist in PaperLib and OptimizationDynamics (Apache-2.0); the multiplier rule with Lipschitz
equalities was not found there. Its proof here uses Ekeland's principle and a chain rule for a strictly differentiable outer function
instead of the max rule over infinite families, and works in Banach spaces. Tangent cones are defined by neighborhoods, normal cones by
polarity in the dual, Jacobians by limits of derivatives in finite dimension. Briefs in `research/m26/`; one package after another, two
reviews for each. Clarke numbers corollaries only within a result or not at all: cite them as "Corollary 1 to [Clarke, Theorem 2.4.7][Clarke]" and "the
corollary to [Clarke, Theorem 2.4.5][Clarke]" (tag "corollary" in the index), not with the corollary inside the brackets.

- [x] A. Tangent and normal cones of sets ([Clarke, 2.4.2–2.4.6]). `ClarkeTangentCone.lean`: the cone by neighborhoods in topological vector
  spaces, with `x ∈ closure C` in the definition; closed, convex, inside Mathlib's `posTangentConeAt`, local, the same for the closure;
  products and linear isomorphisms; in normed spaces, for `x ∈ closure C`, the equivalent forms by `clarkeDeriv (infDist · C) x v ≤ 0`
  (Clarke's definition), by sequences ([Clarke, Theorem 2.4.5]) and with `ε` and `δ`; `ClarkeRegularSetAt`, convex sets are regular, the union of the axes is not.
  `ClarkeNormalCone.lean`: the cone in the dual and in Hilbert spaces, with `x ∈ C` in the definition; for `x ∈ C` the weak-* closure of
  `⋃ c ≥ 0, c ∂_C d x` ([Clarke, Proposition 2.4.2]), in Hilbert spaces the norm closure; the tangent cone as its polar; `normalCone` for
  convex sets; products; stationarity `0 ∈ ∂_C f x + N_C x` for any set, and the smooth form with a derivative within `C`.
  `ExactPenalization.lean`: [Clarke, Proposition 2.4.3] in pseudometric spaces, also for local minimizers (the converse for `k > K` in real
  seminormed spaces and for nonempty `C`) and for residuals with an error bound; with Hoffman's bound this gives an exact `ℓ¹` penalty for linear constraints (`exists_isMinOn_add_mul_sum_of_linear` in
  `HoffmanBound.lean`). *Left out:* sublevel sets, epigraphs, hypertangents, intersections and gradients of the distance function outside
  `C` (package D); limiting normals and the lower limit of contingent cones ([RW, Theorem 6.26], M24; the part of this
  theorem that says that these tangent vectors are derivable follows from `exists_seq_of_mem_clarkeTangentCone` with a constant sequence and is not stated); products of more than two sets.
  *Mathlib:* only the contingent cone; no open pull request on Clarke's cones or on exact penalties. *Other projects:* PaperLib has
  both cones in two versions (`BanachClarke`, `HilbertClarke`, `ClarkeNormalCalculus`), convex sets, the stationarity condition, `∂_C d x ⊆ N_C x` and
  exact penalization of local minimizers (`DirectionalLipschitz`) and of optimal values (`ExactPenalization`); formal-papers-2025 (arXiv 2504.02986)
  has the form by sequences in `ℝⁿ`; OptimizationDynamics adapts `BanachClarke`; ReasBook and optlib have only the contingent cone. Nothing was
  adapted. What was not found in the files read is in the module docstrings. No error was found in these passages of the book.
  Reviews: Claude (`research/m26/review-A-claude.md`) and Gemini (`research/gemini-reviews/review-M26A.md`); what was done is in the section on reviews below.
- [x] B. The Lagrange multiplier rule for Lipschitz data ([Clarke, Theorems 6.1.1, 6.1.3]), Fritz John conditions ([Beck, Theorem 3.77]),
  normal multipliers under Slater and Mangasarian–Fromovitz. `ClarkeOuterChain.lean`: `N ∘ Φ + ψ` and `N' ∘ Φ + ψ` have the same generalized gradient at `u` for `Φ`
  Lipschitz into any normed space and `N` strictly differentiable at `Φ u`; for real functions this is [Clarke, Theorem 2.3.9 (ii)]. `ConstraintResidual.lean`, without an objective, for C:
  the Euclidean residual of `g i ≤ 0`, `h j = 0`; the approximate multiplier rule at a point that violates the constraints; near a point of `C` with a small residual there is a solution of the
  (perturbed) constraints or an approximate unit multiplier; limits of approximate multipliers along any filter. `ClarkeMultiplierRule.lean`: the rule for several objectives and for one, for every `k` at least
  a Lipschitz constant of `(f, g, h)`, with `C` complete near `x`; the separated forms with `N_C x` in the dual and in Hilbert spaces; strictly differentiable data; `IsClarkeMultiplier` and
  `NoAbnormalMultiplierAt`, from which `l = 1`; this qualification under a separated condition, a descent direction in the tangent cone, Slater ([Clarke, Proposition 6.3.1]; only the active constraints need be convex, `C` need not be closed) and
  Mangasarian–Fromovitz; without equalities the separated form for any set in any normed space, through minimax problems over a set; the translation to `IsKKTPoint`; `min y` s.t. `y² = 0` has only
  multipliers with `l = 0`. `ConvexAlternative.lean`: a theorem of the alternative for convex functions in any real vector space (variant of [R, Theorem 21.1]); `KKT.lean` takes its multipliers from it and has now Fritz John
  conditions ([Beck, Theorem 3.77], with a convex set) and [Beck, Lemma 3.76]; `ClarkeBanach.lean` has the max rule ([Clarke, Proposition 2.3.12]) in normed spaces, so that the one in Hilbert spaces no longer needs
  `MaxRule.lean`. *Changes to the brief:* the objective is not a separate component of the residual but one more inequality; the convex Fritz John conditions follow from the alternative, not from
  the multiplier rule, and need no topology for the multipliers. *Left out:* the alternate rule 6.2; maxima over infinite families (2.8.2); infinitely many constraints; the equivalence of the two forms for
  smooth or convex data ([Clarke, Remark 6.1.2 (iv)]); functions that are differentiable but not strictly.
  *Mathlib:* Lagrange multipliers for equalities with strict derivatives; no open pull request on Fritz John or KKT conditions or a theorem of the alternative. *Other projects* (statements read, nothing adapted):
  OptimizationDynamics has KKT conditions for Lipschitz inequalities over any set under a descent direction (`ClarkeConstraints`) and with strictly differentiable independent equalities without a set (`ClarkeEqIneq`);
  PaperLib has smooth Fritz John conditions and the max rule in the dual (`BanachClarke`). ReasBook has [Beck, Lemma 3.76, Theorem 3.77] without a set and in finite dimension (the theorem), and
  [R, Theorem 21.1] on `ℝⁿ`; LMLExplore has Fritz John multipliers for convex-like data. No rule with equalities that are only Lipschitz was found in the files read. No error was found in these passages of the books.
  Reviews: Claude (`research/m26/review-B-claude.md`) and Gemini (`research/gemini-reviews/review-M26B.md`); what was done is in the section on reviews below.
- [x] C. Metric regularity of constraint systems ([Clarke, Theorem 6.6.1]), calm problems and exact penalties ([Clarke, 6.4.1–6.4.4]),
  generalized gradients of value functions ([Clarke, Theorem 6.5.2, Corollaries 1, 2]). `ConstraintRegularity.lean`: the feasible set for a perturbation `w = (p, q)`, one vector in
  `EuclideanSpace ℝ (ι ⊕ κ)`; without an abnormal multiplier at `x` for some `k ≥ K`, and with `C` complete near `x`, from every `y ∈ C` near `x` a solution for `w` is reached within `m` times the residual; the
  error bound, the case `y = x` (6.6.1) and the Aubin property of the solution set; the rational numbers and a set in the plane, not complete, for which solvability and the error bound fail. `CalmProblem.lean`: `IsCalmProblemAt`; equivalence with an exact
  penalty, for the residual, the sum and the maximum of the violations (6.4.3), if the constraints are continuous at `x` within `C` or `f` is bounded below near `x` on `C`, with a counterexample otherwise; calmness of local solutions without abnormal multipliers
  (Corollary 5 to 6.5.2); normal multipliers of calm problems (6.4.4) with the bound `‖b‖ ≤ M`, KKT conditions in the dual and in Hilbert spaces, all in Banach spaces for any set `C`; the set `normalMultipliers`, closed and compact under the
  qualification; the `ℓ¹` penalty of `PenaltyMethods.lean` is exact under Mangasarian–Fromovitz, a penalty under Slater's condition; `min y` s.t. `y² = 0` is not calm; a constraint written twice. `PerturbedValue.lean`: `perturbedValue` in `EReal`,
  `HasCompactSolutions` (Hypothesis 6.5.1 without finite dimension) with two sufficient conditions, 6.4.2, lower semicontinuity at `0`, gradients are normal multipliers, Lipschitz near `0`, limits of gradients are normal multipliers, the inclusion and the formula of 6.5.2 for `∂_C V 0`,
  Corollary 3, strict differentiability (Corollary 2), all without abnormal multipliers, in Banach spaces for any set `C`; two solutions with `V w = -|w|`. Elsewhere: limits of multipliers with variable factors `k` (`isClarkeMultiplier_of_tendsto`), strict differentiability from a single generalized gradient in finite dimension
  (converse part of [Clarke, Proposition 2.2.4], `Clarke.lean`), the residual as the norm of the smallest correction (`ConstraintResidual.lean`).
  *Changes to the brief:* a solution is given instead of a bound for `infEDist` (this follows, `exists_infEDist_le`); in the proof of 6.4.4 the perturbation enters with a small factor, so that `k ≥ K` is enough; the Lipschitz property of `V`
  comes from metric regularity and compactness, before its gradients are used; local completeness, or any set in a Banach space, replaces a closed set. *Left out:* the Robinson–Ursescu theorem (6.3.2), because the package was large
  without it and nothing here uses it; it goes to M25 with the set-valued notions. Sketch: Baire's theorem and a series of convex combinations give a ball in the image of a ball, and a segment argument the estimate;
  for Clarke's bounded version the segment argument alone is enough and needs no completeness. Also left out: Theorem 6.5.2 with abnormal multipliers and asymptotic gradients,
  with the inclusions of Corollary 1 and Corollary 3 for this case; Corollary 4, the bounds for the directional derivatives of `V` at `0` and `V'(0; u)` as an infimum over the solutions (the lower bound follows from Corollary 1; the
  upper one adds `‖y - x‖²` to the objective and needs a localized Lipschitz constant); the corollary to 6.6.1, which needs generalized Jacobians (done in package E); 6.4.5; calm problems in incomplete spaces.
  *Mathlib:* nothing on metric regularity, calmness, exact penalties or value functions, and no open pull request (2026-12-28). *Other projects* (statements read, nothing adapted): OptimizationDynamics has metric regularity of
  set-valued maps, for smooth data plus a convex graph and, in finite dimension, by the limiting coderivative; TauCeti metric regularity, the Aubin property and linear openness of set-valued maps with their equivalence, and the Lyusternik–Graves theorem; TauCeti, PaperLib and OptimizationDynamics Robinson–Ursescu;
  PaperLib also linear openness, criteria by graphical derivatives and coderivatives, error bounds from slopes, calmness of optimal values with exact penalization, and value functions of convex problems. ReasBook has exact penalties for smooth
  data under LICQ and under second-order conditions (after Sun and Yuan, Chapter 10; the first with an open proof on two of three branches), and convex value functions (after Beck and Rockafellar). In the files read we did not find metric regularity worked out for Lipschitz constraints, normal multipliers of calm problems or generalized gradients of nonconvex value functions.
  optlib has none of this (text search). Branches, commits and files are in the module docstrings. No false statement was found in these passages of the book; a slip in the proof of 6.4.3 (signs, and an absolute value that must be dropped)
  is in `FINDINGS.md`.
  Reviews: Claude (`research/m26/review-C-claude.md`) and Gemini (`research/gemini-reviews/review-M26C.md`); what was done is in the section on reviews below.
- [x] E. Generalized Jacobians ([Clarke, 2.6.1–2.6.6]), the inverse and implicit function theorems for Lipschitz maps ([Clarke, Theorem 7.1.1]). `ClarkeJacobian.lean`: `jacobianLimits F x S` and
  `clarkeJacobian F x`, between finite-dimensional normed spaces; nonempty, convex, compact, bounded by the Lipschitz constant, closed graph, upper hemicontinuous, `{F'}` for strictly differentiable `F`, the generalized gradient for
  real-valued functions; null sets may be left out; a Denjoy property of derivatives; the mean value theorem and inequality; the chain rule at a single point, for matrices, and with equality for a strictly differentiable outer
  map (contains scalarization, 2.6.4 and 2.6.6); sums, multiples, pairs, product maps, rows; the Jacobians of `|t|` and `(|t|, |t|)`. `LipschitzInverse.lean`: lower bound for injective, solvability, an error bound for level sets and openness for surjective, a Lipschitz inverse as an `OpenPartialHomeomorph` for bijective Jacobians, with a Lipschitz constant;
  the implicit function theorem for all values of `H` and for one; Jacobians of inverse and implicit functions; `|t|` has bijective limits of derivatives at `0` and no inverse; Clarke's example (p. 253) with its Jacobian. `ConservativeJacobian.lean`: the generalized
  Jacobian lies in the convex hull of every conservative Jacobian, so in that of the backpropagation Jacobians, and is conservative if there is one; the Jacobian of a separable activation is the set of diagonal maps with generalized derivatives as entries; the equilibrium of `z = R (W z + c)` is Lipschitz in the parameters, and its generalized
  Jacobian lies in the convex hull of `(I - D W)⁻¹ D (W'(·) z + c')`. `ClarkeGradientLimits.lean`: the bound for `f°(x; v)` from almost all derivatives now in normed spaces.
  *Changes to the brief:* null sets come first, not scalarization. One lemma (integration by parts with a bump along a linear map `T`, Fubini, then scaling to a point) gives the independence of null sets for `T = 1` and the chain rule for matrices for general `T`;
  scalarization, and with it 2.6.4 and 2.6.6, are special cases. No extension of `F` to a Lipschitz map of the whole space is needed for maps, only for its finitely many scalar components. The inverse function theorem does not use Clarke's separating vector: the lower bound follows from the mean value theorem, solvability from metric
  regularity (package C); this also proves the corollary to 6.6.1, left out there. The spaces need not have the same dimension by assumption, it follows. The generalized Jacobian of the implicit function was added, because the equilibrium needs it.
  *Left out:* the bound of 2.6.2 (d) by the constants of the components (ours is by the constant of `F`); Jacobians in infinite dimensions; coderivatives ([RW, Theorem 9.62], M25); semismooth Newton methods; [Clarke, 7.2–7.8]; conditions for equality in the inclusion for the equilibrium
  (it can be strict, `EquilibriumKink`), and the backward pass at a kink as a conservative field.
  *Mathlib:* nothing, and no open pull request (2026-12-28: "generalized Jacobian", "Clarke", "Rademacher", "Lipschitz inverse function", "implicit function"). *Other projects* (no code copied; two proofs take the same steps as PaperLib's, see `ClarkeJacobian.lean`): PaperLib has the Jacobian with compactness, scalarization, sum and chain rules for matrices, the mean value theorem and the inverse function theorem,
  and, contrary to the survey, the independence of null sets, as a private lemma; OptimizationDynamics has scalarization, a chain rule for real-valued outer functions and the inverse function theorem for `E → E`; ReasBook (Sun and Yuan, Section 14.8) the definition, compactness, closed graph,
  uniform invertibility and semismooth Newton methods, partly with open proofs. In the files read we found no implicit function theorem for Lipschitz maps. optlib has nothing (text search). Findings in `FINDINGS.md`: "strictly differentiable at x" in 2.6.6 must be at `F(x)`; a condition on the
  neighborhood is missing in the proof of 7.1.1; the question about null sets (p. 71) has a known answer; the existence of the derivative in [Winston–Kolter, Theorem 2] needs its context.
  Reviews: Claude (`research/m26/review-E-claude.md`) and Gemini (`research/gemini-reviews/review-M26E.md`); what was done is in the section on reviews below.
- [x] D. Geometry of sets: sublevel sets, level sets `{h = 0}`, epigraphs, hypertangents, intersections ([Clarke, 2.4.7–2.4.9, 2.5.6–2.5.8, 2.9.8]); Clarke's
  cones from limiting normals ([RW, Theorem 6.28, Exercise 6.38]). `ClarkeSublevelSet.lean`: tangent and normal vectors of `{y ∈ C | gᵢ y ≤ 0}` for finitely many Lipschitz `gᵢ` and any set `C`, with equality for regular data; 2.4.7 with both corollaries;
  the tangent cone of an epigraph is the epigraph of `f°(x; ·)`, the contingent cone that of the lower Dini derivative, regularity, `ξ ∈ ∂_C f x` as normality of `(ξ, -1)`; `y²` at `0`, a function that is not Lipschitz. `LyusternikGraves.lean`: a uniform Lyusternik–Graves theorem. `ClarkeLevelSet.lean`: the
  cones of `h ⁻¹' D` for any `D` and of level sets in Banach spaces and for maps into finite dimension, constraint sets without abnormal multipliers, smooth constraints under the Mangasarian–Fromovitz condition in any normed space, the sphere. `ClarkeHypertangent.lean`: `hypertangentCone` in topological vector spaces, 2.4.8 with its corollary, convex sets, sublevel sets and epigraphs,
  Corollary 2 to 2.9.8, the qualification in terms of normals, the two inclusions of Corollary 1 to 2.9.9 on preimages, counterexamples (rational numbers, two balls that touch). `ClarkeConeGeometry.lean`: Fréchet and limiting normals as subgradients of the indicator, [RW, Theorem 6.28, Exercise 6.38 (a)] also without the closure, (a) ⇔ (b) of [RW, Corollary 6.29], the first two formulas of [RW, Example 8.53] (the one for Fréchet subgradients for any set in any inner product space), [RW, Exercise 6.7] for Fréchet and limiting normals;
  2.5.6 with corollaries, 2.5.7, 2.5.8 for any set, with its corollaries, Corollary 3 to 2.9.8; the union of two axes.
  *Changes to the brief:* systems of inequalities on a set come first, and one function is the special case; the normal vectors come from multipliers of the linearized problem: from package B for inequalities, and for constraint sets from Fritz John conditions for convex data with affine equations (`exists_fritzJohn_dual_of_convexOn`), proved by separation in finite dimension, so that the space need not be complete. Level sets are proved for preimages `h ⁻¹' D`. The rule for intersections is proved directly,
  not from the sum rule for extended-valued functions, which is not formalized. In 2.5.8 the bound for the gradients gives `d°(z; w) ≤ 0` near `(x, v)`, and Lebourg's mean value theorem replaces the integral and Fubini's theorem. Nothing of the brief was dropped.
  *Left out:* see the list at the end of this section.
  *Mathlib:* only the contingent cone; no open pull request (2026-12-28: "clarke tangent cone", "hypertangent", "clarke", "sublevel", "tangent cone", "normal cone", "epigraph", "limiting normal"). *Other projects* (statements read, nothing adapted): PaperLib has the inclusions for the normal cones of sublevel sets and, for closed sets in finite dimension under a weaker
  qualification, of intersections, hypertangents, and the polarity with limiting normals, and the subgradients of the distance function; formal-papers-2025 hypertangents in `ℝⁿ`; OptimizationDynamics the inclusions for level sets and KKT conditions for equations and Lipschitz inequalities. ReasBook has convex sublevel sets and linear level sets, optlib only convex epigraphs. In the files read we found no tangent cone of an epigraph,
  no equality for regular data, no closed convex hull of limiting normals, no perpendiculars and no existence of hypertangents for closed sets. Branches, commits and files are in the module docstrings. No false statement was found in the books; a slip in the proof of 2.5.8 is in `FINDINGS.md`.
  Reviews: Claude (`research/m26/review-D-claude.md`) and Gemini (`research/gemini-reviews/review-M26D.md`); what was done is in the section on reviews below.
- [x] the docking pass (ninth run, see Reviews), and a count of what the library has of Clarke's Chapters 2, 6 and 7 (see the coverage section).
- [x] the update of the paper (v1.9, 2026-12-28).

**Left out:** integral functionals and general maxima ([Clarke, 2.7, 2.8]), the calculus of extended-valued functions beyond sets ([Clarke,
2.9], M24), limiting normal cones and coderivatives as a theory (M24, M25), the alternate multiplier rule and the second-order bounds
([Clarke, 6.2, 6.6.2–6.6.4]), dynamic optimization ([Clarke, Chapters 3–5]). Possible later, outside this
milestone: semismooth Newton methods, which can build on E.

**What M26 leaves open** (collected from the packages and their reviews):
- *For M24.* First names for the sets of Fréchet and limiting normals and the product rule for them (`mem_limitingSubdifferential_prod_iff` asks for lower semicontinuity). Then the calculus of limiting normals under conditions on normals
  ([RW, Theorems 6.14, 6.31, 6.42, 6.43]), where the qualification for intersections is weaker than Clarke's; `mem_clarkeTangentCone_inter_preimage` takes the error bound that metric subregularity gives. [RW, Exercise 6.38 (b)] and the bound `n` for the number of summands
  in (a); the parts (c)–(g) of [RW, Corollary 6.29]; the subderivative and the points outside `C` in [RW, Example 8.53]. Clarke's calculus of extended-valued and directionally Lipschitz functions: [Clarke, 2.4.10, 2.4.11] in the extended form, [Clarke, 2.9.1–2.9.10] without
  the corollaries on sets, among them the equality for regular sets in Corollary 1 to 2.9.9, Corollary 2 to 2.9.9 and Theorem 2.9.10.
- *For M25.* The Robinson–Ursescu theorem; coderivatives as normals to graphs, and scalarization with limiting subgradients; the forms of metric regularity for all `k ≥ 0`.
- *Later, or on demand.* A normal cone inclusion for equations that are only Lipschitz; intersections of more than two sets; the converse of `noAbnormalMultiplierAt_of_forall_of_hasStrictFDerivAt`, whose explicit form asks for more; [Clarke, Theorem 6.5.2] with abnormal
  multipliers and its Corollary 4; calm problems in incomplete spaces; one-sided directional derivatives through the generalized Jacobian, for semismooth Newton methods.

## Website

The website has its own address since 2026-12-29: <https://formalconvexity.dev/> (GitHub Pages; the old address
redirects). Next is a rework for readers. The list is a proposal; the author selects and orders the items.

**Readers and what they look for:** someone who knows the textbooks and asks whether a result is formalized and in which
form; a Lean user who wants to apply a theorem; someone who comes from a paper or a finding; someone who asks what a
formal proof guarantees. Every page should serve one of them.

- [ ] **W0, plan.** Read the site as each of the four readers (on a phone too), write down where each gets stuck, and fix
  the pages and the navigation from that. Decide whether the start page stays the README or gets a source of its own.
- [ ] **W1, start page.** What the library is in a few sentences, one theorem in mathematical notation next to its Lean
  statement, entry points for the four readers, the numbers (declarations, checks) taken from the build.
- [ ] **W2, explanations by topic.** One page per topic of `CONTENTS.md` (convex functions, duality, proximal maps and
  monotone operators, algorithms, nonsmooth analysis, global optimization): the ideas and main theorems in formulas and in
  our own words, each linked to its Lean statement, with the hypotheses that differ from the textbooks.
- [ ] **W3, worked examples.** The files of `Examples/` as pages: problem, mathematics, Lean code with explanations and
  links from the names to the API documentation; a link that opens an example in the Lean web editor, if the library can
  be loaded there.
- [ ] **W4, diagrams.** How the main theorems of a topic depend on each other (small and readable, next to the complete
  declaration map); pictures where they explain something (subgradients, the Moreau envelope, the counterexamples in
  `FINDINGS.md`). Drawn by us, as SVG generated from code, legible in light and dark mode.
- [ ] **W5, findings.** A table to filter by book and kind (false as stated, context, slip, weaker hypotheses), with one
  page or anchor per finding: printed statement, counterexample, corrected statement, Lean names, note.
- [ ] **W6, usability and links.** Formulas set with KaTeX or MathML; search over results, names and pages; a layout for
  phones; keyboard and contrast checks; long pages split (Roadmap, Findings); links in both directions between topic
  pages, API documentation, book index, map and papers; a page with the papers and notes and how to cite; title,
  description and preview image per page, a sitemap. Serve the fonts, MathJax and the status images from our own site:
  the API documentation loads them from cdnjs and jsDelivr, the overview from GitHub; then shorten the privacy part of the
  imprint (`site/imprint.md`), which must always name what the pages load.

Constraints: the pages are made from files of the repository, the Lean code shown on them is compiled in CI, all links are
checked (`site/check_links.py`), and the rules on copyright in `AGENTS.md` hold for texts and pictures.

## Coverage of the reference texts

Estimated after M17 (2026-12-05), by chapter and section weight; rough figures, no new survey. The figures before
M17 (survey of 2026-12-03) are in parentheses. The lists of gaps are updated after M19 (2026-12-26), the percentages
only where the entry says so. The rows on Beck, on [R] and on Clarke are counts of single results and not comparable with
the other rows, which are estimates, or with their earlier figures (Beck: 55% before M17, 62% after it).

| Text | Coverage | Main remaining gaps |
|---|---|---|
| [BC] | about 77% (70%) | polars of intersections (6.35–6.37), the barrier cone; support points (7.1); Pasch–Hausdorff envelopes (12.3), infimal postcomposition (12.5); proximal average (14.2), Toland–Singer (14.5); Ekeland–Lebourg (18.1); partial inverses (20.3); Debrunner–Flor (21.2), local boundedness and Rockafellar–Veselý (21.4); distance, perspective and spectral functions (24.3–24.8); local maximal monotonicity, parallel sums and compositions (25.2, 25.5, 25.6); Spingarn and parallel splitting (Chapters 26, 28); subgradient projectors (29.5, 29.6) |
| Beck | 74% of the theorems, lemmas and corollaries, 62% with definitions and examples (count of 2026-12-26 with M20-A and M26-B, below) | block proximal gradient methods (Chapter 11) and dual block methods (12.17, 12.18); further groups in the list below |
| [R] | 43% of the theorems, corollaries and lemmas, 50% in Sections 1–32 (count of 2026-12-27, after M20, below; the older estimates by section weight were 50% and 55%) | closures of convex functions and their relative interiors (7.2.2–7.6, 6.8, 6.9); suprema, compositions, positively homogeneous hulls (9.4–9.7); convergence and Lipschitz bounds for families (Section 10); domains and level sets through conjugates (13.3–13.5, Section 14); gauges and polars of functions (Section 15); convex hulls of functions (17.1); Straszewicz' theorem and the partition into faces (18.2, 18.6–18.8); systems of convex inequalities (Section 21); maxima of convex functions (32.1.1, 32.2.1, 32.4); directional derivatives (23.1–23.4, Sections 24, 25); bifunctions, saddle functions and minimax (Sections 29, 30, 33–39) |
| Neumaier | about 65% (50%) | interpolation forms (2.4); sublinear maps and the distance `q` (3.3, 3.5); the parts of 4.3–4.5 listed as left out in M18-F; hull computation (Chapter 6) |
| NW | about 60% (25%) | Hessian modification and interpolation details (3.4, 3.5); large-scale methods: preconditioned CG, sparse updates, partially separable functions (rest of Chapter 7); derivatives (Chapter 8); quadratic interpolation models and Nelder–Mead (parts of Chapter 9); the watchdog strategy (Chapter 15) |
| Nesterov | about 45% (30%) | minimax and functional constraints (2.3, 3.2.4, 3.2.5); Grünbaum's theorem and the lower bound for minimization with a separation oracle (Lemma 3.2.6, Theorem 3.2.8); the constrained level method (3.3.4); optimal second-order methods, modified Gauss–Newton (4.3, 4.4); epigraph and implicit barriers, Fenchel duality of self-concordant functions, finding the analytic center (rest of Chapter 5); excessive gap (6.2); Chapter 7 |
| Horst–Tuy | about 60% (15%; after M18-I) | convergence of general cutting procedures (III.3–III.6); the linear programs behind the cuts and Rosen's algorithm (parts of V, VI); network flows (VIII.5) and the cone splitting and edge search algorithms of IX; parts of d.c. programming (X) |
| Granas–Dugundji | about 30% (20%) | domain invariance and continuation (1.2, 1.3); Borsuk–Ulam and Lusternik–Schnirelmann–Borsuk (5.4–5.6); Ryll-Nardzewski (7.9); Sections 8–20 (degree theory, homotopy and homology methods) |
| Ortega–Rheinboldt | about 30% (25%) | Hadamard's theorem (5.3); degree theory (Chapter 6); secant and continuation methods (7.2–7.5); monotone and global Newton methods (13.3) |
| [RW] | about 20% (20%) | set convergence (Chapter 4); variational geometry (Chapter 6) except the relation of Clarke's cones to limiting normals, which M26 added; epi-convergence (Chapter 7); horizon and regular subderivatives (Chapter 8); Aubin property and metric regularity (Chapter 9); calculus of limiting subdifferentials (Chapter 10); piecewise linear-quadratic functions (Chapter 11); graphical convergence (Chapter 12); second-order theory and prox-regularity (Chapter 13); measurability (Chapter 14) |
| Clarke 1983 | 50% of the propositions, theorems and corollaries of Chapters 2, 6 and 7, Chapter 2 alone 57% (count of 2026-12-28, after M26, below); about 35% of the book, since Chapters 3–5 are open (estimates before: 20%, Chapter 2 65%) | extended-valued functions (2.4.11, 2.4.12, 2.9 without its corollaries on sets); integral functionals (2.7); maxima over infinite index sets (2.8); partial generalized gradients of functions convex in one variable (2.5.3); the other multiplier rule (6.2), Robinson–Ursescu (6.3.2), generic calmness (6.4.5), value functions with abnormal multipliers and their directional derivatives (6.5.2), second-order bounds (6.6.3, 6.6.4); the topics in analysis except the inverse function theorem and Ekeland's principle (7.2–7.4, 7.6–7.8); dynamic optimization (Chapters 3–5) |

### Rockafellar, result by result

Count of 2026-12-27, at the end of M20. Counted are the numbered theorems, corollaries and lemmas of all 39 sections, found by
their headings in the book: 470. The marks *full*, *part* and *open* and the weight one half for a part are those of the count
of Beck below; examples and definitions have no numbers in this book. The starting point were the citations that the index of
cited results reads. For results without a citation the statement was compared with what the library and Mathlib have, mostly
by name and topic; this is coarser than the count of Beck. A second reader checked a sample of 55 results of Sections 1–32
and found 4 classified wrongly, each by one step, and 7 more by a search among the others. After that the results
counted as full because of a citation were compared with the book once more, and six of them became parts (8.3, 17.1, 18.1.1,
28.3, 28.3.1, 28.4). The results counted as open were not searched for again one by one. In Section 32 a statement for concave
real-valued functions counts for the convex functions of the book, and improper polyhedral functions, which the definition here excludes,
are not counted as missing.

| Part | Sections | full / part / open | covered |
|---|---|---|---|
| I | 1–5 | 28 / 16 / 5 | 73% |
| II | 6–10 | 32 / 17 / 35 | 48% |
| III | 11–16 | 11 / 28 / 36 | 33% |
| IV | 17–22 | 33 / 10 / 28 | 54% |
| V | 23–26 | 23 / 12 / 14 | 59% |
| VI | 27–32 | 19 / 18 / 26 | 44% |
| VII | 33–37 | 2 / 3 / 53 | 6% |
| VIII | 38, 39 | 0 / 0 / 21 | 0% |
| all | 1–39 | 148 / 104 / 218 | 43% |

Without Sections 33–39 it is 50% of 391 results. With parts counted as nothing or as full the overall figure is 31% or 54%.
The sections M20 worked on are at 91% (19, polyhedral sets and functions), 78% (6), 72% (27), 62% (20, 23), 61% (9) and 59% (18);
Section 26 (Legendre functions) is complete. The earlier estimate of 55% was too high as a share of results: it gave little weight
to the many corollaries in Sections 10, 13–15 and 33–39.

### Clarke, result by result

Count of 2026-12-28, at the end of M26. Counted are the numbered propositions, theorems and corollaries of Chapters 2, 6 and 7, a corollary
as a result of its own next to the one it follows: 131. The marks *full*, *part* and *open* and the weight one half for a part are those of the
count of Beck below. Definitions, examples, remarks and lemmas without a number inside a proof are not counted. Every result was read in the book
and compared with the hypotheses of the Lean statements; in doubt it is a part. Some conventions:
- The library works with Fréchet and strict Fréchet derivatives. A result on Gateaux or Hadamard derivatives is a part, and so is one on functions convex on an open
  set where the library needs the whole space.
- A result that follows from one or two theorems of the library but is not stated there is a part (2.3.13–2.3.16).
- If the only case the library has is another counted result, the general one is open: 2.8.2, whose case of finitely many functions is 2.3.12, and 2.9.8, whose
  case of sets is its Corollary 2.
- Results that Mathlib has count as well, among them 2.2.6 and 2.4.1.

| Sections | full / part / open | covered |
|---|---|---|
| 2.1, 2.2 | 2 / 11 / 0 | 58% |
| 2.3 | 5 / 12 / 0 | 65% |
| 2.4 | 15 / 0 / 2 | 88% |
| 2.5 | 10 / 0 / 2 | 83% |
| 2.6 | 4 / 1 / 0 | 90% |
| 2.7, 2.8 | 0 / 1 / 8 | 6% |
| 2.9 | 1 / 3 / 13 | 15% |
| Chapter 2 | 37 / 28 / 25 | 57% |
| 6.1, 6.2 | 2 / 0 / 3 | 40% |
| 6.3, 6.4 | 4 / 1 / 3 | 56% |
| 6.5, 6.6 | 4 / 3 / 5 | 46% |
| Chapter 6 | 10 / 4 / 11 | 48% |
| Chapter 7 | 3 / 0 / 13 | 19% |
| all three | 50 / 32 / 49 | 50% |

With parts counted as nothing or as full the figure is 38% or 63%. Chapter 1 is an introduction without numbered results. Chapters 3–5 on differential inclusions, optimal control
and the calculus of variations have about 55; they were found by their headings and not compared one by one, since the library has nothing on dynamic optimization. With them as open the
book is at about 35%.

What a part lacks, among others: joint semicontinuity of `f°` in the point and the direction (2.1.1), support functions outside Hilbert spaces (2.1.4), converses of the criteria for strict differentiability
in infinite dimension (2.2.1, 2.2.4), continuous Gateaux derivatives (the corollary to 2.2.1), equality for a derivative with dense range (the corollary to 2.3.10), convex functions on open convex sets (2.2.7, 2.3.6), equality in the sum rule with more than two summands of which all but one are smooth (Corollaries 1
and 2 to 2.3.3), abnormal multipliers of value functions (6.5.2). The estimate of 65% for Chapter 2 gave little weight to Section 2.9, which has as many results as
Section 2.3.

### Beck, result by result

Count of 2026-12-26, at the end of M21. Counted are the numbered theorems, lemmas, corollaries, definitions and examples
of Chapters 2–15 (274 theorems, lemmas and corollaries, among them the one proposition; 184 definitions and examples),
found by their headings in the book. Left out are remarks, assumptions and Chapter 1 (normed spaces and linear maps,
Mathlib's field). A result counts as *full* if the library or Mathlib has its statement, also in a more general or
corrected form, as *part* if only a part, a special case or the content without the form of the book is there, else as
*open*; the percentage counts a part as one half. The starting point were the citations that the index of cited results
reads (`site/book_index.py`). The classification compares the statements by reading, book against Lean; results without
a citation were searched for by statement in the library and in Mathlib. An independent review checked a sample of 60
results and found two classified wrongly, both too low. After it, the theorems, lemmas and corollaries counted as open
were searched for once more by statement: 13 results of the count went up (3.11, 3.13 and 6.56 to full; 3.18, 3.19,
3.21, 3.22, 3.25, 4.23, 5.30, 8.2, 8.20 and 10.27 to part), and 10.29, counted as full before, is now there with its
part (c) and with backtracking. Since M20-A (2026-12-27) 3.18, 3.40 and 4.15 are there in full,
without lower semicontinuity; the table includes them, and the docking run after M20 compared the three with the book again.
Since M26-B (2026-12-28) 3.76 and 3.77 are there in full, and the table includes them.

| Chapter | theorems, lemmas, corollaries: full / part / open | covered | definitions, examples: full / part / open | covered, all |
|---|---|---|---|---|
| 2 | 16 / 1 / 1 | 92% | 7 / 4 / 7 | 71% |
| 3 | 26 / 11 / 5 | 75% | 12 / 7 / 14 | 63% |
| 4 | 12 / 3 / 1 | 84% | 3 / 4 / 0 | 80% |
| 5 | 9 / 3 / 2 | 75% | 4 / 5 / 6 | 59% |
| 6 | 20 / 5 / 11 | 62% | 5 / 7 / 21 | 45% |
| 7 | 9 / 0 / 0 | 100% | 5 / 11 / 6 | 63% |
| 8 | 22 / 6 / 4 | 78% | 2 / 0 / 5 | 69% |
| 9 | 14 / 0 / 0 | 100% | 4 / 0 / 3 | 86% |
| 10 | 23 / 9 / 7 | 71% | 8 / 5 / 9 | 62% |
| 11 | 1 / 5 / 9 | 23% | 0 / 0 / 2 | 21% |
| 12 | 10 / 0 / 2 | 83% | 2 / 0 / 3 | 71% |
| 13 | 8 / 2 / 6 | 56% | 4 / 0 / 2 | 59% |
| 14 | 7 / 0 / 2 | 78% | 3 / 0 / 0 | 83% |
| 15 | 2 / 0 / 0 | 100% | 2 / 0 / 2 | 67% |
| all | 179 / 45 / 50 | 74% | 61 / 43 / 80 | 62% |

Uncertainty: the numbers of results are exact (every number in each chapter is accounted for), the classification is a
judgement by reading. With parts counted as nothing or as full the overall figure is 52% or 72%, for theorems, lemmas
and corollaries 65% or 82%. Three conventions raise the figure: a statement for real-valued `f` on the whole space counts
as full where the book lets `f` be smooth on the interior of its domain (mostly Chapter 10); a statement for Hilbert spaces
counts as full where the book has a general norm only as a frame; and a definition counts as full if the notion is used
under another name. The other way round, all examples have the same weight as theorems, although several are numerical
experiments. Results that the search missed would raise the figure.

The main gaps, by number. The corollary 3.19 and the properness of the conjugate without lower semicontinuity (4.5) follow in a few
lines from 3.18 as it is since M20-A, but are not stated, so they still count as parts.

- **Chapters 2–4** (tools): one-dimensional closed convex functions (2.22); half the squared norm
  minus half the squared distance to any set (2.17); a subgradient at some point of the domain (3.19) and unbounded
  subdifferentials (3.20); directional derivatives of convex functions as statements of their
  own (3.21, 3.22, 3.25 and the max formula 3.26 are there only through Clarke's derivative) and the directional derivative
  of a maximum without continuity (3.24; the library has the maximum for Clarke regular functions, by subdifferentials);
  the scalar chain rule (3.47) and explicit subdifferentials of compositions with norms and of the
  distance (3.44–3.56, several); the value function beyond its multipliers (3.57–3.59); the simplex (3.69, 3.70), medians
  and location problems (3.64–3.66); infimal convolutions as conjugates (4.19);
  bounded domains of conjugates of Lipschitz functions (4.23, where only the equivalence with bounded subgradients is there).
- **Chapters 5 and 6**: Taylor's formula with a Hessian in between (5.10); smoothness of infimal convolutions (5.30, only for
  the Moreau envelope);
  `ℓᵖ` norms and the log-sum-exp function (5.11, 5.15, 5.28); proximal points of functions of a norm (6.18–6.23) and
  of the distance (6.43); projections onto a hyperplane or half-space with a box, onto level sets and epigraphs (6.27, 6.30–6.38);
  sums of the largest entries and the squared `ℓ¹` norm (6.50, 6.51, 6.68–6.72); envelopes of separable functions (6.57–6.59).
- **Chapter 7**: Schatten norms for general `p` and Ky Fan norms (7.23, 7.24), some rows of the lists of conjugates and proximal
  maps.
- **Chapter 8**: descent directions (8.2 only for differentiable functions) and the example where exact line search
  fails (8.1–8.6); the greedy projection method (8.21; of 8.20 only the Lipschitz constant of each distance); the
  projected form of the stochastic subgradient method (8.35–8.37, proved without a constraint).
- **Chapter 10**: monotonicity and Lipschitz continuity of the gradient mapping (10.9, 10.10) and rates for its norm
  (10.26, 10.27 (b)); MFISTA (10.40), restarts for strongly convex functions (10.41); the calculus of
  smooth approximations with its examples (10.43–10.50, 10.54, 10.55).
- **Chapter 11**: block proximal gradient methods, cyclic and randomized; only the case of two blocks without
  convexity (PALM) and the recursion 11.17 are there.
- **Chapter 12**: rates of the dual block methods (12.17, 12.18).
- **Chapter 13**: averaged rates for general `p` (13.13), the lower bound of Canon and Cullum (13.15–13.20), strongly convex level
  sets (13.23), the randomized block method (13.29).
- **Chapters 14 and 15**: the two auxiliary estimates 14.13 and 14.14 (inside a proof, not as statements); ADMM for robust and
  `ℓᵖ` regression (15.6, 15.8).

The author's decision (2026-12-04): the focus stays on optimization (global optimization, methods, Newton-type
methods); M18 and M19 take the topics listed in their sections. The other directions (the survey's packages not
selected for M17, relative interiors beyond item V, polyhedral theory, Legendre functions, saddle functions,
set-valued and variational analysis, o-minimal geometry, interior-point methods in general form, Clarke's calculus
for sets, degree theory, rates and Krylov subspaces, verified linear algebra) are scheduled in the plan after M17
(M18-A and M20–M30).

## Paper

A technical paper on the library for the convex analysis and optimization community (`paper/paper.tex`; a tag
`paper-vN.M` publishes the PDF): design (section 3 of `DESIGN.md`), what Lean and Mathlib made easy or hard, a
comparison with optlib and ReasBook, and the use of AI. A first draft described the library at commit `91b1798`;
on 2026-11-30 it was brought up to the final state (commit `f6cda8f`, M0–M12) and revised after an independent review
(Claude Fable: no wrong mathematical statement; fixed a table row, overclaims on the proof check and on FISTA's
optimality, credit to optlib and to Mathlib PRs, notation, length). The author's decisions (2026-11-30): Claude
(Opus 5.5) is named as co-author, as in the short note; the review agents, not the author, check each statement
against its docstring and source (README and paper say so); no archive DOI; venue aiXiv. Layout: KOMA-Script report
in Fira Sans. Released on 2026-11-30 as tag `paper-v1.0` (commit `3005fdb`) and published as
[aiXiv:2611.03751](https://aixiv.online/abs/2611.03751) (math.OC, `ai-authored`, no sessions). v2 was uploaded by
mistake while testing `paper/aixiv-new-version.sh` (same paper, raw LaTeX abstract); v3 restores the metadata.
Every later tag `paper-vN.M` is also uploaded to aiXiv as a new version, with `paper/aixiv-new-version.sh`.
Version 1.1 (tag `paper-v1.1`, commit `4cf1166`, 2026-12-02) describes the library at commit `7fa4b53` (M0–M14),
after an independent review of the draft. Version 1.2 (2026-12-03) describes it at commit `c749639` (M0–M16):
neural networks, the gap in Bolte–Pauwels' Definition 1 and the note on it, the M16 topics and the optlib
coverage, the checks against vacuous statements, con-leche, Gemini as a second reviewer, and the second docking run.
Its draft (`5e7ebc5`) was reviewed by a Claude agent against the repository and by Gemini on the mathematics and the
prose; neither found a false theorem. Acted on, after a check against the Lean statements: hypotheses missing from
the prose statements (KL with `∂_L f x₀ ≠ ∅` and `φ` continuous and concave on `[0, η)`; BFGS with `m > 0` and the
stationary run after a zero gradient; the three parts of the NLP theorem with their own hypotheses; backpropagation
in a parameter almost everywhere in the parameter; the nonconvex proximal gradient inequality; `L > 0`, `t 0 = 1`,
`y 0 = x 0`), the optlib claim ("what optlib proves, in Hilbert-space form, with two exceptions"), con-leche's
relative consistency, the two declaration counts, the 77 theorems the scan skips, formalization errors versus false
theorems, Gemini's two roles, and about six pages of cuts (the v1.1 changes paragraph, the pre-v1.2 review groups,
intermediate timeline rows). Not adopted: that the finite sum rule without properness depends on `⊥ + ⊤ = ⊥`
(if a summand is `⊥` at `x`, the sum there is `⊥` or `⊤` under either convention, so both sides are empty anyway);
removing "Anthropic" under the AI co-author in the title block (a layout decision of the author for v1.0); framing
the section on further basic theory by topic instead of milestone (only `[R]` was added); merging the three
descriptions of the checks into one (the proof standards now point to the section on the checks); a `#check` of
the Lean names (no Lean run for this version; a script resolved every name against the declarations).
Released on 2026-12-03 as tag `paper-v1.2` (commit `33a45ff`, 49 pages) and uploaded as version 5 of
aiXiv:2611.03751. Version 1.3 (2026-12-15, tag `paper-v1.3`) describes it at commit `d38c232` (M0–M17) and is
version 6 of aiXiv:2611.03751. Version 1.4 (2026-12-25, tag `paper-v1.4`, version 7 of aiXiv) describes it at commit `7cf633a` (M0–M18):
convergence rates and large-scale methods, self-concordant barriers and path-following, the section on global
optimization, interval branch and bound, the findings of M18 and the fourth docking run. Reviewed by a Claude agent
and by Gemini (`research/gemini-reviews/review-paper14.md`); neither found an error in a theorem taken from Lean. Acted on:
hypotheses missing from the prose (local convergence theorems assume convergent iterates; the reverse convex
optimality criterion; α ≥ 0 and symmetric bounds for αBB; the width condition for the mean value form; the stages of
the restarts), the counterexample to [HT, Theorem I.1], until then on paper only, now in Lean, stale statements on
pull requests and on which packages Gemini reviewed, and cuts (the list of definitions, the recap of the M17 items,
older version counts, intermediate timeline rows). Not done: a table in place of the four paragraphs on the docking
runs, and a rewrite of Chapter 2 without milestone names.
Version 1.5 (2026-12-26) describes it at commit `b2f6849` (M0–M19): merit functions, line search SQP, a filter method,
active-set identification, the local theory of the method of multipliers, mirror descent, derivative-free methods,
cutting plane, ellipsoid and level methods with lower bounds, the findings of M19, and a corrected account of ReasBook.
Reviewed by a Claude agent (`research/m19/review-paper15-claude.md`) and by Gemini
(`research/gemini-reviews/review-paper15.md`); neither found a false Lean statement. Acted on: hypotheses missing from the
prose, above all in line search SQP (the test of the step, backtracking from 1) and Powell's method (the start along the
last direction), further in Robinson's theorem, active-set identification, implicit filtering, cutting planes and mirror
descent; a reread against Lean added `α_k > 0` for BFGS, `R > 0` and `y₀ = x₀` for S-FISTA, `y₀ = x₀` for the FISTA lower
bound and the subgradients on ℝⁿ for the ellipsoid method; the false statements without a corrected form in the library are
named (parts of three entries); the findings come from seven books; ADMM beyond the golden ratio (arXiv:2611.09169,
formalized in ReasBook) is cited; Table 2.1 fits its page; and cuts, with chapters no longer starting a new page (55 pages).
Not adopted: Gemini's request to drop completeness from the pattern search theorem (the Lean theorem assumes it); the
Claude review's description of ReasBook's `RockafellarSum_2026` as a sum theorem (it is a counterexample in `c₀`);
corrections to the table of the docking runs (the table was replaced by a short paragraph).
Version 1.6 (2026-12-26, tag `paper-v1.6`, reviewed by Claude and Gemini; not on aiXiv) describes it at commit
`bd39a42` (M0–M19, the usability round, M21, the sixth docking run): Legendre functions; non-Euclidean, Bregman, incremental,
dual subgradient and dual proximal gradient methods; alternating minimization; the ergodic rate of ADMM; spectral functions;
the finding on [Beck, Theorem 14.3] with the remark on Tseng's Theorem 4.1; the matrix space; the worked examples and the index
of cited results; the count of Beck's results; and wrong findings of reviewers.
The reviews (`research/m21/review-paper16-claude.md`, C1–C16; `research/gemini-reviews/review-paper16.md`, G1–G13) found no
false theorem, but sentences that differed from the Lean statements; all of these are corrected. Shortened: the abstract, the
list of false statements (what fails, why, the correction; the full hypotheses are in `FINDINGS.md`), the sections on
docking, reviews and checks, the milestone codes, older version statistics, the table of the growth and one listing. Seven
uncited references are removed. The paper has 55 pages (58 in the draft); part of this comes from tighter spacing, slightly
smaller vertical margins and a table of contents in two columns.
Not adopted: the part of G1 that says Bach's estimates do not enter the proof for the damped Newton method (the
one-dimensional case of his Proposition 1 gives the lower bound of the Hessian there, as C4 says; his estimates for the
Hessian itself are used only for the computable error bounds); a table for the false statements (G13; the list is kept, with
shorter entries).
Version 1.7 (2026-12-27, tag `paper-v1.7`, reviewed by Claude and Gemini; not on aiXiv) describes it at commit `d9d51cf` (M0–M19, M21, M27, the seventh docking run and its
review): a section on KL exponents and rates, linear convergence for polyhedral problems, semialgebraic sets and
functions, the methods for semialgebraic problems, hard thresholding and matrix factorization; the findings on
[BST, Remark 3.4 (i)] and on Corollary 6 (ii) of Bolte, Nguyen, Peypouquet and Suter; the results of M27 under weaker
hypotheses; a paragraph on oka (what was adapted, from where, under which license), PaperLib and TauCeti. The numbers of the
axiom check, the vacuity scan, con-leche, Tenet and the index of cited results are macros `\ci…` at the top of `paper.tex`,
from the runs for this state of the Lean files.
Reviewed by Claude (`research/m27/review-paper17-claude.md`, C1–C9) and Gemini (`research/gemini-reviews/review-paper17.md`,
G1–G10). Neither found a false Lean statement. Changed after them: the proof idea for hard thresholding, which was wrong (C1,
G1); PaperLib's linear rates for quadratics on polyhedra and its explicit Hoffman constant (C2, G8); the credits for hard
thresholding, the KL theorem, Kurdyka and oka (C3, C4, G7, C8); omitted hypotheses in the theorems on polyhedral and
semialgebraic problems (C5–C7, G2–G4); the steps for matrix factorization (G5); the fifth statement that needs its context
(G9); cuts, to 57 pages (C9, G10). Not adopted: a table for the false statements (G10), whose smaller items are merged and
shortened instead; Kurdyka is still cited for the monotonicity theorem, which is part of his Lemma 2 (against G7).
Version 1.8 (2026-12-27, tag `paper-v1.8`, reviewed by Claude and Gemini; version 8 of aiXiv:2611.03751) describes it at commit `6b94c2b` (M0–M21 and M27 with the eighth
docking run and its review): a section on polyhedral convexity (calculus with polyhedral terms, the theorem of Minkowski and Weyl, polyhedral
functions, the value of a linear program, closedness and existence of minimizers, extreme points), which also takes over
the rules with relative interiors; the five results of M20 under weaker hypotheses; what other projects have of these topics; the
count of the results of [R] (macros `\rc…`). Shortened: the paragraphs on oka, PaperLib and optlib, the design chapter, the
smaller entries on gaps. The macros `\ci…` are from the CI runs for this state of the Lean files.
Reviewed by Claude (`research/m20/review-paper18-claude.md`, 1–10) and Gemini (`research/gemini-reviews/review-paper18.md`, 1–12).
Neither found a false theorem. Changed after them: the credits for polyhedral results in infinite dimension, also in `FINDINGS.md` and
seven module docstrings (faces, duality and the sum rule for two polyhedral functions, and primal attainment are known from Luan–Yao–Yen
2018 and Luan–Yao 2019 or follow from their theorems); what PaperLib, TauCeti and ReasBook have of these topics; the local formula for
polyhedral functions is sharper than [R, Theorem 23.10], not the same; nine books instead of seven; definitions and conventions in the
section on polyhedral convexity. Cuts, from 60 to 58 pages: repetitions between that section and the one on the literature, one listing,
repeated accounts of false statements, one place per project in the related work, history of the repository.
Version 1.9 (2026-12-28, tag `paper-v1.9`; version 9 of aiXiv:2611.03751) describes it at commit `220d343` (M0–M21, M26 and M27 with the ninth docking run and its review): a section on
Clarke's calculus for sets and maps (M26), networks at kinks, the count of Clarke's Chapters 2, 6 and 7 (macros `\cc…`), OptimizationDynamics in the related work; older passages shortened.
Reviewed by Claude (`research/m26/review-paper19-claude.md`, 1–11) and Gemini (`research/gemini-reviews/review-paper19.md`, 1–14).
Neither found a false Lean statement. Changed after them: the parameter `k` in the theorem on perturbed constraints (part (iv) was false as quantified in the text, not in Lean); the
credit of Bolte–Le–Pauwels–Silveti-Falls 2021 for the formula of equilibrium networks at kinks, also in `FINDINGS.md` and `ConservativeJacobian.lean`; the comparison with Clarke's proof
of the multiplier rule; what PaperLib, OptimizationDynamics and TauCeti have; three statements that shortening had changed (the union of the boxes, Tseng's Theorem 4.1, the ellipsoid method).
Not done: a table in place of the list of false statements, and dropping the paragraph on changes since the last version (G14).
Version 1.10 (2026-12-29, tag `paper-v1.10`; version 10 of aiXiv:2611.03751) describes the same commit `220d343`. It gives the new address of the
website, formalconvexity.dev, and acts on the automated check of version 9 on aiXiv, whose points were confirmed: the rate for the gradient mapping needs
`γ L < 2` (also in the docstring of `forwardBackward_exists_mul_norm_sq_le`), only the pairs `(x_k, s_k)` of the long-step method are bounded for every `A`,
an equivalent norm can destroy Q-linear convergence, and linear convergence needs `γ μ > 0`. No Lean statement changed. The notes aiXiv:2612.01069 and
aiXiv:2611.03750 got a version 2 with the new address only; the note on textbook corrections gets it with its version 4.

Notes on findings (in `notes/`, each published only after the author's decision):
- [x] Bolte–Pauwels, Remark 3(d): conservative fields need local boundedness (`notes/conservative-local-boundedness/`,
  aiXiv:2612.01069)
- [x] a collected note on textbook statements that are false as stated (`FINDINGS.md`; `notes/textbook-corrections/`,
  aiXiv:2612.05112, version 4 of 2026-12-29 with sixteen items); the candidates for version 4 were: Horst–Tuy, Proposition IX.4, Nesterov,
  Theorem 4.2.3 (false by a counterexample in ReasBook, to be credited), and the proof of his Theorem 4.2.4; Beck,
  Theorem 14.3 (with the remark on Tseng's Theorem 4.1 (c); the product domain is in Yu's lecture notes, to be credited). The plan
  was:
  Bauschke–Combettes, Theorem 5.33 (iii) (with errors depending on the point, the distance to `C` need not converge,
  even for closed convex `C`; `QuasiFejer.lean`); Nocedal–Wright, Theorem 3.6 at `c₁ = 1/2` (`NewtonLineSearch.lean`);
  Horst–Tuy, Theorem I.1 as literally stated; Nesterov, Theorem 1.3.4 (the barrier function method: the optimal
  values tend to `inf_{F₀} f₀`, not to `f*`, when the solutions are not in the closure of `F₀`;
  `BarrierMethods.lean`); possibly Nocedal–Wright, Theorem 19.1 read for all iterates of Algorithm 19.1
  (`InteriorPointNLP.lean`); possibly Beck, Theorem 8.31 at `k = 0`; and further findings of M17.
  For each item first a thorough search (errata, earlier editions, the original papers, later uses), then, in the
  style of the first note: the Lean counterexample, how the formalization found it, the corrected statement

For the next versions (from the automated checks on aiXiv of 2026-12-29, confirmed against the sources; neither needs a
version of its own):
- [ ] the note on textbook corrections (after version 4): a counterexample to Horst–Tuy, Theorem I.1, is proved in Lean
  (`exists_concaveOn_closedBall_forall_not_isMinOn`, on the closed unit disk, already at the cited commit `220d343`), so Lean
  checks counterexamples for fifteen of the sixteen items, not fourteen. Change the abstract, the introduction and the list
  "On paper only", and in the section on Theorem I.1 name the Lean theorem and say how its function differs from the one on paper.
- [ ] the paper (after version 1.10): the corrected docstring of `forwardBackward_exists_mul_norm_sq_le` came after commit
  `220d343`; say so in half a sentence, unless that version describes a later commit anyway. The Lean statement is the same.

## Reviews

An independent review agent reads the new code against the references, and its findings are fixed or recorded here.
Until 2026-11-30 this happened after each step; from then on once per milestone or substantial part of one.

- 2026-11-29, M0 and M1 as of commit `116a992`. No wrong definition or theorem. Fixed: the axiom check covered only
  14 listed theorems and missed `set_option warn.sorry false` and `axiom` declarations (now every declaration is
  checked, plus `verify/check_sources.sh`); the sum rule `∂(f + ι_C) = ∂f + N_C` no longer assumes `x ∈ C`; Fermat's
  rule concludes `IsMinOn f univ x` as in PR #45868, plus `hasSubgradientAt_zero_iff`; `protected` for the lemma that
  shares its name with a Mathlib root lemma; normal cone and indicator API; the `ConvexOn ℝ s f` bridge; a citation
  number that could not be confirmed (Rockafellar 27.4) replaced by the section (later confirmed against the book and
  restored); prose on PR #45868, the `∞ - ∞`
  convention and `ConvexOn`. Deferred to the milestone that needs it: the items listed under M2, M3 and M5, the chain
  rule along linear maps (with the adjoint) and a `Within` variant of subgradients (not planned).
- 2026-11-29, existence of subgradients (commit `c934fc3`). No wrong statement. Fixed: the parts of the separation
  proof that the sum rule, the chain rule and duality need are now public lemmas (interior of the epigraph,
  `hasSubgradientAt_of_forall_mem_epigraph_le`); the sharp bound `‖u‖ ≤ (M - f x) / δ`; boundedness under upper
  semicontinuity, without a domain hypothesis; continuity of convex functions in `Continuity.lean`
  (`continuousAt_of_eventually_le` via Mathlib's `ConvexOn.continuousOn_tfae`, `eq_bot_of_mem_interior`), so the
  finite-dimensional results need `f x > ⊥` instead of properness; the sum-rule hypothesis in this file;
  hypothesis names; prose. Deferred: removing the duplicate separation proof in `Subgradient.lean` (with the sum
  rule; done in `a96a1bb`), weak compactness for the max rule.
- 2026-11-29, sum rule (commit `a96a1bb`). No wrong statement; the moved theorems kept their statements. Fixed:
  companion lemmas (the sum rule with `g` continuous, in finite dimension at a point of `interior (dom f) ∩ dom g`,
  the set inclusion `∂f x + ∂g x ⊆ ∂(f + g) x`, the indicator rule and the optimality condition for proper convex
  `f : H → EReal`, sufficiency `0 ∈ ∂f x + N_C x → IsMinOn f C x` for any `f`); the real-valued versions renamed
  with `_coe_` (`subdifferential_coe_add_convexIndicator`,
  `isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone`); `nonempty_subdifferential_of_continuous` moved
  to `SubgradientExistence.lean`; `strongDual_prod_apply` for any normed space; imports; citations (the
  continuity form is classical, [BC] states sum rules for lower semicontinuous functions); prose. Deferred, with
  the plan in M1 and M5: the combined rule `∂(g + f ∘ A)` (next step), finite sums, strong duality without
  attainment.
- 2026-11-29, chain rule (commit `8c22e21`). No wrong statement; the sum rule kept its statement. Fixed: the roles in
  the combined rule follow [BC] (`f + g ∘ A`, `g` continuous), names `…_comp_continuousLinearMap` (the bare
  `subdifferential_comp` is left for an outer composition rule), the notation `A†`; the easy inclusions
  `subset_subdifferential_add_comp_continuousLinearMap` and `subset_subdifferential_comp_continuousLinearMap`
  (`subdifferential_add_subset` renamed `subset_subdifferential_add`); the finite-dimensional rule at
  `A x₀ ∈ interior (dom g)`; translation `subdifferential_comp_add_right`; `ConvexFun.comp_linearMap`,
  `convexFun_zero`, `subdifferential_zero`; the normal cone of `{y | A y = b}`, since `ι_{Ax=b}` is not covered;
  the counterexamples in docstrings and here; citations; DESIGN notes on the adjoint and on PR #45868. Deferred:
  the sandwich lemma (M2, M5), the chain rule for surjective `A` and scaling (M3).
- 2026-11-29, scaling and the chain rule for surjective maps (commit `d68f98d`). No wrong statement; `c > 0` is
  needed in `∂(c f) x = c • ∂f x` (counterexample `f ≡ ⊤`, `c = 0`). Fixed: the inclusion `c • ∂f x ⊆ ∂(c f) x` and
  `HasSubgradientAt.const_mul` for `c ≥ 0` (multipliers `λᵢ = 0` in M5); `mem_subdifferential_const_mul_iff` in the
  form used for proximal points; the order isomorphism `mulOrderIso` of `EReal` instead of ad hoc lemmas, with
  `effectiveDomain_const_mul`, `IsProper.const_mul`, `epigraph_const_mul`, `convexFun_const_mul_iff` and
  `lowerSemicontinuous_const_mul` (needed for `prox_{γf}` in M3); the `0 · ∞ = 0` convention in `DESIGN.md`;
  `∂(f ∘ A) x ⊆ (ker A)ᗮ` for every `A`; the chain rule for affine maps with surjective linear part and for linear
  isometry equivalences; a shorter proof through Mathlib's bounded right inverse
  `nonlinearRightInverseOfSurjective`; docstrings.
- 2026-11-29, finite sums (commit `9b7dc98`). No wrong statement. Fixed: the finite sum rule needs no hypothesis
  that the `fᵢ` never take the value `⊥` (both sides are empty otherwise), like the rule for two functions; the
  corollaries `subdifferential_sum_of_continuousAt` (all summands continuous, also for empty `s`) and
  `subdifferential_add_sum` (`∂(g + ∑ fᵢ)`, the form for KKT); the easy inclusion `subset_subdifferential_sum` and
  `HasSubgradientAt.sum`; `continuousAt_convexIndicator_of_mem_interior` (for Slater points); `continuousAt_sum`
  needs only values `< ⊤`; `dom (∑ fᵢ) ⊇ ⋂ dom fᵢ` without hypotheses; `ConvexFun.add_of_bot_lt_right`; Mathlib's
  `WithBot.bot_lt_sum_iff` instead of an own lemma; shorter proofs by `Finset.sum_induction`; the false claim that
  `ι_{Ax=b}` is continuous nowhere (it is continuous off the set, and everywhere for `A = 0`); citations.
  Recorded, not done: `ConvexFun.add` holds under the weaker `{f = ⊥} ⊆ dom g` (not needed so far).
- 2026-11-29, max formula and max rule (commit `abb1a77`). No wrong statement. Fixed: the citation of
  [R, Section 23] for the max rule (that section has the max formula, not the max rule; the max rule had no [BC]
  citation until it was checked; the check of 2026-11-30 found it as [BC, Theorem 18.5]); attainment
  `exists_isMaxOn_inner`; the segment lemma `ConvexFun.apply_add_smul_lt_of_lt` (monotone difference quotients) and
  the local form of the max formula, `forall_le_of_eventually_le`; `ConvexFun.iSup`; `HasSubgradientAt.iSup`; the
  real valued rule `subdifferential_coe_iSup`; the rule at a common interior point in finite dimension, with
  `upperSemicontinuousAt_of_mem_interior`; `isCompact_convexHull` for finite-dimensional topological vector spaces;
  counterexamples for the upper semicontinuity hypothesis; shorter proofs (`Fintype.sum_of_injective`,
  `Finset.sup_lt_iff`, `fun_prop`). Open: in infinite dimension the convex hull is closed (weak compactness); done
  in M9.

- 2026-11-29, Fenchel conjugate (commit `c2cfac0`). No wrong statement, all `EReal` edge cases checked. Fixed: the
  theorem `HasSubgradientAt.fenchelConjugate` hid the definition inside its namespace (renamed
  `hasSubgradientAt_fenchelConjugate`); `fenchelConjugate_top`/`_bot` stated with `⊤`/`⊥` for `simp`; the `EReal`
  helpers in general form with descriptive names (`ereal_sub_le_comm`, `ereal_sub_add_eq_add_sub`,
  `ereal_sub_add_coe`, `ereal_iSup_add_coe`); new: properness of `f*` (`isProper_fenchelConjugate_iff`,
  `HasSubgradientAt.isProper_fenchelConjugate`, which makes the Moreau decomposition in M3 independent of
  Fenchel–Moreau), the converse at points with `f** x = f x`, the additive Fenchel–Young forms, `f* u = ⊥ ↔ f ≡ ⊤`,
  `f*** = f*`, `f* 0 = -inf f`, `(⨅ fᵢ)*`, `0*`, `⟪a, ·⟫*`, composition with isometries and invertible maps,
  `(g ∘ A)* (A† w) ≤ g* w`, weak Fenchel–Rockafellar duality, support-function API; the Mathlib search recorded in
  `DESIGN.md`; docstrings. Not done (optional): `(f (c • ·))*`, `(γ/2 ‖·‖²)*`, subadditivity of `σ_C`,
  `σ_C = σ_{closed convex hull}`.
- 2026-11-29, Fenchel–Moreau (commit `7aeb976`). No wrong statement. Fixed: completeness of `H` is needed, with a
  counterexample in the docstring (finitely supported sequences, `f = ⟪·, a⟫`, `a ∉ H`); properness weakened to
  `∀ x, f x ≠ ⊥` (adds `f ≡ ⊤`); names in the `ConvexFun` namespace; new: `σ_C* = ι_C`, `σ` of the closed convex hull,
  `ι_C**`, the closed convex hull through support functions, `f** x = f x` at points with a subgradient (no
  hypotheses; the step from a subgradient of the value function to no duality gap in M5), `f**` as the lsc convex hull,
  `f*` proper implies `f` proper, the real valued theorem on a closed convex set (Mathlib's shape) and in finite
  dimension without lsc, `lowerSemicontinuous_coe_add_convexIndicator_iff`; the Riesz split
  `strongDual_prod_apply_eq_inner` and `affine_le_of_forall_mem_epigraph_le` factored out of three proofs; the wrong
  Mathlib name `ConvexOn.univ_sSup_affine_eq` in this file corrected to `ConvexOn.sSup_affine_eq`; docstrings. Noted for
  M3: `(f □ g)* = f* + g*` needs `f`, `g` never `⊥` with Mathlib's `⊥ + ⊤ = ⊥`.
- 2026-11-29, proximal operator (commit `e125495`). No wrong statement. Fixed: the three-point inequality
  `HasSubgradientAt.add_norm_sq_le` and `HasSubgradientAt.prox_eq` for every `f` (no convexity, completeness, lsc or
  properness), which shortens the Moreau decomposition; existence without properness; the argument order
  `IsProxAt f p x` (base point last, as in `HasSubgradientAt f u x`); `IsMinOn` form; `prox f` is `1`-Lipschitz and
  continuous; Mathlib's orthogonal projection onto a subspace is `prox` of its indicator, and projections onto
  complete convex sets exist without `CompleteSpace H`; `prox (γ f)` (`prox_const_mul_eq_iff`, the `‖·‖²/(2γ)`
  form for the Moreau envelope), tilt and translation rules, `prox (½‖·‖²)`; completeness, convexity and lsc
  counterexamples in the docstring; a wrong docstring claim on `norm_eq_iInf_iff_real_inner_le_zero`; names
  (`…_sq_le_inner`, `…_iff_hasSubgradientAt`); simpler proofs. Not done: separable sums (`PiLp 2`), shrinkage
  `prox_{γ‖·‖}`, projection onto balls, `f ∘ L` with `L L† = id`, the scaled Moreau decomposition.
- 2026-11-29, Moreau envelope (commit `d7cfb3f`). No wrong statement. Fixed: differentiability by the sandwich
  `0 ≤ e (x + h) - e x - ⟪g, h⟫ ≤ ‖h‖² / (2γ)` (descent inequality and a subgradient of the envelope, both for every
  `f`), convexity from `e** = e`, so both proofs are a few lines; `id - prox f = prox f*` firmly nonexpansive, moved to
  `Prox.lean`; new: `gradient_moreauEnvelope`, `lipschitzWith_gradient_moreauEnvelope`, `contDiff_one_moreauEnvelope`,
  `(e_γ f)* = f* + γ ‖·‖² / 2` for every `f`, Moreau's identity, minimizers of `e_γ f`, `e_γ f x = f x` iff `x`
  minimizes, monotonicity in `γ`, `IsProxAt.moreauEnvelope_eq` for every `f`, the public value formula; `γ ≥ 0` in
  `iInf_moreauEnvelope`; the `γ = 0` convention in the docstring. Not done: the scaled Moreau identity (needs the
  scaled Moreau decomposition), infimal convolution, `e_γ f ↑ f` as `γ ↓ 0`, convexity of `e_γ f` for every convex `f`
  (all done on 2026-12-01, M13 and the review pass).
- 2026-11-30, KKT (commit `fda066c`). No wrong statement; edge cases (empty `ι`, `EuclideanSpace`) checked. Fixed:
  "strong duality" assumed a primal minimizer; now multipliers exist for any lower bound
  (`exists_lagrangeMultipliers_of_le`) and the zero gap with dual attainment holds without a minimizer for inequality
  constraints (`exists_dual_eq_primal`); the wording in README and here; `def lagrangian` with `⟪A y - b, ν⟫` (point
  first); the shared step `isMinOn_lagrangian_of_stationary`; `lagrangian_le` with explicit `f₀` (it did not
  elaborate before); new: KKT with an abstract convex set, in finite dimension without continuity, the iff form, the
  gradient form and `∂f x = {∇f x}` (`Gradient.lean`), the matrix form on `ℝⁿ`, the saddle point with Mathlib's
  `IsSaddlePointOn`; counterexamples for completeness, continuity of `g i` and the condition on `A` in the docstring;
  [BC] chapters 19 and 27 (titles checked at Crossref). Not done: equality constraints without a primal minimizer, the
  refined Slater condition, dropping the continuity of `f₀`.
- 2026-11-30, milestone review of M5 (commit `9ebdad0`, the first review at the new cadence). No wrong statement.
  Fixed: strong duality needs no hypothesis `⊥ < inf` (weak duality covers `⊥`), so README and ROADMAP claims are now
  exact; the primal–dual optimality conditions (`hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq`, no convexity) and
  the primal condition `isMinOn_add_comp_iff`; the `EReal` zero-gap form `exists_iInf_lagrangian_eq` for the full
  program; finite-dimensional variants without continuity; Fenchel duality split into two theorems; the citation of
  the sandwich theorem; the stale ROADMAP paragraph. Recorded as open: see the paragraph above.
- 2026-11-30, milestone review of M6 (commit `30d4821`). No wrong statement; edge cases (empty index types) checked.
  Fixed: the full LP duality theorem with all feasibility cases and `sInf = sSup`; the `IsMinOn` form; Farkas in
  Hausdorff locally convex spaces; Farkas variants (`A x ≤ b` with and without `x ≥ 0`) and the inequality-form LP; the
  bridge to Mathlib's `PointedCone.FG` and `ProperCone`; the normal cone of a polyhedron and KKT under the refined
  Slater condition at a minimizer (`Polyhedral.lean`); the Farkas citation ([R, Section 22]); helpers made private; the
  Mathlib search and the matrix convention recorded in `DESIGN.md`.
- 2026-11-30, milestone review of M4 and M7 (commits `d87a00d`, `afe2397`, `16df3e6`). No wrong statement. Fixed:
  the FISTA claim in this file overstated `fista_rate`, which bounds by `t_N²` (`t ≡ 1` satisfies its hypothesis);
  the Beck–Teboulle sequence is now proved to grow linearly (`le_beckTeboulle`) with its corollary
  `fista_rate_beckTeboulle`; the fundamental inequality without convexity of `f` (`proxGradStep_le_linearization`,
  with `proxGradStep_le` as its corollary), sufficient decrease, Fejér monotonicity, the strongly convex linear
  rate, `ista_rate_of_le` and `ista_rate_coe`; the M4 lemmas listed above; the momentum of `fista_rate_of_linear`
  written as `k / (k + 3)`; the diminishing-step docstring (a bound for every `y`, a limit only for a minimizer);
  citations (Rockafellar's theorem in [BC, Chapter 20], now [BC, Theorem 20.25], the descent lemma in
  [Beck, Chapter 5], the proximal point rate from Güler 1991); the Mathlib search recorded in `DESIGN.md`. Recorded
  as open: see M4 and M7. Not changed: `∃ r, g x = r ∧ …` in the rates (a `toReal` form would need a separate
  finiteness lemma; `ista_rate_coe` covers real-valued `g`), the hypothesis `hmin` instead of `IsMinOn` on the
  `EReal` sum, and the names `IsMonotoneOp` and `IsMaximalMonotone`.
- 2026-11-30, review of the fixed-point part of M8 (commit `2f37da0`). No wrong statement; edge cases (dimension 0,
  no players, a player without strategies) checked. Fixed: Mathlib's one-dimensional Brouwer theorem, the sequential
  closed-graph criterion `UpperHemicontinuousAt.of_sequences` and further open PRs are now recorded; the attribution
  (Milnor's volume polynomial for the straight-line homotopy to a retraction; Rogers is cited as a related version);
  Brouwer for closed balls, boxes, retracts, homeomorphic spaces and `Convexity.StdSimplex`; closed graph iff upper
  hemicontinuous with closed values (compact range, regular space), Kakutani in its textbook form, the graph in
  `X × Y` for any domain; named projections of `IsNashEquilibrium`, `exists_isNashEquilibrium_iff`, the `StdSimplex`
  form, pure equilibria, the indifference principle; `not_exists_retraction` renamed
  `not_exists_continuousOn_retraction`. Not cited: Krylov's note (arXiv 2502.11311), whose abstract describes a
  different, non-analytic approach. Recorded as open: see M8.
- 2026-11-30, review of the second part of M8 (commit `6c51737`, Ekeland and Clarke). No wrong statement; every
  hypothesis checked to be needed (`ε > 0`, `f x₀` finite, a real lower bound, `Nonempty X` for Caristi, completeness
  of `H` for nonemptiness, the max formula and the sum rule). Fixed: the chain rule (strictly differentiable inner map,
  and linear maps), upper semicontinuity of `y ↦ f°(y; v)`, the closed graph of `∂_C f`, compactness in finite
  dimension, Fréchet derivatives and gradients lie in `∂_C f`, `f°(x; ·)` is the support function of `∂_C f x`,
  convex functions are regular (`tendsto_clarkeDeriv_of_convexOn`); Takahashi's theorem, Caristi–Kirk for set-valued
  maps and the converse of Ekeland's principle (Weston, Sullivan); names (`clarkeDeriv_add_le` for `f + g`,
  `clarkeDeriv_add_le_add` for subadditivity in the direction, `clarkeSubdifferential_const_smul` for every `c`);
  docstrings (completeness, the scope of `clarkeSubdifferential`, Rademacher). Not changed: `LocallyLipschitz`
  corollaries, `ha : f x₀ = a` in the strong form, convexity only near `x`. Recorded as open: see M8.
- 2026-11-30, cleanup pass (`simplify`, four reviewers: reuse, simplification, compile time, altitude) over the whole
  library, after all milestones were done. No public statement changed. The separation from the interior of an
  epigraph is one shared lemma (`ConvexFun.exists_separation_interior_epigraph`) for the max formula and the sandwich
  theorem, which moved to `SumRule.lean`; the sum rule is derived from the sandwich theorem, so the argument appears
  once instead of three times. LP strong duality via the matrix Gale lemma, the inequality form from the dual standard
  form; FISTA with a rescaled Lyapunov function and linear arithmetic only (the file compiles in 5 s instead of
  11–17 s); Clarke's strictly differentiable case, Lebourg's line step and the linear chain rule from the chain rule;
  Fejér monotonicity from the linear rate; duplicated private helpers replaced by Mathlib lemmas
  (`EReal.sub_le_of_le_add`, `HasFDerivAt.hasLineDerivAt`, `Filter.map_eq_of_inverse`, `AntilipschitzWith`,
  `ConvexOn.locallyLipschitz`). About 400 lines fewer. Skipped: replacing the remaining `nlinarith` calls that
  `linarith` closes (gain within noise), splitting `Brouwer.lean` off `Prox` for build parallelism, trimming implied
  Mathlib imports, and dropping the unused-by-the-new-proof hypothesis `IsProper f` of
  `IsProper.hasSubgradientAt_iff_add_fenchelConjugate_eq` (done on 2026-12-01: now
  `hasSubgradientAt_iff_add_fenchelConjugate_eq` for every `f`).

- 2026-11-30, review of the first part of M9 (commit `53e0499`: weak convergence, Fejér, Baillon–Haddad, iterate
  convergence, ε-subdifferentials). No wrong or vacuous statement; all rate constants recomputed. Fixed: the averaged
  and nonexpansive forward step and the forward–backward inequalities hold for any cocoercive `B : H → H`, the gradient
  versions are corollaries (`ConvexOn.…`); one theorem for the Picard iteration of averaged maps
  (`‖T x - T y‖² ≤ ‖x - y‖² - κ ‖(x - T x) - (y - T y)‖²`, `κ > 0`), used for the proximal point method, forward–backward
  and gradient descent, and the relaxed Krasnosel'skiĭ–Mann iteration for averaged maps; boundedness of weakly
  convergent sequences, weak lsc of the norm and demiclosedness without completeness; weaker hypotheses
  (`gradient_eq_zero_of_isMinOn` at one point, a lower bound instead of a minimizer for summability of gradients,
  `⊥ < f x` instead of `∀ y, f y ≠ ⊥` for nonempty `∂_ε f x`); names (algorithm prefix first, `picard_…`); public
  companions: the KM residual bound (the `O(1 / √N)` rate), Fejér monotonicity of the three methods, weak–strong
  closedness of the graph of a maximal monotone operator and of `∂f`, weak–strong limits of inner products,
  Radon–Riesz, weak cluster points of minimizing sequences, `IsProper.isMinOn_coe_add_iff` for the `hmin` form,
  `∂_ε f* = (∂_ε f)⁻¹`, `ConvexFun.ne_bot_of_lowerSemicontinuous`. Kept: `∀ x, f x ≠ ⊥` in the two density results,
  which is necessary (an lsc convex `f` with a value `⊥` has no subgradients). Not done: composition of averaged maps,
  quasi-Fejér sequences; topological weak compactness of balls came with the max rule in infinite dimension.

- 2026-11-30, review of the second part of M9 (commit `f0d2943`: Minty, Poincaré–Miranda, KKM, Schauder). No wrong
  statement; all eight literature references confirmed. Fixed: Schauder's compact-image form needs no completeness
  (Granas–Dugundji form for convex `C`), the totally bounded form does (counterexample in `c₀₀` in the docstring);
  the probability simplex moved from `Nash.lean` to `Simplex.lean` (Mathlib's `Convexity.StdSimplex` is a type, not a
  set), so Schauder no longer imports Nash and Kakutani shares Schauder's projection lemma; Schauder has the plain
  name `exists_isFixedPt_of_isCompact_of_convex`, Brouwer's is `…_of_finiteDimensional`; the predicate `IsKKMMap`;
  completeness is necessary in Minty's theorem (counterexample `2 I + S + S*` on `c₀₀` in the docstring);
  `resolventMap` moved to `MonotoneOperator.lean`; companions for splitting methods (continuity and nonexpansiveness
  of `J_T`, the reflected resolvent, `J_{T⁻¹} = id - J_T`, continuous monotone maps are maximal monotone, the
  forward–backward fixed points `0 ∈ T x + B x`); "constant step" for the proximal point algorithm; Poincaré 1883
  and Kulpa 1997 cited; "hard direction" of Minty's theorem. Not done: "finitely closed" and open-set KKM variants;
  the function proximal point method as a corollary of the operator version.

- 2026-11-30, review of the third part of M9 (commit `de7847e`: PolyhedralDuality, Clarke regularity and gradient
  limits, the max rule in Hilbert space). No wrong or vacuous statement; [R, Theorem 28.2], Clarke's regularity, sum,
  max and gradient-limit theorems checked. Fixed: KKT under the refined Slater condition without continuity of `f₀`,
  also with `A x = b`; Slater duality, its `EReal` and saddle point forms without continuity of `f₀`, `gᵢ` and without
  completeness (moved from `KKT.lean` to `PolyhedralDuality.lean` under the same names), via a multiplier theorem for
  linear functionals on any real vector space; Farkas without completeness and as an iff; the Clarke max rule with the
  convex hull; `f° = limsup ⟪∇f, v⟫` proved instead of only claimed; `subdifferential_iSup_of_finiteDimensional` as a
  corollary of the Hilbert-space rule; duplicated helpers shared (`ConvexOn.add_sum_mul`,
  `strongDual_prod_apply_eq_inner`, `tendsto_add_smul`); stale docstrings; a sensitivity theorem `-μ ∈ ∂v 0`. Not done:
  an equality chain rule under regularity.

- 2026-11-30, review of the fourth part of M9 (commit `cf250d8`: FISTA iterates, hairy ball, Tychonoff,
  Kakutani–Fan–Glicksberg). No wrong statement; FISTA's conventions against Beck–Teboulle and Chambolle–Dossal, the
  arXiv citations and Bauschke–Moursi's Theorem 6.1 checked. Fixed: the FISTA theorem is credited as a mild
  generalization of Bauschke–Moursi (and `a > 2` to Chambolle–Dossal), and needs neither `t 0 = 1` nor `y 0 = x 0`;
  FISTA's Lyapunov lemmas moved to `Algorithms.lean`, from which `fista_rate` follows; `fista_rate_of_linear` for every
  `a ≥ 2` (the old statement is `fista_rate_of_linear_two`); Salzo's lemma and weak ⇒ norm convergence in finite
  dimension in `WeakConvergence.lean`, Opial's lemma derived from Salzo's; the Milnor steps shared between
  `Brouwer.lean` and `HairyBall.lean` (no copies); Kakutani in normed spaces as a corollary of
  Kakutani–Fan–Glicksberg, the second proof removed, `Kakutani.lean` renamed `Hemicontinuity.lean`; the
  Bohnenblust–Karlin attribution; "even-dimensional sphere"; Tychonoff as the single-valued case of KFG only in T1
  spaces; the hairy ball corollary `g x = c x`; an unverified lemma number (Boţ–Chenchene–Csetnek–Hulett) dropped.
  Moved to `Basic.lean`: `ConvexFun.convex_setOf_le_coe`, `ConvexFun.eq_bot_of_lowerSemicontinuous` and its two
  companions, `isMinOn_const_mul_iff`, `IsProper.isMinOn_coe_add_iff`. Open: Himmelberg's form of KFG.

- 2026-11-30, review of M10 (Kantorovich, cubic regularization, interval Newton) and Himmelberg (commits up to
  `91b1798`). No wrong or vacuous statement; Kantorovich's radius, majorants, uniqueness region and error bounds, all
  Nesterov–Polyak constants (checked against the 2003 CORE preprint), the Krawczyk and interval Newton tests and
  Himmelberg's theorem without Hausdorff checked. Fixed: the cubic method needs the Lipschitz Hessian only on a set
  containing the level set, and a lower bound only along the iterates; `IsSlopeEnclosureAt`; the hull diameter lemma
  and the idealized scope of the interval Newton convergence theorem; Kantorovich's minimization corollary and local
  uniqueness; one Taylor bound shared by Kantorovich and the cubic method; "semilocal" instead of "conditions at `x₀`
  only"; the Traub–Woźniakowski citation; names (`intervalNewton_tendsto_diam`, `tendsto_newtonSeq_of_mem_closedBall`).
- 2026-11-30, review of branch and bound and Clarke in normed spaces (commit `cb9e08d`). No wrong statement and no
  vacuous hypotheses (the Lipschitz instance satisfies all of them). Fixed: Horst–Tuy's consistency depends on the run
  and needs no exhaustiveness (`IsConsistentRun`); no minimizer needed (convergence to the infimum, `IsGLB`); a
  sentence on deletion restricted to deletion by bound; best-first as a special case of bound-improving selection;
  the iteration bound sharpened by `2ⁿ`; the namespaces `BranchAndBound` and `Box`, `IsBranchAndBound` → `IsRun`,
  `mem_sel` → `point_mem`, Mathlib's `midpoint`; a pruned best-first run; Lipschitz optimization cited to [HT, Chapter
  XI], Piyavskii and Shubert as related work; Hahn–Banach lemma names (`exists_continuous_extension_of_le_sublinear`);
  dual chain rule for regular `-f` and convex `f`. Not done: convexity only near `x` in the convex Clarke cases.

- 2026-11-30, review of M11 (commit `019ff6e`: interval and ball arithmetic, the radii polynomial theorem, the
  examples). No wrong statement and no unsound definition. Fixed: interval branch and bound needs no condition on
  square roots (`isConsistent_intervalBound`, `exists_isMinOn_and_tendsto_interval`,
  `exists_incumbent_sub_intervalBound_le`, same names): the natural extension converges with a modulus `ω` for every
  expression defined on the box (`exists_length_intervalEval_le_modulus`, from `√b - √a ≤ √(b - a)`), so `e` is
  uniformly continuous there; `SqrtArgPos` is kept for the linear rate, with the counterexample `√x` on `[0, 1]` as a
  theorem; the radii polynomial theorem is credited as a norm form of [DLM2007, Theorem 2.1] (componentwise,
  Yamamoto-type, weighted sup norm, `J` invertible; radii polynomials in their Definitions 3.1–3.3 and Theorem 3.4), a
  special case in a weighted sup norm with strict inequality and a generalization on Banach spaces; the `inclusion`
  bridge now covers `+`, `-` (exact) and `*` (outward rounding) for intervals with endpoints in any ordered type
  (`ofInclusion`), not only `*` with real endpoints; `BallArithmeticExamples.lean` renamed
  `ComputerAssistedProofs.lean`, with an example that uses ball arithmetic; `existsUnique_eq_zero_of_kantorovich`
  needs only the center-Lipschitz bound and the derivative on the ball and returns the zero with convergence and
  uniqueness in one statement (`existsUnique_eq_zero_of_kantorovich_of_subset` is the corollary in the setting of
  `newton_kantorovich_affine`); `RadiiPolynomial.lean` over `RCLike 𝕜` (the Lipschitz forms with
  `IsScalarTower ℝ 𝕜 E`); Neumaier citations checked against the book (Theorem 1.4.1 for the fundamental theorem and
  isotonicity, Theorem 1.4.3 and Corollary 1.4.4 for single use, Theorem 2.1.1 and Corollary 2.1.2 for linear
  convergence, Theorem 2.3.3 and Corollary 2.3.4 for the mean value form) and Moore–Kearfott–Cloud Theorem 5.1 and
  Lemma 6.1; the mean value form with an enclosure of `f(c)`, Neumaier's a posteriori bound, and branch and bound with
  bounded derivative enclosures (`…_of_length_le`); `radiiPolynomial` as a definition, the `radiiPolynomialRoot`
  docstring for `a < 0`; `isRoundedEval_iff`; `exists_lipschitzOnWith_eval` with `K : ℝ≥0`; the `Ball` inverse's
  radius `0` when `‖c⁻¹‖ r ≥ 1` documented; a partial order on balls in normed groups; `Ball ℝ ≃o NonemptyInterval ℝ`;
  `ArithExpr` notation; `BranchAndBound.center` renamed `BranchAndBound.bisectionCenter`; `apply_eq_sum` from
  Mathlib's `LinearMap.pi_apply_eq_sum_univ`; `closedBall_eq_Icc_pi` moved to `Box.lean`; stale text and PR lists.
  New: the Krawczyk operator in interval arithmetic encloses `krawczyk` (`krawczyk_subset_box_intervalKrawczyk`) and
  gives the Krawczyk test (`existsUnique_eq_zero_of_intervalKrawczyk`). Open: slope enclosures from derivative
  expressions (see M11). Not changed:
  `exists_snd_meanValueForm_le` is not derived from the lower endpoint via `-f` (both now follow from the a
  posteriori bounds in two lines), and `exists_mul_eq_fst`/`_snd` are kept as API (endpoints of a product are
  products of points).
- 2026-11-30, review of M12 (commit `4744b1c`: global complexity, smoothing, S-FISTA, the lower bound for smooth
  problems), two reviewers. No wrong theorem; all constants recomputed (Theorem 2.1.7, (2.1.17), (2.1.19), the S-FISTA
  `μ`, `64/3`) and all citations checked against the extracts. Fixed in `GlobalComplexity.lean`: a false sentence in
  the module docstring (pigeonhole gives one far point, not more), the case `n ≥ 1` at `ε = L/2`, "the formula of
  Nesterov's bound" where his theorem assumes `ε < L/2`; the lower bounds assume accuracy only on globally Lipschitz
  `f` (stronger, same proofs), and `isLeast_pow_output_eq_query` asks for answers at test points only on the class;
  `hL` dropped where not needed; Novak's Proposition 1.3.6 (2) gives the non-strict value, the strict one needs
  attainment in addition; variants for answers in the cube (`isLeast_ite_pow_mem_Icc` and four more), as in
  Nesterov's (1.1.7); repair (b) is a gap only for answers that are not test points; the branch-and-bound comparison;
  `centerMethod` shared by the two `iff` theorems; `Method.history_zero`. Fixed in the smoothing files: S-FISTA's `Q`
  is bounded by the hypotheses (`diam_le_of_strongConvexOn`), Beck's Theorem 10.57 assumes bounded level sets, not a
  minimizer of the smoothed problem; the lower bound now assumes `L > 0`, gives the minimizer nearest to `x0` and the
  distance bound for every minimizer (the minimizers form an affine subspace for `n > 2k + 1`); an abstract S-FISTA
  for Beck's smooth approximations with Huber and Moreau-envelope instances; bounds for all `M ≥ N`;
  `gradient_nesterovSmoothing`, `proxGradStep_zero`, `acceleratedGradient_rate`, a variable step in
  `sub_mem_span_of_accelerated`; names (`truncCoord`, `truncDiff`, `exists_le_sub_of_mem_span`,
  `sfista_complexity_nonsmooth`); qualified names in the module docstrings, missing references. Not done:
  `Method` for general domains and oracle values, a named predicate for the success condition and `IsEmpty ι` for
  `Fintype.card ι = 0` (the explicit sets show what is claimed without unfolding a definition, and a published note
  cites these statements); `IsLeast` theorems for the class of globally Lipschitz functions (the docstrings say the
  value is the same; each is three lines from the lower bounds); renaming `grid_mem_Icc`.
- 2026-12-01, the pass on the external review of 2026-11-30 (Gemini, baseline `c99feb5`, M0–M10), commits
  `0f3fd79` to the commit of this entry. Done: all of its sections 1 (docstrings, weaker hypotheses), 2.1 (structure
  and API) and 3 (proofs). The two large refactors: `proxGradStep` takes the step `γ` (rates for `0 < γ`, `γ L ≤ 1`,
  `L = 0` allowed; FISTA with `L⁻¹`), and the Clarke files are split `ClarkeDeriv` → `ClarkeRegular` → `ClarkeBanach`
  → `Clarke`, with every Hilbert-space result derived from the normed-space one. Further: minimizers of `f + g` as
  `IsMinOn`; `IsAveraged`, `IsFirmlyNonexpansive` (`Averaged.lean`); the iterated linear rate for strongly convex
  `f`; KKT for `A x = b` without continuity and `normalCone_polyhedron` without completeness (`Polyhedral.lean`
  removed); Himmelberg with relative closedness; invertibility from coercivity in Kantorovich (Lax–Milgram); branch
  and bound without a bounded root (`ediam`); interval Newton with `2 β L` and the explicit rate; the cubic Newton
  rate with `(k + 5)²` (the review's `(k + 3)²` would have been weaker); conic Carathéodory. Two independent reviews of
  the pass (Claude) found no wrong theorem; fixed after them: consistency in branch and bound still used `diam`, so
  "no bounded root" was empty for the exhaustive theorems (a reviewer proved that an unbounded root forced `f` to be
  constant); the converse characterization of averaged maps and `IsAveraged.mono`; citations of [BC, Definition 4.1]
  for the equivalent form; `ista_exists_tendsto*` removed as duplicates of `forwardBackward_*`; about 190 module
  docstring names qualified; the Tychonoff remark; stale names in the paper. Not done: the sharper contraction factor
  `(1 - γ μ)²` and steps up to `2/(L + μ)` for strongly convex `f` (done in M13); the max rule `⊆` in normed spaces (weak-*
  compactness); `exists_kkt_of_isMinOn_of_convex` (abstract convex set) still assumes continuous `f₀`; `hL0` in the
  interval Newton theorems; the coverage items of section 2.2 (done as M13).
- 2026-12-01, first run of the `mathlib-sync` skill (`.claude/skills/mathlib-sync`): Mathlib `d747d52` → `5a27f5e`
  (90 commits, no repair needed; no tracked PR newly merged). A search of Mathlib for the 289 theorems whose statements
  use only Mathlib's notions (`tools/MathlibOnly.lean`) found 4 identical (`IntervalArith.mem_iff`, `le_iff`,
  `coe_eq_Icc`, `neg_mem_neg`, removed in favour of `NonemptyInterval.mem_def`, `le_def`, `coe_def`, `neg_mem_neg`)
  and a handful of shorter proofs from Mathlib (`abs_sub_le_length`, `apply_eq_sum`, `gradient_eq_zero_of_isMinOn`,
  `eq_of_isMaxOn_inner_sub`, `ae_ae_add_smul_notMem` from `MeasureTheory.ae_ae_add_linearMap_mem_iff`); the other
  theorems have no counterpart in Mathlib. Inside the library: `ArithExpr.intervalEval_mono` derived from
  `ArithExpr.IsRoundedEval.of_box_le`, the mean-value branch-and-bound theorems derived from their `_of_length_le`
  forms, the convexity and closedness proofs of `∂f x` and `∂_ε f x` shared (`convex_setOf_forall_coe_add_inner_le`,
  `isClosed_setOf_forall_coe_add_inner_le`), `ConvexFun.eq_bot_of_mem_interior` from
  `ConvexFun.apply_smul_add_smul_eq_bot`; 31804 → 31743 lines, no statement changed. Left: Schauder as a corollary of
  Schauder–Tychonoff (it would drop the classical normed proof, Granas–Dugundji (6.3.2)); subgradient rules as the
  case `ε = 0` (a change of definition, against the shape of Mathlib PR #45868).
- 2026-12-01, M13 reviews (commit `dcdffce`): the review of the calculus files, acted on in `a533be6`, and the
  reviews of the splitting files, acted on in `b302bc6`. This entry was written afterwards from the two commit
  messages; no verdict beyond the fixes below was recorded. Fixed after the calculus review: the gradient inequality
  from a directional derivative (PR #41494's name and shape for `ConvexOn.add_hasLineDerivAt_le`), first-order
  characterizations of strong convexity, locality of the subdifferential (the max rule without convexity of the
  inactive function), `InfimalConvolution.lean` with domain, convexity and indicators, the conjugate of `f + g ∘ A`
  with attainment ([BC, Theorem 15.27]), citations with item numbers, and lemmas moved to `Subgradient.lean`,
  `Gradient.lean`, `Prox.lean`, `MoreauEnvelope.lean` and `MonotoneOperator.lean`. Fixed after the splitting
  reviews: Svaiter credited for the shadow sequence of Douglas–Rachford, the sign slip of [BC, Corollary 26.6],
  [BC, Theorem 26.11 (i)–(iv)] and [BC, Corollary 28.3 (i)–(iv)] with the dual sequence, `B x k → B x⋆`
  ([BC, Theorem 26.14 (ii)]), `forwardBackwardStep`, the iterations in Krasnosel'skiĭ–Mann form, the relaxed proximal
  gradient method next to its unrelaxed sibling, and `_of_descent` names. The second commit also documented M13 in
  this file, the README file table and the `DESIGN.md` searches and names.
- 2026-12-01, review of the dyadic branch and bound (`IntervalBranchAndBound.lean` and its examples; uncommitted
  work). No unsound definition and no wrong statement; `#eval` counter-tests (a lower bound above the minimum, `p`
  outside the box, `U` below `e(p)`, an exclusion box containing a solution, an empty system, a strict bound below
  `1/e`) all returned `false`, and all numbers and box counts were recomputed. Fixed: box counts in the
  implementation notes, the upper bound of the camel example (`-1.03162`, a bound for the value at `p`, not the
  value), the share of the mean value form in the exponential example, the convergence references (the uniform
  convergence `exists_length_intervalEval_le` with its square-root condition, not only the best-first theorems), the
  exclusion conclusion (`∃ k, F k ≠ 0` instead of a function inequality), one parameter order (`ok` before
  `mvfWidth`), `isNarrow` moved to `DyadicInterval`, the name
  `lt_sub_one_mul_sub_two_mul_sub_three_mul_sub_four`, the camel expression bound once. Not changed (recorded above
  as not done): the continuity condition of `minimumTest` (documented), `_real` forms and defaults; the lower bound
  of the camel example stays `-1.035` (`-1.032` costs about `8` s and `1.5` GB more), and `meanValueEval` evaluates
  each derivative once in the `isSome` check and once in the sum, which the kernel cache shares.
- 2026-12-01, review of the open M11 items (interval differentiation, the `inclusion` bridge and dyadic evaluator,
  complex and matrix examples; commits `173f765`, `4155ac6`, `95be091`). No unsound statement; a counter-test campaign
  (`#eval` of `krawczykTest` on boxes without a zero, with two zeros, a continuum of zeros, a negative logarithm
  argument, `x₀` outside the box, `Y = 0`, low precision, a shifted 2-D box) returned `false` every time; all numerical
  values recomputed. Fixed: the claim that the interval Newton test needs nothing besides the computed inclusion (it
  still needs regularity and the exact Newton set); `intervalKrawczyk` takes an enclosure `Fx₀` of `f x₀`, so the
  dyadic test is an instance of the real-interval statement (`DyadicInterval.mem_krawczyk_of_mem_intervalKrawczyk`)
  and the Krawczyk argument is proved once; `[Nonempty ι]` dropped from the mean value form with computed derivatives;
  redundant bridge lemmas removed; names (`existsUnique_eq_exp_neg_krawczyk`, `existsUnique_mul_log_eq_one_krawczyk`,
  `DyadicInterval.isInside`); docstrings (`IsSmoothAt` sufficient, not necessary; Moore–Kearfott–Cloud cited). Not
  changed: `RatArithExpr` stays separate from `ArithExpr` (parametrizing `ArithExpr` by the constant type would touch
  every statement about it to save about 90 lines); `_real` keeps marking the form stated on `ℝ`.
- 2026-12-01, Hansen–Sengupta and branch-and-bound review (`HansenSengupta.lean`, commit `fdaeed9`;
  `IntervalBranchAndBound.lean`, commit `7e0c2ab`). No unsound statement. Findings and what was done: (1) the complex,
  eigenpair, matrix square root and one-variable bridges took `krawczykTest … = true` but used only its conclusion; they
  now take `RatArithExpr.HasUniqueZero F lo hi` (an `abbrev` for that conclusion) and serve every test
  (`existsUnique_eq_zero_complex_of_hasUniqueZero`, `existsUnique_eigenpair_of_hasUniqueZero`,
  `existsUnique_mul_self_eq_of_hasUniqueZero`, `existsUnique_eq_zero_real_of_hasUniqueZero`, replacing the
  `_of_krawczykTest` forms; `existsUnique_eq_zero_of_krawczykTest_real` kept and
  `existsUnique_eq_zero_of_hansenSenguptaTest_real` added as one-liners); (2) the dyadic sweep checked each side
  instead of intersecting, so it gave neither exclusion nor enclosure: the sweep now intersects
  (`DyadicInterval.inter`, on Mathlib's `Inclusion.Interval.inter`), `RatArithExpr.hansenSenguptaBox` gives exclusion
  (`exists_ne_zero_of_hansenSenguptaBox_eq_none`), enclosure (`mem_hansenSenguptaBox_of_eq_zero`,
  `hansenSenguptaEnclosureTest`, `mem_Icc_of_hansenSenguptaEnclosureTest`) and the existence test; the circle ∩
  hyperbola example also states the enclosure `[1.9246, 1.9391] × [0.5166, 0.5187]` (the review's
  `[1.9247, 1.9390]` rounded to nearest; the computed sides are `[1.924664, 1.939040] × [0.516605, 0.518672]`); the
  kernel time of the test went from about `0.05` to `0.09` s (the sweep no longer stops early), the enclosure test
  adds `0.07` s; (3) the hypothesis `hG : ∀ i, 0 ∉ G i i` is gone: a row with `0 ∈ Gᵢᵢ` keeps its side
  (`hansenSenguptaStep_of_zero_mem`), so inclusion and exclusion hold unconditionally, and the existence test proves
  that no row was skipped (`zero_notMem_of_hansenSengupta`); (4) the existence form with slopes at `x₀`, a zero in `X'`
  (`exists_eq_zero_of_hansenSengupta`, [Neumaier, Corollary 5.4.3 (iii)]), which also gives the zero of
  `existsUnique_eq_zero_of_hansenSengupta` in `X'`; (5) `hf : ContinuousOn f (box X)` dropped from
  `existsUnique_eq_zero_of_hansenSengupta`, `existsUnique_eq_zero_of_intervalKrawczyk` and also
  `existsUnique_eq_zero_of_intervalNewton_subset`, by `IsSlopeEnclosure.continuousOn` (a compact slope enclosure gives
  continuity; `isCompact_setOf_forall_mem`, `convex_setOf_forall_mem`, with `setOf_forall_mem_eq_matrixIcc` moved to
  `RadiiPolynomial.lean`); (6) `IntervalArith.inter` and its four lemmas replaced by the lattice `Interval ℝ` of
  Mathlib (`⊓`, `Interval.coe_inf`; `IntervalArith.mem_of_inf_eq_coe`, `exists_inf_eq_coe`,
  `mem_of_inf_eq_coe_of_lt`); the real operator is not computed, so the kernel is not affected; (7) the stale pointer
  to examples in `IntervalDyadic.lean` removed; (8) Moore–Kearfott–Cloud cited: the interval Gauss–Seidel iteration
  (7.10) is in Section 7.5 of the book, not 7.4 as the review said (checked against the book), and Theorem 8.4, with
  the note that it assumes an enclosure of the whole solution set, which the intersected sweep does not give; (9)
  `existsUnique_eq_zero_of_hansenSengupta` and `_pderiv` take `hx₀` before the enclosure `hb` of `Y f(x₀)`, as the
  Krawczyk forms; (10) `exists_ne_zero_of_exclusionTest` renamed `forall_exists_ne_zero_of_exclusionTest`. Left:
  Hansen–Sengupta pruning inside `allPieces` (the exclusion form fits as a predicate on dyadic boxes, see the module docstring,
  but a preconditioner per piece needs an approximate inverse computed in the kernel); extended division for
  `0 ∈ Gᵢᵢ`.
- 2026-12-01, complex roots and reification tactic review (`ComplexRoots.lean` and the `RadiiPolynomial.lean` changes,
  commit `2b34424`; `IntervalTactic.lean`, commit `aada715`, whose tactic part had an earlier review by the
  implementing agent's reviewer). No unsound statement. Fixed: (1) the Rump citation: [Rump, Section 13.4] is on
  simple and multiple eigenvalues and only remarks that Theorem 13.3 and Algorithm 13.4 imply a verification algorithm
  for simple roots of polynomials; the module now says so, credits complex discs to Sunaga (new entry `Sunaga1958`,
  RAAG Memoirs 2 (1958), checked against the 2009 reprint, DOI `10.1007/BF03186528`) and their use for polynomial
  zeros to Gargantini–Henrici, both as in [Rump, Section 5.1], and cites [Rump, Section 13.3] (Neumaier's criterion
  for `k` roots in a disc, Rump–Oishi) at the not-done item on clusters, here and in the module (`DESIGN.md` had no
  such wording); (2) `GaussRat.exists_roots_eq_of_rootsTest` also concludes
  `∀ i, (toPoly p).derivative.eval (x i) ≠ 0` (after the disc membership), and `exists_roots_quintic` states
  `∀ i, 5 * x i ^ 4 - 1 ≠ 0`, so its "all roots are simple" is proved; the other examples' docstrings claim nothing
  more than their statements; (3) `GaussRat.exists_eval_eq_zero_of_rootDiscTest_of_toPoly_eq` and
  `GaussRat.exists_roots_eq_of_rootsTest_of_toPoly_eq` take `hP : toPoly p = P` for the user's `P : ℂ[X]`; the three
  examples use them (statements unchanged apart from the quintic's new clause), with `hP` by
  `simp [GaussRat.toPoly_cons]; ring` and the clauses translated by `simp` instead of `linear_combination`; (4)
  `rootsTest` removes trailing zeros (`CoeffList.trim`, `CoeffList.ofCoeffList_trim`) before the length check, with
  `[-1, 0, 1, 0]` and `n = 2` as a kernel test; (5) `dyadic_bound` on an empty box (`b < a` in some coordinate) proves
  the goal vacuously (`IntervalTactic.false_of_mem_Icc_of_lt`) instead of reporting a counterexample outside the box,
  with tests; `dyadic_unique_zero` already reported such a box as degenerate (now tested); (6) `Z₂` is written with
  `normBound a ≥ ‖a‖` in the module and here; (7) `sqrt_le_add_div` by Mathlib's `two_mul_le_add_sq`. Left: the name
  `exists_eval_eq_zero_of_rootDiscTest` (with `IsRoot` the conclusion would mix `IsRoot` with `eval` in the derivative
  and need an extra `simp` step).
- 2026-12-01, M14 review: polar cones, recession, best approximation (`Polar.lean`, commit `6e4fe31`;
  `Recession.lean`, commit `3fdea8f`; `BestApproximation.lean`, commit `7250a77`). No wrong statement, definition
  or citation. Fixed: (1) the projection API is in one place: `prox_convexIndicator_eq_of_inner_le`,
  `Convex.prox_convexIndicator_eq_iff` (projection theorem), `Convex.prox_convexIndicator_mem`,
  `Convex.inner_sub_prox_convexIndicator_le`, `Convex.norm_prox_convexIndicator_sub_sq_add_le`,
  `Convex.isFirmlyNonexpansive_prox_convexIndicator`, `Convex.lipschitzWith_prox_convexIndicator`,
  `Convex.fixedPoints_prox_convexIndicator` moved from `BestApproximation.lean` to `Prox.lean` (same names), with
  the new `prox_convexIndicator_of_mem` and `Convex.isProxAt_prox_convexIndicator`; `Brouwer.lean` and
  `TsengPeacemanRachford.lean` use them (the latter no longer imports `BestApproximation.lean`);
  `prox_convexIndicator_pointedCone_eq` is an instance of `prox_convexIndicator_eq_of_inner_le`, and Moreau's cone
  decomposition `prox_convexIndicator_add_prox_convexIndicator_polarCone` follows from
  `ConvexFun.prox_add_prox_fenchelConjugate` and `fenchelConjugate_convexIndicator_pointedCone`; (2) the cone
  lemmas no longer hold generic names: `prox_convexIndicator_eq_iff (K : ProperCone ℝ H)` →
  `prox_convexIndicator_properCone_eq_iff`; `prox_convexIndicator_mem (K)` and `isProxAt_prox_convexIndicator (K)`
  dropped, being instances of `Convex.prox_convexIndicator_mem` and `Convex.isProxAt_prox_convexIndicator`;
  (3) superfluous hypotheses: `ConvexFun.recessionFunction_nonneg` → `IsProper.recessionFunction_nonneg` (proper
  and bounded below, by iterating `f (x + d) ≤ f x + η`), `ConvexFun.recessionFunction_pos_of_isBounded_setOf_le`
  → `IsProper.recessionFunction_pos_of_isBounded_setOf_le` and `ConvexFun.recessionFunction_pos_of_isBounded` →
  `IsProper.recessionFunction_pos_of_isBounded` (proper only), so the backward direction of
  `ConvexFun.recessionFunction_pos_iff` is one line; `ConvexFun.exists_isMinOn_of_isBounded` →
  `ConvexFun.exists_isMinOn_of_isBounded_setOf_le`, `exists_isMinOn_of_isCompact_setOf_le` →
  `LowerSemicontinuous.exists_isMinOn_of_isCompact_setOf_le` (in our namespace); (4) the instance
  `hasOrthogonalProjection_inf` gives `U ⊓ V` an orthogonal projection in a complete space, so `vonNeumann_tendsto`
  and `vonNeumann_tendsto_pow` need only `[CompleteSpace H]` and the instances for `U` and `V`, and
  `vonNeumann_tendsto_prox` takes `IsClosed (U : Set H)`, `IsClosed (V : Set H)` and no instances (checked with a
  scratch `example`); (5) [BC, Proposition 4.21] in its `limsup` form,
  `tendsto_prox_convexIndicator_of_limsup_norm_sub_le` (`‖x k - z‖ ≤ ‖P_C z - z‖ + ε` eventually for every
  `ε > 0`; the `limsup` in `ℝ` is not used because it is junk for unbounded sequences), with
  `tendsto_prox_convexIndicator_of_norm_sub_le` (bound for every `k`, used by Haugazeau) as a corollary;
  (6) docstrings: `frequently_mul_sum_lt_of_summable_sq` needs no sign of `ρ`, `liminf = 0` for `ρ ≥ 0`;
  `haugazeauQ` in the undefined case returns `y` (`haugazeauQ (0 : ℝ) 1 0 = 1`); (7) duplication: the identity
  `‖q - y‖² + ‖q - x‖² ≤ ‖x - y‖² ↔ ⟪y - q, x - q⟫ ≤ 0` is one lemma,
  `norm_sub_sq_add_norm_sub_sq_le_iff_inner_le` (`Prox.lean`), used for firmly quasinonexpansive maps, the
  half-spaces `H(x, y)` and projections; the private `inner_sq_le_norm_sq_mul` replaced by Mathlib's
  `real_inner_mul_inner_self_le`; `tendsto_toWeakSpace_of_tendsto_sub` moved to `WeakConvergence.lean`; the private copies of `tendsto_inner_zero_of_norm_le` and `isBounded_insert_range` in
  `Splitting.lean` and `TsengPeacemanRachford.lean` are one public pair in `Splitting.lean`,
  `tendsto_inner_zero_of_norm_le` and `isBounded_insert_range_of_norm_sub_le`; (8) finite dimension is
  `[ProperSpace E]` in `Convex.isBounded_iff_recessionCone_subset`, the existence results of `Recession.lean`,
  `alternatingProjections_exists_tendsto` and `tendsto_of_tendsto_toWeakSpace`, as in `Fejer.lean` (convention in
  `DESIGN.md`, section 5); (9) the sign-flip bridges `polarCone_eq_innerDual_neg`, `coe_polarCone_eq_neg_innerDual`
  and `polarCone_polarCone_eq_innerDual_innerDual` are one line each from `toPointedCone_polarCone`;
  `ConvexFun.recessionFunction_smul` holds for `c ≥ 0`; (10) `DESIGN.md` notes that `Convex.foo` lemmas are called
  as `Convex.foo hC …` inside the library. Left: the other files that state `[FiniteDimensional ℝ H]` (Splitting,
  iterate convergence, FISTA, …) keep it until they are next touched; `isProxAt_convexIndicator_pointedCone_iff`
  and `prox_convexIndicator_eq_and_eq_of_add` stay as cone-specific characterizations.
- 2026-12-01, M14 review: sums of monotone operators, uniform convexity (`MonotoneSum.lean`, commit `d5b5a46`;
  `UniformConvexity.lean` and the `section UniformlyMonotone` of `Splitting.lean`, commit `8463dcc`). No wrong
  statement and no wrong citation. Fixed: (1) duplicated arguments: `IsModulus`, `UniformConvexFun`,
  `StrongConvexFun`, their bridges to Mathlib and the new
  `UniformConvexFun.existsUnique_isMinOn_of_coe_le` (proper, lsc, bounded below, uniformly convex ⇒ exactly one
  minimizer) moved to the new `UniformConvexFun.lean`, upstream of `Prox.lean`; the existence of proximal points
  (`Prox.lean`) and `UniformConvexFun.existsUnique_isMinOn` are derived from it, with the new
  `ConvexFun.strongConvexFun_add_norm_sub_sq` (`ConvexFun.strongConvexFun_add` is its case `z = 0`) and the public
  `mul_norm_sq_add_mul_norm_sq`, `ereal_sub_coe_le_coe_iff`, `ereal_add_coe_le_coe_iff` (were private);
  `Smoothing.lean` imports `UniformConvexity.lean` and derives `inner_sub_add_le_of_isMaxOn`,
  `eq_of_isMaxOn_inner_sub`, `exists_isMaxOn_inner_sub`, `mul_norm_sub_le_of_isMaxOn`, `conjugateOn_le_of_isMaxOn`
  and `hasGradientAt_conjugateOn` (statements unchanged) from the results on `f = Φ + ι_Q` through the new
  `hasSubgradientAt_coe_add_convexIndicator_iff` and `strongConvexFun_coe_add_convexIndicator_iff`; the private
  `add_le_of_isMinOn` and `strongConvexOn_sub_inner` are gone. For this `StrongConvexFun.hasGradientAt_fenchelConjugate`
  no longer assumes lower semicontinuity or properness (differentiability at every `u ∈ ∂f x`), from the new
  descent inequality `StrongConvexFun.fenchelConjugate_le_add`; (2) `IsModulus` has the field `map_zero : φ 0 = 0`
  (as in [BC]; before, `φ 0 > 0` was allowed and made `UniformConvexFun φ f` exclude finite values), with
  `IsModulus.const_mul`, and `IsModulus.nonneg` holds on `[0, ∞)`; the docstrings no longer say that `φ 0` plays
  no role; (3) API: `isStronglyMonotone_singleton_iff`, `isUniformlyMonotoneOn_singleton_iff`,
  `IsStronglyMonotone.mul_norm_sub_le` (no sign of `β`; `IsStronglyMonotone.norm_sub_le` follows),
  `StrongConvexOn.isUniformlyMonotoneOn_gradient`, `StrongConvexOn.isStronglyMonotone_gradient`,
  `StrongConvexOn.isUniformlyMonotoneOnBounded_gradient`;
  `UniformConvexFun.isUniformlyMonotoneOn_subdifferential_of_add_convexIndicator` (`f + ι_C` uniformly convex ⇒
  `∂f` uniformly monotone on `C` with `2 φ`) and `isUniformlyMonotoneOnBounded_subdifferential_of_forall_closedBall`;
  argument order with the constant first: `IsStronglyMonotone T β` → `IsStronglyMonotone β T`,
  `IsUniformlyMonotoneOn T C φ` → `IsUniformlyMonotoneOn C φ T` (all users updated), and the rule in `DESIGN.md`,
  section 5; (4) [BC, Corollary 25.27 (ii)] as `IsMaximalMonotone.iUnion_add_eq_univ_of_subset` (with (i) through a
  private common step); (5) the docstring of `IsMaximalMonotone.closure_range_subdifferential_add` no longer
  claims `∂(f + g) = ∂f + ∂g` as a conclusion; (6) `isMaximalMonotone_normalCone` and `setOf_normalCone_nonempty`
  moved to `MonotoneOperator.lean` (same names); `IsMaximalMonotone.eq_of_le` by Mathlib's `Maximal.eq_of_ge`;
  `quasiconvexOn_iSup` for any convex set and values in a complete lattice, `QuasiconvexOn.min_const` for any set
  and values in a linear order (the old forms are the case `univ`, `EReal`); (7) the Mathlib PR search, the
  convenient sum rule [BC, Corollary 16.48 (ii)] and the missing primal–dual prerequisites (product operator,
  `A + L* B L`) recorded under M14. Left: `exists_pos_add_smul_mem_of_mem_interior` keeps its direct proof (the
  route through `absorbent_nhds_zero` needs a translation and a sign choice in `cobounded ℝ`, not shorter);
  uniform convexity on nonconvex sets ([BC, (10.3)]) is not covered.
- 2026-12-02, M14 review: Tseng, Peaceman–Rachford, primal–dual, ADMM (`TsengPeacemanRachford.lean`,
  `PrimalDual.lean`, `ADMM.lean` and the metric Opial lemma of `WeakConvergence.lean`, commit `c855e97`; two
  independent reviewers). No wrong statement. Fixed: (1) ADMM no longer assumes the solvability of the subproblems
  (`hfsol`, `hgsol`) nor properness: the Douglas–Rachford method runs on `∂φ_g`, `∂φ_f` for the new
  `admmDualTerm f A c y = f* (-A† y) + ⟪c, y⟫`, which contain the dual operators
  (`admmDualOp_subset_subdifferential`) and are maximal monotone once a Kuhn–Tucker point exists
  (`IsProper.isMaximalMonotone_subdifferential_admmDualTerm`, `admmDualTerm_lt_top`); the resolvents computed by ADMM
  are those of `ρ ∂φ` because resolvents of monotone operators are unique (`admm_douglasRachfordStep_subdifferential`,
  with `admm_douglasRachfordStep` through a private common lemma); the limit `y'` is a Lagrange multiplier of the
  given primal pair (`hasSubgradientAt_and_hasSubgradientAt_of_mem_subdifferential_admmDualTerm`, zero gap and
  Fenchel–Young). `ConvexFun.isMaximalMonotone_admmDualOp` stays, its hypothesis described as weaker than [Beck,
  Assumption 15.2 (D)] with `G = 0`, with `IsMaximalMonotone.admmDualOp_eq_subdifferential`; (2) stronger
  conclusion: `admm_exists_tendsto_toWeakSpace` and `admm_exists_tendsto` now give `-A† y' ∈ ∂f x⋆`,
  `-B† y' ∈ ∂g z⋆` for the given Kuhn–Tucker pair and `A x k ⇀ u`, `c - B z k ⇀ u` with `u ∈ ∂φ_g y'`,
  `-u ∈ ∂φ_f y'` (the dual sequence of [BC, Theorem 26.11 (iv)]); the Kuhn–Tucker point `(x'', z'', y')` with
  `A x k ⇀ A x''`, `B z k ⇀ B z''` asked for holds only with solvable subproblems
  (`admm_exists_tendsto_toWeakSpace_of_solvable`, `admm_exists_tendsto_of_solvable`); without them it fails even in
  finite dimension for lsc `f`, `g` (counterexample in the module docstring of `ADMM.lean`: `B (dom g)` not closed);
  (3) citations: the dual identification is credited to [Gabay1983] and [EcksteinBertsekas1992], cf.
  [BC, Exercise 26.7] for a primal form; ADMM to [GlowinskiMarrocco1975] (new bib entry, Crossref-checked) and
  [GabayMercier1976]; "`B = -id` always solvable" now says lsc `g`; (4) properness dropped where the Kuhn–Tucker point
  or `0 ∈ ∂f x + ∂g x` implies it (`HasSubgradientAt.isProper`, new
  `isProper_and_isProper_of_zero_mem_subdifferential_add`): `admm_exists_tendsto(_toWeakSpace)`, `chambollePock_exists_tendsto(_toWeakSpace)`, `douglasRachford_tendsto_sub`,
  `douglasRachford_exists_tendsto(_toWeakSpace)`, `douglasRachford_tendsto_of_uniformlyMonotone`,
  `peacemanRachford_tendsto_of_uniformlyMonotone(_right)`; the convention is in `DESIGN.md`, section 5 (Tseng for
  `f + g` keeps `hgp`: a minimizer does not make `g` proper); (5) names: `isMinOn_add_of_kkt` →
  `isMinOn_add_of_eq_of_kkt`, `ConvexFun.exists_isMinOn_add_norm_neg_id_add_sq` →
  `ConvexFun.exists_isMinOn_add_norm_sq_neg_id`, the dual function is the new definition `admmDual`
  (`isMaxOn_admmDual_of_kkt` is stated with it); (6) `admm_exists_tendsto` takes `[ProperSpace K]`; (7) [BC, Theorem
  19.1] (ii) ⇒ (i) for `isMinOn_add_comp_and_isMaxOn_of_hasSubgradientAt`; (8) self-adjointness is Mathlib's
  `(P : E →ₗ[ℝ] E).IsSymmetric`, `inner_chambollePockMetric_comm` → `isSymmetric_chambollePockMetric`; (9)
  `tendsto_toWeakSpace_fst`, `tendsto_toWeakSpace_snd` removed, replaced by `tendsto_toWeakSpace_map` (Mathlib's
  `WeakSpace.map`, no completeness) in `WeakConvergence.lean`; (10) docstrings: `P` strongly positive if
  `τ σ ‖L‖² < 1`, the private eigenvalue lemma, the broken code span, the update order (their Algorithm 1 up to an index
  shift, the order of He–Yuan, [Condat2013], [Vu2013], new bib entries); (11) conclusion variables `x' y'` in the
  Chambolle–Pock theorems; (12) `[ProperSpace H] [ProperSpace K]` there; (13) new `chambollePockStep` and
  `IsMaximalMonotone.chambollePockStep_exists_tendsto_toWeakSpace` (the proof is now in the variables `z`), and the
  preconditioned proximal point method moved to `Minty.lean` (same names; `Minty.lean` imports
  `IterateConvergence.lean`); (14) the `_right` Peaceman–Rachford docstrings call them a variant of [BC, Proposition
  26.13] / [BC, Proposition 28.8] (in [BC] the uniformly monotone operator is applied first); (15) duplication: new
  `zero_mem_add_singleton_iff`, and `IsMaximalMonotone.inv_smul_sub_sub_mem_forwardBackwardStep` moved from
  `TsengPeacemanRachford.lean` to `Splitting.lean`, both used in Tseng and in the uniformly monotone forward–backward
  proof; (16) `exists_mem_tendsto_toWeakSpace_of_tendsto_inner_apply` →
  `exists_mem_tendsto_toWeakSpace_of_tendsto_inner_map`, with the [Salzo2025] attribution. Left: the optional
  generalization of `ConvexFun.hasSubgradientAt_of_isMinOn_add_norm_sq` to `f + h` with `h` differentiable (for
  linearized and proximal ADMM, not formalized yet); `douglasRachford_exists_tendsto` keeps
  `[FiniteDimensional ℝ H]` like the rest of `Splitting.lean`.
- 2026-12-02, M14 review: the open items of M13 (commit `b12e700`; `Continuity.lean`, `SumRule.lean`, `MaxRule.lean`,
  `ProxCalculus.lean`, `Yosida.lean`, `Splitting.lean`, `Conjugate.lean`; independent reviewer). No wrong statement.
  Fixed: (1) the Fenchel–Young computation of [BC, Theorem 19.1] was proved three times; now once:
  `hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq` (name kept) moved from `FenchelRockafellar.lean` to
  `Conjugate.lean` next to weak duality, `isMinOn_fenchelConjugate_add_comp_neg_of_hasSubgradientAt` is stated for a
  general `A` (`A† w ∈ ∂f x`, `-w ∈ ∂g (A x)` ⇒ `w` minimizes `f* (A† ·) + g* (-·)`, with the zero gap) and derived
  from it and `neg_fenchelConjugate_sub_le_add_comp`, and `isMinOn_add_comp_and_isMaxOn_of_hasSubgradientAt`
  (`PrimalDual.lean`) and the Douglas–Rachford dual solution (`Splitting.lean`, `A = id`) are derived from that;
  citation [BC, Theorem 19.1] (ii) ⇒ (i) instead of Proposition 19.20, with [BC]'s dual variable `v = -w`; Chapter 19
  in the references of `Conjugate.lean`. The `A = id` case now needs `[CompleteSpace H]` (the adjoint does), which
  its only use has; (2) `ConvexFun.exists_eventually_le_of_eventually_le` proved by Mathlib's
  `ConvexOn.continuousOn_tfae` (the reviewer's proof, shorter), cited as from the proof of [BC, Theorem 8.38]
  ((8.45)–(8.46)); (3) the docstring of `ConvexFun.continuousAt_of_lowerSemicontinuous` claimed `cont f = int dom f`
  but proved `⊆`; it now says so, and the equality is the new
  `ConvexFun.setOf_continuousAt_inter_effectiveDomain_eq_interior` (`⊆` holds for every `f`); (4)
  `ConvexFun.exists_eventually_le_of_lowerSemicontinuous` and `ConvexFun.continuousAt_of_lowerSemicontinuous` take
  `LowerSemicontinuousOn f (interior (effectiveDomain f))` instead of `LowerSemicontinuous f` (the sum rule
  `subdifferential_add_of_lowerSemicontinuous` keeps its hypothesis); (5) the private
  `AffineSubspace.add_starProjection_spec` and the local projection formula in
  `IsMaximalMonotone.douglasRachford_normalCone_tendsto_toWeakSpace` are replaced by Mathlib's
  `EuclideanGeometry.orthogonalProjection` through the new `prox_convexIndicator_affineSubspace` (`Prox.lean`); (6)
  the [BC, Corollary 28.3] docstring now points to `subdifferential_add_of_lowerSemicontinuous`
  (`dom f ∩ int dom g ≠ ∅`) for obtaining `0 ∈ ∂f x⋆ + ∂g x⋆` from a minimizer; new
  `ConvexFun.nonempty_subdifferential_of_lowerSemicontinuous` (`SubgradientExistence.lean`): `int dom f ⊆ dom ∂f`
  for lower semicontinuous convex `f` on a Hilbert space, cited as [BC, Proposition 16.27] (the inclusion is stated
  there; [BC, Corollary 16.49] refines it with `sri`). Left: `paper/paper.tex` (its max-rule theorem states the old,
  stronger hypothesis) is revised separately.
- 2026-12-02, M15 review: activations as proximity operators and Lipschitz certificates (`ProxActivation.lean`,
  `LipschitzCertificate.lean`, commit `125ed1c`). No wrong statement or definition; all theorem numbers checked.
  Fixed: the certificate theorems assumed every hypothesis for all `n ∈ ℕ` (now `k < n`, and only nonexpansiveness
  of the last activation; `networkLipschitzBound_congr`); a docstring claimed that `α = 0` means `R = id` (it means a
  translation, `isNormAveraged_zero_iff`); the norm form of averagedness is now the predicate `IsNormAveraged` with
  bridges to `IsAveraged`, the representation `(1 - α) id + α Q`, and the separable case [Combettes–Pesquet,
  Example 3.4] on `EuclideanSpace ℝ ι` and on `ι → ℝ` with the sup norm; API for later parts of M15: `layer`,
  `layeredNetworkFrom` with the splitting lemma, `IsProx` (prox without `0 ∈ argmin`), and `IsProx` and
  `IsProxActivation` in subgradient form, so that nothing needs completeness; activation lemmas for saturation,
  parametric ReLU and soft thresholding; arXiv numbering in the module docstrings and `eprint` fields; overclaims
  (only [Proposition 2.21 (i)–(iii)]; [BC, Theorem 18.15] (iii)/(vi) ⇒ (ix)); generalizations stated in
  docstrings; `Real.inner_apply`, `EReal.coe_finsetSum`, `lowerSemicontinuous_sum_of_bot_lt` moved to
  `FiniteSum.lean`; the example now proves `θ = ‖N‖²/2`. `Real.tanh_eq_two_mul_sigmoid_sub_one` stays public and is
  named in the module docstring as a Mathlib candidate. Left: deriving the sigmoid case from `tanh` (optional; both
  proofs are short).
- 2026-12-02, M15 review: monotone operator equilibrium networks (`EquilibriumNetwork.lean`, commit `c14b7ca`). No
  wrong statement; all citations checked. Fixed: the Peaceman–Rachford theorem followed [BC, (26.51)], not
  Winston–Kolter's (7) and Algorithm 2 (reflect in `T` first, output `J_{α T} u k`), so the convergence of their
  output was not proved; now the reflected resolvent of the affine `B` is shown to be a contraction, which gives a
  linear rate for `u k` and the outputs, with the formula `J_{α B} y = (I + α (I - W))⁻¹ (y + α c)` and the
  Algorithm 2 form for `prox_{α f}`; the correspondence of the variables is stated, the old theorem is renamed
  `peacemanRachfordStep_tendsto_of_isFixedPt_layer`. The derivative now covers parameters (`W θ`, `c θ`, with
  strong monotonicity near `θ₀`, by calmness); the vector–Jacobian identity is a lemma without derivatives;
  `(I - D W)⁻† g = g + W† v`; gradients in the bias, `U` and `W`; the norm bound of `(I - D W)⁻¹`; for the kinks
  item, convexity and closedness of the firmly nonexpansive linear maps, diagonal maps with entries in `[0, 1]` and
  the derivative of separable activations. Forward–backward for projections (`prox_{α ι_C} = P_C`, the damped
  iteration, the rewrite `x - α ((I - W) x - c) = (1 - α) x + α (W x + c)`); the boundary step size and the sign
  error in (7) are documented; `A` in the converse of [Proposition 1] is square; the `‖U‖ / m` bound is credited to
  Pabbaraju–Winston–Kolter (ICLR 2021; it is not on arXiv and the PDF could not be fetched, so it is cited
  without a theorem number); the Combettes–Pesquet docstrings state Condition 3.1 with index `0`, the
  generalizations and the lemma for [Proposition 3.6 (iii)]; renames
  (`HasFDerivAt.isFirmlyNonexpansive`, `IsFirmlyNonexpansive.isUnit_id_sub_comp`,
  `sub_mem_const_smul_of_resolvent_of_cone`); the strong monotonicity of `(I - W) · - c` is one lemma,
  `IsStronglyMonotone.add` and `add_left` are in `UniformConvexity.lean`, and the stability bound is derived from
  `IsStronglyMonotone.mul_norm_sub_le`; the pages of the NeurIPS entry are from the proceedings site;
  `IsFirmlyNonexpansive` points to its resolvent form.
- 2026-12-02, M15 review: backpropagation at kinks (`NonsmoothBackprop.lean`, commit `84f34b1`). No wrong Lean
  statement; the main theorem and all citation numbers checked. Found and fixed: (1) prior work: the a.e. theorem
  and its proof by induction with the level-set lemma are Berner–Elbrächter–Grohs–Jentzen 2019 [Theorem III.1,
  Section IV] (SampTA, arXiv:1905.04992); now cited in the module docstring, the main theorems, README and here, with
  what the file adds, and the Remark 11 sentence of Bolte–Pauwels reworded; the level-set lemma is called classical
  (Evans–Gariepy, as cited by Berner et al.); (2) a false claim that `∂_C σ` at the kinks always gives a conservative
  field (only for path-differentiable `σ`, Bolte–Pauwels [Corollary 2, Proposition 2]); (3) countability of the
  kinks is a limit of the proof, not of the mathematics (coarea / Ambrosio–Dal Maso), and Lee et al. Proposition 3
  shows that Lipschitz matters; (4) the a.e. theorems are now uniform in the choice (`ae_forall_…`, one exceptional
  set for all `σ'`), with the choice the derivative outside countable sets `K k i` and Lipschitz continuity only near
  them; `ae_backprop_eq` for all pairs of choices; (5) `jacobianProduct` separates the product from the forward pass
  (a `linearNetwork`, with a norm bound), and the a.e. theorem is proved once in a parameter (`paramNetwork`,
  `paramBackprop`, `ae_forall_hasFDerivAt_paramNetwork`), covering weights, biases and input jointly; (7) the
  comparison with Lee et al. (no piecewise analyticity; theirs needs no Lipschitz and covers all variables); (8) the
  ReLU theorem cites Berner et al. instead of Bertoin et al., whose Theorem 1 concerns training problems with
  log-exp losses; (9) the counterexample is a variant of Bolte–Pauwels 2020, and only Clarke is cited for the sum
  rule; (10) the counterexample in the network with the loss `v ↦ v 0` and its Clarke gradient; (11)
  `hℓ` only at the outputs of the network, `locallyLipschitz_layeredNetwork`, the corollary for `deriv`; (12) the
  counterexample lives in the namespace `ReluSubReluNeg` with statements on `EuclideanSpace ℝ (Fin 1)`; (13)
  `separableActivation` moved to `ProxActivation.lean` and used there, in `LipschitzCertificate.lean` and
  `EquilibriumNetwork.lean`; `ConvexAnalysis.Matrix.toEuclideanCLM_diagonal_apply`, `HasFDerivAt.comp_of_eq_zero` and
  the chain rule at kinks moved to `EquilibriumNetwork.lean`, where `hasFDerivAt_euclideanSpace_apply` is now its case
  `G = id`; (14) the Clarke gradients of `relu x - relu (-x)` and `-relu (-x)` from the strict derivative and the
  surjective chain rule; (15) a docstring title, the arXiv eprint of Bolte–Pauwels 2021. Left: (6) the matrix form of
  the Jacobian product, for the interval bound propagation item; an explicit formula for the derivative in the
  weights (`paramBackprop` uses `fderiv` of the affine maps, which is exact); arbitrary locally Lipschitz activations.
- 2026-12-02, M15 review: conservative fields (`ConservativeField.lean`, commit `c7cf3bb`). No wrong statement; all
  citation numbers checked. Fixed: (1) the definitions add nonempty values, closed graph and local boundedness to
  [Definition 4] and to the circulation form of [Definition 1]; the docstrings now say so (the hypotheses of
  [Lemma 2]; without them `J ≡ ∅` is conservative), the reliance on [Remark 3 (d)] is dropped, and the reviewer's
  example is formalized (`spikeField`: closed graph, compact values, the chain rule for `0`, not locally bounded);
  `IsConservativeField` is strictly stronger than Definition 1, with the same path differentiable functions; (2) the
  parameter version for any conservative Jacobians of input and pre-activations (`paramJacobians`), the `C¹` case as
  a corollary, and the training corollary for `C¹` weights and biases; (3) the claims on [Theorem 8] and
  [Corollaries 5, 6] reworded (special case of Theorem 8 for layered networks; the a.e. statement is Theorem 1 with
  Theorem 8, without definability); (4) the loss form of [Corollary 6] with the a.e. gradient and the integral
  formula; (5) no `_root_` declarations; (6) Rademacher for locally Lipschitz maps once, in `AbsoluteContinuity.lean`
  (`LipschitzOnWith.ae_differentiableAt_of_mem_interior`, from which `measure_interior_inter_setOf_not_differentiableAt`
  and `LocallyLipschitz.ae_differentiableAt` follow); (7) Carathéodory with a fixed number of points once
  (`convexHull_eq_image_fin` in `MaxRule.lean`, used by `isCompact_convexHull` and the convex hull of a field); (8) the
  predicate `IsLocallyBoundedClosedGraph` with `image2`, `image`, `pi`, `comp_continuous`, `const`, used for the
  chain rule, sums, pairs, convex hulls, separable activations, the Riesz bridge and Clarke's generalized gradient;
  (9) field versions of `mono`, `isCompact`, `neg` through the predicate; (10) the chain rule on any interval
  (`ae_hasDerivAt_comp_uIcc` by `AbsolutelyContinuousOnInterval.comp_mul_add`), replacing the integer shifts in
  `ae_hasDerivAt_line`; the segments in `sub_eq_sub` and `eq_of_ae_hasFDerivAt_zero` use the shared
  `absolutelyContinuousOnInterval_add_smul` and `hasDerivAt_add_smul`; (11) the coordinatewise integral formula and
  the mean value inequality for maps; (12) long lines; (13) general lemmas moved (`AbsoluteContinuity.lean`,
  `Hemicontinuity.lean`, `ClarkeRegular.lean`, `Clarke.lean`, `EquilibriumNetwork.lean`); (14) docstrings say where
  statements are more general than cited (Lemma 6, Corollary 4, Theorem 1, Remark 3 (b), Remark 7); (15) linked
  citations in the module docstring; (16) Corollary 2 in the faithful form; (17) conjunctions split, finite
  dimension and the junk value of `deriv` explained, `isCompact` for proper spaces, the remark on `D(0) = {0}` for
  `|·|`. Left: nothing.
- 2026-12-02, M15 review: robustness certificates by interval bound propagation (`NetworkVerification.lean`, commit
  `cb72276`). No wrong, unsound or vacuous statement; the kernel times were confirmed. Fixed: (1)
  `NonsmoothBackprop.lean` points to `jacobianProduct_matrixWeight` instead of listing the matrix form as not done;
  (2) the M15 introduction names conservative fields and the IBP certificates, and why IBP is redone here (on
  `layeredNetwork`, checked by the kernel); (3) the comparison with TorchLean: it also proves IBP sound (its Section
  2.4) and has checkers of the same shape, which run as compiled code (runtime floats for VNN-COMP), here under
  `decide +kernel` on exact rationals; (4) the endpoint form is equivalent to the midpoint–radius form (6) of Gowal
  et al.; their ball is open, ours closed; the ICCV version (doi:10.1109/ICCV.2019.00494, pp. 4841–4850, checked at
  Crossref) in the bib entry; (5) the claimed equality of the matrix Lipschitz bound is now proved:
  `norm_mulVecLin_eq` (from Mathlib's `Matrix.linfty_opNorm_eq_opNorm` and `Matrix.linfty_opNorm_def`) replaces
  `norm_mulVecLin_le`, and `networkLipschitzBound_matrixWeightPi` is an equality without hypotheses; (6)
  `networkPi_ofLp` relates the two forms of the toy classifier, and `network_one_lt_zero_by_lipschitz` states the
  Lipschitz certificate for `network`; (7) the failing tests (IBP at `3/8`, Lipschitz at `2/11`) and the value `θ =
  33/4` are kernel-checked examples, and the docstring says that IBP is exact on this network (lower bound `3/2 - 4
  ε`); (8) the last layer may have any common strictly increasing activation; (9) the universe `Type` of the
  Lipschitz section is explained, the biases are `b` as in `layeredNetwork W b R`, and the `dyadic_bound` route is
  `network_one_lt_zero_by_dyadicBound`; (10) `RatArithExpr.max`, `RatArithExpr.min` moved to `IntervalDyadic.lean`
  and are called by the meta code, so the compiled run and the kernel term cannot diverge; the symbolic derivative
  fails at `s = t`; (11) the `erw` for sums over `Fin (width k)` stays, with a comment (rewriting `Finset.univ` by
  `rfl` does not change the type index of the sum); (12) the performance note says that the cost can grow like the
  product of the widths and that deeper networks need materialized vectors; (13) `matrixWeight` and
  `ofLp_matrixWeight_apply` moved to `NonsmoothBackprop.lean`, where `ReluSubReluNeg.weight` is now `matrixWeight` of
  `ReluSubReluNeg.weightMatrix`. Left: `hα` in the Lipschitz test is kept (implied by `hσ` except for empty layers);
  `lipschitzWith_relu` keeps its one-line proof from Mathlib (deriving it from `isProxActivation_relu` would add a
  dependency and no simplification). With this, M15 is complete.
- 2026-12-02, M15 review: results for the note on Bolte–Pauwels Definition 1 (`CirculationField.lean`,
  `ConservativeFieldCounterexamples.lean`, additions to `AbsoluteContinuity.lean`; uncommitted). No wrong statement or
  definition; `IsCirculationConservative` and `IsCirculationPotential` match [Definitions 1, 2], `not_theorem9` meets
  the hypotheses of [Section 6.1, Theorem 9] as printed; citations checked. Fixed: (1) "the class of potentials is the
  same" is now hedged in `ConservativeField.lean` (one direction is formal, the other needs Theorem 1 for fields
  that are not locally bounded); (2) the docstring of `IsCirculationPotential.locallyLipschitz` says that the bound
  `M` of [Remark 3 (d)] can be infinite (not that no bound in terms of `D` exists); (3) `not_theorem9` states that
  `f₁` is locally Lipschitz, and `not_locallyBounded_sgdField` backs the claim that the field is not locally bounded;
  (4) integrability along all curves is cited as implicit in [Remark 3 (a)] and as an extension of [Remark 1];
  (5) README: only the second sentence of [Remark 3 (e)] fails; (6) "step size" instead of "length"; (7) the
  Benaïm–Hofbauer–Sorin citation without a result number is dropped from the Lean docstrings, and the docstring of
  `IsCirculationPotential` says that it is meant for circulation-conservative `D`; (8) `comp_one_sub` moved to
  `AbsoluteContinuity.lean`; (9) `isCirculationConservative_sgdField` and `isCirculationPotential_sgdField` split;
  (10) `not_forall_locallyBounded` renamed `not_forall_locallyBounded_of_hasDerivAt_comp`; (11) `[ProperSpace E]`
  instead of `[FiniteDimensional ℝ E]`; (12) change-of-variable and clamping helpers private, `spikeField_zero` moved
  to `ConservativeField.lean`, one section for `ℝ²`; (13) redundant hypotheses dropped (`0 ≤ S`, nonemptiness of all
  values in `maxPairing_const`); (14) non-terminal `simp` replaced by `simp only`; (15) duplicated calls removed.
  Left: (16) factoring the affine reparametrization shared by `of_le`, `sub_eq_integral` and
  `IsConservativeMap.ae_hasDerivAt_comp_uIcc`, and a general-bounds form of `integral_mul_comp_mul_add` (a
  simplification only); Theorem 1 for closed-graph fields that are not locally bounded (the bad set is σ-compact, so
  the proof along lines should go through), which would formalize that potentials in the sense of Definition 2 are
  path differentiable.
- 2026-12-02, M16 review: Fréchet and limiting subdifferentials and nonconvex proximal points
  (`LimitingSubdifferential.lean`, commit `74ba939`). No wrong statement; the definitions match [RW, Definition 8.3]
  and the inclusion `∂_L f ⊆ ∂_C f` for every real valued `f` is correct for the library's `∂_C`. Fixed: (1) the
  implementation notes say that in infinite dimension the definition is the strong limiting subdifferential, inside
  Mordukhovich's weak* one; (2) strict differentiability cites [RW, Theorem 9.18]; (3) separable sums cite
  [RW, Proposition 10.5] and [BST, Proposition 2.1] and say that the library needs no hypothesis for `∂̂` and only
  lower semicontinuity at the point for `∂_L` (which cannot be dropped: the counterexample drops it for `g` alone);
  (4) the Clarke inclusion cites [RW, Theorems 9.61 and 8.49] instead of [Clarke], and docstring, README and this
  file say that for non-Lipschitz `f` the library's `∂_C` (the polar of `f°`) contains Clarke's set and can be
  larger; (5) docstrings state where results are more general than cited (sum rules, Fermat's rule, convex case,
  Hilbert space); (6) the module summary names the prox-boundedness hypothesis; (7) BST is cited by result
  (Definition 2.1, Remark 2.1, Propositions 2.1, 2.2) with the numbering of the authors' public version, noted in
  the module references and the bib entry; (8) for the KL item: `ofReal_le_infEDist_zero_limitingSubdifferential_iff`
  and `mem_limitingSubdifferential_of_tendsto_of_eq_coe`; (9) for PALM: the partial gradients on `WithLp 2 (H × K)`
  (`HasGradientAt.comp_toLp_fst`, `gradient_comp_toLp_fst` and the `snd` forms) and BST's Proposition 2.1 as
  `mem_limitingSubdifferential_prod_add_iff`, with the Fréchet form `hasFrechetSubgradientAt_prod_add_iff`; (10)
  `IsProxAt.hasFrechetSubgradientAt_const_mul` needs only `dom f ≠ ∅` and `f p > ⊥`; (11) for `f` Lipschitz near `x`
  in finite dimension `∂_L f x` is nonempty and compact with `‖u‖ ≤ K` (the bound in any space); (12) the existence
  and compactness theorems are `LowerSemicontinuous.exists_isProxAt`, `LowerSemicontinuous.isCompact_setOf_isProxAt`
  and their `_const_mul` forms, both existence forms with `∃`; (13) the left-out `∂_L` sum rule under strict
  differentiability cites [RW, Exercise 10.10]; (14) the private ray lemma is replaced by `tendsto_add_smul`, and
  the README is rewrapped. Left: no `dom ∂_L f` definition (optional; `{x | (∂_L f x).Nonempty}` serves until the KL
  item shows which form it needs).
- 2026-12-02, M16 review: the Kurdyka–Łojasiewicz property and the abstract convergence theorem
  (`KurdykaLojasiewicz.lean`, commit `a79783d`). No wrong statement; numbers and bibliographic data checked. Fixed:
  (1) `proximalPoint_tendsto_of_hasKLPropertyAt` no longer assumes `dom f ≠ ∅` and `f > ⊥` (both follow from KL at
  `z`, lower semicontinuity and the proximal steps; the `IsKLFunction` form keeps them, where they are needed); (2)
  public tools for package C: `antitone_of_descent`, `summable_norm_sub_sq_of_descent`, `tendsto_norm_sub_of_descent`,
  `tendsto_add_one_of_tendsto_norm_sub`, `LowerSemicontinuousAt.exists_tendsto_of_descent` (the common first part of
  the (H3) proofs), `Antitone.tendsto_of_tendsto_comp`; the duplicated blocks are gone, and (H3) for the proximal
  method needs only lower semicontinuity at `z` and `f z > ⊥`; (3) the instance `instProperSpaceWithLpProd`, since
  Mathlib does not infer `ProperSpace (WithLp p (H × K))`; (4) `isKLFunction_iff` (KL at critical points suffices)
  and `tendsto_apply_of_descent` (`f (x k) → f z`, [ABS, Lemma 2.6]); (5) the bounded form is cited as the abstract
  form of the argument of [BST, Theorem 3.1] and [ABS, Theorem 4.2]; (6) optlib's KL uses its limiting
  subdifferential, and its `KL_property_with_regularization` is named as not formalized; (7) the module summary says
  "for `x` near `x₀`"; (8) the README introduction is rewrapped; (9) the growth lemma is called elementary (no
  source with a checked number), and its docstring says that `p ≥ 1` is needed only for the exponent form; (10) a
  negative witness, the staircase `1 / ⌊1 / |x|⌋` without the KL property at `0`; (11)
  `proximalPoint_tendsto_apply` renamed `proximalPoint_tendsto_apply_of_tendsto`. Left: the optional bounded form
  with values bounded below instead of `f > ⊥` (the current form suffices for PALM), and the optional linear-`φ`
  version of the growth lemma for `0 < p < 1` (stated in the docstring, not formalized).
- 2026-12-02, M16 review: PALM and the nonconvex proximal gradient method (`PALM.lean`, commit `ac49380`). No wrong
  statement; citations and the optlib coverage checked. Fixed: (1) connectedness of the limit set needs vanishing
  steps, which need a lower bound or a cluster point: the docstrings and README no longer overclaim, and
  `palm_tendsto_norm_sub_of_mapClusterPt` (steps `→ 0` near a cluster point, through the new
  `lowerSemicontinuousAt_prod_add`) and `palm_isConnected_setOf_mapClusterPt` are added; (2) the proximal gradient
  method has the same limit-set results (`proxGrad_tendsto_norm_sub_of_mapClusterPt`,
  `proxGrad_isCriticalPoint_of_mapClusterPt`, `proxGrad_exists_eq_of_mapClusterPt`,
  `proxGrad_isConnected_setOf_mapClusterPt`); (3) the relation to `forwardBackward_tendsto_sub_of_bddBelow` is
  "complements", not "strengthens"; (4) `palm_tendsto_of_hasKLPropertyAt` and `proxGrad_tendsto_of_hasKLPropertyAt`
  no longer assume `dom f, dom g ≠ ∅` (it follows from KL at the point); (5) the docstrings say that `τ₀`, `γ₀` serve
  in the decrease lemmas only for positivity; (6) smooth witnesses (`(x - y)² / 2` with a line of critical points,
  PALM and gradient iterates converging to `(-1/3, -1/3)` and `(1/2, 1/2)`), adapted from the reviewer's sketch,
  besides the indicator witnesses; (7) `hasKLPropertyAt_of_eventually_eq_top` (KL at isolated points of the domain)
  moved to `KurdykaLojasiewicz.lean`; (8) the cluster-point lemmas moved to the new `ClusterPoints.lean`; (9) each
  result proved once: the linearized proximal inequality and `tendsto_apply_of_isProxAt` moved to
  `KurdykaLojasiewicz.lean`, with `IsProxAt.add_norm_sub_sq_div_le` and `proximalPoint_tendsto_apply_of_tendsto`
  derived from them (one private `EReal` cancellation lemma for both), criticality and constancy on cluster points
  as the abstract `isCriticalPoint_of_tendsto_of_descent` and `exists_forall_mapClusterPt_eq_of_descent` (used by
  `IsKLFunction.exists_tendsto_of_descent`, PALM and the proximal gradient method), Mathlib's
  `LipschitzWith.of_dist_le'` for the Lipschitz pattern; (10) hypothesis forms kept, with a note that each lemma takes
  its weakest form; (11) [BST, Remark 3.2 (i)] for every step and the uniform form `γ₁ L < 1` of BST's `t_k > L_h`
  cited; (12) the prefix `proxGrad_` recorded in `DESIGN.md`; (13) the existence theorems take prox-bounded `f`, `g`.
  Left: `proximalPoint_exists_tendsto_of_isKLFunction` stays a four-line instance of the abstract theorem instead of
  the case `f = 0` of `proxGrad_exists_tendsto_of_isKLFunction` (that would need completeness and the descent lemma
  of `Algorithms.lean` in `KurdykaLojasiewicz.lean`; its decrease and value-convergence steps are now shared);
  `proximalPoint_tendsto_apply_of_tendsto` now needs an inner product space (it was stated for normed groups), as it
  is derived from the linearized step; `WithLp.dist_toLp_fst` is stated for `(x, 0)`, so the block Lipschitz
  bounds keep the rewrite to `toLp 2 (x - x', 0)` with `norm_toLp_fst`; no bundled `Prop` structure for the PALM
  step rule (it would shorten the signatures only by the two step bounds).
- 2026-12-02, M16 review: first- and second-order conditions for nonlinear programs (`NonlinearProgramming.lean`,
  commit `4bbea80`). No wrong statement; NW numbers and the NW and Gauvin bib entries checked. Fixed: (1)
  `posTangentConeAt_subset_linearizedCone` needs no differentiability (the gradient of a nondifferentiable function
  is `0`), with `abadieCQAt_iff`; (2) strict differentiability only for the equality constraints under MFCQ/LICQ,
  differentiability for the active inequality constraints; (3) second order: active constraints twice
  differentiable and inactive ones continuous for the necessary conditions, only `f` and the `c i` with `λ i ≠ 0`
  for the sufficient ones (also in `hasFDerivAt_nlpLagrangian`, `differentiableAt_fderiv_nlpLagrangian`,
  `IsKKTPoint.fderiv_nlpLagrangian_eq_zero`); (4) `IsLocalMinOn.exists_isKKTPoint_of_linearizedCone_subset` for a
  local minimizer on any set, and `convex_linearizedCone`; (5) `mem_posTangentConeAt_iff_exists_seq_div` proves the
  agreement with NW's Definition 12.2; (6) `posTangentConeAt_setOf_eq_eq_ker` (Lyusternik); (7) the witness
  [NW, Example 12.9] with the indefinite Hessian and NW's misprint noted; (8) the Gauvin witness `x ≥ 0` twice; (9)
  the cusp of [NW, Section 12.6] (Abadie only) and `¬AbadieCQAt` for the degenerate example; (10) `mfcqAt_of_slater`
  and `IsKKTPoint.isMinOn_of_convex`; (11) `HasDerivWithinAt.mem_posTangentConeAt` renamed
  `mem_posTangentConeAt_of_hasDerivWithinAt_of_eventually`; (12) the docstring of `LICQAt.mfcqAt`; (13) the optlib
  line count dropped; (14) Abadie's condition is called by its standard name, without a citation; (15)
  `isClosed_setOf_isKKTPoint`, `MFCQAt.isCompact_setOf_isKKTPoint` and
  `IsLocalMinOn.nonempty_and_isCompact_setOf_isKKTPoint_of_mfcqAt`; (16) DESIGN.md and this file rewrapped; (17)
  `exists_hasDerivAt_eq_of_linearIndependent`, `eventually_forall_pos_of_notMem_activeSet`,
  `eventually_mem_feasibleSet`, `IsKKTPoint.inner_gradient_eq_sum`, `IsKKTPoint.mul_inner_nonneg`,
  `IsKKTPoint.mul_inner_eq_zero_of_mem_criticalCone` and `IsKKTPoint.mem_criticalCone_iff` factor out the repeated
  arguments; (18) `LinearCQAt.abadieCQAt` through Mathlib's `mem_posTangentConeAt_of_frequently_mem`, and
  `isClosed_tangentConeAt` for any scalars. Left: the optional `HasStrictDerivAt` form and hypothesis-first name of
  Lyusternik's theorem (the current name states the conclusion; no caller needs the other form), and the link of
  `IsKKTPoint.isMinOn_of_convex` to `isMinOn_of_kkt` as a proof (it is proved directly; the docstring names the
  relation).
- 2026-12-02, M16 review: ADMM with dual step `τ ρ` and convergence of the primal iterates (`ADMMStep.lean`, commit
  `ad19afd`). No wrong statement. Fixed: (1) optlib's setting described correctly (its `Admm_sub_Isunique` holds
  trivially; it assumes a minimizer and a given Kuhn–Tucker point); (2) the primal theorem and its case `τ = 1` also
  give the convergence of the values to `f x' + g z'` and that `y'` is a multiplier of the given `(x⋆, z⋆)`; (3) the
  primal theorems take finite-dimensional `H`, `G` and any Hilbert space `K` (was: finite-dimensional `K`): the
  multipliers stay in `y 0 + range A + range B + ℝ c`, and weak convergence in a finite-dimensional subspace is
  convergence in norm (new `tendsto_of_tendsto_toWeakSpace_of_forall_mem` in `WeakConvergence.lean`); (4) the weak
  theorem is attributed as cf. [FPST, Theorem B.1 (c), (B.14)], more general (no injectivity or positive definiteness)
  and with the values, which FPST do not state; (5) the bound stays `(1 + √5) / 2`, named as the golden ratio
  (Mathlib's `Real.goldenRatio`) in the docstrings, since the Mathlib import pulls in Fibonacci, linear recurrences,
  irrationality and `norm_num` prime extensions (build time not measured); (6) README wording; (7) `admmLyapunov`,
  `exists_admmLyapunov_constants` and `admmLyapunov_succ_add_le` are public, as the module docstring describes them;
  (8) the optimality conditions without the multiplier update, `admm_hasSubgradientAt_fst_of_isMinOn` and
  `admm_hasSubgradientAt_snd_of_isMinOn`, are public in `ADMM.lean`, and `admm_hasSubgradientAt_fst`/`_snd` are
  derived from them (the private duplicates removed); (9) the Lagrangian bounds `add_sub_inner_le_of_hasSubgradientAt`
  and `add_sub_inner_le_of_kkt` are public in `ADMM.lean` and give `isMinOn_add_of_eq_of_kkt`; the squeeze of the
  values is the new `tendsto_add_of_hasSubgradientAt_of_kkt`, used by `admm_exists_tendsto_toWeakSpace` and
  `admm_exists_tendsto_toWeakSpace_of_lt_goldenRatio`; the bound on `B z (k + 1) - B z⋆` comes once from the Lyapunov
  consequences; (10) a witness for `τ = 1` (`admm_exists_tendsto_of_injective`, the branch `τ ≤ 1`) with the iterates
  now defined for every `τ`, and `convexOn_sq_sub_div` from `sq_convex` by translation and scaling; (11) the reason
  for leaving out the convergence of `A x k`, `B z k` for `τ ≠ 1` (the counterexample of `ADMM.lean`, whose iterates
  are `τ`-ADMM iterates for every `τ`). Left: nothing.
- 2026-12-02, M16 review: variants of accelerated methods (`AcceleratedVariants.lean` and the generalization of
  `Algorithms.lean`, commit `20d0592`). No wrong statement, no regression (the old statements of `Algorithms.lean`
  are unchanged). Fixed: (1) `nesterovSecond_rate_of_descent` under the sufficient decrease condition, with no `L`,
  and `fista_rate_of_weights_of_descent`; `nesterovSecond_rate` and `fista_rate_of_weights` are derived from them;
  (2) Tseng citations: Proposition 2 is only the one-step inequality (22); the last-iterate bounds are (26) in the
  proofs of Corollaries 1 (a) and 2 (a), which themselves bound the best iterate against `ε`-minimizers; (3) optlib's
  Nesterov files work in Hilbert spaces with convex real-valued `h` and the proximal minimizer as hypothesis, so they
  are covered for lower semicontinuous `h` (automatic in finite dimension); (4) witnesses that do not collapse:
  backtracking with `β = 1/3`, where the step `1` is rejected (`backtrack_sqDecrease_one`), steps `1/4, 1/8, …`
  below `1 / L`, the three-sequence form with `L = 4`; (5) `nesterovSecond_rate_of_linear` renamed
  `nesterovSecond_rate_two_div`, `fista_rate_of_steps` renamed `fista_rate_of_weights`, and the old
  `fista_rate_of_linear*` names recorded as an exception in `DESIGN.md`; (6) `fista_weights_inv_iff` and
  `fista_momentum_inv_eq` are public; (7) Beck citations: Remark 10.17 for steps `≤ 1 / L`, Section 10.4.2 and
  Remark 10.22 for nonincreasing steps; (8) the docstrings say that Tseng needs `f` smooth only on `dom g`; (9) a
  line over 100 characters; (10) `threeSequence_rate_of_weights` for Tseng's general `θ` (`threeSequence_rate` is
  derived from it), and the private `mul_le_one_of_le_inv` replaced by Mathlib's `le_div_iff₀`. A second review by
  Gemini (Google), run alongside the Claude reviewer, found no mathematical error either; fixed from it: (A)
  `ista_rate_backtrack_of_trial` for any trial steps `σ k ≥ min τ (β / L)` (restarts, warm starts, growing steps),
  with `ista_rate_backtrack` derived from it; its claim that Beck's B2 restarts at `s` in every iteration was
  checked against the book and is not right (B2 starts at `L (k - 1)`, like B3; B1 of Section 10.3.3 restarts), and
  the docstrings now say so; (B) the rejection witness `backtrack_sqDecrease_one` is for `ι_[0,1]`, as used in the
  examples; (C) `fista_rate_backtrack` cites the proof of Theorem 10.34 with Remark 10.35. Left: the optional
  variant with the prox optimality condition as hypothesis instead of lower semicontinuity of `g` (the library's
  `ConvexFun`/`prox` setting assumes a proper lsc `g` throughout; noted in `ROADMAP.md`).
- 2026-12-02, M16 review: the smaller items (`SmoothConvex`, `UniformConvexity`, `Cocoercive`, `ProxCalculus`,
  `Algorithms`, `Subgradient`, `ProxActivation`, new `Lasso.lean`; commit `e9148af`), by a Claude reviewer, who
  checked every cited number against the books, and by Gemini (Google), whose claims were checked here before
  acting on them. Neither found a wrong statement or a regression. Fixed: (1) `‖∇f x‖² ≤ 2 L (f x - m)` without
  division (`norm_sq_le_two_mul_mul_sub_of_forall_le`, `_of_isMinOn`; at `L = 0` it gives `∇f x = 0`), the
  `/ (2 L)` forms kept as corollaries for `L > 0`; (2) the quasiconvex condition in Fréchet form on any real normed
  space (`QuasiconvexOn.apply_sub_nonpos_of_hasFDerivWithinAt`), the gradient forms derived from it; (3) the
  converses of (strict, strong) monotonicity and their iff forms, and `convexOn_div_two_mul_norm_sq_sub`, take
  gradients within `s` (Gemini; checked: only the mean value theorem along the segment is used, now the lemma
  `exists_mem_Ioo_sub_eq_inner_of_hasGradientWithinAt`); (4) Beck 8.25: `subgradientMethod_tendsto_inf'_of_tendsto_div`
  (the `_of_tendsto_zero` form derived from it), `tendsto_sum_atTop_of_tendsto_sum_sq_div` for steps not all `0`,
  `exists_subgradientMethod_lt_of_tendsto_div_of_pos` with Beck's hypotheses, and "the unconstrained case
  (`C = H`)" in the docstrings; (5) normalized steps: `t k ‖u k‖ = h k` only for `u k ≠ 0` (Gemini; checked: a
  vanishing subgradient makes `x k` a minimizer, so the bound holds there), and the result is called a variant of
  Nesterov's Theorem 3.2.2 (a bound on the subgradients along the iterates in place of the Lipschitz constant on
  `B(x⋆, R)`) in the docstrings, README and here; (6) `lipschitzOnWith_of_norm_le` needs one subgradient of norm
  `≤ K` at each point (Gemini's example `max 0 (2x)` on `(-∞, 0]` checked: it is constant there, with
  `∂f 0 = [0, 2]`), and the docstrings compare with Beck's setting and note that continuity at one point gives
  continuity everywhere ([BC, Theorem 8.38]); (7) `Lasso.lean`: `LinearMap.toContinuousLinearMap
  (Matrix.toEuclideanLin M)` for rectangular matrices (checked: `Matrix.toEuclideanCLM` is for square ones),
  `softThreshold` moved to `ProxActivation.lean` with `prox_const_mul_abs` and `isProxActivation_softThreshold`
  restated with it, the piecewise description qualified by `τ ≥ 0`, `norm_adjoint_sub_le` renamed
  `norm_adjoint_apply_sub_sub_le`, `ista_rate_lasso` notes that `A = 0` is allowed, and `fista_rate_lasso` takes any
  `L > 0` with `‖A‖² ≤ L` (no `A ≠ 0`); (8) Arrow–Enthoven cited with a Crossref-checked entry
  (`ArrowEnthoven1961`, without a theorem number, which was not checked), "in a Euclidean norm" for Beck 5.8
  (i) ⇔ (v), "closed unit ball" in `Subgradient.lean`; (9) witnesses: `l = -1/2`, `∂‖·‖ e₀ = {e₀}`, a fixed-length
  run of `|x|` from `10` that reaches `0` and takes the subgradient `0`, and LASSO with `μ = 1/2` (minimizers not
  `0`). Left: a witness for `_of_tendsto_div` with steps that do not tend to `0` (optional; the theorem is used with
  `t k → 0` and through `_of_tendsto_zero`), and dropping `0 ≤ L` from `convexOn_div_two_mul_norm_sq_sub_iff`
  (optional; for `L < 0` both sides are false unless `H` is trivial, which needs its own argument).
- 2026-12-02, M16 review: line search and quasi-Newton methods (`LineSearch.lean`, `QuasiNewton.lean`; commit
  `4b4b06e`), by a Claude reviewer, who checked every cited number against the book, and by Gemini (Google), whose
  claims were checked here before acting on them. Neither found a wrong statement. Fixed: (1) no hypothesis
  `f' (x k) ≠ 0` in the BFGS convergence theorems: after a zero gradient `p k = 0`, `s = y = 0` and `bfgsUpdate B 0 0 =
  B`, so the run is stationary (`bfgsUpdate_zero_zero`; `bfgs_isSymmetric_and_pos` without the hypothesis); (2)
  `bfgs_tendsto_of_lipschitzOn` (strong convexity and a Lipschitz gradient on the level set, `M = L² / m`, no
  Baillon–Haddad), from which `bfgs_tendsto_of_strongConvexOn` is derived; (3) the claim that the rate for `c₁ < 1/2`
  needs bounded level sets was false: `steepestDescent_armijo_mul_sub_le` and `steepestDescent_armijo_rate_of_le` give
  it for every `c₁ > 0` with the term `τ / c₁ (f (x 0) - f y)` (the reviews' sharper `τ (1 / c₁ - 2)` is not
  formalized); (4) [NW, Theorem 3.4] is cited for a nondegenerate minimizer, Theorem 3.3 for quadratics; (5)
  `det_bfgsUpdate` without surjectivity (for singular `B` both sides vanish, by a kernel vector combined with `s`);
  (6) `exists_strongWolfeConditions` with `c₁ ≤ c₂`, `dennisMore_of_isLittleO_sub` without `x k → x⋆` (now
  `tendsto_of_isLittleO_sub`), and `exists_Ioo_strongWolfeConditions` with continuity of the slope `t ↦ ⟪f' (x + t p),
  p⟫` only; (7) witnesses: Dennis–Moré on `ℝ²` with `B k = diag (1 + 2⁻ᵏ, 2)` (both directions used, `B k ↛ A`), and
  a two-dimensional BFGS run with exact line searches on `x₁² + 2 x₂²` (Claude's numbers checked, by hand and by a
  Lean `example` for `B 1`; it reaches `0` after two steps); (8) README (Dennis–Moré needs `A` bounded below), the
  docstring of the `ψ` step ((6.50) with (6.43) and Exercise 6.8, the per-step form of (6.51)), and the docstring of
  `exists_armijo_lt_and_inner_eq`; (9) `det_pos_of_isSymmetric` and the sharp `log_det_add_finrank_le_trace` (`ψ ≥
  dim E`), from which `log_det_le_trace` is derived; (10) `summable_norm_sq_of_armijoCondition` (Armijo steps
  bounded below, no differentiability), from which `steepestDescent_armijo_summable` and the constant-step
  `gradientDescent_summable_norm_sq` (`c₁ = 1 - γ L / 2`) are derived; `Cocoercive.lean` now imports
  `LineSearch.lean`; (11) uniqueness of the minimizer in `bfgs_tendsto`, and the docstring of
  `bfgsUpdate_apply_bfgsInvUpdate_apply` says that only the right-inverse direction is proved; (12)
  `HasGradientAt.hasDerivAt_apply_add_smul`, (6.8) in the docstring of `WolfeConditions.inner_sub_smul_pos`, no
  redundant variables in `bfgs_isSymmetric_and_pos`, `hc₁half`, and `ProperSpace E` for the convergence theorems and
  the injective Dennis–Moré form. Left: `gradientDescent_le_sub` keeps its own proof (it is the descent lemma, which
  `armijoCondition_neg_of_mul_le` also uses); the left-inverse direction `H⁺ (B⁺ z) = z` (optional).
- 2026-12-03, M16 review: stochastic gradient methods (`StochasticGradient.lean`; commit `c7395b5`), by a Claude
  reviewer, who checked every cited BCN number and NJLS (2.14)–(2.18) against the sources, and by Gemini (Google),
  whose claims were checked here before acting on them. Neither found a wrong statement; both confirmed that
  `α c μ ≤ 1` is needed in Theorem 4.6. Fixed: (1) the counterexample (`f = 0`, `g = 0`, `M > 0`, `M_G = 0`,
  `a c μ = 3`, `k = 2`) in the docstring of `integral_sub_le_of_polyakLojasiewicz_of_const`;
  `mul_mul_le_one_of_mul_mul_le` derives `a c μ ≤ 1` from `a L M_G ≤ μ`, `μ² ≤ M_G`, `c ≤ L`, `L > 0`;
  `le_of_strongConvexOn_of_lipschitz` gives `c ≤ L` on a nontrivial space, and the corollaries
  `integral_sub_le_of_strongConvexOn_of_const`, `integral_sub_le_div_of_strongConvexOn` state Theorems 4.6 and 4.7
  in BCN's form; (2) NJLS (2.8)–(2.10), `E ‖x k - x⋆‖² = O(1 / k)` for strongly convex `f` without smoothness
  (`integral_norm_sub_sq_le_div_of_strongConvexOn`; the induction needs `2 m α k ≤ 1`, assumed through `α 0`);
  (3) `ae_tendsto_of_strongConvexOn` uses `m ‖x - x⋆‖² ≤ ⟪u, x - x⋆⟫` with the full constant `m`
  (`mul_norm_sub_sq_le_inner_of_strongConvexOn`, quadratic growth at the minimizer with subgradient `0`); (4)
  unbiasedness only as the inequality `⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]` in the convex and almost sure
  theorems (Gemini; checked: the proofs use only this direction), and the implementation notes no longer say that
  this form admits scaled directions (only (4.7a) does); (5) `Measurable f` (Borel `H`) in place of `Continuous f`;
  no `0 ≤ M` in `summable_mul_integral_norm_sq` and its two corollaries (`max M 0`); subgradients, monotonicity,
  lower bounds and the Polyak–Łojasiewicz inequality only along the iterates and almost surely;
  `IsFiniteMeasure` in the almost sure section; `integrable_comp_and_integral_sub_le` takes its hypotheses at its
  `k` only; all moment and unbiasedness hypotheses of SGD in the form `∀ᵐ ω ∂P, … ≤ …` (the Robbins–Siegmund lemma
  keeps Mathlib's `≤ᵐ[P]`); (6) DESIGN (total second moments for the convex rates, why `L²` is part of
  `IsSGDSeq`), the Robbins–Siegmund bullet (`V k` integrable), the docstring of `le_add_pow_mul_of_le_mul_add`
  (only `q ≤ 1` is assumed; Gemini), the README row and its example count, the citation links and blank lines in
  `verify/NonVacuity.lean`; (7) witnesses for `integral_average_sub_le`, `ae_frequently_lt_of_hasSubgradientAt`,
  `tendsto_sum_mul_integral_norm_sq_div`, `integral_norm_sub_sq_le_div_of_strongConvexOn` and
  `integral_sub_le_of_strongConvexOn_of_const`; (8) names: `pl` spelled out as `polyakLojasiewicz`, the
  deterministic part of Robbins–Siegmund private, the field `stronglyMeasurable_dir_succ` and the derived
  `IsSGDSeq.stronglyMeasurable_dir`; (9) `abs_le_of_lipschitz_gradient` (with `L / 2`, from the descent lemma for `f`
  and `-f`, no `0 ≤ L`; Gemini), `continuous_of_lipschitz_gradient` and
  `two_mul_mul_sub_le_norm_sq_of_strongConvexOn` moved to `Algorithms.lean`, with the new
  `sub_le_inner_of_hasSubgradientAt` and `exists_le_div_of_two_mul_sum_mul_le`, which `exists_subgradientMethod_le`
  and `exists_integral_sub_le` now share. Left: almost sure convergence of the iterates to a random minimizer for
  convex `f` with several minimizers (not cheap; recorded under M16), and NJLS's (2.13) (a corollary of the
  distance bound).
- 2026-12-03, second run of the `mathlib-sync` skill, on M15 and M16 (the files written since `7fa4b53`): Mathlib
  `5a27f5e` → `24cdd2a` (81 commits, toolchain `v4.37.0-rc1` unchanged, no repair needed; `docbuild` pins the same
  Mathlib). Tracked PRs: #46628 (cosine in the `inclusion` tactic) is merged; its `Inclusion.IntervalDyadicReal.cos`
  is not bridged, since `ArithExpr` has no trigonometric functions (adding `cos` and `sin` with their derivatives is
  a feature, left); #45891, #39168, #45868, #41494 and the others are still open and unchanged in shape. A search of
  Mathlib for the 146 new theorems whose statements use only Mathlib's notions (`tools/MathlibOnly.lean`, `exact?`
  and grep) found no identical statement; Mathlib's `Asymptotics.IsLittleO.sum_range` now proves
  `tendsto_sum_sq_div_sum_of_tendsto_zero`, and Mathlib's `le_geom` replaces seven geometric-rate inductions
  (Algorithms, Cocoercive, EquilibriumNetwork, QuasiNewton, `le_add_pow_mul_of_le_mul_add`). Proved once and derived
  elsewhere: `HasGradientAt.add`, `.neg`, `.sub`, the chain rule with the adjoint `hasGradientAt_comp_of_hasFDerivAt`
  (from `NonsmoothBackprop.lean`) and the derivative along a ray `HasGradientAt.hasDerivAt_apply_add_smul` (from
  `LineSearch.lean`), all now in `Gradient.lean`, which Mathlib lacks; they replace a private copy in
  `LimitingSubdifferential.lean` and inline proofs in Algorithms, Cocoercive, NonlinearProgramming, Smoothing and
  SmoothingComplexity; `add_inner_add_norm_sub_sq_div_le_of_forall_le` (gradient and descent inequality, any `L ≥ 0`)
  gives both `add_inner_add_norm_sub_sq_div_le_of_descent` and ProxActivation's `add_inner_add_norm_sub_sq_le`;
  `lowerSemicontinuous_comp_toWeakSpace_symm_of_convex_setOf_le` gives the convex and the quasiconvex weak lower
  semicontinuity; the KL proximal inequalities `IsProxAt.add_norm_sub_sq_div_le` and
  `IsProxAt.add_inner_add_norm_sq_le` follow from `isProxAt_const_mul_iff_forall` (a 28-line private cancellation
  lemma removed); `LowerSemicontinuous(At).add_ereal` (sums of lower semicontinuous `EReal` functions, no condition
  on the values) replaces ten inline `EReal.continuousAt_add` arguments; `IsProxAt.lt_top_of_const_mul` three
  copies in KL and PALM; `summable_of_mul_le_sub` and `tendsto_zero_of_summable_norm_sq` moved from Fejer to
  WeakConvergence and give `summable_norm_sub_sq_of_descent`; the KL core takes the step limit from
  `tendsto_norm_sub_of_descent` (a private copy removed); `tendsto_add_coe` and `coe_le_of_forall_sub_mul_le` are
  public in `Basic.lean` (two private copies removed); `inner_nonneg_of_norm_sq_le_mul_inner`, `coe_le_add_norm_sq`,
  `sub_le_inner_of_hasSubgradientAt` and `StrongConvexFun.isStronglyMonotone_subdifferential` replace re-derivations
  in Splitting, ProxCalculus, Algorithms, Cocoercive and StochasticGradient. Generalized (no statement weaker):
  `lowerSemicontinuous_sum_of_bot_lt` is now `lowerSemicontinuous_sum_ereal` without the hypothesis `⊥ < f i x`;
  `lowerSemicontinuous_sum_apply_euclideanSpace` and `lowerSemicontinuousAt_prod_add` without their `⊥`
  hypotheses; `continuous_of_lipschitz_gradient` without `0 ≤ L`. 70464 → 70330 lines. An independent review
  compared all changed public statements with the old ones and found none weaker; acted on: #46628 in
  `IntervalDerivative.lean`, the name `_of_convex_setOf_le`, `tendsto_add_coe` moved to `Basic.lean`, the main
  statements of WeakConvergence. Left: the derivative along a ray in `CubicNewton.lean` and `Kantorovich.lean`
  (they import only Mathlib); the limit `x + t • v → x` as `t ↓ 0`, proved in two lines at seven places; the norm
  expansion `‖a - t • u‖²`, redone by the same `rw` chain at about a dozen places (about one line each); the
  identical identities `norm_one_sub_smul_add_smul_sq` (Averaged) and `mul_norm_sq_add_mul_norm_sq`
  (UniformConvexFun), in files that do not import each other; the long ADMM, BFGS and KL proofs, which no Mathlib
  lemma shortens clearly.
- 2026-12-05, third run of the `mathlib-sync` skill, on M17 (the files written or changed since `c749639`): Mathlib
  `24cdd2a` → `07be4be` (58 commits), toolchain `v4.37.0-rc1` → `v4.37.0-rc2`, no repair needed; `docbuild` pins
  doc-gen4 `v4.37.0-rc2` and the same Mathlib. Tracked PRs: #45891 (positive tangent cone through curves) is merged as
  `HasDerivWithinAt.mem_posTangentConeAt`, with any base point `t₀` and the curve in the set only for `t ↓ t₀`, so it
  is the library's local form, which is removed (`mem_posTangentConeAt_of_hasDerivWithinAt_of_eventually`; the two
  tangent cone theorems of `NonlinearProgramming.lean` call Mathlib's `HasDerivAt.mem_posTangentConeAt`); #42647
  (polytopes, `IsPolytope` in abstract convex spaces, no extreme points or H-representations yet) is merged and noted
  in `BasicFeasible.lean` and `ConcaveMinimization.lean`; the other tracked PRs are open and unchanged in shape. A
  search of Mathlib for the 328 new theorems whose statements use only Mathlib's notions (`tools/MathlibOnly.lean`,
  `exact?` on each, 51 of them stopped by the heartbeat limit; grep) found one statement Mathlib has:
  `finiteDimensional_quotient_ker` (unused) is Mathlib's `Submodule.CoFG.ker` and is removed. A scan for theorems with
  identical statements (up to binder and universe names) found `isSymmetric_of_hasGradientAt` (`SQP.lean`) identical
  to `isSymmetric_of_hasFDerivAt_gradient` (`CubicNewton.lean`, imported by `SQP.lean`); the first is removed. Proved
  once: the interval matrix as a set of matrices, its compactness and convexity, are `IntervalArith.matrixBox` and its
  lemmas of `IntervalLinearSystems.lean` (any `m × n`), which `RadiiPolynomial.lean` now imports; the square copies
  `setOf_forall_mem_eq_matrixIcc`, `isCompact_setOf_forall_mem` and `convex_setOf_forall_mem` are removed; the
  gradient of the trust-region model, `hasGradientAt_quadraticModel`, follows from `hasGradientAt_quadratic` of
  `LineSearchRates.lean`. No statement changed. 114892 → 114812 lines. Left: `lipschitzWith_relu` has the statement of
  Mathlib's `MeasureTheory.Lp.lipschitzWith_pos_part`, a one-line lemma in the `Lp` files (importing them for the name
  is not worth it); `LipschitzWith.isClosed_fixedPoints` is a one-line wrapper of Mathlib's `isClosed_fixedPoints`,
  kept as the closed half of [BC, Corollary 4.24] next to `LipschitzWith.convex_fixedPoints`;
  `Matrix.PosSemidef.dotProduct_mulVec_self_nonneg` and `.mulVec_eq_zero_iff` are one-line real forms of Mathlib's
  lemmas with `star`; the exact Krasnosel'skiĭ–Mann theorems of `Fejer.lean` as the case `e = 0` of `QuasiFejer.lean`
  (decided in M17-F: they carry the rate and are imported by the splitting files); private helpers that restate a
  Mathlib lemma in one line (`EReal.coe_toReal` for `∃ r, f x = r`, affine maps as convex and concave functions). The
  M17 packages already derive their Newton, Dennis–Moré, quadratic-model and perturbation lemmas from the older files
  (`Kantorovich.lean`, `QuasiNewton.lean`, `LineSearchRates.lean`), so no larger merge was found. The
  unused-hypothesis scan (Batteries' `unusedArguments` linter over the whole library, rerun until clean) found 3
  theorems (two in the first run, one after the first fixes), all with unused instance arguments, all dropped:
  `strongRelativeInterior_submodule` and `core_eq_empty_and_strongRelativeInterior_eq` ([BC, Example 6.11 (ii)])
  without `[ContinuousAdd E] [ContinuousConstSMul ℝ E]`, `isCompact_matrixIcc` without `[Finite m] [Finite n]`
  (Tychonoff), and with it `isCompact_matrixBox`, which only passed them on. No definition and no named hypothesis was
  hit: Lean's own `linter.unusedVariables` already rejects unused named hypotheses under `--wfail`, so the Batteries
  linter adds only instance arguments; no binder of the library is named `_h…`. None is kept, and none is a hypothesis
  of a cited source, so `FINDINGS.md` gets no entry. The one-at-a-time removal pass was not done; a textual scan for
  hypotheses `0 < c` that the proof uses only as `0 ≤ c` or `c ≠ 0` lists candidates for it (66 theorems, for example
  `exists_moreSorensen_of_isMinOn`, `add_mem_lpTwoNormNbhd`, `IsKKTPoint.eventually_exists_le_add_sum`,
  `projectedSubgradient_best_le_of_const`, `dampedNewton_le_sub`). Review: the lead compared every changed public statement in the diff with the old one
  (dropped instance arguments only, removed names replaced at their call sites); none is weaker, and the build was
  rerun green.
- 2026-12-25, fourth run of the `mathlib-sync` skill, on M18 (the files written or changed since `d38c232`): Mathlib
  `07be4be` → `affbfc3` (496 commits), toolchain `v4.37.0-rc2` → `v4.38.0-rc2`; `docbuild` pins doc-gen4 `v4.38.0-rc2` and the same
  Mathlib; con-leche, lean4export and Tenet moved to revisions for Lean 4.38. Repairs: `Set.mem_insert` and
  `Set.mem_singleton` renamed to `_self`, the import `Analysis.Convex.Strong` split, three renamed implicit arguments,
  `ProperCone.positive` renamed to `nonneg`. `Lean.collectAxioms` no longer reads stored axioms of imported modules in
  Lean 4.38 and would walk through Mathlib once per declaration, so `verify/Axioms.lean` now walks once through all
  dependencies (checked with a canary: without `Quot.sound` in the allowed list it fails). Tracked PRs: #46311
  (inverse and division) and #45432 (`rpow`) of the `inclusion` tactic are merged: the library's dyadic inverse
  `DyadicInterval.inv` and `inv_mem` are replaced by Mathlib's `Inclusion.IntervalDyadicReal.inv` and `inv_mem`, the
  bridge is `IntervalArith.inv_le_of_ofInclusion`; `rpow`, sine, cosine and `π` are not bridged, as `ArithExpr` has no
  such functions. #39574 (`LipschitzSmoothWith`) was withdrawn by its author; #47157 (supporting hyperplane theorem)
  is new in the list of DESIGN.md. A search for the new theorems whose statements use only Mathlib's notions
  (`tools/MathlibOnly.lean`, `exact?`; about half of the printed statements do not parse back and were compared by
  reading and `grep` only) found one: `IntervalArith.update_le_update` is Mathlib's `update_le_update_iff` and is
  removed. A scan for identical statements found only the two proofs of one bound in `NetworkVerification.lean`, which
  are meant as a comparison. The unused-hypothesis scan found one instance argument, `[Finite ι]` of
  `closure_ofPred_forall_inner_lt`, which is dropped. No statement got weaker. 142751 → 142702 lines. Left:
  `concaveOn_generatingInf` as a case of `concaveOn_sInf_image` (a new import for four lines),
  `strongConvexOn_of_hessian` from the criterion of `AlphaBB.lean` (its proof is already short).
- 2026-12-26, fifth run of the `mathlib-sync` skill, on M19 (the files written or changed since `4620347`): Mathlib
  stays at `affbfc3`. Master was 16 commits ahead, without anything for this library, and all tracked PRs were open
  and unchanged in state. Replaced or proved once: `exists_isPiyavskiiRun` uses `exists_seq_of_forall_exists_of_congr`
  (moved to `BestValue.lean`); `linearizationCut_le` is a case of `linearizationCut_le_of_mem` (moved to
  `OuterApproximation.lean`, out of the namespace `CuttingPlaneModel`); one proof of the second-order Taylor bound,
  `abs_sub_sub_inner_sub_le`, with `abs_sub_sub_inner_le_of_lipschitz` as the case `A = 0` (both in
  `Algorithms.lean`); `MapClusterPt.neBot_inf_comap`, moved to `NonlinearProgramming.lean`, replaces three inline
  copies; `inner_sq_lt_one` uses Mathlib's `inner_lt_one_iff_real_of_norm_eq_one`. Moved to the file of their topic:
  `HasGradientAt.hasGradientWithinAt` (`Gradient.lean`) and `hasSubgradientAt_coe_add_convexIndicator_iff_forall`
  (`Subgradient.lean`). Weaker hypotheses: `abs_sub_sub_inner_sub_le` needs the gradient only within the set,
  `Convex.descent_lemma` and `abs_le_of_lipschitz_gradient` the Lipschitz condition only relative to one point. New:
  softmax as a proximity operator (`EntropicMirrorDescent.lean`; Combettes–Pesquet, Example 2.23). The new theorems
  whose statements use only Mathlib's notions were compared with Mathlib by reading, `grep` and, for the general ones,
  `exact?`: 18 statements, two of them stopped by the heartbeat limit; none is in Mathlib. The scan for identical
  statements found only the pair in `NetworkVerification.lean` that is meant as a comparison. The unused-hypothesis
  scan found one instance argument, `[BorelSpace E]` of `EllipsoidMethodCounterexample.exists_lt_sub`, which is
  dropped. The Lean lines over 100 characters are wrapped, and `verify/check_sources.sh` checks the length.
  `tools/mathlib_changes.sh` no longer stops when a section is empty. **ReasBook**: its default branch has only link
  pages; its version branches were searched for the topics of M19 by text search and by reading statements, without
  building them. The earlier records that it has nothing on Bregman distances and mirror descent, cutting planes and
  the ellipsoid method, exact penalties and the Maratos effect were wrong; they are corrected in M19 and in the module
  docstrings (for further such records see the review below). Nothing on filter methods, pattern search, the cosine
  measure or the local theory of the method of
  multipliers was found. No statement got weaker. 160479 → 160595 lines (the increase is the softmax section and the
  records of the search). Left: `concaveOn_generatingInf` as before; the Lipschitz condition of `descent_lemma`,
  `GoldsteinConditions.mul_inner_sq_div_le`, `IsUnsuccessfulPoll.norm_gradient_le` and `condGrad_add_le` relative to
  one point; the gradient within the set in `abs_sub_quadraticModel_le`; the interval matrix products in
  `HansenSengupta.lean`; the two forms of the KKT theorem for quadratic programs.
  **Review** (Claude, 2026-12-26): no statement got weaker and the Lean code needed no change; the errors were in the
  documentation. Acted on: every record on ReasBook was checked again with a local copy of all its branches (text search
  and reading of statements, no builds). Wrong were the records on the conditional gradient method, the stochastic
  subgradient method, quasi-Fejér sequences, the complexity of global optimization, self-concordance, the
  Browder–Göhde–Kirk theorem, projections onto several sets, basic feasible solutions, inexact Newton methods and the
  Brøndsted–Rockafellar theorem; many records of a `sorry` on `v4.30.0` now say that `book/optimization-lean432` has a
  proof, partly with changed hypotheses. `FINDINGS.md` says for the entries on books that ReasBook covers which form it
  states. Its counterexample to
  the printed bound of Nesterov, Theorem 4.2.3, answers a question that the entry called open. Also corrected: the
  docstring of `isProx_softmax_sub`, the scope of the line length check (now with `tools/`) and its description, the
  error handling in `tools/mathlib_changes.sh`, three rows of `README.md`. The variant in the module docstring of
  `KakutaniFanGlicksberg.lean` keeps its short name, since the full one does not fit into a line; doc-gen4 links short
  names within a module.
- 2026-12-26, sixth run of the `mathlib-sync` skill, on M21 (the files written or changed since `5e9eeb4`): Mathlib
  stays at `affbfc3`, whose pin is one day old. All twelve tracked PRs are open (#45868, #39168, #41494, #43429, #41501,
  #45720, #47157, #37951, #39393, #41477, #44928, #46264). **Mathlib**: of the new theorems whose statements use only
  Mathlib's notions, 23 general ones were tried with `exact?` (four stopped by the heartbeat limit); none is in Mathlib. A
  private lemma on the inner product of `ℝ` in `LegendreExamples.lean` was Mathlib's `Real.inner_apply` and is gone.
  **Proved once** instead of several times:
  - Fermat's rule for a convex plus a differentiable function, until now with four proofs: the core is
    `ConvexOn.le_add_of_isMinOn_add` (`Gradient.lean`; on a set in a real vector space, with a directional derivative).
    `le_add_of_isMinOn_coe_add` and `ConvexFun.hasSubgradientAt_neg_of_isMinOn_add` follow from it and moved to
    `Cocoercive.lean`; `hasSubgradientAt_neg_iff_isMinOn` and `isMinOn_add_iff_forall_le` use it.
  - Quadratic functions `x ↦ ½ xᵀ Q x + cᵀ x`: the expansion, the derivative and the convexity moved from
    `NonEuclideanGradient.lean` to `BregmanDistance.lean`; the weak duality identity and the KKT theorem for quadratic
    programs in `InteriorPointQP.lean` use them.
  - Proximal maps of `τ * (σ * ∑ |x i|)`: the new `prox_const_mul_mul_sum_abs` (`Lasso.lean`) replaces the private
    versions in the examples on dual methods and ADMM.
  - Jensen's inequality for `f : E → EReal` (`ConvexFun.apply_sum_smul_le`, `ConvexFun.apply_average_le`) moved from
    `ADMMErgodic.lean` to `Basic.lean`.

  The scan for identical statements found two pairs, both intended. The unused-hypothesis scan (2,389 theorems, and
  Batteries' linter for the instance arguments) found the finiteness assumptions of `diagCLM` and `edgeDiffCLM`, which are
  dropped. No statement got weaker and no public name disappeared. 178512 → 178408 lines (before the review). Left, because the
  statements differ: the recursions behind the rates (`mul_one_add_le_of_le_sub_mul_sq`, those of `NonEuclideanGradient.lean`,
  `le_two_mul_div_of_le_sub_mul_add`, `le_div_of_le_mul_add`), the lemmas on quadratic growth at a minimizer (each already a few
  lines from one subgradient inequality), the Lyapunov functions of the two ADMM proofs, and `prox_mul_sum_abs_entries`
  (matrices).
  Checks after the changes: build with `--wfail`, sources, axioms, `NonVacuity.lean`, examples, website and the
  docstring and unused-argument linters pass; the vacuity scan of the 15 changed modules has no hit.
  This run also counted what the library has of Beck's book, see "Beck, result by result" in the coverage section.
  An independent review compared the 8,260 public declarations before and after and confirmed all statements and
  signatures; its findings are on the count of Beck and on leftovers. Acted on: the classification of 3.13, 3.18, 3.19, 3.21,
  3.22, 3.25 and 6.56, a second search through the results counted as open, and the text of that section. New theorems:
  `ConvexFun.nonempty_subdifferential_of_mem_intrinsicInterior` (3.18, for lower semicontinuous functions) and the rest of
  10.29, the linear rate of the values with constant step (`ista_sub_le_pow_of_strongConvexOn`) and both rates with
  backtracking (`ista_rate_backtrack_of_strongConvexOn`), from the common `ista_rate_of_strongConvexOn_of_descent`. The limit
  of the slopes along a segment is proved once (`Convex.tendsto_slope_of_hasLineDerivWithinAt`, `Gradient.lean`), and
  `hasGradientAt_norm_sq_add_inner` moved to `ADMM.lean`, where it also serves the penalty term. Not done: 3.18 without
  lower semicontinuity, and the directional derivative of convex functions apart from Clarke's. The library now has 178521
  lines. All checks of the run were repeated and pass; the vacuity scan covers the nine changed modules.
- 2026-12-27, seventh run of the `mathlib-sync` skill, on M27 (the files written or changed since `bd39a42`): Mathlib
  stays at `affbfc3`. Master was 35 commits ahead, with nothing that we use or track. All twelve tracked PRs are open;
  #44900 (conic Carathéodory) is new in the table of `DESIGN.md`. **Mathlib**: of the new theorems whose statements use only
  Mathlib's notions, 18 general ones were tried with `exact?`: 17 were not found. For the closedness of the matrices of rank at
  most `r` the search stopped at the heartbeat limit; Mathlib has it for continuous linear maps
  (`isOpen_setOfPred_nat_le_rank`), and ours transfers it to matrices. Private lemmas and steps replaced by Mathlib's:
  `EReal.add_ne_top_iff_ne_top₂` (finite terms of a finite sum; also in `InfimalConvolution.lean`),
  `ContinuousLinearMap.orthogonal_range` with `Submodule.sub_starProjection_mem_orthogonal` (the normal equation in
  `SparseLeastSquares.lean`).
  **Proved once** instead of several times:
  - `‖T† v‖ ≤ ‖T‖ ‖v‖` is the new `norm_adjoint_apply_le` (`Gradient.lean`), used in eight other files.
  - Strong convexity at a midpoint for `h (A x) + P x` is the new `StrongConvexOn.mul_norm_sub_sq_le_of_midpoint`
    (`PolyhedralFunction.lean`), behind the existence of minimizers and the growth in `KLPolyhedral.lean`.
  - `exists_projectedGradient_seq` moved from `SemialgebraicDescent.lean` to `PALM.lean`;
    `exists_iterativeHardThresholding_seq` follows from it.
  - Proximal points of a multiple of an indicator go through `const_mul_convexIndicator` and
    `isProxAt_convexIndicator_iff`; the gradient of `h ∘ A` through `hasGradientAt_comp_of_hasFDerivAt`; the adjoint as a
    continuous linear map is built once in `BilinearLeastSquares.lean`.

  A docstring of `KurdykaLojasiewicz.lean` still called semialgebraic functions open; corrected. The scan for identical
  statements found two pairs, both intended. A script compared the statements of all public declarations before and after:
  none disappeared, the two named above are new, and only two changed: `IsSemialgebraicFun.matrix_elem` and
  `IsSemialgebraicFun.matrix_of` lose finiteness assumptions that Batteries' linter reported as unused. 190404 → 190378 lines. Left, because the
  statements differ: the recursions of `KLRates.lean` (a real exponent and nonnegative sequences) and those of
  `NonEuclideanGradient.lean`, `LineSearchRates.lean` and their neighbours (other constants, or no condition on the sign);
  the geometric ones already use Mathlib's `le_geom`. Also `StrongConvexOn.mul_norm_sub_sq_le_sub_of_isMinOn` (growth at a
  minimizer) and `exists_rightInverse_of_surjective` (Hilbert spaces; Mathlib has a finite-dimensional target, or a
  nonlinear right inverse between Banach spaces). Two short private lemmas also stay: `tendsto_of_forall_norm_sub_le_pow`
  (`SparseLeastSquares.lean`), a one-line proof through Mathlib, where `ConvergesRLinearly.tendsto` would need the import of
  `ConvergenceRates.lean`; and `isBigO_pow_of_le` (`KLRates.lean`), which gives `=O` for sequences nonnegative from `N` on, where
  `exists_forall_le_mul_pow_of_add` gives one constant for all `k`, without a sign, in a later file. The closedness of the matrices of
  bounded rank and of the sparse vectors is proved once each.
  The text comparison with the reference texts found in the changed files only titles, marked quotations and common
  technical phrases.
  **Polyhedral sets, for M20.** What is where: finitely generated cones (Carathéodory, closedness, Farkas) in
  `LinearProgramming.lean`; the nonhomogeneous Farkas lemma and the normal cone of a polyhedron in `PolyhedralDuality.lean`;
  extreme points, for algebraic functionals, in `PolyhedronVertices.lean` (since M20-E also in `Faces.lean`); `conv V + cone U` as
  `convexHull ℝ V + PointedCone.hull ℝ U` in `MinkowskiWeyl.lean` and `PolyhedralSet.lean` (since M20-B); `bendersPolyhedron` in `Decomposition.lean`; the projection onto a polyhedron in
  `DualProximalGradientExamples.lean`; the error bound in `HoffmanBound.lean`; `IsPolyhedralFun` in `PolyhedralFunction.lean`.
  Mathlib has `IsPolytope` (convex hulls of finite sets) and the cones `PointedCone.FG` and `PointedCone.DualFG`, but no
  predicate for polyhedral sets and no Minkowski–Weyl theorem. Recommended is the solution set of finitely many inequalities
  `c j x ≤ d j` with **continuous** functionals, indexed by `Fin n`, with a constructor for finite index types: such sets are
  closed in every dimension, and the definition matches `IsPolyhedralFun`. The survey for M20 came to the same definition
  (`research/m20/survey.md`, Section 5). The first lemmas exist for explicit families in `PolyhedralDuality.lean`:
  `convex_setOf_forall_le` (algebraic functionals) and `isClosed_setOf_forall_le` (continuous ones, any index type); the
  lemmas for algebraic functionals apply by coercion.
  Checks after the changes: build with `--wfail`, sources, axioms, `NonVacuity.lean`, examples, website and the docstring
  and unused-argument linters pass; the vacuity scan of the 16 changed modules has no hit.
  An independent review confirmed that no statement got weaker; its findings were leftovers. Acted on: the new
  `isClosed_setOf_forall_le` replaces five inline proofs, and `convex_setOf_forall_le` two; `norm_adjoint_apply_le` replaces
  three more proofs of the bound; the new `isClosed_setOf_card_nonzeroIndices_le` (sparse vectors) follows from
  `lowerSemicontinuous_comp_nonzeroIndices`; the comparisons with Mathlib and the lemmas left as they are, above. These two
  theorems are the only change in the public statements. The library now has 190395 lines. All checks of the run were
  repeated and pass; the vacuity scan covers the 14 changed modules.
- 2026-12-27, M20-C as of commit `c91bee7`, by Claude (`research/m20/review-C-claude.md`) and Gemini (`research/gemini-reviews/review-M20C.md`). No false and no
  vacuous statement. **Weaker hypotheses**: `exists_add_comp_eq_iSup_of_isPolyhedralFun_right` for every Hilbert space `K`; `isMaxOn_iff_lpValue_eq` without feasibility;
  `mem_subdifferential_lpValue_iff` without any hypothesis (Claude proposed a value other than `⊥`, Gemini none; at the value `⊥` the subdifferential is empty by definition,
  and no dual feasible point exists). Finite dimension of `H` is needed for `…_left` and `…_of_intrinsicInterior` (counterexample on `ℓ²` in `verify/NonVacuity.lean`); for `…_right` and
  the infimal convolutions the module docstring has arguments by hand. **New**: the local identity on a whole neighborhood; the shadow price; `IsPolyhedralFun.exists_isMinOn` and
  its form on polyhedral sets; Fenchel duality with a minimizer for `A = id`; the `iff` form for partial minimization, used in two proofs; finite maxima of affine functions; recession functions;
  optimal faces and unique supports; properness for finite families; `lpValue_eq_bot_iff`, `effectiveDomain_lpValue`, `convexFun_lpValue`; `isPolyhedralSet_epigraph_of_generators`,
  `isPolyhedralSet_polar_iff`; the attainment lemma `exists_eq_iInf_of_isClosed`, now public. **Changed**: `exists_nonneg_mulVec_eq_zero_and_pos_iff` is now
  `exists_tucker_complementary`; `mem_convexHull_range_iff_exists_sum_smul` moved from `ConcaveMinimization.lean` to `MinkowskiWeyl.lean`, over ordered fields, and replaces a private copy.
  **Texts**: the attainment in the paper of Luan, Yao and Yen, the tags and the first sentences of the citations, notes on ReasBook (checked in its files), Section 5 of
  `Examples/LinearProgram.lean` with an exact statement, direct applications in `verify/NonVacuity.lean`. Not followed: Gemini's doubt about
  [R, Theorem 23.10] as a source of `bot_lt_of_isPolyhedralSet_epigraph`; its proof does use the fact, in parentheses, and [R, Corollary 7.2.1] is now cited first.
  All local checks repeated and pass; the vacuity scan covers the nine changed modules (258 theorems, no hit).
- 2026-12-27, M20-D as of commit `9d419b1`, by Claude (`research/m20/review-D-claude.md`) and Gemini (`research/gemini-reviews/review-M20D.md`). No false and no
  vacuous statement, but one wrong tag and one false note. **Corrected**: `ConvexFun.exists_isMinOn_add_of_isPolyhedralFun_of_le` asks for affinity only along directions in which the sum recedes; it now
  contains [R, Corollary 27.3.1], and `√(1 + x²) - x` in `verify/NonVacuity.lean` shows that directions with `rec f d ≤ 0` alone do not suffice. `epi (rec f) = rec (epi f)` holds for every `f`
  (`epigraph_recessionFunction`, formerly `IsProper.epigraph_recessionFunction`), which the note denied; therefore `ConvexFun.convexFun_recessionFunction`,
  `ConvexFun.recessionFunction_le_coe_iff_of_le` and three theorems on polyhedral functions (M20-C) no longer assume properness or a finite value.
  **New**: strong separation as an equivalence; [R, Corollary 27.3.3]; the recession cone in [R, Corollary 9.8.1]; polyhedral members in [R, Theorem 9.8]; `Convex.isClosed_sub`; existence of
  minimizers from one bounded sublevel set, which needs no convexity; `ConvexOn.exists_isMinOn_inter`, which contains the case of a polyhedral set, and `ConvexOn.exists_isMinOn_of_isPolyhedralSet_of_le`;
  `convexOn_finsetSum`, which Mathlib does not have; the lemmas for package E. **Weaker hypotheses**: no topology on the target of a map where the statement mentions none, no finite dimension of the second factor
  for attained partial minima, `[ProperSpace E]` everywhere (it follows from `[FiniteDimensional ℝ E]` by instance).
  **Texts**: tags "part of" and "variant of", the entry in `FINDINGS.md` with all hypotheses and with the size of the gain, the goal table of `GETTING_STARTED.md`, a second problem in
  `Examples/ExistenceOfSolutions.lean` that needs its constraint. Not followed: a separate theorem for boundedness in [R, Corollary 9.8.2], since `isCompact_convexHull_iUnion` has it in every topological vector
  space; a companion of `ConvexFun.exists_isMinOn_of_isClosed` for sets with lines, where the docstring now points to `ConvexFun.exists_isMinOn_inter`; polyhedral members in the
  infimal convolution of a finite family, and one form for "the domains meet" (`∃ x, f x + g x < ⊤` and a common point), which is a matter of taste.
  All local checks repeated and pass, the docstring linters with `unusedArguments`; the vacuity scan covers the nine changed modules (416 theorems, no hit).
- 2026-12-27, M20-E as of commit `79b51af`, by Claude (`research/m20/review-E-claude.md`) and Gemini (`research/gemini-reviews/review-M20E.md`). No false and no
  vacuous statement. **New**: for `extremeDirections` scaling, sets with lines, sets of at most one point, the inclusion in the extreme directions of the recession cone, and cones
  (`mem_extremeDirections_pointedCone_iff`, which shortens `PointedCone.hull_eq_of_forall_isFaceOf`); `intrinsicInterior_setOf_forall_le_and_forall_eq` for polyhedra with equations, which
  replaces the arguments by hand in both theorems on optimal faces in `StrictComplementarity.lean`; [R, Theorem 32.3] as an equality of greatest lower bounds for unbounded sets, without and with lines;
  [R, Theorem 18.1, Corollaries 18.1.1–18.1.3]; `Convex.eq_zero_of_forall_add_smul_mem_of_mem_extremePoints` in every topological vector space; the minimum of a continuous linear
  functional at an extreme point; the corners of a box. **Weaker hypotheses**: `ConcaveOn.exists_mem_extremePoints_inter_apply_le` needs finite dimension of the affine hull only.
  **Stronger**: `IsCompact.exists_finset_subset_extremePoints` gives the number of points.
  **Less duplication**: `Convex.mem_linealitySpace_of_forall_add_smul_mem` (used in five places); the inclusion `conv V ⊆ conv V + cone U` now in `PolyhedralSet.lean`; the recession cone of von
  Neumann bounded sets in `Recession.lean`, with the normed case as a corollary; `IsExposed.isExtreme` in the induction; `IsExtreme.image_affineMap` moved to `Faces.lean`.
  **Texts**: tags, ReasBook up to Theorem 18.8, the relation to the proof in TauCeti, the source of the example of the parabola, the entry in `FINDINGS.md`, the missing results of [R, Sections 18–20] by number.
  The hypothesis on half-lines in `exists_pos_smul_mem_of_mem_extremeDirections` keeps its form, since no simpler one is as weak; the docstring compares it with the book's.
  **For the docking run**: `convexHull_extremePoints_convexHull` (`McCormick.lean`) follows from Minkowski's theorem without local convexity; `finite_extremePoints_lp` (`BasicFeasible.lean`) follows
  from `isPolyhedralSet_setOf_mulVec_eq_and_nonneg` and `IsPolyhedralSet.finite_extremePoints`; recount the coverage of [R].
  All local checks repeated and pass, the docstring linters with `unusedArguments`; the vacuity scan covers the ten changed modules (387 theorems, no hit).
- 2026-12-27, eighth run of the `mathlib-sync` skill, on M20 (the files written or changed since `d9d51cf`): Mathlib
  stays at `affbfc3`. Master was 46 commits ahead, with nothing that we use or track. All sixteen tracked PRs are open. **Mathlib**: of
  the new theorems whose statements use only Mathlib's notions, 72 from the files on polyhedra, faces, relative interiors, closedness
  and existence were pasted into a file that imports only Mathlib; 49 of them elaborated there and were tried with `exact?`, and none
  was found. The printed form of the other 23 could not be read back, so these were not tried.
  **Older results derived from those of M20**, with the same names:
  - The theorem of Minkowski and Weyl is now the base. `isClosed_of_fg` (finitely generated cones are closed) moved from
    `LinearProgramming.lean` to `MinkowskiWeyl.lean` and follows from it; the proof with linearly independent generators is gone.
    Farkas' lemma for linear functionals, `exists_nonneg_sum_smul_eq_of_forall_le`, moved there from `PolyhedralDuality.lean`; it no longer
    needs Hilbert spaces and closed cones, and holds over every linearly ordered field.
  - Linear programs: `exists_isMinOn_lp` from the attained minimum on polyhedral sets, `exists_lp_strong_duality` from Farkas' lemma for
    functionals, `exists_strongDual_of_notMem_finiteCone` from Mathlib's `ProperCone.hyperplane_separation_point`, and
    `exists_mem_extremePoints_isMinOn_lp` from the theorem on concave functions on closed convex sets without lines.
  - The multiplier theorem for extended-valued functions moved from `PolyhedralQualification.lean` to `PolyhedralDuality.lean`;
    `exists_lagrangeMultipliers_of_le_of_linear`, which had a proof of 65 lines of its own, is a special case.
  - `IsPolyhedralFun.exists_isMinOn_comp_add` moved to `KLPolyhedral.lean`, next to its uses, and follows from the image of a
    polyhedral function and the minimizer of a strongly convex function, without a minimizing sequence.
  - `convexHull_extremePoints_convexHull` (`McCormick.lean`) from Minkowski's theorem.

  A script compared the statements of all public declarations before and after. None disappeared. New are `exists_nonneg_sum_smul_eq_of_forall_nonneg`
  (homogeneous Farkas' lemma) and `coe_le_add_coe_of_forall` (`Basic.lean`, private before). Three statements are more general:
  `exists_nonneg_sum_smul_eq_of_forall_le` (ordered fields in place of `ℝ`), and `convexHull_extremePoints_convexHull` and
  `exists_mem_extremePoints_isMinOn_convexHull_prod`, which no longer assume local convexity. The scan for identical statements finds
  the two intended pairs of the seventh run, the linter no unused argument. 201732 → 201430 lines.
  **Left**: `finite_extremePoints_lp` (`BasicFeasible.lean`) keeps its proof, because it allows infinitely many equations, where the feasible set is not given
  as a polyhedral set; the vertex theorems of `PolyhedronVertices.lean` for spaces without a topology, whose steps are used on their own;
  `exists_linearIndepOn_of_mem_finiteCone` until Mathlib has the conic theorem of Carathéodory (#44900).
  **Counts**: [R] was counted result by result for the first time (42%, Sections 1–32 50%; the table is in the coverage section). For Beck, 3.18, 3.40 and 4.15
  were compared with the book: all three are there in full, and the table is right. **Documentation**: rows on polyhedra in
  `GETTING_STARTED.md`; `CONTENTS.md` and the module docstrings follow the moves. The list of open items named Helly's theorem without
  saying that Mathlib has it for finite and compact families; corrected. **Wording**: `tools/text_overlap.py` over the whole
  repository gives seven hits that were not there at the seventh run. Four are the title of [BC], one is a phrase on relative interiors; the
  other two (a row of `CONTENTS.md`, a line of a review) were reworded.
  All local checks pass (the external checker con-leche was left to CI); the vacuity scan covers the eleven changed modules (423 theorems, no hit).
  **Review** (by Claude, not involved in the docking): no statement got weaker and the derivations are right. The findings concern the count
  of [R], a stale summary and leftovers. Eleven classifications were corrected after a comparison with the book, six more in a check
  of the results counted as full (list in the coverage section); the total is now 43%, 50% in Sections 1–32. The docstrings now say
  "part of" or "special case of" where that is the case. New are two short statements, `HasSubgradientAt.subdifferential_fenchelConjugate_fenchelConjugate`
  ([R, Corollary 23.5.2]) and `ConcaveOn.eq_of_isMinOn_of_mem_intrinsicInterior` ([R, Theorem 32.1]). The theorem that the consistent right sides
  of a linear system form a closed set is removed from `HoffmanBound.lean`: it was unused and is one step from the polyhedral version.
  `PolyhedralFunction.lean` no longer imports `HoffmanBound.lean`, and three rows of `GETTING_STARTED.md` name their hypotheses in full.
  Not changed: `exists_mem_extremePoints_lp` (`BasicFeasible.lean`) keeps its short proof from Carathéodory's theorem for cones instead of
  using the existence of extreme points in closed convex sets without lines.
- 2026-12-27, M26-A as of commit `7df4799`, by Claude (`research/m26/review-A-claude.md`) and Gemini (`research/gemini-reviews/review-M26A.md`). No false and no
  vacuous statement. **Comparison with other projects corrected**: PaperLib also has exact penalization and hypertangents, formal-papers-2025 the form by sequences in `ℝⁿ`; ReasBook (version
  branches, by file name) and optlib have only the contingent cone. **New**: congruence of `clarkeDeriv` and of both Clarke subdifferentials for functions equal near the point, and
  `infDist_inter_eventuallyEq`; for convex `C` the corollary to [Clarke, Theorem 2.4.4] and `x + v ∈ C → v` tangent; whole space, submodules, translations, linear isomorphisms; stability of
  `ClarkeRegularSetAt` (locality, closure, products, linear isomorphisms); the Hilbert versions of the results on the normal cone, with both cones as polar cones; `0 ≤ f°(x; v)` for contingent `v` at a local
  minimizer, with the version for tangent `v` as a corollary; penalties from a local error bound; the converses for `k > K`: local minimizers and the distance, minimizers and error bounds, Hoffman's bound.
  `not_monotone_clarkeTangentCone` says that the tangent cone is not monotone, with the coordinate axes as witness. **Weaker hypotheses**: `isMinOn_add_mul_infDist_iff` needs `C` closed relative to `S` only;
  `IsLocalMinOn.clarkeDeriv_nonneg` needs no `x ∈ C`. **Texts**: hypotheses in the summaries, one naming scheme for the smooth versions (`…_of_hasFDerivWithinAt`), "special case of" and "variant of" at the citations, and a
  tag "corollary" in the index of cited results.
  **Left**: level sets `{h = 0}` and hypertangents (done in package D); the Hilbert version of the normal cone under linear isomorphisms (it needs the adjoint); translations for `ClarkeRegularSetAt`; the converse for the
  regularity of products; wrappers for `HasFDerivAt` and `HasGradientAt`.
  All local checks repeated and pass, the docstring linters with `unusedArguments`; the vacuity scan covers the seven changed modules (296 theorems, no hit).
- 2026-12-28, M26-B as of commit `b3441f9`, by Claude (`research/m26/review-B-claude.md`) and Gemini (`research/gemini-reviews/review-M26B.md`). No false and no vacuous statement.
  **New**: `eq_zero_of_fritzJohn_of_not_isComplete`, the multiplier rule fails for a set in the plane that is not complete; `noAbnormalMultiplierAt_neg_abs_iff`, the qualification is not monotone in `k`; a
  Mangasarian–Fromovitz condition for Lipschitz equalities and the case of one equality, `0 ∉ ∂_C h x`; KKT conditions with the qualification for all `k ≥ 0`; limits of multipliers; the residual against the
  maximum and the sum of the violations; `infDist_prod_univ`; public lemmas on convex functions Lipschitz near a point and on complete parts of `C` in balls; Hilbert versions of the minimax condition, of the
  KKT conditions under a descent direction, of the separated qualification and of the outer chain rule. **Weaker hypotheses**: `k ≥ K` in place of `k > K`, by a factor `k + σ` in the approximate rule; in Slater's
  condition only the active constraints are convex. Strictness of the active constraints alone, called a weakening before, is none if all constraints are convex and the point is feasible; `FINDINGS.md` and the docstrings say so now.
  **Renamed**: the minimax condition in the dual is `IsLocalMinOn.exists_weights_dual_of_iSup`. **Texts**: comparison with ReasBook, optlib and LMLExplore (the version of [Beck, Lemma 3.76] in ReasBook is for functions on any type,
  not only on normed spaces); tags at the citations; what the hypotheses of `IsClarkeMultiplier` leave out.
  **Left**: Hilbert versions of the Fritz John conditions without equalities for several objectives; the set of normal multipliers (package C); the estimate for Clarke's book in the coverage table keeps its percentage until the docking.
- 2026-12-28, M26-C as of commit `4b67d89`, by Claude (`research/m26/review-C-claude.md`) and Gemini (`research/gemini-reviews/review-M26C.md`). No false and no vacuous statement.
  **Hypotheses dropped**: normal multipliers and KKT conditions of calm problems hold in Banach spaces for any set `C`, since calmness passes to the closure (`isCalmProblemAt_closure_iff`); the same for the three theorems on the value
  function, where the compactness of `Ω` replaces the completeness of `C`. In exchange these results no longer cover incomplete spaces with `C` complete near the point. Exact penalties: a local lower bound of `f`, or constraints continuous within `C`,
  in place of lower semicontinuity, with a counterexample if both fail. `HasCompactSolutions`: lower semicontinuous `f` and `g i` suffice in both sufficient conditions. The `ℓ¹` penalty under Mangasarian–Fromovitz: inactive constraints need only be continuous.
  **New**: limits of gradients of the value function are normal multipliers, the formula of [Clarke, Theorem 6.5.2] and Corollary 3 without abnormal multipliers; the converses for the penalties with the sum and the maximum; the rational numbers as a
  counterexample to solvability; an exact penalty under Slater's condition; the multipliers of smooth data without a set as an equation in the derivatives; the derivative if one constraint is perturbed; forms of the error bound, of calmness and of
  the value function theorems with one Lipschitz constant per function and the qualification for all `k ≥ 0`; monotonicity in the perturbation; compactness of the set of solutions. The converse of [Clarke, Proposition 2.2.4] moved to `Clarke.lean`.
  **Texts**: the comparison with other projects after reading the files named there; the slip in the proof of 6.4.3 with both pages; the citation of 6.4.2; "Hypothesis" in the index of cited results; links to `HoffmanBound.lean`, `ExactPenalization.lean`,
  `PenaltyMethods.lean` and `Sensitivity.lean`.
  **Left**: Theorem 6.5.2 with abnormal multipliers, and Corollary 4 (see the item); calm problems in incomplete spaces, by completion; a statement in Lean that `K ≤ k` is needed for metric regularity (the docstring derives it from
  `noAbnormalMultiplierAt_neg_abs_iff`); forms for all `k ≥ 0` of metric regularity itself and of the inclusion for `∂_C V 0`.
  All local checks repeated and pass, the docstring linters with `unusedArguments`; the vacuity scan covers the seven changed modules on this topic (236 theorems, no hit).
- 2026-12-28, M26-E as of commit `3ddec78`, by Claude (`research/m26/review-E-claude.md`) and Gemini (`research/gemini-reviews/review-M26E.md`). No false and no vacuous statement.
  **Constants**: `exists_ball_forall_mul_norm_le`, a lower bound `m` of the Jacobians at `x` gives every `m' < m` near `x`, for `F` and for its Jacobians; from it the inverse function theorem with every Lipschitz constant `L > 1 / m`. The
  statements without constants are derived from these. **New**: changes of coordinates, translations, negatives, differences, finite sums; equality for inner maps with surjective derivative; the pair rule in the other order; one element
  only where `F` is strictly differentiable; an error bound for level sets (for package D); surjective and injective Jacobians near `x`; the Jacobian of an implicit function in explicit form, and of the solution `ζ (y, w)` for all values;
  equality for separable activations, with functions Lipschitz only near the point; networks in the weights; the separable equilibrium with diagonal `D` and entries in `[0, 1]`. **Weaker hypotheses**: `I - W θ₀` strongly monotone at `θ₀` only;
  Lipschitz neighborhoods in `clarkeJacobian_symm_subset`. **Examples**: `EquilibriumKink`, a network on `ℝ³` found by the reviewer, for which the inclusion for the equilibrium is strict; `max θ 0`, an equilibrium without derivative.
  **Renamed**: `map_nhds_eq_of_surjective`, with the sides as in Mathlib. **Moved**: `isLocallyBoundedClosedGraph_clarkeJacobian` to `ClarkeJacobian.lean`.
  **Texts**: what `U` is in the entry on the proof of 7.1.1; a new entry on [Winston–Kolter, Theorem 2]; Clarke's Remarks 7.1.2 (ii), (iii) and the last sentence of the proof of the corollary to 7.1.1 credited; files and proof steps of
  PaperLib; the search in ReasBook by text on five branches; no theorem number for Warga's paper, which was not read; tags and titles for the index of cited results. The theorem of Fabian and Preiss has no number.
  **Not changed**: `isClosed_jacobianLimits` and `mem_jacobianLimits_iff_forall_exists` keep their own proofs beside those for `gradientLimits`; the misprint in 2.6.6 stays under "Gaps and slips", as other harmless slips.
  **Left**: one-sided directional derivatives in the form `A h` with `A` in the Jacobian, for semismooth Newton methods; scalarization with limiting subgradients (M25); conditions for equality in the inclusion for the equilibrium.
  All local checks repeated and pass, the docstring linters with `unusedArguments`; the vacuity scan covers the five changed modules (216 theorems, no hit). The external checker con-leche was left to CI.
- 2026-12-28, M26-D as of commit `16096df`, by Claude (`research/m26/review-D-claude.md`) and Gemini (`research/gemini-reviews/review-M26D.md`). No false and no vacuous statement.
  **New**: smooth constraints under the Mangasarian–Fromovitz condition in any normed space, also for `MFCQAt`; Fritz John conditions for convex data with affine equations without completeness; a lemma from the explicit qualification to `NoAbnormalMultiplierAt`; tangent vectors of `C ∩ h ⁻¹' D` from an error
  bound, from which the inclusion for preimages follows; preimages under a hypertangent condition; Fréchet and limiting normals of preimages; the equality for the Fréchet subgradients of the distance function; smooth inequalities on a regular set, one inequality on a set; the sphere in the dual; Hilbert versions for preimages, level
  sets and constraint sets; maps into finite dimension; the cones at points outside the closure, translations of hypertangents. **Weaker hypotheses**: `N_C x = {0}` is characterized by `closure C ∈ 𝓝 x` without closedness; normal vectors of constraint sets without completeness of the space and without feasibility of `x`
  as a separate hypothesis; the rules for intersections do not ask for `x ∈ closure (C₁ ∩ C₂)`; `m > 0` in the Lyusternik–Graves theorem. **Renamed**: eight theorems, so that the name says which sets or points it is about. **Moved**: the Lyusternik–Graves theorem to its own file, the lemma on polars of
  intersections to `Polar.lean`, two lemmas on tangent vectors to `ClarkeTangentCone.lean`. Repeated Lipschitz estimates are shared lemmas now.
  **Texts**: tags for the index of cited results; the comparison with PaperLib and OptimizationDynamics after reading the files named; `FINDINGS.md` on Corollary 2 to 2.4.7; "complete near `x`" where the space is not complete; where the generality of the solvability estimate lies.
  **Not changed**: inactive constraints are Lipschitz as well (one that is only continuous can be dropped first); no names yet for limiting normals (M24).
  **Left**: the list at the end of the section M26.
  All local checks repeated and pass; the vacuity scan covers the eight changed modules (359 theorems, no hit). The full vacuity scan and the external checker con-leche were left to CI.
- 2026-12-28, ninth run of the `mathlib-sync` skill, on M26 (the files written or changed since `5756dae`): Mathlib stays at `affbfc3`. Master is 49 commits ahead, on the same toolchain, and changes nothing that we use or
  track; the pull requests in section 7 of `DESIGN.md` are all open. Of the 55 new theorems whose statements use only Mathlib's notions, 48 could be printed and were tried with `exact?` in a file that imports only Mathlib, together
  with five more written by hand. None was found; eight of the 53 attempts were inconclusive (the printed statement did not elaborate in full, or the search ran out of time).
  **Older results derived from those of M26**, with the same names:
  - Lyusternik's theorem, `exists_hasDerivAt_eq_of_hasStrictFDerivAt` (`NonlinearProgramming.lean`), from the Lyusternik–Graves theorem instead of the inverse function theorem on `F × ker G'`. The step from the linear estimate to a solution
    that depends differentiably on a parameter is a lemma of its own, `exists_hasFDerivAt_eq_of_eventually_exists` (`LyusternikGraves.lean`). The same lemma gives the map behind the chain rule for limiting
    subgradients (`LimitingCalculus.lean`).
  - The estimate for the distance to the feasible set in the analysis of the exact `ℓ₁` penalty, `HasStrictFDerivAt.exists_eventually_norm_sub_le` (`PenaltyMethods.lean`), is a case of `exists_eq_and_norm_sub_le_of_finiteDimensional`.
  - Two proofs that linearly independent functionals form a surjective map became one, `surjective_linearMapPi_of_linearIndependent` (`NonlinearProgramming.lean`), for linear functionals on a vector space over any field. `surjective_pi_of_linearIndependent` and
    `exists_inner_eq_of_linearIndependent` follow from it.
  - Limits of gradients and limits of derivatives are cluster points: `mem_gradientLimits_iff_mapClusterPt`, `mem_jacobianLimits_iff_mapClusterPt`. The criterion with `ε` and the closedness, proved twice before, come from two lemmas in `ClusterPoints.lean`.
  - The lemmas on the contingent cone from `NonlinearProgramming.lean` and `ClarkeTangentCone.lean` are in the new file `ContingentCone.lean`; the form with sequences follows from the form with neighborhoods.

  A script compared the statements of all public declarations before and after. None disappeared. Six are new, the four lemmas named above and the two in `ClusterPoints.lean`. Four are more general: `exists_hasDerivAt_eq_of_hasStrictFDerivAt`, `posTangentConeAt_setOf_eq_eq_ker` and
  `HasStrictFDerivAt.exists_eventually_norm_sub_le` no longer need a complete space, `mem_posTangentConeAt_iff_exists_seq_div` no longer needs the point to lie in the set. The scan for identical statements finds the two intended pairs of the
  seventh run, the linters nothing. The library has as many lines as before (215969 → 215974): the shorter proofs save about as much as the new file and the new lemmas with their docstrings take.
  **Left**: the KKT theorem for convex programs beside the Fritz John conditions, whose derivation is not shorter; the tangent cone under the Mangasarian–Fromovitz condition in `NonlinearProgramming.lean`, which needs only differentiable
  active constraints, where the version for Clarke's cone needs strict differentiability; the `ℓ₁` penalty under linearly independent gradients, whose weight is explicit, where calmness gives only its existence; the proof of the Lyusternik–Graves theorem from `ApproximatesLinearOn`, since
  Mathlib's `HasStrictFDerivAt.map_nhds_eq_of_surj` has no estimate; `concaveOn_generatingInf`, as noted in M18, because neither file imports the other.
  **Count**: Clarke's Chapters 2, 6 and 7 result by result, 50% of 131 results (Chapter 2 57%, Chapter 6 48%, Chapter 7 19%; see the coverage section). The estimate for [RW] stays at 20%, since M26 added single results of its Chapter 6.
  **Documentation**: rows on Lipschitz data, generalized Jacobians, constraint sets and value functions in `GETTING_STARTED.md`; `CONTENTS.md`, `README.md` and the module docstrings follow the moves. **Wording**: `tools/text_overlap.py` gives two hits that were not there at
  the eighth run, a common phrase on regular sets and the title of a paper; nothing had to be reworded.
  All local checks pass (the external checker con-leche was left to CI); the vacuity scan covers the ten changed modules (302 theorems, no hit).
- 2026-12-28, independent review of the ninth run (commit `82b4c3e`) by Claude. No error in the Lean part: no public declaration lost, and exactly the four statements named above are more general. More than 80 of the 131 results of the count of
  Clarke were compared with the book once more.
  **Count corrected**: 2.3.15 and the corollary to 2.3.10 from open to part, the corollary to 2.2.1 and Corollary 3 to 2.3.3 from full to part. Proposition 2.5.4 went from part to full, since `gradient_infDist_eq` (`ClarkeConeGeometry.lean`), so far private,
  is public now. The totals stay at 50% and about 35%.
  **Changed**: `surjective_linearMapPi_of_linearIndependent` holds over any field; three rows in `GETTING_STARTED.md` name their hypotheses; the source of the distance estimate for the `ℓ₁` penalty.
  **Left**: 2.3.15 and 2.1.5 (c), which follow in a few lines from `clarkeSubdifferentialDual_comp_eq_of_clarkeRegularAt` and `mem_clarkeSubdifferentialDual_of_tendsto`, as statements of their own; a file of its own for the lemma on linearly independent functionals,
  once there is a second one of its kind.
  All local checks repeated and pass; the vacuity scan covers the two changed modules (121 theorems, no hit). The full vacuity scan and the external checker con-leche were left to CI.
