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
- [x] nonempty and bounded subdifferential at points of continuity (Hahn–Banach): `∂f x` is bounded if `f` is
  bounded above near `x`, and nonempty if moreover `f` is convex and `f x > ⊥` (complete `H`); in particular at
  points of `dom f` where `f` is continuous, and in finite dimension at interior points of `dom f` for proper
  convex `f`
- [~] sum rule (Moreau–Rockafellar) `∂(f + g) x = ∂f x + ∂g x` for proper convex `f`, `g` with `f` continuous at a
  point of `dom g`: `⊇` done for any `f`, `g`; `=` done for continuous convex `f : H → ℝ` and `g = ι_C`, `C` convex,
  at every `x`
- [ ] chain rule `∂(f ∘ A) x = A* ∂f (A x)` with a bounded linear map `A` (uses the adjoint, so complete spaces),
  max rule for finitely many functions
- [x] constrained optimality `0 ∈ ∂f x + N_C x` for continuous convex `f : H → ℝ`, convex `C`, `x ∈ C`, complete `H`
  (generalizes `math-nonsmooth-optimality`)

## M2. Conjugation
- [ ] Fenchel conjugate `f*`, Fenchel–Young inequality, `f*` convex and lower semicontinuous, `f** ≤ f`
- [ ] Fenchel–Moreau: `f** = f` iff `f` is proper, convex, lower semicontinuous (or `f ≡ ±∞`)
- [ ] `y ∈ ∂f x ↔ f x + f* y = ⟪x, y⟫`, and `∂f* = (∂f)⁻¹` for proper lsc convex `f`
- [ ] examples: `ι_C* = σ_C` (support function), `‖·‖* = ι_ball`, `(½‖·‖²)* = ½‖·‖²`

Needed first (from the review of M0 and M1): `ConvexFun.add` for functions that never take the value `⊥`
(`DESIGN.md`, section 3), `ConvexFun.iSup` (the epigraph of a supremum is an intersection, so `f*` is convex), composition
with affine maps, the convexity inequality on `dom f`. Fenchel–Young is stated as `↑⟪x, u⟫_ℝ - f x ≤ f* u`.
Mathlib has `ConvexOn.univ_sSup_affine_eq` (`Mathlib/Analysis/Convex/Approximation.lean`): a lower semicontinuous
convex `φ : E → ℝ` is the supremum of its continuous affine minorants, the core of Fenchel–Moreau for real valued `f`.

## M3. Proximal operator and Moreau envelope
- [ ] existence and uniqueness of `prox_f x` for proper lsc convex `f` (complete `H`)
- [ ] `p = prox_f x ↔ x - p ∈ ∂f p`; `prox_f` is firmly nonexpansive; `prox_{ι_C}` is the projection onto `C`
- [ ] Moreau envelope: convex, Fréchet differentiable, `∇(e_γ f) = (id - prox_{γf}) / γ`
- [ ] Moreau decomposition `x = prox_f x + prox_{f*} x`

Mathlib has the projection onto a complete convex set (`exists_norm_eq_iInf_of_complete_convex`) and its
characterization `norm_eq_iInf_iff_real_inner_le_zero`, which says `x - p ∈ N_K p`
(`Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean`). Needed: `∂f x = {∇f x}` for differentiable convex `f`
(also for M7). `H × ℝ` has no inner product instance; a projection onto an epigraph needs `WithLp 2 (H × ℝ)`.

## M4. Monotone operators
- [ ] monotone and maximal monotone set-valued operators `H → Set H`
- [ ] resolvent of a monotone operator is firmly nonexpansive
- [ ] `∂f` is maximal monotone for proper lsc convex `f` (Rockafellar), via surjectivity of `id + ∂f`

## M5. Duality and KKT
- [ ] Fenchel–Rockafellar duality: weak duality; strong duality under a constraint qualification
- [ ] Lagrangian duality for `min f₀ x` s.t. `fᵢ x ≤ 0`, `A x = b` on `ℝⁿ`: weak duality
- [ ] Slater's condition implies strong duality and existence of a dual solution
- [ ] KKT conditions: sufficient for convex problems; necessary under Slater

Useful: for `x ∈ C` the normal cone is an inner dual cone, `N_C x = ProperCone.innerDual ({x} - C)`
(`Mathlib/Analysis/Convex/Cone/InnerDual.lean`), which connects it to Mathlib's cone duality and Farkas lemmas.

## M6. Linear programming
- [ ] strong duality for linear programs, from Farkas' lemma (Mathlib's dual cones)
- [ ] complementary slackness

## M7. Algorithms
- [ ] gradient descent for `L`-smooth convex `f`: `f xₖ - f* ≤ L ‖x₀ - x*‖² / (2k)`
- [ ] subgradient method with diminishing and constant step sizes
- [ ] proximal gradient (ISTA), `O(1/k)`; proximal point method converges
- [ ] FISTA, `O(1/k²)`

## M8. Further topics
- [ ] Ekeland's variational principle (complete metric spaces)
- [ ] Clarke generalized gradient for locally Lipschitz functions on `ℝⁿ`
- [ ] fixed points: Brouwer (via Sperner) and Kakutani, existence of Nash equilibria

## Paper

A technical paper on the library for the convex analysis and optimization community. Planned once M1 to M3 are done:
design (section 3 of `DESIGN.md`), what Lean and Mathlib made easy or hard, a comparison with optlib, and the
use of AI.

## Reviews

After each step an independent review agent reads the new code against the references, and its findings are fixed
or recorded here.

- 2026-11-29, M0 and M1 as of commit `116a992`. No wrong definition or theorem. Fixed: the axiom check covered only
  14 listed theorems and missed `set_option warn.sorry false` and `axiom` declarations (now every declaration is
  checked, plus `verify/check_sources.sh`); the sum rule `∂(f + ι_C) = ∂f + N_C` no longer assumes `x ∈ C`; Fermat's
  rule concludes `IsMinOn f univ x` as in PR #45868, plus `hasSubgradientAt_zero_iff`; `protected` for the lemma that
  shares its name with a Mathlib root lemma; normal cone and indicator API; the `ConvexOn ℝ s f` bridge; a citation
  number that could not be confirmed (Rockafellar 27.4) replaced by the section; prose on PR #45868, the `∞ - ∞`
  convention and `ConvexOn`. Deferred to the milestone that needs it: the items listed under M2, M3 and M5, the chain
  rule along linear maps (with the adjoint) and a `Within` variant of subgradients (not planned).
