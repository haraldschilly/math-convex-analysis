# Roadmap

Status: `[ ]` open, `[~]` in progress, `[x]` done (proved, no `sorry`). Each item names the main result.
The order follows dependencies: later milestones use earlier ones.

## M0. Foundations
- [x] effective domain, proper functions, epigraph for `f : H → EReal`
- [x] `ConvexFun` (convex epigraph) and the bridge to Mathlib's `ConvexOn`
- [x] indicator function `ι_C`: convex iff `C` convex, lower semicontinuous iff `C` closed
- [x] lower semicontinuity: closed epigraph, Mathlib's `LowerSemicontinuous`

## M1. Subdifferential
- [x] subgradient, subdifferential `∂f x`; Fermat's rule `x` minimizes `f` iff `0 ∈ ∂f x`
- [x] `∂f x` is convex and closed; `∂f` is a monotone operator
- [x] normal cone `N_C x = ∂ι_C x`
- [~] nonempty and bounded subdifferential at points of continuity (Hahn–Banach): nonempty done for
  continuous `f : H → ℝ`; bounded and the extended valued case open
- [~] sum rule (Moreau–Rockafellar) `∂(f + g) = ∂f + ∂g` if `f` is continuous at a point of `dom g`:
  `⊇` done; `=` done for `g = ι_C` and continuous `f : H → ℝ`
- [ ] chain rule with a bounded linear map, max rule for finitely many functions
- [x] constrained optimality `0 ∈ ∂f x + N_C x` (generalizes `math-nonsmooth-optimality`)

## M2. Conjugation
- [ ] Fenchel conjugate `f*`, Fenchel–Young inequality, `f*` convex and lower semicontinuous, `f** ≤ f`
- [ ] Fenchel–Moreau: `f** = f` iff `f` is proper, convex, lower semicontinuous (or `f ≡ ±∞`)
- [ ] `y ∈ ∂f x ↔ f x + f* y = ⟪x, y⟫`, and `∂f* = (∂f)⁻¹` for proper lsc convex `f`
- [ ] examples: `ι_C* = σ_C` (support function), `‖·‖* = ι_ball`, `(½‖·‖²)* = ½‖·‖²`

## M3. Proximal operator and Moreau envelope
- [ ] existence and uniqueness of `prox_f x` for proper lsc convex `f` (complete `H`)
- [ ] `p = prox_f x ↔ x - p ∈ ∂f p`; `prox_f` is firmly nonexpansive; `prox_{ι_C}` is the projection onto `C`
- [ ] Moreau envelope: convex, Fréchet differentiable, `∇(e_γ f) = (id - prox_{γf}) / γ`
- [ ] Moreau decomposition `x = prox_f x + prox_{f*} x`

## M4. Monotone operators
- [ ] monotone and maximal monotone set-valued operators `H → Set H`
- [ ] resolvent of a monotone operator is firmly nonexpansive
- [ ] `∂f` is maximal monotone for proper lsc convex `f` (Rockafellar), via surjectivity of `id + ∂f`

## M5. Duality and KKT
- [ ] Fenchel–Rockafellar duality: weak duality; strong duality under a constraint qualification
- [ ] Lagrangian duality for `min f₀ x` s.t. `fᵢ x ≤ 0`, `A x = b` on `ℝⁿ`: weak duality
- [ ] Slater's condition implies strong duality and existence of a dual solution
- [ ] KKT conditions: sufficient for convex problems; necessary under Slater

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
