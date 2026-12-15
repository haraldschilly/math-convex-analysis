# Package M18-E: αBB underestimators

Read `research/m18/common-brief.md` first; its rules apply. Sources (check data at Crossref, add to
`docs/references.bib`): I. P. Androulakis, C. D. Maranas, C. A. Floudas, *αBB: A global optimization method for
general constrained nonconvex problems*, J. Global Optim. 7 (1995); C. D. Maranas, C. A. Floudas, *Global minimum
potential energy conformations of small molecules*, J. Global Optim. 4 (1994) (the maximal separation); C. S.
Adjiman, S. Dallwig, C. A. Floudas, A. Neumaier, *A global optimization method, αBB, for general twice-differentiable
constrained NLPs — I. Theoretical advances*, Comput. Chem. Eng. 22 (1998) (rigorous α from interval Hessians;
Gerschgorin and scaled Gerschgorin). Use public versions where they exist; state results from first principles if a
paper is not accessible and say so.

## Existing API (reuse)
- `DampedNewton.lean`: strong convexity from Hessian lower bounds on convex sets (`strongConvexOn_of_hessian`,
  `strictConvexOn_of_hessian`, integrated Hessian bounds); `CubicNewton.lean` (Hessian symmetry);
  `ConcaveMinimization.lean` (`convexMinorants`, `convexEnvelope`); `BranchAndBound.lean` (consistency, boxes,
  [HT, Theorem IV.3]); `McCormick.lean` (package M18-D, if committed); the interval files (`IntervalLinearSystems`
  `matrixIcc`/`matrixBox`, `MMatrices`, `IntervalArithmetic`) for interval Hessians.

## Content, in priority order
1. **The αBB underestimator** `L x = f x + α ∑ᵢ (lᵢ - xᵢ)(uᵢ - xᵢ)` on a box `[l, u] ⊆ ℝⁿ` (EuclideanSpace or
   `Fin n → ℝ`, as the library does for boxes): `L ≤ f` on the box, `L = f` at the vertices; `L` is convex on the box
   when `∇²f x + 2α I ⪰ 0` on the box (i.e. `α ≥ max(0, -λ_min/2)`); the **maximal separation**
   `max (f - L) = α ∑ (uᵢ - lᵢ)² / 4`, attained at the center. Also the nonuniform-`αᵢ` variant if free.
2. **Rigorous α from an interval Hessian** (Adjiman et al.): if every Hessian on the box lies in an interval matrix
   `[H̲, H̄]`, then the Gerschgorin bound `λ_min ≥ minᵢ (H̲ᵢᵢ - ∑_{j≠i} max(|H̲ᵢⱼ|, |H̄ᵢⱼ|))` gives a valid `α`; reuse the
   interval matrix API; Gerschgorin's theorem for symmetric real matrices may be in Mathlib (`Matrix.eigenvalue`
   / `gershgorin` — search) — use it.
3. **Convergence of αBB branch and bound**: the separation tends to `0` as the box shrinks, so the bound is
   consistent and the convergence theorem of `BranchAndBound.lean` applies for `C²` objectives on a box with a closed
   feasible set; with the interval-Hessian α the whole method is rigorous.
4. Optional: the comparison with the McCormick envelope for `x y` (αBB with `α = 1/2` on a box is weaker than
   McCormick's) as a remark or a small lemma.

## Non-vacuity
`verify/NonVacuity.lean`: `f x = x³ - x` or `sin` on an interval with a concrete α, the separation at the center, and
the convergence theorem applied.

File: `AlphaBB.lean`. Mathlib search terms: Gershgorin, alphaBB, convex underestimator, Hessian eigenvalue bound.
Finish as in the common brief; tick item M18-E in ROADMAP.
