# M21-F. Spectral functions

Source: [Beck, Chapter 7]: Definition 7.1, Theorem 7.9, Theorems 7.14, 7.15, 7.17, 7.18, 7.25, 7.26, 7.28, 7.29 and the tables
of examples. The rules are those of `research/m19/common-brief.md` and `AGENTS.md`. The notes are the lead's sketch;
verify each claim. This is a large package: finish part A before part B, with a commit after each.

Mathlib: `Matrix.IsHermitian.eigenvalues`, `LinearMap.IsSymmetric.eigenvalues` (sorted), the spectral theorem,
`LinearMap.singularValues` (`Analysis/InnerProductSpace/SingularValues.lean`), Birkhoff's theorem
(`Analysis/Convex/Birkhoff.lean`), the rearrangement inequality, the Frobenius norm and inner product on matrices, continuous
functional calculus. Check first what exists for the singular value decomposition and for trace inequalities in master
and in open pull requests (for example #32126, #41477), and in ReasBook (branch `v4.30.0`).

**Design decision first**: the space. Candidates: symmetric matrices as a submodule of matrices with the Frobenius inner product,
or symmetric operators on `EuclideanSpace` with the Hilbert-Schmidt inner product. `ConvexFun`, `fenchelConjugate` and
`prox` need a real inner product space. Choose the one with the least friction for users who have a `Matrix`, avoid
global instances that clash with Mathlib's, and record the reason in `DESIGN.md`.

Part A, symmetric matrices (`SpectralFunction.lean`):
1. **Fan's inequality** `tr (X Y) <= <l X, l Y>` with ordered eigenvalues (doubly stochastic matrix of the squared entries of an
   orthogonal matrix, Birkhoff, rearrangement), with the case of equality at least in the direction used for proximal operators.
2. **Symmetric functions**: conjugates of functions invariant under a set of orthogonal maps (Theorem 7.9; in Hilbert spaces),
   permutation symmetric functions; `(f o l)* = f* o l`; `f o l` is closed and convex iff `f` is; the proximal operator
   `U diag (prox_f (l X)) U^T` for every diagonalization.
3. **Examples**: `- log det`, the negative entropy of eigenvalues, the largest eigenvalue, the trace norm, the projection onto the
   positive semidefinite cone and onto the spectahedron, as far as the vector results are in the library
   (`LegendreExamples.lean`, `EntropicMirrorDescent.lean`, projections onto the simplex). At least one with concrete data.
   Subdifferential of a spectral function if it follows shortly from the conjugate.

Part B, rectangular matrices (`SingularValueFunction.lean`): von Neumann's trace inequality; conjugates, convexity and proximal operators
of `f o s` for absolutely symmetric `f`; the nuclear norm with singular value thresholding as proximal operator, Ky Fan and
Schatten norms as norms if short. The route through the symmetric matrix `[0 X; X^T 0]` and part A may save a second proof.
If part B is too long, leave a precise record in `ROADMAP.md`.

Do not follow the order and wording of the book's tables of examples (Copyright section of `AGENTS.md`).
