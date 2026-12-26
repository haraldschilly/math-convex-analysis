# M21-B. Non-Euclidean gradient and proximal gradient methods, V-FISTA

Source: [Beck, Section 10.9] (Lemmas 10.61, 10.65, 10.66, 10.69, 10.70, Theorems 10.67, 10.71, Examples 10.62-10.64,
10.73, 10.74, Assumptions 10.77, 10.78, Theorem 10.81) and [Beck, Theorem 10.42] (V-FISTA). The rules are those of
`research/m19/common-brief.md` and `AGENTS.md`. The notes below are the lead's sketch; verify each claim.

Existing API: `BregmanDistance.lean`, `BregmanProx.lean` (`IsMirrorStep`, its existence theorems), `MirrorDescent.lean`,
`EntropicMirrorDescent.lean`, `EssentiallySmooth.lean`, `LegendreFunction.lean` (package A), `Algorithms.lean` and
`FistaConvergence.lean` (proximal gradient, FISTA, descent lemma), the backtracking results
(`backtrack_steps_spec`), Nesterov's constant step scheme for strongly convex functions (search
`IsOptimalMethodRun`), `ClarkeBanach.lean` (dual norms). Search before you write; the descent lemma for a norm that is
not Euclidean may exist or be a small generalization.

Suggested files: `NonEuclideanGradient.lean` (1), `BregmanProxGradient.lean` (2, 3), V-FISTA next to FISTA (4).

1. **Non-Euclidean gradient method** on a real normed space, derivative in the dual: the step
   `x - (|f'(x)| / L) v` with `|v| <= 1` and `f'(x) v = |f'(x)|`. In a general normed space such a `v` need not exist (it
   does in reflexive ones); take it as a hypothesis of the run, or allow an approximate `v` if this costs nothing.
   Sufficient decrease, the nonconvex result (Theorem 10.67), the `O(1/k)` rate for convex `f` (Theorem 10.71) with a
   bound of the distance to minimizers only on the sublevel set of `x 0`. Examples: greedy coordinate descent as the
   case of the `l1` norm (Example 10.73), with a comparison of the two smoothness constants for a quadratic function
   (Example 10.74), as far as it is short.
2. **Bregman proximal gradient method** (Theorem 10.81): run predicate from `IsMirrorStep` with `g = f'(x k)`;
   monotone values; `F (x N) - F u <= max L * B(u, x 0) / N` for every comparison point `u`. Beck's Assumption 10.78 lacks
   the condition found in M19-F (`BregmanProx.lean`, the counterexample to [Beck, Lemma 9.7]), so his statement that the
   method is well defined is false as printed, too, if the counterexample can be brought into this form. Check this;
   if so, extend the entry in `FINDINGS.md`. The runs with backtracking (procedure B5).
3. **Relative smoothness** (Bauschke, Bolte, Teboulle 2017; Lu, Freund, Nesterov 2018): replace the norm by the
   condition that `L w - f` is convex, so that `f x <= f y + f'(y) (x - y) + L B(x, y)`. Prove the theorem of item 2 in
   this generality first, if the norm version then is a corollary (it is one when `w` is strongly convex). Convergence of the
   iterates for Legendre kernels only if short. The steps exist without strong convexity of `w`:
   `IsLegendre.existsUnique_isMirrorStep` (condition on `int (dom w*)`, covers the Burg entropy),
   `IsLegendre.existsUnique_isMirrorStep_of_isCofinite`, and `IsEssentiallySmooth.existsUnique_isMirrorStep_of_isBounded` in
   normed spaces (`LegendreFunction.lean`); runs built from them are left to this package. With relative strong convexity the linear rate, if short. One concrete
   example where `f` has no Lipschitz gradient, for instance a Poisson type objective with the Burg entropy
   (`LegendreExamples.lean`).
4. **V-FISTA**: `F (x k) - F* <= (1 - 1 / sqrt k)^k (F (x 0) - F* + s / 2 |x 0 - x*|^2)` for `s`-strongly convex `f`, in
   Hilbert spaces; compare with what the library has for Nesterov's constant step scheme with `g = 0`, and derive one from
   the other if possible. The printed statement writes the bound at a minimizer; a comparison with any point is possible only
   if the proof gives it.

Look at ReasBook's version of [Beck, Chapter 10] (branch `v4.30.0`) and record how the statements relate.

Non-vacuity: a run of 2 with the entropy on the simplex and of 1 in the `l1` norm, on concrete data.

Not in this package: the block methods of Chapters 11 and 12, stochastic variants, accelerated Bregman methods.
