# M21-E. Alternating minimization

Source: [Beck, Chapter 14]: Lemma 14.1, Definition 14.2, Theorem 14.3, Examples 14.4, 14.5, Lemma 14.7, Corollary 14.8,
Theorems 14.9, 14.11, Lemmas 14.13, 14.14, Theorem 14.15. The rules are those of `research/m19/common-brief.md` and
`AGENTS.md`. The notes are the lead's sketch; verify each claim.

Existing API: `PALM.lean` (two blocks, proximal), Gauss-Seidel type results for linear systems, the recursion lemma of
[Beck, Lemma 10.70] in `NonEuclideanGradient.lean` (`le_div_of_sq_le_mul_sub`), the gradient mapping of the proximal
gradient method, separable sums (`LegendreExamples.lean` and the calculus of subdifferentials), optlib's block
coordinate descent (for comparison).

Suggested files: `AlternatingMinimization.lean`, `AlternatingMinimizationExamples.lean`.

1. **Definitions**: blocks as a dependent product over `Fin p` (`PiLp 2` where the inner product matters), the run as a
   predicate on iterates and subiterates (`Function.update`), coordinate-wise minima. Lemma 14.1 (runs exist).
2. **Theorem 14.3** (limit points are coordinate-wise minima if the block minimizers are unique). **The lead suspects that it is
   false as printed**: it assumes `F` closed and continuous on its domain, not that the domain is a product. In the limit
   `F (x_1, x_2^k, ...)` can be infinite for every `k` and finite at the limit. Candidate in the plane: domain `D` = the
   wedge `{0 <= a <= 1, a / 2 <= b <= a}` together with the segment `[-1, 0] x {0}`, `F (a, b) = a + b` on `D`. From `(1, 1)`
   the method gives `(1, 1/2), (1/2, 1/2), (1/2, 1/4), ...`, or the like, with limit `(0, 0)`, which is not a
   coordinate-wise minimum since `F (-1, 0) < 0`; all block minimizers seem to be unique. Check it with care, then
   prove the counterexample in Lean, prove the theorem for a product domain (or under a weaker condition that the proof
   needs), and look for a convex counterexample with three blocks or larger blocks. See what Bertsekas, whom Beck cites,
   assumes (a product of closed convex sets, as far as the lead remembers). Then `FINDINGS.md`.
3. **Composite model**: coordinate-wise minima of `f + sum g_i` are stationary (Lemma 14.7), Corollary 14.8; for convex `f`
   limit points are minimizers without uniqueness (Theorem 14.9).
4. **Rates** for convex `f`: Theorem 14.11 for `p` blocks, Theorem 14.15 for two blocks with `min {L_1, L_2}`; the bounded
   level sets enter through the distance of the sublevel set of `x 0` to one point or to points that depend on the iterate
   (compare `sub_le_div_of_descent`). Recompute the constants; the maximum of two terms comes from a recursion lemma
   ([Beck, Lemma 11.17]); put it next to the other recursion lemmas.
5. **Examples**: Powell's cycling example (Example 14.4) with exact iterates as far as this is short: a run whose limit points are
   not stationary; the nonsmooth convex function of Example 14.5, stuck at every point of a line.

Not in this package: block proximal gradient methods (Chapter 11), block conditional gradient.
