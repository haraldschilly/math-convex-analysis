# M21-A. Legendre functions

Source: [R, Section 26]: Theorems 26.1, 26.3-26.6, Lemmas 26.2, 26.7 and their corollaries. The rules are those of
`research/m19/common-brief.md` (read "M21" for "M19") and `AGENTS.md`, also `verify/check_site.sh`. The notes below are
the lead's sketch, not checked; verify each claim against the source and by proof.

Existing API: `Subdifferential.lean`, `Conjugate.lean`, `FenchelMoreau.lean`, `Gradient.lean`, `UniformConvexity.lean`
(conjugates of strongly convex functions), `BregmanDistance.lean`, `BregmanProx.lean`
(`exists_strongDual_forall_le_of_mem_interior`, `mem_interior_iff_of_isMinOn_add`), the finite-dimensional results on
relative interiors and on differentiability of convex functions with a unique subgradient. Search before you write.

Suggested file: `LegendreFunction.lean`, split if it passes about 1,200 lines.

1. **Definitions**: essentially smooth, essentially strictly convex, Legendre type, for `f : H -> EReal`. Decide the form
   first. Rockafellar's three conditions (interior not empty, differentiable there, gradients blow up at the boundary)
   are the definition a reader expects; "the subdifferential has at most one element at each point" is equivalent in
   finite dimension only (Theorem 26.1). In Hilbert spaces the notions of Bauschke, Borwein and Combettes (2001)
   differ. Finite dimension is enough for the main theorems; prove what needs no dimension without it.
   Essentially strictly convex: strictly convex on every convex subset of `dom (subdifferential f)`.
2. **Theorem 26.1**: the subdifferential is single-valued iff `f` is essentially smooth; then it is the gradient in the
   interior and empty elsewhere. This may need [R, Theorem 25.6] or a direct argument for one direction: at a boundary
   point with a subgradient, the normal cone gives unbounded subgradients, so a contradiction to single-valued; but
   condition (c) needs a bounded sequence of gradients. Record what is used. **Lemma 26.2** (directional form) if short.
3. **Theorem 26.3**: essentially strictly convex iff the conjugate is essentially smooth. **Corollary 26.3.1**.
4. **Theorems 26.4, 26.5**: the conjugate on the range of the gradient, `f* (grad f x) = <x, grad f x> - f x`; the gradient
   of a function of Legendre type is a homeomorphism from `interior (dom f)` onto `interior (dom f*)` with inverse
   `grad f*`. State it with Mathlib's bundled maps where this is usable (`OpenPartialHomeomorph` or `Set.BijOn` with
   continuity), and give the pointwise forms.
5. **Theorem 26.6, Lemma 26.7** (finite differentiable functions on the whole space, cofinite) and Corollaries 26.3.2,
   26.3.3 if they follow shortly.
6. **Bregman distances of Legendre functions**, for the later packages: `B(x, y) = B*(grad f y, grad f x)`; `B(., y)`
   vanishes only at `y`; the Bregman step (`IsMirrorStep`) for a Legendre function has its solution in the interior,
   as an easier form of `existsUnique_isMirrorStep_mem_interior`, if the hypotheses become simpler for the user.
7. **Examples**: `|.|^2 / 2`, the negative entropy on the nonnegative orthant (conjugate: sum of `exp (y i - 1)`), the
   Burg entropy `- sum log x i`; one function that is not essentially smooth. In `verify/NonVacuity.lean` or the file.

Check whether each printed statement holds in degenerate cases (empty interior, dimension 0, `f*` with empty interior,
closed but not proper: Theorem 26.5 says "closed convex", not "proper"). If one fails, follow the rule on findings.

ReasBook formalizes Rockafellar's book completely (branch `v4.26.0`): look at how it states Section 26 and say in the
docstring how the statements relate; do not adapt proofs without attribution.

Not in this package: Sections 25 beyond what is needed, the non-Euclidean proximal gradient method (package B).
