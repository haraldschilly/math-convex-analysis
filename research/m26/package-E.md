# M26-E. Generalized Jacobians and the Lipschitz inverse function theorem

Sources: [Clarke, Definition 2.6.1, Propositions 2.6.2, 2.6.4, 2.6.5, Theorem 2.6.6, Theorem 7.1.1 with the implicit function theorem that
follows it]; compare [RW, Theorem 9.62, Corollary 9.63]. Rules: `research/m19/common-brief.md`, `AGENTS.md`. Background: `survey.md`,
Sections 4 and 5. The sketches are hand arguments; verify each step.

Existing API: `ClarkeGradientLimits.lean`, Lebourg's theorem and the closed graph in `ClarkeBanach.lean`, item 1 of package B,
`ConservativeField.lean`, Mathlib's `Rademacher.lean`.

Suggested files: `ClarkeJacobian.lean`, `LipschitzInverse.lean`.

1. **Definition** `jacobianLimits F x S`, `clarkeJacobian F x` (drafts in `survey.md`), for maps between finite-dimensional normed spaces.
   Nonempty, compact, convex for `F` Lipschitz near `x`; norm bound by the Lipschitz constant (closed ball); closed graph and upper
   semicontinuity (use the hemicontinuity notion of Mathlib); `{F'}` for strictly differentiable `F`; for real-valued `F` it is
   `clarkeSubdifferentialDual`.
2. **Scalarization:** `∂_C (w ∘ F) x = {w ∘ A | A ∈ clarkeJacobian F x}` for functionals `w`, from the gradient formula with the null set
   where `F` is not differentiable. This contains [Clarke, Proposition 2.6.4]. Rows: inclusion in the product [Clarke, Proposition 2.6.2
   (e)].
3. **Null sets:** `clarkeJacobian F x = convexHull ℝ (jacobianLimits F x S)` for every null set `S`. Sketch in `survey.md`, Section 5, with
   `LipschitzWith.integral_lineDeriv_mul_eq`. Extend `F` to a globally Lipschitz map first. The book leaves the question open; later
   literature answers it. Read Warga (1981) or a paper that states it before citing. If this takes too long, keep items 4–6, which do not
   depend on it.
4. **Mean value theorem** [Clarke, Proposition 2.6.5]: `F y - F x` in the convex hull of `A (y - x)`, `A ∈ clarkeJacobian F z`, `z` on the
   segment. By separation, scalarization and Lebourg; closedness of the hull from compactness.
5. **Chain rules:** `∂_C (g ∘ F) x ⊆ conv {ζ ∘ A}` [Clarke, Theorem 2.6.6]; equality without the hull for `g` strictly differentiable at
   `F x`, by item 1 of package B and item 2.
6. **Inverse function theorem** [Clarke, Theorem 7.1.1] if all elements of `clarkeJacobian F x₀` are bijective; dimensions of domain and
   range equal, not necessarily the same space. State it with open sets and a Lipschitz inverse, or as `OpenPartialHomeomorph` with
   Lipschitz bounds in both directions, whichever fits Mathlib's inverse function theorem better. Surjectivity in a norm from an inner
   product on the range. Then the **implicit function theorem** from the map `(y, z) ↦ (y, H (y, z))`.
7. **Link to conservative Jacobians:** `clarkeJacobian F x ⊆ convexHull ℝ (J x)` for every conservative Jacobian `J` of `F`, from item 3
   with the null set of `IsConservativeMap.ae_eq_singleton_fderiv` and the closed graph of `J`. This is the vector-valued form of
   `IsConservativeField.clarkeSubdifferential_subset_convexHull`. Then revisit the two gaps in `ROADMAP.md` (equilibrium networks,
   backpropagation): state what the new theorem gives, do not rewrite these files.

**Witnesses:** `F (x, y) = (|x| + y, 2 x + |y|)` at `0`, an example of the book, or one of our own with a computed Jacobian; `|x|` on `ℝ`,
where every derivative near `0` is invertible but `0 ∈ clarkeJacobian`; a map for which `clarkeJacobian` is smaller than the product of the
rows, for instance `x ↦ (|x|, |x|)`.

**Adapt or compare:** PaperLib `ClarkeJacobian`, `ClarkeMeanValueExt`, `ClarkeInverse`; OptimizationDynamics `ClarkeJacobian`,
`ClarkeInverse` (both Apache-2.0). With scalarization first, items 4–6 should be much shorter than there. Item 3 was not found elsewhere.

**Left out:** infinite-dimensional Jacobians (Páles–Zeidan); coderivatives [RW, Theorem 9.62] (M25); semismooth Newton methods (separate
decision; PaperLib `Optimization/FirstOrder/SemismoothRoot`); [Clarke, Sections 7.2–7.8].
