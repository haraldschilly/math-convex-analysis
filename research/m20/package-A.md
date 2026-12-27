# M20-A. Exact calculus with polyhedral terms

Sources: [R, Theorems 11.3, 16.3, 16.4, 20.1, 20.2, 23.8, 23.9, 31.1, Corollaries 23.8.1, 31.2.1]; [BC, Fact 15.25, Theorem 15.27 (ii), (iii),
Corollary 15.28 (ii), Theorem 16.47 (ii), (iii), Corollary 16.53 (ii)]. Rules: `research/m19/common-brief.md`, `AGENTS.md`. Background:
`survey.md`, Sections 4 and 6. The sketches are hand arguments; verify each step. The drafts were not compiled.

Existing API: `exists_nonneg_sum_smul_eq_of_forall_le` (`PolyhedralDuality.lean`), `RelativeInterior.lean`, `IsPolyhedralFun`, and the shared
steps from dual attainment to the other rules in `ConjugateCalculus.lean` and `Conjugate.lean`. Do not repeat these steps.

Suggested files: `PolyhedralSeparation.lean`, `PolyhedralQualification.lean`.

1. **Proper separation**, finite dimension. If `0 ∉ ri S` for a nonempty convex `S`, some functional is nonnegative on `S` and positive
   somewhere on it. Then [R, Theorem 11.3] as an equivalence for two sets. PaperLib (`RelativeInteriorSeparation`) has it in inner product spaces.
2. **Separation from a polyhedron** [R, Theorem 20.2], as an equivalence; proof in `survey.md`, Section 4.
   ```lean
   theorem exists_separation_polyhedron_of_disjoint_intrinsicInterior [FiniteDimensional ℝ E] {κ : Type*} [Finite κ]
       (c : κ → E →L[ℝ] ℝ) (d : κ → ℝ) {D : Set E} (hD : Convex ℝ D) (hC : ∃ x, ∀ j, c j x ≤ d j)
       (hdisj : ∀ x ∈ intrinsicInterior ℝ D, ∃ j, d j < c j x) (hne : D.Nonempty) :
       ∃ (w : E →L[ℝ] ℝ) (β : ℝ), (∀ x, (∀ j, c j x ≤ d j) → w x ≤ β) ∧ (∀ x ∈ D, β ≤ w x) ∧ ∃ x ∈ D, β < w x
   ```
3. **Duality.** For convex `f : H → EReal`, `g : K → EReal` and `L : H →L[ℝ] K`, the dual attains the primal value in each case:
   - (a) `g` polyhedral, a point of `dom g` in `intrinsicInterior ℝ (L '' dom f)`. Reduce to finite dimension: `g` factors through finitely many
     functionals, and the property "every segment from a point of the set to `y₀` can be prolonged in the set" passes to linear images
     ([R, Theorem 6.4] turns it back into a relative interior).
   - (b) `f` and `g` polyhedral, `dom g ∩ L '' dom f` nonempty. Farkas alone, any dimension.
   - (c) `K` finite-dimensional, `ri (dom g)` meets `ri (L '' dom f)`; `f`, `g` not lower semicontinuous. The same argument with proper separation.
   State the result like the theorem of `FenchelRockafellar.lean`, so that the shared steps apply. Decide what is assumed on the value `⊥`; it
   should follow from a primal value above `⊥` where possible.
4. **Consequences** for (a), (b), (c): the conjugate of `f + g ∘ L` and of `g ∘ L` with attainment; the sum and chain rules for `∂`; the case
   `L = id`; normal cones of intersections. For finite sums [R, Theorem 20.1]: `k` polyhedral terms with `dom`, the others with
   `ri (dom)`; group the terms with `IsPolyhedralFun.sum` and [R, Theorem 6.5].
5. **An application:** optimality conditions for `min f x` subject to finitely many affine inequalities, `f` convex with values in `EReal`, if
   a feasible point lies in `ri (dom f)`. Compare with `PolyhedralDuality.lean`, where the objective is real-valued, and say which
   statements there follow now. Do not rewrite that file in this package.

**Witnesses** (`verify/NonVacuity.lean`)
- (a) where neither (c), `sri` nor continuity applies: on `ℝ²`, `f (x, y) = -√(1 - x²)` for `y = 0`, `|x| ≤ 1`, `⊤` elsewhere, and `g` the
  indicator of `{y ≥ 0}`. The relative interiors of the domains are disjoint and the cone of the difference of the domains is a half-plane.
- (b) the indicators of `[0, 1]` and `[-1, 0]`.
- Sharpness: the unit disc around `(0, 1)` and the line `y = 0` meet only in `0`. The line is polyhedral, but `0` is not in the relative interior
  of the disc, and the sum rule fails at `0`. A counterexample theorem in the library.
- (c) for a function that is not lower semicontinuous: `f = 0` for `x₁ > 0`, `f 0 = 1`, `⊤` elsewhere.

**Compare** with ReasBook, branch `v4.26.0` (`Chap04/section20_part11`, `section20_part14`, `Chap06/section31_part9`), and TauCeti
(`FenchelRockafellar/Intrinsic`, `Subdifferential/Sum/Intrinsic`), which has (c) without a hypothesis on `⊥`. Nothing needs to be adapted.

**If confirmed**, record in `FINDINGS.md` (weaker hypotheses): [BC, Fact 15.25] and its consequences hold without finite dimension of `H` and
`K` and without lower semicontinuity of `f`.

**Left out:** the dual qualification (conjugate domains), which needs [R, Theorem 19.2]: package C.
