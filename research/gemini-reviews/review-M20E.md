**Overall verdict:** **No Lean statement in commit `79b51af` is false or vacuous.** Every new and modified theorem is mathematically sound, handles degenerate cases (`∅`, dimension 0, full set, empty index types) properly, and preserves exact signatures for all moved/rederived declarations (`ConcaveOn.le_apply_add_smul_of_forall_le`, `finite_extremePoints_polyhedron`, `IsPolyhedralSet.finite_extremePoints`, `extremePoints_convexHull_add_hull_subset`, `ConcaveOn.exists_mem_extremePoints_le_polyhedron`, `exists_mem_extremePoints_isComplementaritySolution`). In `ConcaveOn.sInf_image_extremePoints`, the junk value of `Real.sInf` is explicitly documented and harmless because `C.Nonempty ↔ (C.extremePoints ℝ).Nonempty` and `BddBelow (f '' C.extremePoints ℝ) ↔ BddBelow (f '' C)`, so both sides either are genuine infima or hit the default `0` simultaneously.

*(Unverified against the printed book: the exact numbering, wording, and remark placement of `[R, Corollaries 6.5.1, 6.5.2]`, `[R, Theorem 18.3, Corollary 18.3.1, Theorem 18.5, Corollaries 18.5.1–18.5.3]`, `[R, Theorem 19.1, Corollary 19.1.1]`, `[R, Theorem 22.7]`, and `[R, Theorem 32.3, Corollaries 32.3.1–32.3.4]` were not checked against the book text here.)*

---

### Findings

1. **[MinkowskiTheorem.lean](ConvexAnalysis/MinkowskiTheorem.lean#L595-L614), `ConcaveOn.exists_mem_extremePoints_inter_apply_le`**
   - **Severity:** missing generality or API
   - **What is wrong:** The theorem assumes `[FiniteDimensional ℝ E]` solely to obtain `IsClosed (M : Set E)` (line 600) so that `C ∩ M` is closed. However, `[FiniteDimensional ℝ (vectorSpan ℝ C)]` already suffices (matching every other theorem in `MinkowskiTheorem.lean` except the polyhedrality equivalence, where full finite dimension is genuinely needed). Given `z ∈ C ∩ M` (obtained from `hx : x ∈ C` via `Convex.eq_add_inter_of_codisjoint`), one has `C ∩ M = C ∩ {y | y - z ∈ (vectorSpan ℝ C ⊓ M : Submodule ℝ E)}`, and `vectorSpan ℝ C ⊓ M` is finite-dimensional, hence closed in any `[T2Space E]` (`Submodule.closed_of_finiteDimensional`), without assuming `M` itself is closed in `E`.
   - **Concrete fix:** Replace `[FiniteDimensional ℝ E]` by `[FiniteDimensional ℝ (vectorSpan ℝ C)]`, deduce `IsClosed (C ∩ M)` via `C ∩ M = C ∩ {y | y - z ∈ (vectorSpan ℝ C ⊓ M : Submodule ℝ E)}` and `(vectorSpan ℝ C ⊓ M).closed_of_finiteDimensional`, and update the corresponding sentence in the module docstring (lines 55–56).

2. **[Faces.lean](ConvexAnalysis/Faces.lean#L185-L188), `finite_setOf_isExtreme_convexHull_add_hull`, and [Faces.lean](ConvexAnalysis/Faces.lean#L425-L427), `IsPolyhedralSet.finite_setOf_isExtreme`**
   - **Severity:** citation
   - **What is wrong:** Both docstrings write `the step from (c) to (b) in [R, Theorem 19.1][R]` and `the step from (a) to (b) in [R, Theorem 19.1][R]`. Neither phrase matches any regex in `TAGS` of [book_index.py](site/book_index.py#L123-L138), so both one-way implications will appear **untagged** on the `[R, Theorem 19.1]` row and sort *ahead* of the equivalences `isPolyhedralSet_iff_finite_setOf_isExtreme` and `isPolyhedralSet_iff_exists_finset` (which are tagged `part`).
   - **Concrete fix:** Change the phrases to `part of [R, Theorem 19.1][R], (c) ⇒ (b)` and `part of [R, Theorem 19.1][R], (a) ⇒ (b)` so `book_index.py` assigns the `part` tag.

3. **[MinkowskiTheorem.lean](ConvexAnalysis/MinkowskiTheorem.lean#L356-L358), `Convex.eq_convexHull_extremePoints_add_recessionCone`**
   - **Severity:** citation
   - **What is wrong:** The docstring writes `a consequence of [R, Theorem 18.5][R]`. The word `consequence` is not in `TAGS` of [book_index.py](site/book_index.py#L123-L138), so this weaker form will appear untagged alongside the primary statement `Convex.eq_convexHull_extremePoints_add_hull_extremeDirections`.
   - **Concrete fix:** Change `a consequence of [R, Theorem 18.5][R]` to `variant of [R, Theorem 18.5][R]` (or `part of` / `special case of` per `AGENTS.md`).

4. **[PolyhedralSet.lean](ConvexAnalysis/PolyhedralSet.lean#L92-L93), module docstring**
   - **Severity:** documentation
   - **What is wrong:** The module docstring still states `*Not formalized*: condition (b), on finitely many faces, in [R, Theorem 19.1][R], and the formulas for the sets in Theorems 19.6 and 19.7 of the book.`, contradicting the updated docstring of `isPolyhedralSet_iff_exists_finset` at [PolyhedralSet.lean](ConvexAnalysis/PolyhedralSet.lean#L399-L400), which points to `isPolyhedralSet_iff_finite_setOf_isExtreme`.
   - **Concrete fix:** Remove condition (b) of `[R, Theorem 19.1][R]` from `*Not formalized*` (or move a reference to `ConvexAnalysis.Faces` / `ConvexAnalysis.MinkowskiTheorem` into `*Use*`).

5. **[Faces.lean](ConvexAnalysis/Faces.lean#L207-L260) and [MinkowskiTheorem.lean](ConvexAnalysis/MinkowskiTheorem.lean#L466-L479), `extremeDirections` API and `PointedCone.hull_eq_of_forall_isFaceOf`**
   - **Severity:** missing generality or API / proof simplification
   - **What is wrong:** `extremeDirections` is defined without basic structural lemmas:
     1. `extremeDirections_empty : extremeDirections (∅ : Set E) = ∅`
     2. positive-scaling invariance `smul_mem_extremeDirections : 0 < c → d ∈ extremeDirections C → c • d ∈ extremeDirections C` (which is needed whenever callers treat `extremeDirections C` as classes up to positive multiples)
     3. characterization for cones: `mem_extremeDirections_pointedCone_iff : d ∈ extremeDirections (K : Set E) ↔ d ≠ 0 ∧ (PointedCone.hull ℝ {d}).IsFaceOf K`, which holds for *every* `PointedCone ℝ E` without `IsClosed K`, salience, or finite dimension (since `y ∈ H ⊆ K` and `y ∈ openSegment ℝ 0 (2 • y)` put both `0` and `2 • y` in `H`, forcing `y = 0`).
     Using (3) also shortens lines 466–479 of `PointedCone.hull_eq_of_forall_isFaceOf` in `MinkowskiTheorem.lean`.
   - **Concrete fix:** Add these three lemmas in `Faces.lean` and use `mem_extremeDirections_pointedCone_iff` in `PointedCone.hull_eq_of_forall_isFaceOf`.

6. **[MinkowskiTheorem.lean](ConvexAnalysis/MinkowskiTheorem.lean#L373-L387), `Convex.extremePoints_nonempty_iff`**
   - **Severity:** missing generality or API
   - **What is wrong:** The forward direction of the equivalence ("a closed convex set with an extreme point contains no line") holds in every real topological vector space without `[T2Space E]`, `[FiniteDimensional ℝ (vectorSpan ℝ C)]`, or `hne : C.Nonempty` (as the proof at lines 377–383 already shows), but it is only available inside the finite-dimensional `iff`.
   - **Concrete fix:** Factor out the forward direction as a standalone lemma in any real TVS (e.g., `Convex.eq_zero_of_forall_add_smul_mem_of_mem_extremePoints`) and call it in `Convex.extremePoints_nonempty_iff`.

7. **[RelativeInterior.lean](ConvexAnalysis/RelativeInterior.lean#L166-L174), `Convex.intrinsicInterior_subset_intrinsicInterior_of_subset_intrinsicClosure`**
   - **Severity:** citation
   - **What is wrong:** The docstring begins `Part of [R, Corollary 6.5.2][R], in every real topological vector space, with the closure of C in its affine hull...`. Because it modifies the hypothesis (`intrinsicClosure` in place of `closure` and drops convexity of `D` in arbitrary dimension) rather than proving one conjunct of Corollary 6.5.2, `Variant of` fits better than `Part of`.
   - **Concrete fix:** Change `Part of [R, Corollary 6.5.2][R]` to `Variant of [R, Corollary 6.5.2][R]`.

8. **[NonVacuity.lean](verify/NonVacuity.lean#L22430-L22443), witness for `Convex.intrinsicInterior_subset_intrinsicInterior`**
   - **Severity:** documentation
   - **What is wrong:** The witness tests `Convex.intrinsicInterior_subset_intrinsicInterior` on the nonconvex set `D = {0, 1} ⊆ closedBall (0 : ℂ) 1`. While the hypotheses are indeed satisfied, `intrinsicInterior ℝ ({0, 1} : Set ℂ) = ∅` (since `affineSpan ℝ {0, 1}` is the real line), so the conclusion `intrinsicInterior ℝ {0, 1} ⊆ intrinsicInterior ℝ (closedBall 0 1)` holds trivially as `∅ ⊆ _`.
   - **Concrete fix:** Use a nonconvex subset with nonempty relative interior, e.g. `D = closedBall (0 : ℂ) (1 / 2) ∪ {1}`, where `0 ∈ intrinsicInterior ℝ D`.

9. **[CONTENTS.md](CONTENTS.md#L40) and [ROADMAP.md](ROADMAP.md#L5444-L5476)**
   - **Severity:** documentation
   - **What is wrong:** Three small prose precision issues:
     1. [CONTENTS.md](CONTENTS.md#L40) writes `closed convex sets without lines are generated by their extreme points and extreme directions, or extreme points and recession cone (Rockafellar, Theorem 18.5), and exactly these have extreme points` — omitting `nonempty` (the empty set contains no line and has no extreme point).
     2. [ROADMAP.md](ROADMAP.md#L5446-L5448) summarizes `exists_pos_smul_mem_of_mem_extremeDirections` (`[R, Corollary 18.3.1]`) right after `(in every vector space, any V, U)` without mentioning the boundedness-along-half-lines hypothesis on `V`, and at lines 5452–5454 does not distinguish that `isPolyhedralSet_iff_finite_setOf_isExtreme` (and currently `exists_mem_extremePoints_inter_apply_le`) requires finite dimension of the ambient space rather than only the affine hull.
     3. In the M20 summary ([ROADMAP.md](ROADMAP.md#L5473-L5475)), the summary of package (C) omits strict complementarity (`StrictComplementarity.lean`).
   - **Concrete fix:** Add `nonempty` in `CONTENTS.md`; note the boundedness hypothesis on `V` and the ambient finite-dimension requirement of Theorem 19.1's converse in `ROADMAP.md` (M20-E), and mention strict complementarity in the `(C)` clause of the M20 summary.

10. **[MinkowskiTheorem.lean](ConvexAnalysis/MinkowskiTheorem.lean#L113-L121), `IsExtreme.image_affineMap`**
    - **Severity:** missing generality or API
    - **What is wrong:** `IsExtreme.image_affineMap` is a general algebraic lemma on faces (no topology or finite dimension), placed at the top of `MinkowskiTheorem.lean` instead of [Faces.lean](ConvexAnalysis/Faces.lean), where all other `IsExtreme` lemmas live.
    - **Concrete fix:** Move `IsExtreme.image_affineMap` to `Faces.lean`.

*(Everything else reviewed—including `FINDINGS.md`, `DESIGN.md`, `GETTING_STARTED.md`, `StrictComplementarity.lean`, `PolyhedronVertices.lean`, `SpecialConcaveProblems.lean`, `ConcaveMinimization.lean`, and the remaining proofs in `Faces.lean`, `MinkowskiTheorem.lean`, and `RelativeInterior.lean`—is clean and accurate.)*
