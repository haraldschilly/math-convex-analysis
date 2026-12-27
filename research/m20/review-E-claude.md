# Review of M20-E

Reviewed: commit 79b51af against e227697. I found no false or vacuous statement, and no moved theorem lost content. The findings concern missing lemmas, citation tags, some sentences in the texts, and duplication. "Compiled" means that I checked it in Lean in a scratch file.

## Findings

### Statements and API

**1. `extremeDirections` lacks its basic lemmas.** (`Faces.lean`; all four proposals compiled, 5 to 20 lines each)
- **Scaling:** `0 < c → d ∈ extremeDirections C → c • d ∈ extremeDirections C`. The docstring relies on "directions up to positive multiples", but no lemma says so.
- **Recession cone:** `extremeDirections C ⊆ extremeDirections (recessionCone C)` for closed convex `C`. [R, Section 18] states this just before Theorem 18.1. The package proves only `⊆ recessionCone C`. The docstrings explain that the converse fails, but do not mention the stronger inclusion.
- **Sets with lines:** if `v ≠ 0` and `v`, `-v` are directions of recession, then `extremeDirections C = ∅`. This is the book's remark after Corollary 18.3.1. The library has the counterpart for extreme points only inside `Convex.extremePoints_nonempty_iff`.
- **Simple sets:** `∅`, a point, and dimension 0 have no extreme directions.

**2. The relative interior of a polyhedron with equations is missing.** (`RelativeInterior.lean`)
- `intrinsicInterior_setOf_forall_le` covers inequalities only. A linear program in standard form, a simplex or an optimal face must first be rewritten with pairs of inequalities.
- *Proposal* (compiled, about 20 lines from the existing theorem): for `{x | (∀ k, a k x ≤ β k) ∧ ∀ l, e l x = f l}`, the relative interior consists of the points of the set that satisfy strictly each inequality that is not an equation on it.
- The brief wanted this description to be used in `StrictComplementarity.lean`, but the two new theorems there repeat the prolongation argument by hand. With the lemma I reproved the primal one. That proof is only slightly shorter, but it needs neither the convexity step nor the filter argument.

**3. [R, Theorem 32.3] is not available as an equality of infima for unbounded sets.** (`MinkowskiTheorem.lean`)
- The book states equality of the two suprema. The library has this form only for compact sets; for unbounded sets the user gets `∃ y, f y ≤ f x`, which is stronger but has to be converted.
- *Proposal* (compiled): `IsGLB (f '' C.extremePoints ℝ) m ↔ IsGLB (f '' C) m` under the hypotheses of `ConcaveOn.exists_mem_extremePoints_apply_le`. The proof is that of the compact case.

**4. The half-line hypothesis of `exists_pos_smul_mem_of_mem_extremeDirections` is weaker than the book's, so the theorem is slightly stronger. The docstring should say so.**
- The book asks that no half-line in `C` contains an unbounded set of points of `S`. The theorem asks this only for half-lines in the direction `d`.
- For this `d` the two conditions agree. The quantifier over all `x : E` adds nothing: if `{t | x + t • d ∈ V}` is unbounded above, then by convexity a half-line in direction `d` lies in `C`.
- The proof uses the bound only for the one half-line that is a face.

### Citations

**5. Three declarations appear in the index as full statements of a result.** (output of `site/book_index.py`)

| Declaration | Listed under | Problem | Tag |
|---|---|---|---|
| `IsPolyhedralSet.finite_setOf_isExtreme` | Theorem 19.1 | only (a) ⇒ (b) | "part of" |
| `finite_setOf_isExtreme_convexHull_add_hull` | Theorem 19.1 | only (c) ⇒ (b) | "part of" |
| `Convex.eq_convexHull_extremePoints_add_recessionCone` | Theorem 18.5 | a weaker consequence, as its docstring says | "variant of" |

- The words "the step from (a) to (b) in" and "a consequence of" match no tag.
- `ConcaveOn.exists_mem_extremePoints_isMinOn_of_isCompact_inter` (older) is also listed untagged under Corollary 32.3.1. It assumes lower semicontinuity and compact sublevel sets. Now that the real corollary is there, it should be "variant of".

### Texts

**6. FINDINGS: "for arbitrary `V` and `U`" is no gain over the book.** Theorem 18.3 is stated for any set `S` of points and directions. The gain is only the vector space without topology or dimension. *Proposal:* "holds in every real vector space; as in the book, `V` and `U` are arbitrary". The rest of the entry is right and fair, including the statement that nothing is claimed as new. The weaker hypothesis of finding 4 could be added.

**7. ReasBook also has a version of Theorem 18.8.** `MinkowskiTheorem.lean` and ROADMAP say "up to Theorem 18.7". `section18_part9.lean` on the version branch contains `theorem18_8_closedBoundedConvex_eq_sInter_tangentHalfspaces_exposedPoints`, for bounded sets and in a form with extreme points. Its Theorem 18.7 is also stated for bounded sets only. *Proposal:* "up to Theorem 18.8, Theorems 18.7 and 18.8 for bounded sets".

**8. The relation to TauCeti's proof should be described.**
- `MinkowskiCaratheodory.lean` there uses the same induction and the same case distinction: a point outside the relative interior lies in a face of smaller dimension; otherwise there is a direction in which the set is left both ways, or every `w` or `-w` is a direction of recession and the set is a point or a half-line.
- The Lean texts differ, and I cannot judge whether the proof was seen.
- *Proposal:* add to "Other libraries" that TauCeti's proof has the same structure. If the file was read beyond its statements, "statements read, nothing adapted" must be corrected.

**9. Smaller corrections.**
- **CONTENTS**, `MinkowskiTheorem.lean`: "exactly these have extreme points" is false for `∅`. Write "a nonempty closed convex set has an extreme point iff it contains no line".
- **`Faces.lean`, implementation notes:** "no result on the faces … of sets given by generators" overlooks Mathlib's `extremePoints_convexHull_subset`. Restrict the sentence to `conv V + cone U`.
- **Parabola:** the example of a set without extreme directions is the book's (Section 18, before Theorem 18.1). Cite it there.
- **`IsCompact.exists_finset_subset_extremePoints`:** the bound `n + 1` is in the docstring but not in the statement. Add the cardinality or a corollary; TauCeti has it.

### The milestone

**10. The M20 summary is accurate apart from three points.**
- **Open points:** [R, Theorem 18.1, Corollaries 18.1.1–18.1.3, Theorem 18.4] are neither formalized nor listed as left out. The survey leaves 18.1 to Mathlib #46264; ROADMAP should say this. Theorem 18.1 has a proof of about five lines in every topological vector space, without convexity of `D` (compiled). Corollary 32.3.2 is in the list of E but not in the final "Open" list.
- **Vague claim:** "of [R, Sections 18–20] the results used in optimization are there" cannot be checked. Name the missing results instead.
- **Coverage table:** the row for [R] still says "about 55%", the figure from before M20, although parts of Sections 9, 18–20, 27 and 32 were added. Recount it or date it.

**11. Duplication for the docking run**, by expected gain:
1. **From a line to `±d ∈ rec C`:** derived by hand in `Convex.extremePoints_nonempty_iff`, `PointedCone.hull_eq_of_forall_isFaceOf`, `Convex.eq_zero_of_forall_add_smul_mem_inter`, `ConcaveOn.exists_mem_extremePoints_le_polyhedron` and `Convex.linealitySpace_eq_bot_iff`. One lemma with the conclusion `d ∈ Convex.linealitySpace hC` serves all five.
2. **Prolonging a segment in a polyhedron:** the same filter argument is in `IsExtreme.eq_setOf_forall_eq` and in both new theorems on optimal faces (see finding 2).
3. **`V ⊆ conv V + cone U`:** proved inline three times in `PolyhedralSet.lean`, once in `PolyhedralConjugate.lean` and once in `ConcaveSuccessiveApproximation.lean`. `convexHull_subset_convexHull_add_hull` now exists, but in a later file; move it to `PolyhedralSet.lean`.
4. **`recessionCone_subset_singleton_of_isBounded`** is a special case of the new version for von Neumann bounded sets (compiled). Move the general one to `Recession.lean`.
5. **`convexHull_extremePoints_convexHull`** (`McCormick.lean`) follows from Minkowski's theorem without local convexity (compiled).
6. **`finite_extremePoints_lp`** (`BasicFeasible.lean`) follows from `isPolyhedralSet_setOf_mulVec_eq_and_nonneg` and `IsPolyhedralSet.finite_extremePoints` (compiled).
7. **The face in `subset_aux`:** 10 lines that Mathlib's `IsExposed.isExtreme` gives in about 4 (compiled).

## Usability tasks (all compiled)

| Task | Result |
|---|---|
| (i) linear function on a compact convex set | One term with the older `ConcaveOn.exists_mem_extremePoints_isMinOn`; needs `.concaveOn` and a proof of lower semicontinuity. A version for linear functionals, and this theorem in the goal table of `GETTING_STARTED.md`, would help. |
| (ii) finitely many faces of the simplex | One line: `isPolyhedralSet_simplex.finite_setOf_isExtreme`. |
| (iii) vertices of a box | Three lines with Mathlib's `extremePoints_pi` and `Set.extremePoints_Icc`. The second is not available after `import ConvexAnalysis`; it needs `Mathlib.Analysis.Convex.Strict.Extreme`. Import it or add the box as a lemma. |
| (iv) relative interior of an optimal face | `min x₀ + x₁ + 2x₂` on the simplex in `ℝ³`: the face is `x₂ = 0`, its relative interior `x₀, x₁ > 0`. It works, but the user must supply a strictly complementary pair. |

## Checked and found correct

- **`extremeDirections`** matches the book: closed half-lines that are faces, `d ≠ 0`, directions up to positive scaling. Compiled: empty set, point, ray, sets with lines, dimension 0. The open half-line `(0, ∞)` has no extreme direction, since only closed half-lines count.
- **Faces of polyhedra:** the hypothesis `F.Nonempty` is needed. For `{x | x ≤ 0}` in `ℝ` no choice of equations gives `∅` (compiled). Redundant inequalities do no harm, because `J` need not be unique. For an inconsistent system the only face is `∅`. The proofs need no finite dimension.
- **[R, Theorem 19.1 (b)]:** the closedness condition is included, and the remark that the converse fails in infinite dimension is right.
- **`ConcaveOn.sInf_image_extremePoints`:** both sides are `0` for functions unbounded below and for `∅`, as documented. `ConcaveOn.isGLB_image_extremePoints_iff` avoids the default value.
- **[R, Corollaries 6.5.1, 6.5.2]:** the statements agree with the book. Convexity of the smaller set is indeed not needed. The counterexample for infinite dimension in the docstring is right.
- **[R, Theorems 18.3, 18.5, 32.3, Corollaries 18.5.1–18.5.3, 32.3.1]:** hypotheses and conclusions compared with the text. The arguments by hand on `c₀` and `ℓ²` are right.
- **Moved and rederived theorems:** I compared the signatures in `PolyhedronVertices.lean`, `SpecialConcaveProblems.lean` and `ConcaveMinimization.lean` before and after by script. The only two differences are variables that moved into a `variable` line. "No statement changed" is true.
- **Checks run:** the vacuity scan of the two new modules (52 theorems, no hit), the test of the citation index, and the axioms of three main theorems (standard ones only). The overlap script reports no passage shared with [R] in the changed Lean files, FINDINGS or ROADMAP.

## Not checked

- The full build, `verify/NonVacuity.lean` as a run (I read the new examples), the examples, the website and con-leche.
- The proofs of other libraries, except the main part of TauCeti's `MinkowskiCaratheodory.lean`. For PaperLib and ReasBook I read statements only.
- The state of the three Mathlib pull requests.
- The book on rendered pages; I used the text extraction, which was readable in the passages concerned.
