# Review of M20-D

Reviewed `git diff ecda873 9d419b1`. I found no false theorem and no lost statement. One docstring claims a generalization that does not hold (finding 1), and one implementation note is false (finding 2). "Compiled" means checked in a scratch file against the current build. The scratch files are deleted.

## Findings

**1. `ConvexFun.exists_isMinOn_add_of_isPolyhedralFun_of_le` is not "more general than [R, Corollary 27.3.1]", and its hypothesis can be weakened.** (`ExistenceMinimizers.lean`)
- **Not a generalization.** The book asks for affinity only in directions of recession, `rec f d ≤ 0`. The theorem asks for it wherever `rec f d < ⊤`. Compiled counterexample: `f = |x|` satisfies the condition of the book vacuously but fails this one, since `rec f 1 ≤ 1` and `rec f (-1) > 0`. With `g = ι_P` the theorem therefore does not give the corollary, and the index shows a wrong tag.
- **More than `rec f d ≤ 0` is needed.** The docstring is right here. Compiled counterexample: `f = √(1 + x²)`, `g = -x`. Here `f` has no direction of recession and `f + g ≥ 0`, but there is no minimizer.
- **The right condition lies between.** This version compiled with the existing proof almost unchanged:
  ```lean
  (h : ∀ d, recessionFunction f d < ⊤ → recessionFunction f d + recessionFunction g d ≤ 0 →
    recessionFunction f (-d) ≤ -recessionFunction f d)
  ```
  It is implied by the present hypothesis. For `g = ι_P` it reduces to `d ∈ rec P`, `rec f d ≤ 0`, the condition of `exists_isMinOn_of_isPolyhedralSet_of_le`; I compiled that derivation too.
- **Proposal:** adopt this version. The tag "more general than" is then true. Add the `√(1 + x²) - x` example to `verify/NonVacuity.lean`.

**2. The note "For improper functions the two differ" is false.** (`ClosednessFunctions.lean`, implementation notes)
- `epigraph (recessionFunction f) = recessionCone (epigraph f)` holds for **every** `f : E → EReal` on an additive group (compiled, about 30 lines). For `f = ⊤` both sides are the whole space, because `rec ∅` is everything here.
- What differs from the book is only that Rockafellar defines `f0⁺` for proper functions.
- **Proposal:** correct the note. Optionally drop `IsProper` from `IsProper.epigraph_recessionFunction`, which would also shorten some proofs here.

**3. The tag "special case of [R, Theorem 11.4]" on `exists_le_lt_le_of_isClosed_sub` misleads.**
- The hypothesis is narrower than in the book (closed difference instead of `0 ∉ cl (C - D)`), the space is more general, and only one direction is stated.
- The full theorem costs about ten more lines. This compiled in every locally convex space, with empty sets allowed:
  ```lean
  (0 : E) ∉ closure (C - D) ↔ ∃ (w : E →L[ℝ] ℝ) (γ δ : ℝ), γ < δ ∧ (∀ x ∈ C, w x ≤ γ) ∧ ∀ x ∈ D, δ ≤ w x
  ```
- **Proposal:** state this, tagged "more general than [R, Theorem 11.4]", and keep the present lemma as a corollary. Otherwise change the tag to "variant of".

**4. [R, Corollary 27.3.3] is listed as left out, but it is a short corollary of `exists_isMinOn_inter`.**
- I compiled it in about 35 lines for an **arbitrary** index set with a finite polyhedral subfamily. `P` is the intersection of the polyhedral sublevel sets and `C` that of the others. `Convex.recessionCone_iInter` and `ConvexFun.recessionCone_setOf_le` give the recession cones. Helly's theorem is not needed.
- It is the form a user with constraints `f i x ≤ 0` wants.
- **Proposal:** add it, and correct the "left out" lines in `ROADMAP.md` and in the module docstring.

**5. Partial results without the tag "part of".**
- `isClosed_convexHull_iUnion_of_recessionCone_eq` is cited as [R, Corollary 9.8.1], which also says that the hull has recession cone `K`. That half is missing. It follows from `recessionCone_closure_convexHull_iUnion` for a nonempty family of nonempty sets (compiled, about 20 lines). Add it or tag "part of". The same applies to boundedness in Corollary 9.8.2.
- `ConvexFun.recessionFunction_add` is one part of [R, Theorem 9.3] for two functions. `recessionFunction_sum` is also only part of it: closedness of the sum and the closure formula are not in the statement.
- `ConvexFun.exists_isMinOn_of_isClosed` and `…_of_isPolyhedralSet` are each one half of [R, Theorem 27.3].
- `lowerSemicontinuous_iInf_image` and `lowerSemicontinuous_iInf_sum` lack the tag that their companion theorems have.

**6. The FINDINGS entry is correct, but it should say how small the gain is.**
- The reading of the book is right: "a direction in which h is constant" means both senses and the whole space, by the conventions of Section 8.
- **Image theorem.** Closedness of `A (P ∩ C)` follows directly from Theorem 20.3. Apply it to `{(x, A x) | x ∈ P}` and `(-C) × {0}` and take the slice over `0`; the recession condition becomes exactly the one in the package. I compiled this for a finite-dimensional target.
- **Real valued version of 27.3.** By the package's own proof, `φ` factors through a lower semicontinuous convex function on the polyhedral image of `P` in a quotient. Replacing `φ` outside `P` by the pullback of that function puts the problem under the book's theorem (argued by hand). In the example `max (-x, 0)` on `[0, ∞)` the replacement is the constant `0`.
- **Proposal:** add one sentence saying that both versions reduce to the printed theorems, and that the gain is a hypothesis checked on `P` only.

**7. Unused hypotheses.** The `unusedArguments` linter reports exactly one declaration in the whole library, and it is new: `IsPolyhedralSet.recessionCone_image_snd` does not use `[IsTopologicalAddGroup E]` and `[ContinuousSMul ℝ E]`. Remove both.

**8. Usability.** All four tasks compiled.

| Task | Result |
|---|---|
| (i) `‖A x - b‖²` over a polyhedron | About 8 lines, plus a hand-made lemma that a bounded ray has direction `0` |
| (ii) logistic loss with ridge term | About 30 lines; roughly half re-prove that a coercive function increases along every direction |
| (iii) linear plus negative entropy on the simplex | 4 lines with compactness alone; about 12 through `ConvexOn.exists_isMinOn_of_isClosed` |
| (iv) closed convex cone plus subspace | 5 lines with `IsPolyhedralSet.isClosed_add`; it needs the condition `V ∩ K ⊆ -K` |

Missing, in order of value:
- **Bounded sublevel sets.** The docstring of `ConvexOn.exists_isMinOn_comp_of_isPolyhedralSet` says the condition holds for every `S` if the sublevel sets of `φ` are bounded, but no lemma says so. I compiled it in about 20 lines, with boundedness needed only on `L '' S`. It removes the auxiliary lemma from part 1 of the example file. An analogue for `ConvexOn.exists_isMinOn_of_isClosed` would shorten (ii).
- **A `ConvexOn` version for `P ∩ C`**, for problems with linear and other convex constraints.
- **A `ConvexOn` version of Corollary 27.3.1**: bounded below, and affine along the directions where the function does not increase.
- **Convexity of a finite sum.** I found no lemma `ConvexOn … (∑ i, f i x)` by name and proved it by hand; `Examples/ExistenceOfSolutions.lean` does the same.

The example file is readable for a newcomer. The introduction explains the idea well, and section 3 shows how the condition is checked.

**9. Smaller points in the prose.**
- `GETTING_STARTED.md` lists the example, but its goal table has no row "a minimizer exists".
- `Closedness.lean` says that all other results are derived from the two image theorems, and `ROADMAP.md` says that the rest follows from one theorem. `exists_le_lt_le_of_isClosed_sub` and `Convex.isClosed_homogenizationCone` do not depend on them.
- `Convex.homogenizationCone`: "the cone over `{1} × C` with its limits" holds for closed `C` only. The docstring also says that it is the closure of the generated cone. Only closedness is proved; density is not stated as a theorem.

**10. What package E will need and does not find.**
- **"Contains no line" as `Convex.linealitySpace hC = ⊥`** for a nonempty closed convex set. Compiled in about 12 lines, in every topological vector space:
  ```lean
  Convex.linealitySpace hC = ⊥ ↔ ∀ x d, (∀ t : ℝ, x + t • d ∈ C) → d = 0
  ```
- Lineality spaces of intersections and of closed convex subsets, so that the condition passes to faces in the induction for [R, Theorem 18.5].
- The recession cone of an exposed face `C ∩ {x | w x = γ}`: `rec C ∩ ker w`. It follows from `Convex.recessionCone_inter` and should be a lemma.
- The decomposition `C = K + (C ∩ L)` for a complement `L` of the lineality space. Only the quotient form `exists_eq_preimage_mkQ` is there. It is needed only if E treats sets with lines.

## Checked and found correct

- **Statements against the source.** I compared Theorems 9.1, 9.2, 9.3, 9.8, 11.4, 20.3, 27.1 (b) and 27.3, their corollaries used here, and Theorem 8.2 and Corollaries 8.3.3 and 8.3.4 with the text extraction. Apart from findings 1, 3 and 5 they match or are more general as stated.
- **Edge cases**, by reading statements and proofs:
  - Empty sets and disjoint `P`, `C` are covered in the closedness theorems. Nonemptiness is assumed where the recession cone needs it.
  - An empty index family is correct in the sums, the hulls and `lowerSemicontinuous_iInf_sum`. `[Nonempty ι]` is needed where it stands.
  - `g = ⊤` contradicts the condition, as the docstring says. `f + g = ⊤` is handled. Dimension 0 needs no exception.
- **Finite dimension.** The two `ℓ²` examples show that it is needed for images and for existence. Targets of maps are arbitrary Hausdorff spaces.
- **One-sided conditions.** The claim that the condition of Corollary 9.2.1 implies the one for polyhedral `g` is right, because `0 ≤ rec g d + rec g (-d)`.
- **Existing statements.** In `Recession.lean` only `exists_isMinOn_of_recessionFunction_nonpos_imp` was removed. It is in `ExistenceMinimizers.lean` with the same name, hypotheses and conclusion. The other changes there are additions. In `PolyhedralImage.lean` a private lemma became the public `epigraph_injective`.
- **Checks.** `verify/NonVacuity.lean` passes with warnings as errors (8.5 minutes), as do `verify/check_sources.sh` and `site/test_book_index.py`. The `docBlame` linters report nothing. Four main theorems depend only on the standard axioms.
- **Index.** Every citation of the package in the new files and `Recession.lean` is read by `site/book_index.py`; the wrong or missing tags are in findings 1, 3 and 5.
- **Other libraries.** PaperLib has the image theorem only for a kernel without directions of recession, as stated. ReasBook, on its version branch, has Theorems 9.1, 9.8, 20.3, 27.1–27.3 and Corollaries 27.3.1–27.3.3 on `Fin n → ℝ`, with no `sorry` in the files of Sections 9, 20 and 27. A short search found no open Mathlib pull request on closedness criteria.

## Not checked

- `verify/Vacuity.lean`, con-leche, `verify/examples.sh`, the full website check and a rebuild from scratch.
- The rendered pages of the book. I used the text extraction; the formula in Corollary 9.2.2 is garbled there, and I read the condition from the docstring.
- ReasBook's Theorems 9.2 and 9.3 statement by statement, and the claims about TauCeti and optlib.
- A systematic comparison of the prose with the book for close paraphrase (`tools/text_overlap.py` was not run). I noticed none while reading.
- The review by Gemini, which was committed while I was working. I did not read it.
