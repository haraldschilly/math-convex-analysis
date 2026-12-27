# Review of M20-C

Reviewed: c87bb22 and c91bee7 against 09de78b. I found no false theorem and no vacuous one. There are two unnecessary hypotheses (both removals proved in scratch), one wrong statement about the literature, and some gaps in the index, the API and the prose. Statements marked "checked in Lean" compiled in scratch with the standard axioms only.

## Findings

### 1. `exists_add_comp_eq_iSup_of_isPolyhedralFun_right` does not need `[FiniteDimensional ℝ K]` (statement; checked in Lean)
- **Place:** `PolyhedralDualQualification.lean:399`. The docstring says "on finite-dimensional spaces".
- **Evidence:** the same statement compiles with `K` any real Hilbert space and only `H` finite-dimensional. The proof is about 60 lines and uses only public results:
  - Apply `…_left` to `g ∘ A` in front, `f` behind and the identity.
  - If `dom g` meets `range A`, translate the dual with `exists_fenchelConjugate_comp_eq_of_isPolyhedralFun` for `u ∈ range A†`. For other `u`, `(g ∘ A)* u = ⊤` by `fenchelConjugate_comp_eq_iInf_of_isPolyhedralFun`.
  - If `dom g` misses `range A`, the primal value is `⊤`. Apply `…_of_isPolyhedralFun_of_isPolyhedralFun` to the linear function `⟪A† w₀, ·⟫` and `g`. This gives `w` with `A† w = A† w₀` and `-g* (-w)` arbitrarily large, so the dual value is `⊤` too.
- **Proposal:** drop the hypothesis, change the docstring to "more general than", and update the module docstring. All four cases then assume at most that `H` has finite dimension.
- **`H` itself is needed (hand argument, not in Lean):** on `ℓ²` take `A = id`, `T` injective, compact and self-adjoint, `v ∉ ran T`, `f` the indicator of `{⟪y, T v⟫ = 1}` and `g = ½‖T y‖²`. The point `-w = 0` qualifies, since `dom g* = ran T` is a subspace. The infimum `1 / (2‖v‖²)` would need `T y = v / ‖v‖²`, so it is not attained. The docstrings of `…_left` and of the infimal convolution results do not say whether finite dimension is needed. One sentence would do.

### 2. The FINDINGS entry is wrong about attainment in Luan–Yao–Yen
- **Place:** `FINDINGS.md`, last entry: "except for the attainment, on which we found nothing there".
- **Evidence:** the proof of their Proposition 3.12 (arXiv v1, pp. 31–32) shows `epi (f₁ □ f₂) = epi f₁ + epi f₂` and states it explicitly. At a point with a finite value, this equality is attainment. It is also the library's own `IsPolyhedralFun.epigraph_infimalConvolution`.
- **Proposal:** "The attainment is not stated there, but follows at once from the equality of epigraphs in the proof of Proposition 3.12." Also mention that equality in the docstring of `epigraph_infimalConvolution`.
- **Two further points of fairness in the same entry:**
  - "The first three statements … are known" suggests that the fourth, on `inf f + g ∘ A`, is new. Say that no source was found, or that none was searched for.
  - The last sentence says that conjugates and subdifferentials "do need finite dimension". Add that with the wider notion (inequalities plus a closed affine subspace) they do not: Theorem 4.12, Proposition 4.15, and Proposition 4.11 for polars.

### 3. `mem_subdifferential_lpValue_iff`: both hypotheses can be replaced by "the value is not `⊥`" (statement; checked in Lean)
- **Place:** `LinearProgramValue.lean`. The theorem assumes `hp` and `hd`; `forall_lpValue_add_le_iff` assumes only `hbot`.
- **Evidence:** with `hbot : lpValue A c (ofLp b) ≠ ⊥` alone, the unchanged conclusion holds. If the primal program is infeasible, the value is `⊤` and the subdifferential is empty. No dual point is then optimal, by `not_bddAbove_lp_dual_of_infeasible`.
- `isMaxOn_iff_lpValue_eq` likewise does not need `hp`.
- **Proposal:** state both in the stronger form. "Both feasible" implies `hbot`, so a corollary keeps the convenient version. `eventually_inv_mul_lpValue_sub_eq` should keep both hypotheses, because it needs a finite value at `b`.

### 4. The index of cited results misattributes several results
I ran `site/book_index.py` on the current docstrings.
- **Two theorems get no tag:** `infimalConvolution_eq_…_of_isPolyhedralFun_of_isPolyhedralFun` and `exists_add_comp_eq_iSup_of_isPolyhedralFun_of_isPolyhedralFun`. The phrase "more general than the case of two polyhedral functions in [R, …]" is not recognised, so the index lists them as if they stated Corollaries 20.1.1 and 31.2.1. Write "more general than part of [R, …]" and explain afterwards.
- **`…_left` and `…_right` appear only under "mentioned by"** for Corollary 31.2.1, because the citation is not in the first sentence. Move it there ("part of").
- **The FINDINGS mark is missing for Corollaries 20.1.1 and 31.2.1.** The title parser stops at "the polyhedral cases of". Use "Rockafellar, Corollaries 19.3.4, 20.1.1 and 31.2.1, Theorem 23.10" and put the restriction in the text.
- **`subdifferential_eq_convexHull_add_hull`** has both of its citations in a later sentence, so it is also only "mentioned".

### 5. `[R, Theorem 31.1 (b)]` is missing as a source
- **Evidence:** for `A = id`, the primal attainment with polyhedral terms is Theorem 31.1 (b) with its addition on polyhedral functions, and the book proves it by duality (pp. 327–329). The module cites only Corollary 31.2.1, whose addition is left unproved, so a reader may think the book has no proof of any case.
- **Proposal:** cite Theorem 31.1 (b), and add the versions with `A = id` (finding 6).
- The remark in that theorem that the closedness assumption is "superfluous" is discussed in `PolyhedralQualification.lean`. A pointer from the new module would help.

### 6. Usability: missing lemmas
All four tasks were solved. What was awkward:
- **(iii) Minimizer of `f + g`, `f` polyhedral, `g` closed convex.** It works, but needs `A = .id`, `simpa` for the adjoint, a conversion from `intrinsicInterior` to `algebraicRelativeInterior`, and a second theorem to reach `IsMinOn`. Add, for `A = id` in finite dimension, a theorem with `intrinsicInterior ℝ` that concludes `∃ x, IsMinOn (fun x ↦ f x + g x) univ x` and equal values. The primal side already has such versions (`…_iInf_add_of_isPolyhedralFun`).
- **A polyhedral function that is bounded below has a minimizer** ([R, Corollary 27.3.2]). This is not in the library; only the linear case is. It is three lines from `exists_eq_iInf_image` with the zero map, in every normed space (checked in Lean). Add `IsPolyhedralFun.exists_isMinOn`.
- **(i) Shadow price.** For `min x₀ + 2 x₁`, `x₀ + x₁ = b`, the slope at `b = 1` came out right. Most of the work was describing the dual solution set. A corollary for a unique dual solution `y` (quotient equal to `v ⬝ᵥ y` for small `t`) is what users will look for.
- **(ii) Conjugate of `max(|x|, 2x − 1)`.** One line after polyhedrality. The only friction is the coercion of a real `max` into `EReal`; a constructor for real-valued finite maxima would remove it.
- **(iv) Strictly complementary pair.** No problem, either by the theorem or explicitly.

### 7. `_left` and `_right`: the asymmetry is justified but not explained
- `…_left` puts the relative interior on `dom g*` in `K`, which may have infinite dimension, so the algebraic form is right. In `…_right` it lies in `H`, which is finite-dimensional, so `intrinsicInterior ℝ` is right. After finding 1 this rule is uniform.
- The `…_left` docstring says that the two notions agree in finite dimension, but names no lemma.
- **Proposal:** state the rule once in the implementation notes and name `Convex.algebraicRelativeInterior_eq_intrinsicInterior` in the docstring of `…_left`.

### 8. What packages D and E will not find here
- **D, items 3–5:**
  - No link between `recessionFunction` and images or infimal convolutions of polyhedral functions. The set versions `IsPolyhedralSet.recessionCone_image` and `recessionCone_add` exist, and `IsProper.epigraph_recessionFunction` should connect them.
  - Not found: a statement that the recession function of a polyhedral function is polyhedral.
  - `IsPolyhedralFun.exists_isMinOn` from finding 6 is the polyhedral base case of item 5.
- **E, item 5 (optimal face):** a strictly complementary pair should describe the face. For `x`, `y` as in `exists_lp_strictly_complementary_iff` and any feasible `z`, `z` is optimal iff `z j = 0` wherever `x j = 0`. I proved this in seven lines from `lp_complementary_slackness`. It also gives the uniqueness of the partition. Better added here than in E.

### 9. Notes on other projects are incomplete
- `StrictComplementarity.lean` does not mention that ReasBook has Theorem 22.7 for arbitrary subspaces, with unique supports (`section22_part9.lean`). That is more than is proved here.
- `PolyhedralDualQualification.lean` names ReasBook's Theorems 20.1 and 31.1, but not its Corollary 20.1.1, which has the polyhedral terms. Its Corollary 31.2.1 has no polyhedral case, and its condition (b) is stated as strong consistency of the dual program.

### 10. Smaller points
- `isLeast_fenchelConjugate_sum_…` is tagged "more general than" Corollary 20.1.1, but does not state that the result is proper, which the book does. Say so or add it.
- `exists_nonneg_mulVec_eq_zero_and_pos_iff`: nobody will find Tucker's theorem under this name. Something like `exists_tucker_complementary` would be better.
- `Examples/LinearProgram.lean`, Section 5: the prose is readable, but the proofs use `value_eq ▸ EReal.coe_ne_bot _` and `h ▸ ?_`, which a newcomer cannot follow. The final example repeats the bound of Section 3 in standard form. The new content would be an exact statement: one more hour of sawing is worth exactly 10, for small changes.

## Checked and found correct
- **Statements against the sources:** Rockafellar, Theorems 19.2, 22.7, 23.10, 29.1, 29.2 and Corollaries 19.1.2, 19.2.1, 19.2.2, 19.3.1, 19.3.4, 20.1.1, 31.2.1; Horst–Tuy, Proposition VIII.1; Luan–Yao–Yen, Theorems 3.9, 4.12, 4.14 and Proposition 3.12. Except for the points above, the docstrings describe them correctly.
- **Edge cases in Lean:** the constant `⊥` has a polyhedral epigraph; `⊤ □ ⊤` is polyhedral; `lpValue` with empty `m` and with empty `m` and `n`; an unbounded program with empty `m` gives a value function that is not polyhedral.
- **Edge cases by reading:** a constant `⊤` in the duality theorems, empty fibres, and empty active sets (at a finite value one affine piece is always active).
- **Lower semicontinuity** of the non-polyhedral term is needed; the counterexample in `verify/NonVacuity.lean` is right.
- **Finite dimension** is needed for images, conjugates of polyhedral functions and polyhedral subdifferentials, as the docstrings say.
- **Existing theorems:** no statement changed; `Decomposition.lean` and `PolyhedralSet.lean` only gained results.
- **Bibliography:** title, authors and pages of Goldman–Tucker and Luan–Yao–Yen agree with Crossref.
- **PaperLib:** the descriptions of `RhsSensitivity`, `ParametricSensitivity`, `StrictComplementarity` and `PolyhedralFunction` match their module docstrings and theorem lists.

## Not checked
- I did not run the full build, the vacuity scan, con-leche or the website checks, and built no other project.
- Goldman and Tucker (1956) was not read; the docstring cites it without a result number.
- Horst–Tuy, Theorem VIII.4 was not compared. The package proves nothing about it.
- The published version of Luan–Yao–Yen was not compared with arXiv v1.
- The claims on Mathlib, its pull requests, TauCeti and optlib were not re-searched.
- I read the prose for closeness to the books, but did not rerun the overlap script.
- Commit 58dcbae (review by Gemini) appeared during this review; I did not read it.
