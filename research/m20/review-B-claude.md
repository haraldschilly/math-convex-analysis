# Review of M20-B

Commit 456c04b. I found no false statement. The definition is sound, the proof is short and independent, and the theorems are easy to use. The findings concern hypotheses that are too strong, a few missing lemmas and the prose. "Compiled" below means that I proved the claim in a scratch file, with only the standard axioms.

## Findings

### Statements

**1. `ConcaveOn.exists_isMinOn_of_isPolyhedralSet` assumes too much and misses its source** (`ConcaveSuccessiveApproximation.lean:214`).
- It assumes `ConcaveOn ℝ univ f` and finite dimension. `ConcaveOn ℝ C f` is enough, and the theorem then holds on every real topological vector space (both compiled).
- The same library already assumes concavity only on the polyhedron in `ConcaveOn.exists_mem_extremePoints_isMinOn_polyhedron`.
- The result is the case "bounded below" of [R, Corollary 32.3.3], which assumes only `C ⊆ dom f`. The docstring compares with [HT, Corollary VI.1] instead.
- "This needs the theorem of Minkowski and Weyl" is too strong. The line-free case in `PolyhedronVertices.lean` is proved without it, and lines can be divided out, because a concave function bounded below is constant along them.
- *Proposal:* assume concavity on `C` and use `ConcaveOn.le_apply_add_smul_of_forall_le` along the rays (about 15 lines). Cite "special case of [R, Corollary 32.3.3][R]" and write "the proof uses". Dropping finite dimension is optional; see finding 2.

**2. Finite dimension is assumed without need in four theorems on sets.** Finitely many polyhedral sets are preimages of polyhedral sets under one continuous linear surjection onto a finite-dimensional space, and that map is open.

| Theorem | In every dimension? |
|---|---|
| `IsPolyhedralSet.closure_convexHull_iUnion` | yes (compiled), no Hausdorff condition |
| `IsPolyhedralSet.closure_hull` | yes for `C ≠ ∅` (compiled); false for `C = ∅`, where the set is `{0}` (compiled) |
| `IsPolyhedralSet.hull_of_zero_mem` | yes by hand: the common kernel of the functionals lies in `C`; not compiled |
| `IsPolyhedralSet.convexHull_union` | yes (compiled): a bounded nonempty polyhedral set forces finite dimension |

- The note "Finite dimension" in `PolyhedralSet.lean` says where it is not needed (sources of images, sums) and omits these.
- *Proposal:* add the factorization as a public lemma and derive the first three from it. `IsPolyhedralSet.add` could use it too. Otherwise, say in the note that these hypotheses are for convenience.

**3. The same holds for cones** (`MinkowskiWeyl.lean`).
- `PointedCone.fg_inf` needs no finite dimension, and `PointedCone.fg_comap` needs it only for the source `E`, not for `F` (both compiled, by restriction to the span).
- `PointedCone.dual_dual_flip_of_fg` also holds in every dimension for `p = .id`. TauCeti has it as `Submodule.FG.cone_dual_dual_flip_id`; I did not reprove it.
- The docstrings begin "In finite dimension", which reads as a requirement.
- *Proposal:* generalize the first two (about 40 lines together), and mention TauCeti's more general third one.

**4. Unused instance arguments** (`PolyhedralSeparation.lean`, `IsPolyhedralSet.exists_le_lt_le_of_disjoint`). `IsTopologicalAddGroup X` and `ContinuousSMul ℝ X` are not used. The `unusedArguments` linter reports exactly this one declaration in the whole library. Remove both.

**5. [R, Theorem 19.5] is not covered for the multiple `0`.**
- The book has every scalar. `IsPolyhedralSet.smul` needs `t ≠ 0`; its docstring explains why, but no finite-dimensional version follows, and `ROADMAP.md` does not list the gap.
- *Proposal:* add the version for all `t` in finite dimension. It is one line (compiled): `hC.image (t • LinearMap.id)`.

### Missing lemmas

**6. For users.**
- The standard form `{x | A *ᵥ x = b ∧ 0 ≤ x}` has no constructor. The short proof takes the preimage of a point through `isPolyhedralSet_singleton_iff.2 inferInstance`, which is hard to guess. Add the matrix forms `A x = b, x ≥ 0` and `A x ≤ b`.
- Add `isPolyhedralSet_singleton` in finite dimension as a lemma of its own.
- `IsPolyhedralSet.pi` is stated for `{x | ∀ i, x i ∈ C i}`. A version for `Set.pi univ C` would match Mathlib.
- `IsPolyhedralSet.exists_isMinOn` has no citation. It is the case of a linear function in [R, Corollary 27.3.2].

**7. For packages C, D and E.**

| Package | Not found | Size |
|---|---|---|
| C | `P` with a polyhedral epigraph and one finite value is never `⊥` (needed before the epigraph bridge applies to images) | short |
| C | support function of `convexHull ℝ V + hull U`; generator form of `IsPolyhedralFun` | medium |
| D | `recessionCone (A '' C) = A '' recessionCone C` for nonempty polyhedral `C`, and the same for sums | image compiled in about 8 lines (finite-dimensional source) |
| E | extreme points of `convexHull ℝ V + hull U` lie in `V` | compiled in about 12 lines |
| E | finitely many extreme points for `IsPolyhedralSet` ([R, Corollary 19.1.1]) | compiled in 2 lines from `finite_extremePoints_polyhedron` |

These already work (compiled):
- the image of an epigraph under `A × id` (C);
- the epigraph of the value function of a linear program in standard form (C);
- the image in the quotient by a subspace (D).

### Citations and prose

**8. Three results appear in the index as [R, Theorem 19.1] itself.**
- "the case of cones of" and "the bounded case of" match no tag, so these carry none: `PointedCone.fg_iff_dualFG`, `isPolyhedralSet_pointedCone_iff_fg`, `isPolyhedralSet_and_isBounded_iff_exists_finset`. I ran the index code on the docstrings.
- *Proposal:* "special case of [R, Theorem 19.1][R], for cones" and the same for bounded sets.
- `normalCone_inter_of_isPolyhedralSet` and `normalCone_inter_of_isPolyhedralSet_of_isPolyhedralSet` have the same problem: words stand between "more general than" and the citation.

**9. "The third equivalent condition of the book, on faces"** (`isPolyhedralSet_iff_exists_finset`). In the book it is condition (b), the second. Write "condition (b), on faces".

**10. The notes on other libraries** (`MinkowskiWeyl.lean`).
- "Three other Lean projects" is followed by four: TauCeti, Mei, PaperLib and ReasBook.
- PaperLib deserves a more precise sentence. It has Fourier–Motzkin elimination over ordered fields (`Geometry/Convex/Polyhedron/FourierMotzkin.lean`), the idea of the ray step here. The Minkowski–Weyl file I found there is for rational polyhedra.

**11. A leftover name.** `ROADMAP.md:6763` ("What is where", for M20) still gives `genPolyhedron` as the place of `conv V + cone U`. The other mentions are the record of the change, old briefs and old reviews, which can stay. The list of changed statements omits the removed `convexHull_subset_genPolyhedron`.

**12. `FINDINGS.md`.** `ROADMAP.md` records that the versions of [R, Corollaries 19.3.2, 19.3.3] hold in every dimension. The section on weaker hypotheses already has a similar entry for package A. Add one here, or say why not.

## Is attribution due?

No. The statement "no code was taken" is fair.

| Part | Here | TauCeti and Mei |
|---|---|---|
| Half-space step | bilinear induction over the two spans | support reduction on coefficients |
| Generators to inequalities | elimination of one ray at a time | theorem of the alternative and double duality |
| Homogenization | direct cone, no closure | closed homogenization |
| Images | range of `(A, c)`, then generators | same idea, different code |

The induction in `fg_of_dualFG`, the scaling of generators to height one and several statements agree closely. These are the standard choices, and the brief proposed most of them. Since the brief told the implementer to adapt these files, I suggest one more honest sentence in the docstring: the sources were known, and the statements follow the same form.

## Checked and found correct

- **Source:** I read Section 19 of [R] in the text extraction. The label "part of" is right for Theorems 19.1, 19.3, 19.5, 19.6 and 19.7. `hull_of_zero_mem` is Corollary 19.7.1 in full, and "more general than" is right for Corollaries 19.3.2 and 19.3.3. Sublevel sets are in the text of Section 19. I also found no false statement there.
- **Edge cases compiled:** the empty set; every set in dimension 0; `V = ∅` with nonempty `U` gives `∅`; the constant `⊥` has a polyhedral epigraph but is not an `IsPolyhedralFun`; the constant `⊤` is one. Empty members and an empty index set in `closure_convexHull_iUnion` are handled.
- **Finite dimension is needed** for both directions of the main theorem and for the target of an image, as the docstrings say.
- **Removed and renamed statements:** the old theorem on `genPolyhedron` follows from the new one through `coe_hull_range_eq` (compiled), and the new one allows infinite `U`. The removed inclusion is `subset_add_left _ (zero_mem _)`. The renamed normal cone theorem is equivalent to the old one. `isClosed_setOf_exists_forall_le` and the indicator lemmas keep their statements.
- **Usability** (compiled): box and simplex are direct; the standard form takes 2 lines; images and sums of such sets are closed in 1 line each; the attained minimum takes 1 line.
- **Checks:** `verify/check_sources.sh` passes, and the docstring linters report nothing. The comparison with the reference texts has no hit in the two new files.
- **Mathlib:** the pinned version names Minkowski–Weyl only in comments and a to-do list. A search of open pull requests found none on it.

## Not checked

- The full build, `verify/Axioms.lean`, `Vacuity.lean`, `NonVacuity.lean`, the examples, the website and con-leche were not run. I read the new examples in `NonVacuity.lean` but did not compile them.
- The book was read in the text extraction, not on rendered pages.
- ReasBook was compared by its statement headings only, PaperLib by two files, and Mei by its cone file and what TauCeti adapted. None was built.
- [HT, Corollary VI.1, Proposition IX.10, Corollary IX.3] were not compared with the book.
- The coverage percentages in `ROADMAP.md` were not recomputed.
