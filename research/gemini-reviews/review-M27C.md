### Summary Verdict

- **Are any Lean statements false or vacuous?** **No.** Every theorem is true and non-vacuous, and every predicate (`SameGap`, `LeftAnchor`, `RightAnchor`, `SignMatch`, `SignsAgree`, `ControlsOn`, `IsSemialgebraic`, `IsSemialgebraicFun`) is non-trivial. (One expected nuance: `IsSemialgebraicFun (f : V → W)` is unsatisfiable whenever `W` is infinite-dimensional, since `0 ∈ V` and every semialgebraic set in `V × W` is invariant under a finite-codimension subspace; this is documented in [Definable.lean](ConvexAnalysis/Semialgebraic/Definable.lean#L55-L56), and lemmas without `[FiniteDimensional ℝ W]` such as `prodMk` and `ite` remain non-vacuous because `W` is universally quantified.)
- **Core architecture:** The sign-diagram and Cohen–Hörmander proofs ([SignDiagram.lean](ConvexAnalysis/Semialgebraic/SignDiagram.lean), [ParametricSignDiagram.lean](ConvexAnalysis/Semialgebraic/ParametricSignDiagram.lean)) handle all edge cases cleanly (vanishing leading coefficients via `eraseLead`, repeated polynomials in the multiset, constant polynomials and the zero polynomial `0`, degree-1 polynomials whose derivative is a nonzero constant, and 0-dimensional spaces). The vector-space definition `IsSemialgebraic` in [Basic.lean](ConvexAnalysis/Semialgebraic/Basic.lean) is equivalent to the usual one in finite dimension (`isSemialgebraic_pi_iff_exists_biUnion`, `isSemialgebraic_euclideanSpace_iff`), works cleanly in dimension 0 (where `polyFun V` consists of constants and both `∅` and `univ` are semialgebraic), and makes `semialg` very effective for M27-E's Fréchet subgradient formula.
- **Main issues found:** (1) a false prose claim about infinite dimension in [Basic.lean](ConvexAnalysis/Semialgebraic/Basic.lean#L65-L66); (2) unnecessary `[FiniteDimensional]` hypotheses—most notably `[FiniteDimensional ℝ V]` on `iInf`/`iSup`/`sInf_image` (undocumented) and `[FiniteDimensional ℝ W]` on `image_fst` (which is removable under the `polyFun` definition); (3) missing `@[fun_prop]` lemmas for linear/continuous linear maps, `Polynomial.eval`, and matrix multiplication, plus missing `IsSemialgebraic.prod`, `isSemialgebraic_real_iff`, and `IsSemialgebraicFun.sSup` needed for packages C/D/E; (4) a missing `docs/references.bib` entry for Hörmander; and (5) a non-recursive glob in [tools/mathlib_changes.sh](tools/mathlib_changes.sh#L22).

---

### Numbered Findings

#### 1. False prose claim about infinite dimension and `MvPolynomial`
- **Location:** [ConvexAnalysis/Semialgebraic/Basic.lean](ConvexAnalysis/Semialgebraic/Basic.lean#L65-L66) (module docstring); also [DESIGN.md](DESIGN.md#L162) and [ROADMAP.md](ROADMAP.md#L5232).
- **Severity:** documentation
- **What is wrong:** `polyFun V` is `Algebra.adjoin ℝ (range fun l : Dual ℝ V ↦ (l : V → ℝ))`, which is the right canonical algebraic definition on a bare real vector space `V` and agrees with coordinates in finite dimension. However, [Basic.lean](ConvexAnalysis/Semialgebraic/Basic.lean#L65-L66) states:
  > `` `V` may have infinite dimension as long as nothing is projected out of it; `MvPolynomial` with an infinite index type gives the same kind of sets, with finitely many variables in each. ``
  Both clauses are inaccurate:
  1. When `ι` is infinite (e.g. `ι = ℕ`), `Dual ℝ (ι → ℝ)` is the full *algebraic* dual, which strictly exceeds finite linear combinations of coordinate projections (by choice, there exists `l : Dual ℝ (ℕ → ℝ)` vanishing on all finitely supported sequences with `l (fun _ ↦ 1) = 1`; its zero set `{x | l x = 0}` is `IsSemialgebraic` in `ℕ → ℝ`, whereas no finite set of `MvPolynomial ℕ ℝ` can define it because each `MvPolynomial` depends on finitely many coordinates). In an infinite-dimensional normed space, `IsSemialgebraic` characterizes cylinder sets over finite-dimensional quotients defined by finitely many *algebraic* (possibly discontinuous) linear functionals—so the kernel of a discontinuous linear functional is semialgebraic while the unit ball of `ℓ²` is not.
  2. As shown in Finding 2, projecting out an infinite-dimensional factor also preserves `IsSemialgebraic`, so "as long as nothing is projected out of it" is not actually a barrier.
  - Additionally, [DESIGN.md](DESIGN.md#L162) ("in `ι → ℝ` it is the usual definition") and [ROADMAP.md](ROADMAP.md#L5232) ("equivalence with the usual definition in `ι → ℝ`") omit the finiteness condition on `ι`.
- **Concrete fix:** Rewrite lines 65–66 of `Basic.lean` to explain accurately that in infinite dimension `IsSemialgebraic` means sets determined by signs of polynomials in finitely many algebraic linear functionals (strictly more than `MvPolynomial ι ℝ` for infinite `ι`, and not topological on normed spaces). Add "(for finite `ι`)" in `DESIGN.md` and `ROADMAP.md`.

#### 2. Unnecessary `[FiniteDimensional]` hypotheses on projections, quantifiers, `comp`/`preimage`/`image`, and `iInf`/`iSup`/`sInf_image`
- **Location:**
  - [ConvexAnalysis/Semialgebraic/Definable.lean](ConvexAnalysis/Semialgebraic/Definable.lean#L593-L630): `IsSemialgebraicFun.iInf`, `IsSemialgebraicFun.iSup`, `IsSemialgebraicFun.sInf_image` (have `[FiniteDimensional ℝ V]`).
  - [ConvexAnalysis/Semialgebraic/Basic.lean](ConvexAnalysis/Semialgebraic/Basic.lean#L365-L398): `IsSemialgebraic.image_fst`, `image_snd`, `image_linearMap` (on `V`).
  - [ConvexAnalysis/Semialgebraic/Definable.lean](ConvexAnalysis/Semialgebraic/Definable.lean#L126-L355): `ofPred_exists`, `ofPred_forall`, `IsSemialgebraic.preimage`, `IsSemialgebraic.image`, `IsSemialgebraicFun.comp`, `fst`, `snd`, `neg`, `ofLp`, `toLp`.
- **Severity:** missing generality or API (and documentation for `iInf`/`iSup`/`sInf_image`)
- **What is wrong:**
  1. **`iInf`, `iSup`, `sInf_image` unnecessarily require `[FiniteDimensional ℝ V]`** on the outer parameter space `V`, and their docstrings do not mention this hypothesis (while `IsSemialgebraicFun.sInf` directly above does not require it). It is only used because the proofs write `hf.comp (f := fun q ↦ (q.1.1, q.2)) (by fun_prop)` instead of `hf.preimage_linearMap`.
  2. **`IsSemialgebraic.image_fst` does not actually need `[FiniteDimensional ℝ W]`!** If `S : Set (V × W)` is `IsSemialgebraic`, its finite defining family `F ⊆ polyFun (V × W)` uses only finitely many linear functionals `l₁, ..., lₖ ∈ Dual ℝ W`. Letting `L : W →ₗ[ℝ] (Fin k → ℝ)` be `w ↦ (l₁ w, ..., lₖ w)`, the image `range L` is a subspace of `Fin k → ℝ`, hence semialgebraic (common zero set of finitely many linear functionals on `Fin k → ℝ`). Then `S' := Prod.map id L '' S ⊆ V × (Fin k → ℝ)` is semialgebraic (decided by the induced polynomials on `V × (Fin k → ℝ)` together with the linear equations for `range L`), and `Prod.fst '' S = Prod.fst '' S'` is semialgebraic by `exists_fin`.
  3. Consequently, `[FiniteDimensional]` on the eliminated variable can be dropped from `image_fst`, `image_snd`, `ofPred_exists`, `ofPred_forall`, `IsSemialgebraic.preimage`, `IsSemialgebraic.image`, `IsSemialgebraicFun.comp`, `IsSemialgebraic.image_linearMap` (on `V`; `[FiniteDimensional ℝ W]` *is* genuinely required on `W`, since a 1D subspace of an infinite-dimensional `W` is not semialgebraic), and `iInf`, `iSup`, `sInf_image` (on both `V` and `W`).
  4. Independently, `IsSemialgebraicFun.neg`, `ofLp`, `toLp` do not need `[FiniteDimensional ℝ W]` (their graphs are linear preimages of the graph of `f`), and `fst`/`snd` requiring *both* factors to be finite-dimensional forces manual `LinearMap.isSemialgebraicFun` proofs (`r1`–`r4` in [Definable.lean](ConvexAnalysis/Semialgebraic/Definable.lean#L550-L558)) whenever `V` is not assumed finite-dimensional.
- **Concrete fix:**
  - At minimum, remove `[FiniteDimensional ℝ V]` from `iInf`, `iSup`, `sInf_image` by rewriting the auxiliary set with `preimage_linearMap` instead of `hf.comp (by fun_prop)`.
  - Better, prove `IsSemialgebraic.image_fst` without `[FiniteDimensional ℝ W]` via factorization through the finite-dimensional `Fin k → ℝ` above (~25 lines) and drop the resulting unnecessary `[FiniteDimensional]` assumptions from `image_snd`, `image_linearMap` (on `V`), `ofPred_exists`, `ofPred_forall`, `preimage`, `image`, `comp`, `iInf`, `iSup`, `sInf_image`. (Keep `[FiniteDimensional]` on `singleton`, `Set.Finite.isSemialgebraic`, `ofPred_eq`, `isSemialgebraicFun_id`, `isSemialgebraicFun_const`, `LinearMap.isSemialgebraicFun`, `inner`, `norm`, `dist`, where it is genuinely necessary.)
  - Add base-form `@[fun_prop]` lemmas `isSemialgebraicFun_fst [FiniteDimensional ℝ V]` and `isSemialgebraicFun_snd [FiniteDimensional ℝ W]` requiring finite-dimensionality only on the projected factor.

#### 3. Missing `@[fun_prop]` lemmas for linear/continuous linear maps, univariate polynomials, and matrix operations
- **Location:** [ConvexAnalysis/Semialgebraic/Definable.lean](ConvexAnalysis/Semialgebraic/Definable.lean#L180-L189), [L238-L241](ConvexAnalysis/Semialgebraic/Definable.lean#L238-L241), [L285-L287](ConvexAnalysis/Semialgebraic/Definable.lean#L285-L287), [L321-L335](ConvexAnalysis/Semialgebraic/Definable.lean#L321-L335).
- **Severity:** missing generality or API
- **What is wrong:** Several core function families are missing from the `fun_prop` rule set, causing `fun_prop` and `semialg` to fail on routine formulas needed in packages D and E:
  - `LinearMap.isSemialgebraicFun` and `IsSemialgebraicFun.linearMap_comp` do not have `@[fun_prop]`, and there is no lemma for `ContinuousLinearMap` (`A : H →L[ℝ] K`, the library's standard linear map type per `DESIGN.md` section 1) or `LinearEquiv`. Hence `semialg` fails on `{x | ‖A x - b‖ ^ 2 ≤ t}` (least squares / PALM in M27-E).
  - There is `@[fun_prop] isSemialgebraicFun_eval` for `MvPolynomial ι ℝ`, but no `@[fun_prop]` lemma for univariate `Polynomial.eval` (`q : Polynomial ℝ`), which M27-D (`OneVariable.lean`) uses constantly.
  - There are no `@[fun_prop]` lemmas for `Matrix.mul`, `Matrix.transpose`, `Matrix.mulVec`, or `dotProduct`. In [Examples.lean](ConvexAnalysis/Semialgebraic/Examples.lean#L147), `isSemialgebraic_setOf_rank_le` had to unfold `X = A * B` with `simp only [← Matrix.ext_iff, Matrix.mul_apply]` before calling `semialg`; that workaround does not apply to Frobenius-norm matrix factorization terms like `‖A * B - X‖ ^ 2` needed in M27-E.
- **Concrete fix:** Add `@[fun_prop]` to `LinearMap.isSemialgebraicFun` (and a `ContinuousLinearMap.isSemialgebraicFun` lemma), add `@[fun_prop] isSemialgebraicFun_poly_eval (q : Polynomial ℝ) : IsSemialgebraicFun fun x : ℝ ↦ q.eval x`, and add `@[fun_prop]` lemmas for `Matrix.mul` (in binary/composition form `fun v ↦ f v * g v`) and `Matrix.transpose` (via `LinearMap.isSemialgebraicFun`).

#### 4. Missing API items requested by M27-C or needed by M27-D and M27-E
- **Location:** [ConvexAnalysis/Semialgebraic/Basic.lean](ConvexAnalysis/Semialgebraic/Basic.lean), [ConvexAnalysis/Semialgebraic/Definable.lean](ConvexAnalysis/Semialgebraic/Definable.lean).
- **Severity:** missing generality or API
- **What is wrong:**
  1. **Products of semialgebraic sets (`IsSemialgebraic.prod`):** [research/m27/package-C.md](research/m27/package-C.md#L15) explicitly calls for "closure under Boolean operations, products, polynomial preimages and projections; images", but `IsSemialgebraic (S ×ˢ T)` is missing from `Basic.lean` and not listed under "Left out" in `ROADMAP.md`.
  2. **`isSemialgebraic_real_iff`:** `Basic.lean` has `mem_polyFun_real_iff` and `isSemialgebraic_pi_iff`, but lacks the 1D counterpart `isSemialgebraic_real_iff` (`IsSemialgebraic S ↔ ∃ F : Finset (Polynomial ℝ), ...`). `not_isSemialgebraic_range_intCast` already duplicates its forward direction, and M27-D (`OneVariable.lean`) will need it immediately.
  3. **`IsSemialgebraicFun.sSup` (and `sSup_image`):** `Definable.lean` provides `sInf`, `sInf_image`, `iInf`, and `iSup`, but omits `sSup` and `sSup_image`. M27-D's coordinatewise choice (`Choice.lean`) without compact fibres needs suprema of semialgebraic sets of reals to find right endpoints of unbounded-below intervals.
- **Concrete fix:** Add `IsSemialgebraic.prod` (`(hS.preimage_linearMap (LinearMap.fst ℝ V W)).inter (hT.preimage_linearMap (LinearMap.snd ℝ V W))`) and `isSemialgebraic_real_iff` to `Basic.lean`, and add `IsSemialgebraicFun.sSup` / `IsSemialgebraicFun.sSup_image` (by negation from `sInf` / `sInf_image`) to `Definable.lean`.

#### 5. First-order interface and `semialg` gaps on natural formulas
- **Location:** [ConvexAnalysis/Semialgebraic/Definable.lean](ConvexAnalysis/Semialgebraic/Definable.lean#L435-L457) (`semialg_step`, `semialg`).
- **Severity:** missing generality or API / documentation
- **What is wrong:**
  - *Safety checks (passing):* `semialg` cannot loop (`semialg_step` strictly reduces formula structure under `with_reducible` or closes the goal); failure is visible (unsolved atomic formulas stay as goals, or the tactic fails if no rule applies); and there are no `@[simp]` or `@[aesop]` attributes anywhere in `Semialgebraic/` (only `@[refl]` on `SameGap.refl` and `@[fun_prop]` scoped to `IsSemialgebraicFun`), so library users incur no attribute pollution.
  - *Natural formulas where `semialg` fails* (besides Finding 3):
    1. **Bounded quantifiers over `s : Finset α`** (`∀ i ∈ s, φ x i`, `∃ i ∈ s, φ x i`) when `α` is not `Finite` (e.g., `Finset ℕ`, or `Finset ℝ` as in root sets in M27-D: on `∀ r ∈ (s : Finset ℝ), ...`, `ofPred_forall` quantifies over `r : ℝ` and then fails on `r ∈ s`).
    2. **Unique existence** `∃! y, φ x y` (`ExistsUnique` is not reducible).
    3. **Pattern-matching set comprehensions** `{(x, y) | φ x y}` (already noted in `Definable.lean` line 53).
    4. **Pointwise vector inequalities** `0 ≤ x` on `ι → ℝ` or `EuclideanSpace ℝ ι` (must be written `∀ i, 0 ≤ x i`), and `ℕ`-valued inequalities like `card ≤ s` (as in `Examples.lean` line 88).
    5. **Parametric set membership** `p.2 ∈ C p.1` (forcing manual `preimage_linearMap` setup in `sInf` and `sInf_image`) and membership in compound sets (`x ∈ S ∩ T`, `x ∈ Set.Icc a b`, `x ∈ Metric.closedBall c r`).
    6. **`if ... then ... else ...` expressions** inside formulas (`IsSemialgebraicFun.ite` is not usable by `fun_prop`).
    7. *Performance note:* Each quantifier wraps the ambient space in another product `V × W`, so deeply nested quantifiers (6+) repeatedly run `fun_prop` and `FiniteDimensional` synthesis on nested products; for 2–3 alternations (such as Fréchet subgradients in `NonVacuity.lean`) this is fine.
- **Concrete fix:** Add `IsSemialgebraic.ofPred_forall_mem_finset`, `ofPred_exists_mem_finset`, and `ofPred_existsUnique` (and add them to `semialg_step` before `ofPred_forall`/`ofPred_exists`), and mention the remaining syntactic restrictions (`if`-terms, pointwise vector `≤`, compound set membership) in the `Implementation notes` of `Definable.lean`.

#### 6. Missing bibliography entry for Hörmander
- **Location:** [ConvexAnalysis/Semialgebraic/SignDiagram.lean](ConvexAnalysis/Semialgebraic/SignDiagram.lean#L55) and [docs/references.bib](docs/references.bib).
- **Severity:** citation
- **What is wrong:** `SignDiagram.lean` line 55 cites `Hörmander, *The Analysis of Linear Partial Differential Operators II*, Appendix A.2`, without an entry in `docs/references.bib` or a link in `SignDiagram.lean`'s `## References` section. `AGENTS.md` requires an entry in `docs/references.bib` for every cited work.
- **Concrete fix:** Add a `Hormander1983` (or `Hormander2005` for the reprinted edition, verified via Crossref) entry to `docs/references.bib`, link it in `SignDiagram.lean` line 55, and list it under `## References`.

#### 7. Flat glob in `tools/mathlib_changes.sh` misses the new `Semialgebraic/` subdirectory
- **Location:** [tools/mathlib_changes.sh](tools/mathlib_changes.sh#L22).
- **Severity:** missing generality or API (repository tooling)
- **What is wrong:** [research/m27/package-C.md](research/m27/package-C.md#L6) asks to check that repository scripts handle the new `ConvexAnalysis/Semialgebraic/` directory. While `verify/check_sources.sh` and `verify/check_site.sh` recurse properly, `tools/mathlib_changes.sh` line 22 still greps `ConvexAnalysis/*.lean`, so future Mathlib docking passes will miss the Mathlib modules imported only under `ConvexAnalysis/Semialgebraic/` (such as `Mathlib.Analysis.Polynomial.Order` and `Mathlib.Data.Multiset.DershowitzManna`).
- **Concrete fix:** Replace `ConvexAnalysis/*.lean` on line 22 of `tools/mathlib_changes.sh` with a recursive scan, e.g. `find ConvexAnalysis -name '*.lean' -print0 | xargs -0 grep -hoE '^(public )?import Mathlib(\.[A-Za-z0-9_]+)+'`.

#### 8. Minor docstring, prose, and workflow nits
- **Location:**
  - [ConvexAnalysis/Semialgebraic/Definable.lean](ConvexAnalysis/Semialgebraic/Definable.lean#L321), [L519-L535](ConvexAnalysis/Semialgebraic/Definable.lean#L519-L535) (`LinearMap.isSemialgebraicFun₂`, `inner`, `norm`, `dist`).
  - [CONTENTS.md](CONTENTS.md#L172), [ROADMAP.md](ROADMAP.md#L5236), [paper/paper.tex](paper/paper.tex#L15-L16).
- **Severity:** documentation
- **What is wrong:**
  - In `Definable.lean`, the docstrings of `IsSemialgebraicFun.inner`, `norm`, `dist` say "into an inner product space" without mentioning "finite-dimensional" (which is essential: `‖·‖` is not semialgebraic in infinite dimension). Conversely, `LinearMap.isSemialgebraicFun₂` says "between finite-dimensional spaces", though the Lean signature only assumes `[FiniteDimensional ℝ V]` and `[FiniteDimensional ℝ E]` (not `W`).
  - `CONTENTS.md` line 172 says "linear images" without noting finite-dimensionality (`image_linearMap` currently requires both spaces to be finite-dimensional, and always requires the target space to be finite-dimensional).
  - `ROADMAP.md` line 5236 says "The set of `(t, x, v)` with `v` a Fréchet subgradient of `f` at `x` and `f x = t`, which package E needs, is one call of `semialg` (`verify/NonVacuity.lean`)"; strictly speaking, `NonVacuity.lean` tests this for a concrete real-valued function `|x₀| - ‖x‖²`, not yet an abstract `EReal`-valued `f` (though the abstract version with a graph hypothesis `hG : IsSemialgebraic G` will work the same way once `HasFrechetSubgradientAt` is unfolded to real inequalities over `G`).
  - `paper/paper.tex` was touched (a 2-line comment) even though `research/m19/common-brief.md` says "never touch `notes/` or `paper/`" (harmless here, noted for completeness).
- **Concrete fix:** Add "finite-dimensional" to the docstrings of `inner`, `norm`, `dist` and `CONTENTS.md` line 172; clarify `LinearMap.isSemialgebraicFun₂` and `ROADMAP.md` line 5236.

#### 9. Minor proof simplification in `isSemialgebraicFun_of_mem_polyFun_real`
- **Location:** [ConvexAnalysis/Semialgebraic/Definable.lean](ConvexAnalysis/Semialgebraic/Definable.lean#L169-L178).
- **Severity:** proof simplification
- **What is wrong:** The proof passes `(linear_mem_polyFun l)` into `comp_mem_polyFun`, which immediately unfolds to applying the function argument to `l` itself.
- **Concrete fix:** Drop the redundant `comp_mem_polyFun` wrapper and prove `fun v ↦ l (f v) ∈ polyFun V` directly (or apply `IsSemialgebraic.ofPred_eq_zero_of_mem_polyFun` to `fun p : V × ℝ ↦ f p.1 - p.2`).

---

### Notes on Focus Areas 6 and 7 & Unverified External Facts

- **Examples and witnesses (Focus 6):** All examples in [Examples.lean](ConvexAnalysis/Semialgebraic/Examples.lean), `not_isSemialgebraic_range_intCast` in [Basic.lean](ConvexAnalysis/Semialgebraic/Basic.lean#L496-L529), and the eight `example`s in [verify/NonVacuity.lean](verify/NonVacuity.lean#L19773-L19831) are clean, accurate, and handle edge cases properly (including `r = 0` and `r > min (card m) (card k)` in `matrix_rank_le_iff_exists_mul`, empty index types, `s = 0` in `isSemialgebraic_setOf_card_support_le`, and `Metric.infDist` on `∅`).
- **Attribution, licence, and novelty (Focus 7):** All four adapted files (`SignDiagram.lean`, `ParametricSignDiagram.lean`, `Basic.lean`, `Definable.lean`) retain the upstream copyright notice, name the license (Apache-2.0), the repository URL, the full 40-character commit hash, the upstream file paths, the authors, and a clear summary of changes—satisfying Apache-2.0 §4(b)–(c) (and `LICENSE` satisfies §4(a)). Statements on novelty, Mathlib, `oka`, PaperLib, and TauCeti in `Basic.lean`, `Definable.lean`, `README.md`, and `ROADMAP.md` are appropriately cautious and make no undue novelty claim. Citation tags (`more general than`, `variant of`) in first sentences match `site/book_index.py`.
- **Unverified (requires outside sources):**
  - Exact upstream copyright lines, author list, license text, file paths, commit `60e2b6115f79362c3e0f96899499808f451c494d`, and absence of a `NOTICE` file in `chrisflav/oka`.
  - Exact numbering and statements of `[AttouchBolteSvaiter2013]` Definition 2.1, Theorem 2.2, Lemma 2.3, Section 2.2 (HAL version `hal-00790042`), and bibliographic details/DOI of `[BochnakCosteRoy1998]` in [docs/references.bib](docs/references.bib#L1454-L1462).
  - Current status of Mathlib PRs `#41112–#41116` and absence of other open Mathlib PRs on semialgebraic sets / Tarski–Seidenberg, as well as the descriptions of PaperLib and TauCeti.
