# Review of M21-D

Commit eaca195. I found no false theorem, no vacuous statement and no wrong constant. The most serious findings are a corrupted docstring, a false statement about ReasBook, and a gap in the source that the package closes without recording it. "Compiled" means checked in a scratch file against the built library.

## Findings

### 1. A docstring is corrupted (prose, must fix)

**Place:** `subdifferential_sum_univ_of_intrinsicInterior`, `SriQualification.lean:848`.

**Evidence:** the text reads "[R, Theorem 23.8][R], there for proper convex X finite index type." The end of one sentence and the start of the next are missing. The missing text should also say how the hypotheses differ, because the Lean statement assumes lower semicontinuity.

**Proposal:** "**Sum rule for a finite family in finite dimension**, variant of [R, Theorem 23.8][R] (there for proper convex functions without lower semicontinuity): `ConvexAnalysis.subdifferential_sum_range_of_intrinsicInterior` for a finite index type."

### 2. ReasBook does have Beck's Theorem 12.18 (prose, false claim)

**Place:** ROADMAP, item D: "we read only a few of the files and found none for Theorem 12.18".

**Evidence:**
- On branch `v4.30.0`, `Chap12/Theorem_12_14.lean` is the randomized dual block method under another number.
- Its header calls it the randomized-order `O(1/k)` rate. It proves the expected dual gap and the expected squared primal distance.
- The second bound is `2p / (σ (p + k + 1)) · (‖y⁰ - y*‖² / (2σ) + q_opt - q(y⁰))`, which is exactly Theorem 12.18 (b). It assumes that the observables are integrable.
- The file contains no `sorry`.
- `Definition_12_22.lean` and `Definition_12_23.lean` also cover the splitting of the isotropic total variation (Example 12.23).

**Proposal:** correct the sentence and name the file. This matters for the later package on block methods.

### 3. A gap in Beck, Section 12.4.1 is not recorded (FINDINGS)

**Evidence:**
- Beck assumes only that `S = {x | A x ≤ b}` is nonempty and says that the problem fits model (12.1).
- Assumption 12.1 (D) for the box `g` requires a point with `A x < b` in every row, since `ri (dom g)` is the open orthant below `b`.
- This fails, for example, when an equation is written as two inequalities. Theorems 12.2, 12.8 and 12.10 as stated then do not apply.
- The conclusion stays true. Beck's Theorem A.1 treats affine constraints without strict feasibility, and `exists_dual_projection_polyhedron` proves it here.
- For intersections (Section 12.4.2), Beck does name the extra condition.

The present entry says only that "the rates hold for every nonempty polyhedron", so a reader does not learn that the book's argument does not cover this case.

**Proposal:** add a short, neutral entry: a gap in the hypotheses, the result is correct, and it follows from polyhedral duality.

### 4. The rate for intersections misses half-spaces (statement, usability)

**Place:** `projection_iInter_tendsto`, `projection_iInter_rate`, `exists_dual_projection_iInter`.

- The docstring of `projection_iInter_tendsto` says that a common relative interior point "is needed only for a rate". It is sufficient for the rate, not necessary.
- For half-spaces, dual blocks exist whenever the intersection is nonempty. This is Beck's Example 12.11 with Algorithm 5, which ROADMAP lists as left out.

This compiled in a few lines from `exists_dual_projection_polyhedron`, with the blocks `ys k • a k`:

```lean
example (a : κ → H) (β : κ → ℝ) (d : H) (hne : {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k}.Nonempty) :
    ∃ (ys : PiLp 2 fun _ : κ ↦ H) (xs : H), xs = ∑ k, ys k + d ∧
      ∀ k, -ys k ∈ normalCone {x | ⟪a k, x⟫_ℝ ≤ β k} xs
```

**Proposal:** add this lemma, and write "which is used only for a rate".

### 5. The ℓ₁ dual solution and its bound are private (usability)

**Place:** `exists_dual_l1`, `prox_mul_l1`, `l1_props` in `DualProximalGradientExamples.lean`.

**Evidence:** task (c), a strongly convex quadratic plus `τ ‖A x‖₁`, is the natural general form of the total variation theorems.
- I proved `‖x (k + 1) - xs‖² ≤ L |κ| τ² / (σ (k + 1))` from `y 0 = 0`.
- The proof took about 80 lines. Roughly 30 of them repeat these private lemmas.
- `exists_dual_l1` is already stated for a general `f` and a general continuous linear `D`.

**Proposal:**
- Make `exists_dual_l1` public, with a docstring.
- Better, state the two rates for `f + τ ‖A ·‖₁` with a strongly convex `f`, and derive `tv_denoising_rate` and `tv_denoising_rate_fast` from them.
- A lemma that `⟪Q z, z⟫ / 2 - ⟪q, z⟫` is `σ`-strongly convex, with subproblem `Q u - q = v`, would also help. `hasGradientAt_quadratic` and `strongConvexOn_of_hessian` are available for it.

### 6. No quantitative bound without a dual solution (statement, optional)

The proof gives more than convergence. This compiled in four lines for the plain method, for every `z`:

```lean
σ / 2 * ‖xs - x (k + 1)‖ ^ 2 + fenchelDual f g A z ≤
  f xs + g (A xs) + L * ‖y 0 - z‖ ^ 2 / (2 * (k + 1))     -- in EReal
```

- It bounds the primal error through any approximate dual point.
- It contains Theorem 12.8 as the case of a dual solution `z`, and it implies the convergence theorem.
- The same should work for the fast method with `2 L ‖y 0 - z‖² / (k + 2)²`; I did not compile that version.

**Proposal:** add both.

### 7. The index attributes some citations wrongly (prose)

I ran `citations` from `book_index.py` on the docstrings of the new files and the two new lemmas in existing files. These have no tag, or the wrong meaning:

| Declaration | Citation | Proposal |
|---|---|---|
| `ConvexFun.prox_comp_of_comp_adjoint_eq_smul` | Beck 6.15 | "special case of": Beck allows a shift `b`. The present "with a shift" can also be read as describing our statement |
| `prox_mul_sum_abs_edge_of_injective` | Beck 6.15 | "special case of" |
| `StrongConvexFun.hasGradientAt_fenchelConjugate_adjoint_add` | Beck 12.5 | "a step of", or move it to a later sentence; it is not Lemma 12.5 |
| `exists_dual_of_intrinsicInterior` | Beck, Assumption 12.14 | "the hypotheses of" |

### 8. The comparison with Combettes, Dũng and Vũ is incomplete (prose, low)

**Place:** "Implementation notes" of `DualProximalGradient.lean` and the FINDINGS entry.

**Evidence:** what is written is correct (their Theorem 3.7 (ii), condition (1.5)). Three facts are missing:
- Their steps may go up to `2 / ‖L‖²`, twice the range `1 / L ≤ σ / ‖A‖²` used here.
- They allow summable errors.
- They also prove weak convergence of the dual sequence.

**Proposal:** add one sentence, so that dropping the `sri` condition does not read as a pure generalization.

### 9. Small points

- **Existence of the total variation minimizer.** The module docstring refers to `existsUnique_isMinOn_add_comp`, which is stated in `EReal`. The `tv_*` theorems use a real-valued `IsMinOn`. The conversion took about 15 lines; a small public lemma would close the gap.
- **`isDualProxGradRun_diagCLM_iff`** cites Beck, Section 12.5 for the unaccelerated method. That section has only the fast one (Algorithm 9). Say "the unaccelerated form of".
- **"The block methods of [Beck, Section 12.5.3]"**: the methods are in Section 12.5.2, their convergence in 12.5.3.

## Checked and found correct

- **Statements against the source:** Theorems 12.2, 12.4, 12.8–12.10 and 12.19, Lemmas 12.3, 12.5, 12.7 and 12.15, Remark 12.20, and Algorithms 1–4, 6, 7 and 9. The shift from `k` to `k + 1` is right everywhere.
- **Constants:**
  - `2 m` for a graph with degree at most `m`, so `4` for a path and `8` for a grid;
  - `4 N τ²` and `16 N τ²` for paths;
  - `8 |κ'| τ²` for two matchings, from `‖D† ys‖² = 2 ‖ys‖²`;
  - `4 N τ²` for even and odd edges, a quarter of the fast bound.
- **Edge cases:** no index in `ι`, `A = 0` with `L > 0`, and `f + g ∘ A` nowhere finite.
- **FINDINGS on (12.31):** confirmed on the rendered page. The sum is printed with `|x_{i-1} - x_i|` for `i = 1, …, n - 1`. The `g₁` and `g₂` printed below it use the intended differences.
- **Discs that touch:** the normal cones at `0` are horizontal, so no dual solution exists unless `d` lies on the horizontal axis. The example is right.
- **Usability:** all three tasks compiled.
  - (a) Existence of the minimizer for a signal of any length. The explicit bounds for `(3, 0, 0)` are already in `NonVacuity.lean`.
  - (b) A polyhedron given by a matrix, with `L ≥ ∑ M i j²`. This was short; only the translation from rows to `mulVec` is needed.
  - (c) See finding 5.
- **Other citations:** [BC] 13.30, 16.9 and 24.14, and [Beck] 4.21, 6.6 and 6.15.
- **Refactoring:** the `EuclideanSpace` versions in `ProxActivation.lean` and `LegendreExamples.lean` keep their statements. `const_mul_convexIndicator` and `prox_const_mul_convexIndicator` moved unchanged. I found no duplicate of the new lemmas in the library.
- **optlib:** its file list has no dual proximal gradient method.
- **Wording:** `text_overlap.py` reports only titles for the three new files. I saw no close paraphrase.
- **Builds:** `lake build ConvexAnalysis --wfail` succeeds. `verify/NonVacuity.lean` with warnings as errors gives no message. Three main theorems depend only on the standard axioms.

## Not checked

- `verify/Axioms.lean`, `verify/Vacuity.lean`, `check_sources.sh`, `check_site.sh`, con-leche and the docBlame lint.
- The claim that no open Mathlib pull request covers the topic: my searches returned nothing even for very general terms, so I do not trust them.
- The proofs line by line; I relied on the kernel.
- Constants in Beck's Theorems 12.17 and 12.18, which are outside the package.
- The papers of Beck–Teboulle (2014) and Chambolle–Pock (2015); I compared only their bibliographic data with Beck's reference list.
- ReasBook beyond its file list and a few files of Chapter 12.
