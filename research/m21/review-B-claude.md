# Review of M21-B

Commit f1bd583. I found no false theorem, no vacuous main theorem and no wrong constant. The main problem is the boundedness hypothesis in the rate of the non-Euclidean gradient method. It makes the advertised generality of the quadratic case empty, and it is stronger than the hypothesis in ReasBook.

## Findings

### 1. The rate for greedy coordinate descent on quadratics never applies to a singular matrix (statement)

**Place:** `greedyCoordinateDescent_quadratic_sub_le` and its source `sub_le_div_of_descent` (`hR`), in `NonEuclideanGradient.lean`.

**Evidence:**
- The docstring says "with a positive semidefinite matrix `A`", which reads as a generalization of Beck's positive definite `A`.
- `hR` bounds the distance from one fixed `u` to the whole sublevel set. If `A d = 0` and `d ≠ 0`, that set contains a ray in direction `d` or `-d`, so no `R` exists.
- I proved this in Lean: `hA : A.PosSemidef`, `hR` and `A *ᵥ d = 0` imply `d = 0`. So the theorem covers exactly the positive definite case.
- ReasBook's Theorem 10.71 assumes only `infDist y XStar ≤ Rα` on the sublevel set. That is weaker, and it allows unbounded solution sets. Our theorem is therefore not a generalization of ReasBook's, contrary to the impression given by FINDINGS and the docstring.

**Proposal:** Let the comparison point depend on `z`. This version compiled, with almost the same proof as the present one:

```lean
theorem … (hf) (hf') (hM : 0 < M) (hdesc) {m : ℝ} (hR0 : 0 < R)
    (hR : ∀ z, f z ≤ f (x 0) → ∃ u, f u ≤ m ∧ ‖z - u‖ ≤ R) (k : ℕ) :
    f (x (k + 1)) - m ≤ R ^ 2 / (M * (k + 4))
```

- The current theorem is the case `m = f u` with constant `u`; the case `R = 0` needs the existing separate argument.
- Carry the change through `IsNonEuclideanGradientRun.sub_le` and both greedy theorems. A singular `A` with a solution is then covered.
- If the statement stays as it is, say "positive definite in effect" in the docstring and mention ReasBook's weaker condition.

### 2. Two matrix norm lemmas duplicate Mathlib

**Place:** `abs_apply_le_norm_toEuclideanCLM` and `norm_toEuclideanCLM_le_card_mul`, in `NonEuclideanGradient.lean`.

**Evidence:** `Mathlib/Analysis/CStarAlgebra/Matrix.lean` has `Matrix.norm_apply_le_l2_opNorm`, `Matrix.l2_opNorm_le_sqrt_card_mul_norm` and the bridge `Matrix.l2_opNorm_toEuclideanCLM`. Both proofs below compiled:
- first lemma: `rw [Matrix.l2_opNorm_toEuclideanCLM]; exact Matrix.norm_apply_le_l2_opNorm A i j`;
- second lemma: four lines from `l2_opNorm_le_sqrt_card_mul_norm`, `Real.sqrt_mul_self` and `Matrix.norm_le_iff`, in place of about 17.

**Proposal:** Use these proofs, or drop the lemmas and cite Mathlib's names. The search note mentions only gradient methods, so add the matrix norms.

### 3. Lemmas a user needs are missing or hidden in proofs (usability)

All three requested scenarios are feasible. These are the gaps I hit:

- **Derivative and convexity of `½ xᵀ A x + bᵀ x`.** Both are proved only inside `greedyCoordinateDescent_quadratic_sub_le`. For the exponentiated gradient method on a quadratic I had to prove them again, and `verify/NonVacuity.lean` does the same for its `sepF`. Extract two public lemmas. `abs_mulVec_add_sub_le` is already public and fits `hL` directly.
- **Strong convexity of least squares.** V-FISTA for lasso needs `StrongConvexOn univ m fun y ↦ ‖A y - b‖ ^ 2 / 2` from `∀ v, m * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2`. `Lasso.lean` has only convexity. The proof is six lines from `strongConvexOn_of_mul_norm_sub_sq_le_inner`.
- **`vfista_rate_lasso`.** With that lemma, the explicit soft-thresholding form follows as for `fista_rate_lasso`. I had to give `f`, `f'`, `r₀` and `s` explicitly; without `f` and `f'` elaboration timed out.
- **The radius `R` for greedy descent.** Nothing derives `R` from a lower bound `m ∑ (z i)² ≤ zᵀ A z`. For `b = 0`, `u = 0` it is a short Cauchy–Schwarz argument, `R = √(n x₀ᵀ A x₀ / m)`.
- **Runs of greedy descent.** No theorem gives a run. The non-vacuity example builds one with `Finite.exists_max` and `Nat.rec`.
- **The entropy on a closed convex part of the simplex.** `exists_forall_isMirrorStep_negEntropy` combines with `bregmanProxGrad_sub_le_of_const`, but the user must repeat most of the private `expGrad_setting`. A public version for `C ⊆ l1Simplex ι` would shorten this and could also give the existing theorem.
- **`hB` in `bregmanProxGrad_exists_tendsto`.** The docstring says it is needed only where `w'` is not continuous, but no lemma discharges it in the continuous case. Add one.

### 4. FINDINGS overstates what is new for V-FISTA (attribution)

**Place:** FINDINGS.md, "Theorem 10.42 (V-FISTA) holds in Hilbert spaces", and `StronglyConvexFista.lean`.

**Evidence:**
- Beck's footnote says the proof follows Theorem 4.10 of Chambolle and Pock's 2016 review. That review works in a "Hilbert or Euclidean space".
- Its theorem has the factor `(1 - √q)ᵏ` and also allows `g` to be strongly convex.
- Neither file mentions the review, and `docs/references.bib` has no entry for it.

**Proposal:** Add the entry, credit the review in the module docstring, and say in FINDINGS that the Hilbert space setting is known. What remains of our own is the free comparison point and the descent condition at the taken steps only.

### 5. The ReasBook comparison in FINDINGS is incomplete

**Place:** FINDINGS.md, "ReasBook proves these results for minimizers and with Beck's constants".

**Evidence:** This is true as far as it goes, and the remark on Lemma 10.70 is right. It omits the weaker boundedness condition from finding 1.

**Proposal:** Add that condition, or make it unnecessary by finding 1.

### 6. The backtracking induction is written twice

**Place:** `bregmanProxGrad_sub_le_of_backtrack` and `bregmanProxGrad_sub_le_of_backtrack_norm`.

**Evidence:** The `key` inductions are the same text with a different test and a different `δ`. The comment explains correctly why `backtrack_steps_spec` does not apply directly: the test and membership in `D` must be proved together.

**Proposal:** One private lemma for a general test `P : E → ℝ → Prop` that holds for `0 < τ ≤ δ` on `D`. It returns `x k ∈ D`, `min s (β δ) ≤ t k` and `P (x k) (t k)`.

### 7. Citations and the index of cited results

I ran `site/book_index.py` on the docstrings of the four modules.

- **Parts are lost.** `[Beck, Theorem 10.67][Beck], part (b)` puts the part outside the brackets, so the index shows none for Theorems 10.67 and 10.81 and Lemma 10.61. The rest of the library writes `[Beck, Lemma 9.4 (a)][Beck]` (45 occurrences, none in the new style outside these files). Change to that form.
- **`IsPrimalCounterpart` is listed under "mentioned by".** Its citation of (10.76) is in the second sentence. Move it to the first.
- **`IsMirrorStep.mul_add_sub_add_le`** is listed as [BauschkeBolteTeboulle2017, Lemma 5] without a tag, because "as in" is not a known phrase. It is stronger, since it keeps the term `t D_f (u, x)` and needs no convexity. Write "more general than".

### 8. Small inaccuracies in the prose

- **`isPrimalCounterpart_l1Dual`:** "The others are the convex combinations of these vectors" is false for `a = 0`, where every vector of the unit ball is one. Beck assumes `a ≠ 0`. Add the condition.
- **DESIGN.md:** "need not attain the dual norm (`ρ ≤ 1`), so that runs exist in every normed space" holds for `ρ < 1` only. ROADMAP has it right.
- **`bregmanProxGrad_bregmanDist_le_pow`, `bregmanProxGrad_sub_le_pow`:** the docstrings state `0 ≤ μ ≤ L`, but the theorems assume only `μ ≤ L`. Drop `0 ≤` or say it is not needed.
- **CONTENTS.md and `BregmanProxGradientExamples.lean`:** the Poisson loss "has no Lipschitz gradient" fails for `b = 0`, which the theorems allow. Write "in general". `not_exists_lipschitz_poisson` proves only the case of one variable with `A = b = 1`, as its docstring says.

### 9. Optional: derive `constantStep_sub_le` from V-FISTA

It follows from `vfista_sub_le` with `g = 0` in about six lines (checked, with `proxGradStep_zero`). The present proof is as short once `isOptimalMethodRun_of_constantStep` is there. The reason in ROADMAP for keeping it is sound, since it is an instance of Nesterov's scheme. I would leave it.

## Checked and found correct

**Constants, recomputed**
- **Lemmas 10.65 and 10.66:** all three step rules, with `c = γ`, `τ₀ = 1 / s`, `β = 1 / η`; for `ρ = 1` they are Beck's values of `M`.
- **Lemma 10.70:** `a 1 ≤ γ / 4` and the induction give `γ / (k + 3)` for `k ≥ 1`. The better constant is right, and FINDINGS makes no claim of novelty for it.
- **Theorem 10.81 with B5:** `1 / min s (β / L)` is Beck's `α L_f`.
- **Theorem 10.42:** factor, momentum and initial term agree.
- **[LuFreundNesterov2018, Theorem 3.1]:** both bounds of (26), the bound (27), and the case `μ = 0`.
- **[BauschkeBolteTeboulle2017]:** Lemmas 1, 5 and 7, the step range and the rate of Theorem 1 (iv) are described correctly. "Variant of" is right for Theorem 2.

**Edge cases**
- `μ = L` works in V-FISTA and in the power bounds; the sharp rate excludes it.
- `N = 0` is excluded where one divides by `N`.
- `R = 0` is handled.
- `L > 0` costs nothing, since a larger constant is always allowed.

**FINDINGS on Section 10.9.2**
- The statement is right and fair. Beck defines differentiability only at interior points (Definition 3.28), so `dom ∂ω` lies in the interior of `dom ω`. The start is then the common point that Lemma 9.7 lacks.
- `exists_forall_isMirrorStep_mem_interior` has matching hypotheses.
- The data `ω x = x log x`, `g = δ_{0}` satisfy the assumptions (for example with `f = 0`) and leave no admissible start.

**Other checks**
- **Existing theorems:** the statements of `abs_sub_sub_inner_sub_le` and `convexOn_of_forall_add_inner_le` are unchanged; only their proofs now go through normed spaces.
- **Descent lemma:** I found no second version of it in normed spaces in the library.
- **ReasBook and optlib:** the settings described for ReasBook's Lemmas 10.61, 10.65 and 10.70 and Theorems 10.42, 10.67, 10.71 and 10.72 (which is Beck's 10.81) are right. optlib's file list matches the claims about it.
- **Copyright:** the overlap script reports only titles for the four new Lean files, and I noticed no close paraphrase.
- **Lean:** `verify/NonVacuity.lean` passes with warnings as errors, `verify/check_sources.sh` passes, and six main theorems use only the three standard axioms.

## Not checked

- The full build, `verify/Vacuity.lean`, `verify/Axioms.lean` as a whole, con-leche, the website build and the docBlame lint. I used the existing compiled files.
- Appendix A.2 of Lu, Freund and Nesterov beyond its opening. I did not compare its treatment of the composite term line by line.
- The published version of Bauschke, Bolte and Teboulle, and the bibliographic data at Crossref.
- optlib's proofs; I looked only at its file list. ReasBook's proofs and its Lemmas 10.66 and 10.69 in detail.
- Mathlib pull requests beyond a few keyword searches, which found nothing that contradicts the notes.
- The later commit with the Gemini review, which appeared while I was working. I did not read it.
