### Verdict

* **False or vacuous Lean statements:** **None.** Every theorem in commit `a547312` is mathematically true and non-vacuous. However, `not_forall_rad_gaussInv_le` is **weaker than the intended negation** of Neumaier's Theorem 4.5.12 because it omits the strict diagonal dominance / H-matrix (`0 < mig`) hypothesis inside the negated universal quantifier (Finding 1).
* **Theorem 4.5.12 counterexample:** **Confirmed.** Hand recomputation in exact rational arithmetic verifies all details:
  * Let $A = \begin{pmatrix} [2, 3] & 1 \\ 1 & 2 \end{pmatrix}$, $b = \begin{pmatrix} 1 \\ 2 \end{pmatrix}$, and $C = I$.
  * **Hypotheses:** $CA = A$ is regular, an H-matrix, and strictly diagonally dominant with row ratios
    $$\frac{|(CA)_{01}|}{\langle (CA)_{00} \rangle} = \frac{1}{2}, \qquad \frac{|(CA)_{10}|}{\langle (CA)_{11} \rangle} = \frac{1}{2},$$
    so Neumaier's condition (22) holds with $\beta = 1/2 < 1$ (and $C = I$ is nonsingular).
  * **Solution set and hull:** Every $\tilde{A} \in A$ has the form $\begin{pmatrix} \alpha & 1 \\ 1 & 2 \end{pmatrix}$ with $\alpha \in [2, 3]$. Solving $\alpha x_0 + x_1 = 1$, $x_0 + 2x_1 = 2$ gives $(2\alpha - 1)(x_1 - 1) = 0$; since $2\alpha - 1 \in [3, 5]$, $x_1 = 1$ and $x_0 = 0$ independently of $\alpha$. Thus $\Sigma(A, b) = \{(0, 1)\}$, $A^H b = ([0, 0], [1, 1])$, and $\operatorname{rad}(A^H b) = (0, 0)$, so $\|\operatorname{rad} A^H b\| = 0$ in every norm.
  * **Interval Gauss elimination:** Pivot $A_{00} = [2, 3] \not\ni 0$, multiplier $A_{10} / A_{00} = [1/3, 1/2]$.
    * Schur complement: $\Sigma(A) = 2 - [1/3, 1/2] \cdot 1 = [3/2, 5/3] \not\ni 0$.
    * Reduced right-hand side: $b'_0 = 2 - [1/3, 1/2] \cdot 1 = [3/2, 5/3]$.
    * Back substitution:
      $$x_1 = \frac{[3/2, 5/3]}{[3/2, 5/3]} = \left[\frac{3}{2}, \frac{5}{3}\right] \cdot \left[\frac{3}{5}, \frac{2}{3}\right] = \left[\frac{9}{10}, \frac{10}{9}\right], \qquad \operatorname{rad}(x_1) = \frac{19}{180} > 0,$$
      $$x_0 = \frac{1 - 1 \cdot [9/10, 10/9]}{[2, 3]} = \left[-\frac{1}{9}, \frac{1}{10}\right] \cdot \left[\frac{1}{3}, \frac{1}{2}\right] = \left[-\frac{1}{18}, \frac{1}{20}\right], \qquad \operatorname{rad}(x_0) = \frac{19}{360} > 0.$$
    Hence Neumaier's upper bound (23), $\|\operatorname{rad} (CA)^G(Cb)\| \le \frac{1+\beta}{1-\beta} \|\operatorname{rad} A^H b\| = 0$, fails for every norm and every constant factor. Meanwhile, $([0,0], [1,1])$ solves the Jacobi equations $z_0 = (1 - z_1)/[2,3]$, $z_1 = (2 - z_0)/2$, so $A^F b = ([0, 0], [1, 1])$ is thin, matching Theorem 4.4.9.
  * **Corrected theorem (`rad_gaussInv_le_of_mid_eq_zero`):** Correct and non-vacuous; adding $\operatorname{mid}(CA)$ diagonal lets Theorem 4.5.11 apply directly to $CA$.
  * **Proof-gap diagnosis:** Mathematically completely plausible. Symmetrizing off-diagonal entries to $B_{ii} = (CA)_{ii}$, $B_{ik} = [-1, 1](CA)_{ik}$ keeps $\langle B \rangle = \langle CA \rangle$ (and the same $\beta = 1/2$) while making $\operatorname{mid}(B)$ diagonal, so $(CA)^G(Cb) \subseteq B^G(Cb) \subseteq B^F(Cb)$ holds by 4.5.1(i) and 4.5.11; however, Theorem 4.4.9 applied to $B$ bounds $\operatorname{rad} B^F(Cb)$ by $\operatorname{rad} B^H(Cb)$, not $\operatorname{rad} A^H b$ (here $\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix} \in B$ yields $(4/3, 5/3) \in \Sigma(B, Cb)$, so $B^H(Cb)$ is fat). *Unverified:* the exact printed wording of Theorem 4.5.12 and its proof in [Neumaier1990] could not be checked without the book.

---

### Numbered Findings

1. **Location:** [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L2269-L2276), `ConvexAnalysis.IntervalArith.not_forall_rad_gaussInv_le`  
   **Severity:** wrong statement (logically weaker than the negation of Neumaier's Theorem 4.5.12)  
   **What is wrong:** The negated universal statement omits `IsStrictlyDiagDominant (matMul (C.map .pure) A)` and `IsHMatrix (matMul (C.map .pure) A)` (as well as `IsUnit C` and `0 ≤ β`). Because Lean defines `x / 0 = 0`, the hypothesis
   ```lean
   ∀ i, ∑ k ∈ Finset.univ.erase i, mag (matMul (C.map .pure) A i k) /
     mig (matMul (C.map .pure) A i i) ≤ β
   ```
   with `β < 1` does **not** force `0 < mig (matMul (C.map .pure) A i i)`, strict diagonal dominance, or the H-matrix property (any row with `0 ∈ (CA) i i` evaluates to `0 ≤ β`). Consequently, `not_forall_rad_gaussInv_le` negates an overly broad statement—making it logically weaker than the negation of Theorem 4.5.12 and not the negation of `rad_gaussInv_le_of_mid_eq_zero` without `hmid` (since `rad_gaussInv_le_of_mid_eq_zero` assumes `h : IsHMatrix (matMul (C.map .pure) A)`). Although the *proof* instantiates a genuine strictly diagonally dominant H-matrix with `C = 1`, the *type signature* does not record this.  
   **Concrete fix:** Strengthen the negated universal statement by adding `IsStrictlyDiagDominant (matMul (C.map .pure) A)` (or `h : IsHMatrix (matMul (C.map .pure) A)`), `IsUnit C`, and `0 ≤ β` to the hypotheses inside `¬ ∀ ...`:
   ```lean
   theorem not_forall_rad_gaussInv_le :
       ¬ ∀ (A : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ)) (b : Fin 2 → NonemptyInterval ℝ)
         (C : Matrix (Fin 2) (Fin 2) ℝ) (β r : ℝ)
         (h : IsHMatrix (matMul (C.map .pure) A)),
         IsUnit C → IsStrictlyDiagDominant (matMul (C.map .pure) A) →
         0 ≤ β → β < 1 →
         (∀ i, ∑ k ∈ Finset.univ.erase i, mag (matMul (C.map .pure) A i k) /
           mig (matMul (C.map .pure) A i i) ≤ β) →
         (∀ k, rad (hull A b (h.isRegular.of_matMul_map_pure) k) ≤ r) →
         ∀ i, rad (gaussInv (matMul (C.map .pure) A) (mulVec (C.map .pure) b) i) ≤
           (1 + β) / (1 - β) * r
   ```
   The existing proof already satisfies all of these with `C = 1`, `β = 1/2`, and `isHMatrix_counterexample`.

2. **Location:** [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L1450-L1451) (`fixedPointInv`) and [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L1736-L1737) (`IsMMatrix.fixedPointInv_eq_hull`)  
   **Severity:** documentation  
   **What is wrong:** Both docstrings split a citation reference key across a line break: `[Neumaier, Theorem 4.4.4][\nNeumaier1990]` and `[Neumaier, Theorem 4.4.8][\nNeumaier1990]`. These are the only two places in `ConvexAnalysis/` with `][` at end-of-line; line breaks inside `[key]` can prevent doc-gen4's bibliography linker from matching `Neumaier1990`.  
   **Concrete fix:** Reflow those two docstrings so `[Neumaier, Theorem 4.4.4][Neumaier1990]` and `[Neumaier, Theorem 4.4.8][Neumaier1990]` do not split inside `[Neumaier1990]` (or at least keep `[Neumaier1990]` intact on one line, matching the rest of the repository).

3. **Location:** [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L1766-L1772), `ConvexAnalysis.IntervalArith.isRegular_of_isHMatrix_matMul`  
   **Severity:** proof simplification / API duplication  
   **What is wrong:** `isRegular_of_isHMatrix_matMul` duplicates `IntervalArith.IsRegular.of_matMul_map_pure` from [IntervalLinearSystems.lean](ConvexAnalysis/IntervalLinearSystems.lean#L829-L832) and reproves it via `Matrix.det_mul`. Similarly, `one_mem_matrixBox_one` ([IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L898-L903)) is already `map_pure_one ▸ mem_matrixBox_map_pure 1`.  
   **Concrete fix:** Replace the proof of `isRegular_of_isHMatrix_matMul` with `h.isRegular.of_matMul_map_pure` (or use `h.isRegular.of_matMul_map_pure` directly at call sites and drop the wrapper). Simplify `one_mem_matrixBox_one` to `map_pure_one (n := ι) ▸ mem_matrixBox_map_pure 1`.

4. **Location:** [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L1040-L1083), [L1389-L1410](ConvexAnalysis/IntervalGaussSeidel.lean#L1389-L1410), [L1936-L2006](ConvexAnalysis/IntervalGaussSeidel.lean#L1936-L2006)  
   **Severity:** missing generality or API (API placement / mild overlap)  
   **What is wrong:** Several general scalar-interval and `symmInterval` lemmas (`exists_eq_sub_of_mem_sub`, `mig_eq_zero_of_zero_mem`, `mul_swap`, `mag_div_eq`, `mag_symmInterval`, `mul_symmInterval`, `symmInterval_mul`, `div_symmInterval`, `mag_sub_symmInterval`, `sub_symmInterval_eq_add`) are defined in `IntervalGaussSeidel.lean`. In particular, `mag_div_eq` strengthens `IntervalArithmetic.mag_div_le` ([IntervalArithmetic.lean](ConvexAnalysis/IntervalArithmetic.lean#L925)), and `mag_sub_symmInterval` + `sub_symmInterval_eq_add` strengthen `add_le_mag_add_symmInterval` ([IntervalPreconditioning.lean](ConvexAnalysis/IntervalPreconditioning.lean#L1618)). Also, `exists_eq_sub_of_mem_sub` can be proved in 3 lines from `coe_add` and `coe_neg` (`sub_eq_add_neg`).  
   **Concrete fix:** During the next docking/cleanup pass (or now), consider moving the general `NonemptyInterval` lemmas to `IntervalArithmetic.lean` and the `symmInterval` algebra to `MMatrices.lean` (and reusing `mag_sub_symmInterval` / `sub_symmInterval_eq_add` in `IntervalPreconditioning.lean`).

5. **Location:** [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L2169-L2183), `rad_gaussInv_le_of_mid_eq_zero`, and [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L131-L147) (left-out list)  
   **Severity:** missing generality or API  
   **What is wrong:** Three small, useful corollaries that are almost immediate from the existing machinery were left out:
   1. **Neumaier's (24) (`C = (mid A)⁻¹`)**: `IntervalPreconditioning.lean` already proves `map_mid_matMul_inv` (`(matMul ((M.map mid)⁻¹.map .pure) M).map mid = 1`, [IntervalPreconditioning.lean](ConvexAnalysis/IntervalPreconditioning.lean#L299)), so specializing `rad_gaussInv_le_of_mid_eq_zero` to `C = (A.map mid)⁻¹` is a ~5-line theorem that formally backs up the claim in `FINDINGS.md` and the module docstring that the corrected theorem covers Neumaier's (24).
   2. **Convergence of Gauss–Seidel iteration from `Aᶠ b ≤ X₀`** (part of Corollary 4.4.6): using `IsHMatrix.exists_gaussSeidelOp_eq_some_of_fixedPointInv_le` and the same `excess`-contraction argument already written for `jacobiIter` in `IsHMatrix.exists_jacobiOp_eq_self_of_le`, one gets convergence of `gaussSeidelIter A b l X₀` to `fixedPointInv A b h` in ~20 lines.
   3. **Translated Hansen–Sengupta bridge for general `x₀`**: `hansenSengupta_zero_eq_gaussSeidelOp` only covers `x₀ = 0`, whereas the general identity `H(x₀, X) = x₀ + Γ(G, -b, X - x₀)` (when `∀ i ∈ l, 0 ∉ G i i`) is a short induction useful to nonlinear interval-Newton packages.  
   *(All three omissions are honestly documented, and leaving out Theorems 4.3.9, 4.4.5 (ii), sublinear maps 4.4.1–4.4.3, and 4.5.13–4.5.15 is reasonable.)*  
   **Concrete fix:** At minimum, add the 5-line corollary for `C = (A.map mid)⁻¹` (Neumaier's (24)) right after `rad_gaussInv_le_of_mid_eq_zero`.

6. **Location:** [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L1857-L1867), `hull_le_fixedPointInv_matMul`  
   **Severity:** documentation  
   **What is wrong:** The docstring (and module docstring line 111) states that the second conclusion is `(C A)ᶠ (C b) ⊆ x̌ + w [-1, 1]`, whereas the actual Lean statement is the equivalent magnitude inequality
   `(fun i ↦ mag (z i - .pure (mid (x i)))) ≤ (comparison (CA))⁻¹ *ᵥ ((CA).map mag *ᵥ (rad ∘ x))`.  
   **Concrete fix:** Update the docstring to say `|(C A)ᶠ (C b) - x̌| ≤ w` (equivalent to `(C A)ᶠ (C b) ⊆ x̌ + w [-1, 1]`), matching the Lean statement verbatim.

7. **Location:** [README.md](README.md#L219)  
   **Severity:** citation / documentation  
   **What is wrong:** The status table says `Propositions 4.3.1–4.3.4`, whereas 4.3.3 is an Example (`Example 4.3.3`), not a Proposition.  
   **Concrete fix:** Change `Propositions 4.3.1–4.3.4` to `Propositions 4.3.1, 4.3.2, 4.3.4`.

8. **Location:** [FINDINGS.md](FINDINGS.md#L172) and [verify/NonVacuity.lean](verify/NonVacuity.lean#L13160-L13181)  
   **Severity:** documentation  
   **What is wrong:** Two minor polish items:
   1. In `FINDINGS.md`, `(Aᴳb)₁ = [-1/18, 1/20]` is 1-indexed (consistent with `FINDINGS.md`'s book convention, while `IntervalGaussSeidel.lean` and `ROADMAP.md` write 0-indexed `(Aᴳ b)₀`), and omits the second component `(Aᴳb)₂ = [9/10, 10/9]`—whose radius `19/180` is actually larger than `rad (Aᴳb)₁ = 19/360` and realizes `‖rad Aᴳb‖_∞`.
   2. In `verify/NonVacuity.lean`, the non-vacuity example for `rad_gaussInv_le_of_mid_eq_zero` uses `b = 0` (`r = 0`), which establishes satisfiability of the hypotheses but only exercises the degenerate `0 ≤ 0` bound.  
   **Concrete fix:** In `FINDINGS.md`, write `Aᴳb = ([-1/18, 1/20], [9/10, 10/9])` (both components fat). In `verify/NonVacuity.lean`, consider testing `rad_gaussInv_le_of_mid_eq_zero` on `gdA` with a nonzero right-hand side (or a non-identity midpoint preconditioner `C = (mid A)⁻¹`).

---

### Verification Summary of Other Checked Items

* **`gaussSeidelHull` and formula (5):** Defining `gaussSeidelHull` as `intervalHull (truncSolutionSet a b x)` in `_root_.Interval ℝ` (with `⊥` for empty) is sound; `truncSolutionSet ⊆ x` ensures boundedness so the unbounded junk branch of `intervalHull` is never hit. The four cases (`0 ∉ a`; `0 ∈ a, 0 ∈ b`; `0 ∈ a, 0 < b.fst`; `0 ∈ a, b.snd < 0`) are exhaustive and mathematically exact (minor note: the `0 ∈ a`, `b > 0` / `b < 0` cases keep `intervalHull` on the RHS, matching Neumaier's (5), without closed-form endpoint splits). All of Proposition 4.3.2 (7)–(14) and Lemma 4.5.10 are correctly stated and proved, with (14) and 4.5.10 appropriately generalized to `a ≤ a' + a''`.
* **`gaussSeidelOp` with a list `l`:** Clean `List.foldlM` design matching `HansenSengupta.lean`. Hypotheses on `l` (`∀ i, i ∈ l` where all rows must be visited, arbitrary `l` otherwise) are tight; repeated rows do not break any statement. Theorem 4.3.5 (`gaussSeidelIter_le_splittingIter`, `gaussSeidelIter_le_krawczykIter`) interfaces cleanly with `IntervalPreconditioning.krawczykIter` (nonemptiness of the Gauss–Seidel iterate forces Krawczyk's intersections to be nonempty). Propositions 4.3.7, 4.3.11 and Corollary 4.3.12 are sound.
* **Hansen–Sengupta bridge:** `hansenSengupta_zero_eq_gaussSeidelOp` is sound and rightly assumes `∀ i ∈ l, 0 ∉ G i i` (since `HansenSengupta.hansenSenguptaStep` skips rows with `0 ∈ G i i` whereas `gaussSeidelRow` can shrink or empty them). Docstring updates in `HansenSengupta.lean` and `IntervalGaussElimination.lean` are accurate.
* **`fixedPointInv` and Barth–Nuding:** Existence via nested Jacobi iterates from `⟨A⟩⁻¹ |b| [-1, 1]` and `excess` contraction is clean and avoids Perron–Frobenius; uniqueness (`IsHMatrix.eq_fixedPointInv_iff`) ensures proof irrelevance in `h : IsHMatrix A`. `fixedPointInv_map_pure` rightly restricts to thin `b` (for fat `b` and a thin H-matrix that is not signature-similar to an M-matrix, e.g. $3I + (J - I)$ on $\mathbb{R}^3$ with $b = [-1,1]^3$, $A^F b \neq A^{-1} b$). Barth–Nuding (`IsMMatrix.fixedPointInv_eq_hull`) is sound for arbitrary `b`.
* **Theorem 4.4.9 ((21), (22)) and Theorem 4.5.11:** The single-use row-by-row construction in `mig_mul_mag_sub_mid_le` is rigorous and avoids inflating the diagonal factor in (22). Stating (22) with an arbitrary upper bound `r` on the radii of `Aᴴ b` is equivalent to the `ℓ∞`-norm form on nonempty index types and more ergonomic when `r = 0`. The Schur-complement induction for `IsHMatrix.gaussInv_le_jacobiOp` and `IsHMatrix.gaussInv_le_fixedPointInv` (Theorem 4.5.11) is sound and uses `∀ i k, i ≠ k → mid (A i k) = 0` cleanly.
* **Documentation & formatting checks:** All lines in changed Lean files are ≤ 100 characters; every public declaration in `IntervalGaussSeidel.lean` has a docstring; the module docstring contains all required sections in Mathlib order; `Neumaier1990` is present in `docs/references.bib`; all qualified Lean names in docstrings and `FINDINGS.md` anchors match declarations.
* **Unverified against the physical book [Neumaier1990]:** Exact theorem/proposition/corollary/equation numbers across Sections 4.3–4.5 (including (4)–(25), Theorem 4.3.5, Proposition 4.3.7, 4.3.11, Corollary 4.3.12, Theorems 4.4.4, 4.4.5, 4.4.8, 4.4.9, Lemma 4.5.10, Theorems 4.5.11–4.5.12), the exact printed proof of Theorem 4.5.12, and the remark on a typo in Corollary 4.4.7.
