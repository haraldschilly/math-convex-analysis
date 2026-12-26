# Review of M21-F

The statements are correct. I found no false theorem, no vacuous hypothesis and no result weaker than the Beck result it cites. Finding 1 is a real obstacle to using the matrix space with the rest of the library. Findings 2 and 3 are gaps in the API and in one claim. The rest is small.

## Findings

**1. The operator norm of a linear map on matrices does not elaborate, so the library's operator theorems cannot be used on this space (important).**
- **Place:** `SpectralFunction.lean:120–148`, and the item on the matrix space in `DESIGN.md`.
- **Evidence:** After `open scoped Matrix.Norms.Frobenius`, all of these fail:
  - `#synth Norm (Matrix m n ℝ →L[ℝ] Matrix m n ℝ)`
  - the same with target `EuclideanSpace ℝ m`
  - the same with source `symmetricMatrices n`
- **Cause:** `→L[ℝ]` picks up Mathlib's `instTopologicalSpaceMatrix`. It does not unify with the topology of the Frobenius norm at instance transparency. The failure also occurs with Mathlib alone, so the package did not introduce it, but its choice of space inherits it.
- **Consequences:**
  - `γ * ‖A‖ ^ 2 ≤ 1` cannot be written for a linear map `A` on matrices.
  - `norm_adjoint_apply_sub_sub_le` cannot be stated.
  - `rw [ContinuousLinearMap.eq_adjoint_iff]` fails.
  - Task (c), matrix completion, stops here. The same obstacle meets any library theorem that mentions `‖A‖` for such a map.
- **Proposal:** Add one reducible instance to the scope, with high priority:
  ```lean
  @[reducible] noncomputable def frobeniusTopologicalSpace : TopologicalSpace (Matrix m n ℝ) :=
    (Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)).toMetricSpace
      |>.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  scoped[Matrix.Norms.Frobenius] attribute [instance high] frobeniusTopologicalSpace
  ```
  - With it (written with plain projections) as a local instance, the norm exists and task (c) goes through completely, including the rate.
  - `SpectralFunction.lean` still compiles with the instance placed before `inner_eq_trace`, and `‖A‖` then also works on `symmetricMatrices`. I did not rebuild the other files with it.
  - If you do not want the instance, document the limitation and the workaround in `DESIGN.md` and in the module docstring.
  - Either way, add an example with a linear map on matrices to `verify/NonVacuity.lean`.

**2. The nuclear norm lacks the lemmas that the algorithms ask for.**
- **Place:** `SingularValueFunctionExamples.lean`, section `NuclearNorm`.
- **Missing:**
  - Convexity and continuity of `nuclearNorm`. `ista_rate_coe` needs convexity and lower semicontinuity.
  - Continuity of `singularValueVector` and `eigenvalueVector` as named lemmas. Now one has to go through `isNormalDecomposition_….lipschitzWith.continuous`. `fun_prop` runs into a timeout on `Continuous nuclearNorm`.
  - `lowerSemicontinuous_sum_singularValueVector`. The eigenvalue version exists.
  - The scaling step. `proxGradStep` uses `(γ : EReal) * g y`, while `prox_const_mul_nuclearNorm` is stated for `((τ * nuclearNorm Z : ℝ) : EReal)`. The helper `coe_mul_nuclearNorm` is private. `Lasso.lean` has `proxGradStep_mul_sum_abs` for exactly this purpose.
- **Proposal:** Add `convexOn_nuclearNorm`, `continuous_nuclearNorm`, `continuous_singularValueVector`, `continuous_eigenvalueVector`, `lowerSemicontinuous_sum_singularValueVector` and `proxGradStep_mul_nuclearNorm`. Each took me a few lines or follows the eigenvalue version. A theorem `ista_rate_matrixCompletion` or an example would then be short.

**3. "Every proximal point" is claimed, but at matrix level only points with a given `U` are treated.**
- **Place:** `FINDINGS.md:1285`; `isProxAt_comp_eigenvalueVector_iff`; `isProxAt_comp_singularValueVector_iff`.
- **Evidence:**
  - The two matrix theorems take `P = U diag(p) Uᵀ` (or `U diag(p) Vᵀ`) as a hypothesis, with the `U` that diagonalizes `X`.
  - They do not say that every proximal point of `f ∘ λ` at `X` has this form for some diagonalization. Drusvyatskiy and Paquette, Theorem 4.1, does say that.
  - In the library it follows only from the abstract `IsNormalDecomposition.isProxAt_comp_iff`, which also needs `f (γ P) = r`.
- **Proposal:** Add for both cases the analogue of `hasSubgradientAt_comp_eigenvalueVector_iff`, for proper `f`:
  - `IsProxAt (f ∘ λ) P X ↔ ∃ U ∈ orthogonalGroup, ∃ p v, X = … ∧ P = … ∧ IsProxAt f p v`.
  - For proper `f` the value at a proximal point is finite, so `hr` disappears.
  - Otherwise weaken the sentence in `FINDINGS.md`.

**4. The list of misprints in `ROADMAP.md` is partly wrong and incomplete.**
- **Place:** `ROADMAP.md:5035–5036`.
- **Evidence from the rendered pages:**
  - The star in the proof of Theorem 7.26 is **not** missing. Page 190 prints `(f* ∘ σ)(Y)`. The star is misplaced only in the text extraction.
  - The real slip in that proof is `Tr(XY)` in the first display, which should be `Tr(XᵀY)`. For `m ≠ n` the product `XY` is not defined.
  - Definition 7.22 (p. 189) has the same slip as Definition 7.12, `f` for `g`.
  - Theorems 7.15 and 7.26 write `f : 𝔼 → (-∞, ∞]` where `ℝⁿ` and `ℝʳ` are meant.
  - The set `C` before (7.11) on p. 194 is printed as a subset of `ℝ^{m×n}` and should be in `ℝʳ`.
- **Proposal:** Remove the claim about `*` and list these slips instead.

**5. Opening a second norm scope silently changes the meaning of `prox` on matrices.**
- **Evidence:**
  - `prox` and `IsProxAt` need only a norm, not the inner product.
  - With `Matrix.Norms.L2Operator` opened after `Matrix.Norms.Frobenius`, `prox (…) X` elaborates without any error to the proximal point for the **operator norm**.
  - `‖X‖` changes in the same way.
  - `prox_const_mul_nuclearNorm` then fails with a `whnf` timeout, which gives no hint of the cause.
  - In the opposite order everything is right.
- **Proposal:** Put one sentence into the paragraph "The space" of `SpectralFunction.lean` and into `DESIGN.md`: open no other `Matrix.Norms.*` scope, or open the Frobenius scope last. The docstring in `SingularValueFunctionExamples.lean` says only that the scopes compete.

**6. A longer proof than necessary for Theorem 7.9.**
- **Place:** `fenchelConjugate_apply_linearIsometryEquiv` in `NormalDecomposition.lean`.
- **Evidence:** It follows from the existing `fenchelConjugate_comp_linearIsometryEquiv` (`Conjugate.lean:400`). This compiles:
  ```lean
  have h := congrFun (fenchelConjugate_comp_linearIsometryEquiv g f) u
  rw [show f ∘ g = f from funext hf] at h
  exact h.symm
  ```
- **Proposal:** Use this proof.

**7. The level `μ` for the spectral norm has no existence lemma.**
- **Place:** `prox_const_mul_iSup_abs`, `prox_const_mul_iSup_singularValueVector`.
- **Evidence:** The hypothesis is a disjunction together with `0 ≤ μ`. `exists_sum_max_sub_eq` gives a level for `|x|` that may be negative, so a user has to argue by cases.
- **Proposal:** Add `∃ μ ≥ 0, ∑ i, max (|x i| - μ) 0 = α ∨ μ = 0 ∧ ∑ i, |x i| ≤ α` for `α ≥ 0`, and refer to it in both docstrings.

**8. The index type `Fin (min (card m) (card n))` is awkward with explicit matrices.**
- **Evidence:**
  - For a `3 × 2` matrix, `prox_comp_singularValueVector` accepts factors indexed by `Fin 2` if all types are fixed beforehand.
  - When I proved the factorization inside the call of `exists_perm_singularValueVector_eq`, the sums ran over `Fin (min …)`, and `Fin.sum_univ_two` did not apply.
  - Separable functions and the spectral norm avoid this, since they take any `κ`.
- **Proposal:** State the value, permutation and proximal theorems for a column type `κ` with an equivalence to `Fin (min …)`. A docstring hint to state the factorization as a separate `have` would be the minimum.

**9. Small points of prose and form.**
- `ConvexFun.apply_zero_le_of_even`: the docstring says "proper", but the theorem does not assume it.
- `prox_const_mul_iSup_abs` cites [Beck, Example 6.48] as if the statement were the same. Beck writes `x - λ P(x / λ)`. Use "a variant of", as for Example 6.49.
- `DESIGN.md` calls `G` a group, but `IsNormalDecomposition` asks only for a set.
- The scaled functions have two forms: `(α : EReal) * …` for `logDetBarrier` and the largest eigenvalue, and `((τ * … : ℝ) : EReal)` for the trace, nuclear and spectral norms. Choose one or explain it in `DESIGN.md`.
- `FINDINGS.md`, entry "Spectral functions": the first line is much longer than the others.
- `FINDINGS.md` could mention one gain. Beck's Definition 7.1 makes properness part of symmetry, so Theorem 7.9 read literally fails for `f x = -‖x‖²`, whose conjugate is `⊤` everywhere. The Lean version has no such problem. Nothing later in the chapter is affected.

## Usability tasks

| Task | Result |
|---|---|
| (a) `prox` of `τ‖·‖_*` with `τ = 1` at `!![3,0;4,0;0,2]` | Solved, value `!![12/5,0;16/5,0;0,1]`. Easy once the factorization is known. `‖·‖_*` without a factor needs `one_mul` first. |
| (b) Projection of `!![0,2;2,3]` onto the semidefinite cone | Solved, value `!![4/5,8/5;8/5,16/5]`. The only work is the arithmetic with `√5` in `U`. A criterion without diagonalization would help: `P ⪰ 0`, `P - X ⪰ 0`, `tr (P (P - X)) = 0`. |
| (c) Matrix completion, step and rate | Fails as the library stands (finding 1). With the topology instance and the lemmas of finding 2 I proved the step `U diag(soft_{γτ} v) Vᵀ` and, for `γ = 1`, the rate `‖X₀ - Y‖² / (2 (N + 1))` from `ista_rate_coe`. Only the standard axioms are used. |

## Checked and found correct

- **`IsNormalDecomposition`:** The four fields are what the proofs need, and both instances satisfy them. The theorems give Beck's 7.14, 7.15, 7.17, 7.18, 7.25, 7.26, 7.28 and 7.29, with weaker hypotheses where the docstrings say so.
- **Equality in the trace inequalities:** Both directions, with the same order of the eigenvalues, as Beck's theorems ask.
- **Thin decomposition:** It covers `m ≤ n`, `n ≤ m`, zero matrices and empty index types. `mul_mul_transpose_eq_submatrix` translates the full form.
- **Proximal formulas:** Any order, repeated or zero values, negative entries of `v`, and decompositions with fewer columns for separable functions and the spectral norm.
- **Examples:** I recomputed the formulas for `-log det` and its conjugate, entropy, largest eigenvalue, trace norm, semidefinite cone, spectahedron, nuclear norm, spectral ball, spectral norm and Eckart–Young.
- **Chapter 7:** I compared the tables of 7.13, 7.16, 7.19, 7.20, 7.27, 7.30 and 7.31 on rendered pages and found no false entry. The finding on the sentence before Theorem 7.14 (p. 183) is right and fair.
- **Completeness:** `Matrix n n ℝ` and `symmetricMatrices n` are accepted where the library asks for a complete inner product space, for example by `ista_rate`.
- **Sources:** [R, Corollary 12.3.1], and Theorem 4.1 and Appendix A of Drusvyatskiy–Paquette, fit their citations. The four Mathlib pull requests are open and have the described topics. A search of the pinned Mathlib found no trace inequality, nuclear norm or singular value decomposition. ReasBook's branch has a Chapter 7 for Beck.
- **Tools:** `verify/check_sources.sh` passes, the docstring linter reports nothing, and the four main theorems I tested use only the standard axioms.

## Not checked

- The full build with `--wfail`, the vacuity scan, `verify/NonVacuity.lean`, the website check and con-leche. I read the new examples but did not run them.
- The effect of the instance in finding 1 on files other than `SpectralFunction.lean`.
- The texts of Fan, Theobald, Davis, Lewis, Mirsky, Hoffman–Wielandt and Cai–Candès–Shen, and their bibliographic data at Crossref.
- The content of ReasBook's files (only the list of files), and optlib.
- Overlap of wording with the book by `tools/text_overlap.py`. Reading the prose, I noticed no close paraphrase.

A review of this package by Gemini was committed while I worked. I did not read it.
