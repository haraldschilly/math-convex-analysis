# Review of M18-K (`ConvexAnalysis/LimitedMemoryBFGS.lean`)

**Verdict.** I found no false or vacuous theorem and no definition that contradicts the sources. The main gaps are:
- There is no existence theorem for runs.
- The library does not contain the step from Liu–Nocedal's hypotheses to ours, although the "weaker hypotheses" claim relies on it.
- One lemma duplicates an existing one that is already imported.

My Lean checks are in two scratch files, `A.lean` and `B.lean`. In `B.lean` everything compiles. `exists_run` and `LN` use only the standard axioms; I did not print axioms for the other lemmas. `A.lean` has one remaining error, in a first draft of the cocoercivity lemma; `B.lean` has the working version. Nothing in the repository was changed.

## Findings

### 1. (major) No existence of runs — `LimitedMemoryBFGS.lean:488` (`IsLBFGSRun`), `ROADMAP.md:4306`
Liu–Nocedal's Theorem 6.1 says that the algorithm *generates* a sequence. All convergence theorems here assume `IsLBFGSRun`. The only witness is the one-dimensional `x²` example in `NonVacuity.lean`. The neighbouring packages prove existence (`exists_isNewtonCGDirection_run`, `exists_isTrustRegionRun`, `exists_isPathFollowingRun`), and the "Left out" lists do not mention the omission.

**Proposal (verified in Lean, `Rev.exists_run`, about 60 lines):**
- Hypotheses: `f` has a gradient everywhere and is bounded below, `0 < c₁ < 1`, `c₁ ≤ c₂ < 1`. The rule `R : List (E × E) → E →L[ℝ] E` gives a positive definite `R l` whenever all pairs of `l` have `⟪y, s⟫ > 0`.
- Conclusion: from every `x₀` there are `x`, `α` with `x 0 = x₀`, `α k > 0` and `IsLBFGSRun f f' c₁ c₂ n (fun k ↦ R (lbfgsPairs x (f' ∘ x) n k)) (lbfgsPairs x (f' ∘ x) n) x α`.
- For `n ≥ 1` the rule can express the scaling (7.20): `R [] = γ₀ • 1`, `R ((s, y) :: _) = (⟪s, y⟫ / ⟪y, y⟫) • 1`. I did not write out this instance.
- My proof assumes `[CompleteSpace E]`.

### 2. (major) "Weaker hypotheses than Liu–Nocedal" is not backed by a Lean statement — `LimitedMemoryBFGS.lean:709` (docstring of `convergesRLinearly`), `FINDINGS.md:780`
The claim is mathematically right, but it depends on this implication: Hessian bounds `0 ≤ G ≤ M` on the convex level set give `‖f' y - f' z‖² ≤ M ⟪f' y - f' z, y - z⟫` there. The library has no such lemma:
- `Cocoercive.lean` treats functions convex on the whole space.
- `bfgs_tendsto_of_lipschitzOn` gets only `M = L² / m` from a Lipschitz bound, which would worsen the explicit factor.

A user with a `C²` function therefore cannot apply the theorem directly.

**Proposal (verified in Lean):**
- `coco`: for a convex `S` and `f'` with a symmetric derivative `G x` within `S`, `0 ≤ ⟪G x z, z⟫ ≤ M ‖z‖²`, the cocoercivity holds on `S`. The proof needs no integral. With `v = f' y - f' z` and `s = y - z`, apply the mean value theorem to `t ↦ ⟪v - (M/2) s, f' (z + t s)⟫` and use `⟪G (v - M s), v - M s⟫ ≥ 0`. It belongs in `Cocoercive.lean` or beside `strongConvexOn_of_hessian`, and it also serves `bfgs_tendsto`.
- `LN`: a corollary of `convergesRLinearly` under Liu–Nocedal's Assumptions 6.1. It follows in a few lines from `coco` and `strongConvexOn_of_hessian` (`DampedNewton.lean`).
- At least add a corollary for a gradient that is Lipschitz on the level set, as `bfgs_tendsto_of_lipschitzOn` does.

### 3. (minor) Duplicate lemma — `LimitedMemoryBFGS.lean:406` (`sq_norm_apply_le_of_inner_le`)
`ConvexAnalysis.norm_map_sq_le_mul_inner` (`LineSearchRates.lean:150`, already imported) is the same statement for linear maps, without `0 < b`. `norm_map_sq_le_mul_inner hH h0 hHb z` proves it directly. **Verified.** Delete the lemma and use the existing one at line 450.

### 4. (minor) Positivity hypothesis stronger than needed — `LimitedMemoryBFGS.lean:307` (`inner_lbfgsInv_apply_self_pos`), `:117` (`bfgsInvUpdate_zero_zero`)
If `⟪y, s⟫ = 0`, then `bfgsInvUpdate Hm s y = Hm` for all `s`, `y`, because of division by zero. **Verified.** Consequences:
- `inner_lbfgsInv_apply_self_pos` holds with `0 ≤ ⟪p.2, p.1⟫`. **Verified.** The present version does not cover the stored `(0, 0)` pairs that the file itself discusses under "Zero gradients".
- `bfgsInvUpdate_zero_zero` can be replaced by the general lemma. In `lbfgsInv_bounds`, the derivation of `s = 0` and `y = 0` then disappears.
- This does not carry over to `lbfgsMatrix`: `bfgsUpdate` with `⟪y, s⟫ = 0` still subtracts a term.

### 5. (minor) "Its inverse is `lbfgsMatrix`" is proved on one side only — `LimitedMemoryBFGS.lean:35` and `:337`
`lbfgsMatrix_apply_lbfgsInv_apply` shows only `B (H z) = z`. In infinite dimension this alone is not "inverse". The other side, `lbfgsInv H₀ l (lbfgsMatrix B₀ l z) = z`, follows from the same hypotheses, since `lbfgsMatrix` is positive definite and so injective. **Verified** (`left_inv`, 6 lines). Add it. The remark "Only this direction is proved; in finite dimension …" at `bfgsUpdate_apply_bfgsInvUpdate_apply` (`QuasiNewton.lean`) could be improved in the same way.

### 6. (minor) The compact representation is not connected to L-BFGS — `LimitedMemoryBFGS.lean:1007` (`bfgs_apply_eq_compact`)
The theorem speaks of a sequence `B` indexed oldest first; `lbfgsMatrix` uses a list with the newest pair first. NW's point is (7.29), the limited-memory matrix in compact form, and neither the file nor "Left out" mentions it.

**Proposal:** add `lbfgsMatrix (B 0) ((List.range n).map fun i ↦ (s i, y i)).reverse = B n` for BFGS updates `B`. **Verified** (`mat_eq`, 6 lines). Then state the compact form for `lbfgsMatrix B₀ …` as a corollary.

### 7. (minor) L-BFGS equals BFGS in the first iterations — not stated
Both sources say this (NW after Algorithm 7.5; Liu–Nocedal, Section 2). With `H (k + 1) = bfgsInvUpdate (H k) …`, one has `lbfgsInv (H 0) (lbfgsPairs x g n k) = H k` for `k ≤ n`. **Verified** (`eq_bfgs`). It also checks the order of the pairs in `lbfgsPairs`.

It needs a recursion that is useful API anyway: `lbfgsPairs x g n (k + 1) = ((x (k + 1) - x k, g (k + 1) - g k) :: lbfgsPairs x g n k).take n`. **Verified** (`pairs_succ` in `B.lean`). At present `lbfgsPairs` has no lemma that says what it contains beyond "at most `n` pairs, from earlier steps".

### 8. (minor) The Hestenes–Stiefel claim is larger than the theorem — `LimitedMemoryBFGS.lean:44`, `:389`; `README.md:141`
The theorem is the formula (7.23) for one direction. The library has no Hestenes–Stiefel method (`NonlinearCG.lean:60` lists it as left out), so "memoryless BFGS … *is* the Hestenes–Stiefel method" is not a statement about methods here.

Write "gives the Hestenes–Stiefel direction (7.23)" in the module docstring, the theorem docstring and the README. The name `neg_lbfgsInv_one_apply_eq` is also hard to find; something like `neg_lbfgsInv_one_eq_hestenesStiefel` would be better.

### 9. (minor) `exists_isMinOn_of_strongConvexOn_setOf_le` is in the wrong file — `LimitedMemoryBFGS.lean:646`
It is a general result on strongly convex functions. The nearest existing one is `StrongConvexFun.existsUnique_isMinOn` (`UniformConvexity.lean:742`, for `EReal`-valued functions).
- Move it to a general file, for example next to `sub_sq_div_le_of_strongConvexOn_sublevel` in `DampedNewton.lean:532`.
- That lemma already gives its lower bound, and also the Polyak–Łojasiewicz step inside `convergesRLinearly`; both are proved again here.
- `bfgs_tendsto` could use it instead of its own compactness argument.

I did not check the import graph for such a move in Lean.

### 10. (nit) Docstring of `x_succ` — `LimitedMemoryBFGS.lean:491`
"with the direction from the two-loop recursion", but the field uses `lbfgsInv`. Say "with the L-BFGS matrix; `lbfgsTwoLoop_eq` computes the product".

### 11. (nit) `IsLBFGSRun` also allows repeated pairs — `LimitedMemoryBFGS.lean:480`
The docstring says "in any order". The structure also allows the same pair several times and fewer than `min k n` pairs. Both only make the theorems stronger; one clause would make it clear.

### 12. (nit) Non-vacuity examples are thin — `verify/NonVacuity.lean:14598`
- The convergence example is one-dimensional with `m = M`. There the L-BFGS matrix after one pair is the exact inverse Hessian, whatever `H₀` is.
- `sub_le_pow_mul` (the Polyak–Łojasiewicz version) has no example.
- With finding 1, a run for a quadratic on `ℝ²` with `m < M` and memory 2 comes almost for free.

### 13. (nit) "Left out" lists — `LimitedMemoryBFGS.lean:80`, `ROADMAP.md:4315`
If not added, these belong there: existence of runs, (7.29), equality with BFGS for `k ≤ n`, and the compact form of the inverse matrix that NW mention with a reference.

## Checked and found correct

**Definitions**
- `lbfgsInv`: the newest pair is applied last, as in (7.16) and (7.19).
- `lbfgsTwoLoop`: agrees line by line with Algorithm 7.4 (`α`, `q`, `H₀ q`, `β`, `r`, and the order of both loops).
- `lbfgsPairs`: the indices `k-1, …, k-min(k, n)` are right, including `k = 0` and `n = 0`.
- `bfgsMiddleMatrix`: blocks, `L` strictly lower triangular, and the sign of `D` agree with (7.24), (7.26), (7.27). The index shift in (7.26) is handled correctly.
- `IsLBFGSRun`: covers Algorithm 7.5 and Liu–Nocedal's Algorithm 6.1. Steps `α = 0` are excluded automatically at nonzero gradients in the convergence theorems, by the curvature condition with `c₂ < 1`.

**Scaling and zero gradients**
- (7.20) is the right quotient. The factors lie in `[1/M, 1/m]`.
- At a critical point the factor is `0 / 0 = 0`, and requiring the bounds for `H₀ k` only at nonzero gradients handles this. `apply_le_and_bounds` proves that the last step is nonzero there.

**Main theorems**
- The one-step bounds, `lbfgsInv_bounds`, `WolfeConditions.sub_le_mul_of_inner_bounds`, `sub_le_pow_mul`, `convergesRLinearly` and `convergesRLinearly_of_scaling` say what their docstrings say. The case of a negative factor is treated.
- `m ≤ M` is no real restriction, since `M` may be enlarged.
- No relation `c₁ < c₂` and no `c₁ < 1/2` is needed; Liu–Nocedal assume `c₁ < 1/2 < c₂ < 1`.
- The compact representation and the nonsingular middle matrix need no finite dimension. NW indeed give no proof.

**Comparison with Liu–Nocedal**
- They assume `C²`, a convex level set and Hessian bounds on it. They use trace and determinant and an unspecified `r`. (6.5) and the R-linear conclusion match ours. They refer to Byrd–Nocedal for backtracking.
- The note on the numbering (Section 7, but Algorithm, Assumptions and Theorem 6.1) is right for the preprint.
- The FINDINGS entry is correct; see finding 2 for the missing Lean link.

**Citations**
- The numbers (7.19), (7.20), (7.23), (7.24), (7.26), (7.27), (7.30)–(7.33), Algorithms 7.4 and 7.5 and Theorem 7.4 agree with the text.

**Not checked**
- The statements about ReasBook and open Mathlib PRs (they need the network).
- The bibliographic data of `LiuNocedal1989` against Crossref.
- The full build, the axiom check and the vacuity scan.
