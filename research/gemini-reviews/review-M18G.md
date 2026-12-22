**Verdict on soundness and vacuity:** No Lean statement in [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean) or [ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean) is false or vacuous; every theorem has satisfiable hypotheses and a valid proof.

Below is the complete numbered list of findings, ordered by priority. Claims about the literal text of Horst–Tuy [HT] are marked *(unverified)* where the book itself was not consulted.

---

### Findings

1. **Inverted docstring on `le_of_forall_cutSet_apply_le_one`, and missing strict-cut part of [HT, Theorem V.1]**
   - **Location:** [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L186-L196), `le_of_forall_cutSet_apply_le_one`
   - **Severity:** documentation / missing generality or API / citation
   - **What is wrong:**
     1. The docstring states: *"if the current cut excludes strictly every point of `D k` that is not better than the incumbent"*. This is the opposite of the hypothesis `hk : ∀ y ∈ cutSet D x π k, f y < γ k → 1 < π k (y - x k)`, which says every point of `D k` *strictly better* than the incumbent (`f y < γ k`) satisfies the cut strictly (is *kept* strictly; equivalently, every point excluded by `π k (y - x k) ≤ 1` is not better than the incumbent).
     2. The theorem cites `[HT, Theorem V.1]`, but takes `hk` as a hypothesis instead of deriving the strict inequality `1 < π (y - x₀)` from a linear functional `π` solving `π (u i) ≥ 1 / θ i` with all `θ i` finite *(exact statement of Theorem V.1 in [HT] unverified)*. `ConcavityCuts.isValidCut_of_le_apply` only proves `≥ 1` (not `> 1`), so the degenerate-vertex strict cut of Theorem V.1 is missing from the library.
   - **Concrete fix:** Rewrite the docstring to describe `hk` accurately, and add the strict-cut theorem `one_lt_apply_sub_of_le_apply` (when `I = Finset.univ` and `∀ i, 1 / θ i ≤ π (u i)`, `f x < γ → 1 < π (x - x₀)`), deriving [HT, Theorem V.1] from it.

2. **Three public theorems lack docstrings (violates `AGENTS.md` / `docBlame`)**
   - **Location:** [ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#L608-L637), `ConcaveOn.le_of_mem_convexHull_graph`, `nonempty_setOf_mem_convexHull_graph`, `ConcaveOn.le_concaveInterpolant`
   - **Severity:** documentation
   - **What is wrong:** These three declarations are inside `@[expose] public section` and are not `private`, yet none has a docstring. This fails the `AGENTS.md` rule *"Every public declaration has a docstring"* (`#lint only docBlame docBlameThm`).
   - **Concrete fix:** Add docstrings to all three declarations (or mark helper lemmas `private` if they are not meant to be public API).

3. **Incomplete repair claim for [HT, Proposition V.5] and scope gap in `not_forall_dotProduct_smul_le_one`**
   - **Location:** [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L78-L84), [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L689-L704) (`not_forall_dotProduct_smul_le_one`), and [FINDINGS.md](FINDINGS.md#L496-L503)
   - **Severity:** documentation / missing generality or API
   - **What is wrong:**
     - The criticism of HT's intermediate bound is mathematically sound *(that p. 210 actually makes that inference is unverified)*: since `0` is a vertex of `conv {0, θ₁ e₁, …, θₙ eₙ}`, `p = (1, -M)` satisfies `p · 0 ≤ 1`, `p · e₁ ≤ 1`, `p · e₂ ≤ 1` with `1 / ‖p‖ = 1 / √(1 + M²) → 0`.
     - However, the claimed repair in [FINDINGS.md](FINDINGS.md#L500-L502) — *"The proposition holds: `D` has interior points ..., so by the continuity of `f` there is a point better than the incumbent with positive coordinates, and the hyperplanes separate it from `0`, which bounds their coefficients below as well"* — has two mathematical gaps:
       1. It requires `min_{x ∈ D} f x < γ` so that a strictly better point `xs` exists. When `γ ≤ min_{x ∈ D} f x` (the incumbent is already optimal, or `γ = f(x⁰) - ε < min_D f` in ε-optimal termination), no such `xs` exists and `not_forall_dotProduct_smul_le_one` does not apply.
       2. Even when `xs ∈ int D` with `f xs < γ` and `xs > 0` exists, *only* the hyperplanes `H_j` of cones `K_j` containing `xs` (`hcone`) separate `xs` from `0`. Along an infinite chain of cones *not* containing `xs`, `p j` can still blow up and fail to separate `xs` from `0`: e.g. on `ℝ²` with `f(x, y) = min(y - (max(x - 1, 0))², 1 - y)` (concave on `ℝ²`), `γ = 0`, `θ = (1, 1)`, `z j 1 = (1, 0)`, `z j 2 = (1 + ε_j, ε_j²)` (`ε_j → 0⁺`), we have `f(0) = f(z j i) = 0`, `p j = (1, -1 / ε_j)` satisfies `p j · z j i = 1` and `p j i * θ i ≤ 1`, and `x* = (2, 0)` lies in every cone with `f(x*) = -1 < 0`, yet for any `xs = (2 - δ, δ)` with `δ > 0`, `p j · xs = 2 - δ - δ / ε_j → -∞` and `‖p j‖ → ∞`. Thus `not_forall_dotProduct_smul_le_one` only rules out an infinite sequence of cones *containing* a fixed strictly positive better point `xs` (linking it to finiteness of Algorithm V.3 requires knowing that the cone containing `xs` is split infinitely often, e.g. under a fair selection rule, and still leaves the case `γ ≤ min_D f`).
   - **Concrete fix:** Qualify the repair in [FINDINGS.md](FINDINGS.md#L500-L502) and the module docstring of [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L81-L84) to state explicitly that the repair applies to the branch of cones containing `xs` when `min_D f < γ` (and does not cover arbitrary branches or the case `γ ≤ min_D f`). Also link `[Jacobsen][Jacobsen1981]` in the docstring of `not_forall_dotProduct_smul_le_one`.

4. **Flawed critique of [HT, Theorem VI.5] in `ConcaveSuccessiveApproximation.lean`**
   - **Location:** [ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#L90-L92)
   - **Severity:** documentation
   - **What is wrong:** The implementation note asserts: *"In the proof of [HT, Theorem VI.5][HT] (p. 280), '`X k ≠ X h` for all `h < k`' does not bound the number of steps by the number of vertices; the argument is `x k ∉ X k ⊇ {x h | h < k}`"*. This mathematical claim is wrong in the context of Algorithm VI.5: since `X (k + 1) = X k ∪ {x k}` with `x k ∈ V`, the condition `X (k + 1) ≠ X k` (a special case of `∀ h < k, X k ≠ X h`) is logically equivalent to `x k ∉ X k`, so `|X k \ X 0|` increases by `1` at every step and *does* bound the number of steps by `|V|`. *(What p. 280 actually writes — e.g. whether it writes `φ_k ≤ φ_h` instead of `<` to infer `X_k ≠ X_h`, or whether Theorem VI.5 claims `≤ |V|` vs. bare finiteness — is unverified.)*
   - **Concrete fix:** Correct the note so that it does not falsely claim `X k ≠ X h` fails to give the `|V|` bound (if HT's slip is writing non-strict `φ_k ≤ φ_h` to deduce `X_k ≠ X_h`, state that accurately after checking p. 280).

5. **Dimension `n = 1` omission and inconsistency in the [HT, Theorem VI.2] literature claim**
   - **Location:** [FINDINGS.md](FINDINGS.md#L509-L515) and [ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#L75-L81)
   - **Severity:** documentation
   - **What is wrong:**
     - **Recomputation check (passes):** The counterexample for constant `f` on `D = {(a, b) | a > 0, a b ≥ 1}` (which equals `{g ≤ 0}` for the smooth convex function `g(a, b) = √((a - b)² + 4) - (a + b)` with `g(2, 2) = -2 < 0`), starting from `D₁ = ℝ²_+` and `x⁰ = (2, 2)`, is mathematically exact:
       - `x¹ = (0, 0)` → `y¹ = (1, 1)` → cut `a + b ≥ 2` → rightmost vertex `x² = (2, 0)`;
       - `x² = (2, 0)` → `y² = (2, 1/2)` → cut `a/2 + 2b ≥ 2` → `x³ = (4, 0)`;
       - `x³ = (4, 0)` → `y³ = (2 + √3, 2 - √3)` → cut `a/(2 + √3) + (2 + √3)b ≥ 2` → `x⁴ = (4 + 2√3, 0)`;
       - general recurrence `r_{k+1} = r_k + √(r_k² - 2 r_k + 4) ≥ r_k + 2 → ∞`.
       (Minor: the text lists `(2, 0), (4, 0), (4 + 2√3, 0), …`, omitting the first iterate `x¹ = (0, 0)`.)
     - **Inconsistency on `n = 1`:** The module docstring ([ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#L80-L81)) correctly restricts the equivalence "`{f = α}` bounded ⇔ `{f ≥ α}` bounded for nonconstant concave `f`" to `n ≥ 2` (it holds for `n ≥ 2` because `ℝⁿ \ B(0, R)` is connected, while `∂{f ≥ α} ⊆ {f = α}` and nonconstant concave `f` is unbounded below). By contrast, [FINDINGS.md](FINDINGS.md#L512-L513) writes *"For nonconstant `f` the statement is fine"* without noting `n ≥ 2` or that [HT, Lemma VI.2] fails in `n = 1` even for nonconstant concave `f` (e.g., `f(x) = -max(x, 0)`, `x⁰ = 0`, `α = -1`: `{f = -1} = {1}` is bounded while `{f ≥ 0} = (-∞, 0]` is unbounded; Theorem VI.2 itself is vacuous in `n = 1` only because a convex set in `ℝ` has at most two boundary points). *(The exact wording of Theorem VI.2 / Lemma VI.2 on pp. 237–238 is unverified.)*
   - **Concrete fix:** Mention the starting vertex `(0, 0)` and align [FINDINGS.md](FINDINGS.md#L509-L515) with the module docstring by noting `n ≥ 2` for Lemma VI.2 / the equivalence with `{f ≥ α}` bounded.

6. **Missing `pᵢ ≥ 0, α < 0` qualification in the [HT, Proposition V.9] finding, and `α = 0` restriction in `isGreatest_quadratic_root`**
   - **Location:** [FINDINGS.md](FINDINGS.md#L504-L508) and [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L661-L679) (`isGreatest_quadratic_root`)
   - **Severity:** documentation / missing generality or API
   - **What is wrong:**
     1. The core mathematical finding is right: positive semidefiniteness of `C` allows `cᵢᵢ = 0`, invalidating the quadratic formula `(pᵢ + √(pᵢ² - cᵢᵢ α)) / cᵢᵢ` *(that p. 219 asserts `cᵢᵢ > 0` for semidefinite `C` is unverified)*. However, [FINDINGS.md](FINDINGS.md#L506-L507) says *"If `cᵢᵢ = 0`, then `θᵢ = +∞` and there is no positive root"* without stating the hypotheses `pᵢ ≥ 0` and `α < 0` (which are mentioned in the docstring of [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L86)). If `pᵢ < 0` and `α < 0`, then `2 pᵢ λ = α` *does* have the positive root `λ = α / (2 pᵢ)` and `θᵢ` is finite.
     2. `isGreatest_quadratic_root` requires `hα : α < 0`, which excludes the boundary case `α = 0` with `π > 0` (where `(π + √(π² - c α)) / c = 2 π / c > 0` is still the greatest element of `{τ | α ≤ 2 π τ - c τ²}`).
   - **Concrete fix:** Add `pᵢ ≥ 0` and `α < 0` to the sentence in `FINDINGS.md`. Optionally relax `hα : α < 0` in `isGreatest_quadratic_root` to `hα : α ≤ 0` with `0 < π ∨ α < 0` (or state `IsGreatest` for `0 ≤ π² - c * α` and positivity as a separate lemma).

7. **`not_forall_mem_facialCut` models only `N = 1` of Algorithm V.2's `(δ, N)` device and omits the vertex-face bridge**
   - **Location:** [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L428-L465), `not_forall_mem_facialCut`
   - **Severity:** missing generality or API / documentation
   - **What is wrong:**
     1. The hypothesis `hdeep : ∀ k ∉ S, k + 1 ∉ S → ‖π k‖ * δ k ≤ 1` forces a step in `S` immediately after any single shallow concavity cut (i.e., `N = 1`), whereas [HT, Algorithm V.2] allows a fixed bound `N` of consecutive shallow cuts before invoking a facial cut *(unverified against p. 197–199)*. The proof generalizes almost unchanged to any fixed `m : ℕ` with `∀ k, ∃ j ∈ Icc k (k + m), j ∈ S ∨ ‖π j‖ * δ j ≤ 1` (after `N₀ = max S`, pick one deep cut from each block of length `m + 1` and apply `not_forall_one_le_apply_sub` to that subsequence).
     2. The docstring says `hmeet`/`hcut` *"covers the vertices and the facial cuts of [HT]"*, which relies on `zeroFace D ℓ (tightSet ℓ y) = {y}` for `y ∈ D.extremePoints ℝ`. That 3-line corollary of `notMem_extremePoints_of_tightSet_subset` is not stated.
   - **Concrete fix:** Generalize `hdeep` to allow up to `m` consecutive shallow cuts (or note in the docstring that `hdeep` is the `N = 1` case), and add the lemma `zeroFace_tightSet_eq_singleton_of_mem_extremePoints`.

8. **`generatingInf` docstring omits nonemptiness of `M` when warning about junk values**
   - **Location:** [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L475-L477), `generatingInf`
   - **Severity:** documentation
   - **What is wrong:** All theorems (`le_generatingInf_iff`, `concaveOn_generatingInf`, `isGLB_image_generatingInf_iff`) properly guard against the junk value `0` of real `ciInf` for both empty and unbounded-below `M`. However, the docstring of `generatingInf` says only *"meaningful where `F x` is bounded below on `M`"*: when `M = ∅`, `F x '' M = ∅` is `BddBelow`, yet `generatingInf F ∅ x = 0` is a junk value.
   - **Concrete fix:** Change the docstring to *"meaningful when `M` is nonempty and `F x` is bounded below on `M` (otherwise it takes the junk value `0`)"*.

9. **Docstring/statement mismatches on `isMinOn_of_isMinOn_relaxedSet`, `one_lt_sum_repr_div_of_generating_concavityCut`, `IsExtremeFaceRel`, and `README.md`**
   - **Location:**
     - [ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#L239-L243) (`isMinOn_of_isMinOn_relaxedSet`)
     - [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L404-L407) (`IsExtremeFaceRel`) and [L585-L597](ConvexAnalysis/ConcaveCuttingPlanes.lean#L585-L597) (`one_lt_sum_repr_div_of_generating_concavityCut`)
     - [README.md](README.md#L244)
   - **Severity:** documentation
   - **What is wrong:**
     1. `isMinOn_of_isMinOn_relaxedSet` says *"a minimizer over a relaxation that satisfies all constraints is a minimizer over the feasible set"*, but `x ∈ relaxedSet D₁ A b univ` is not a hypothesis (since Mathlib's `IsMinOn` does not include membership).
     2. `one_lt_sum_repr_div_of_generating_concavityCut` says *"let `y i ∈ D` minimize `F (θᵢ bᵢ) ·`..."*, whereas `y i ∈ D` is not a hypothesis (only `IsMinOn`).
     3. `IsExtremeFaceRel F M` does not include "`F` is a face of `D`"; the docstring should say *"A face `F` of a polyhedron is an extreme face relative to `M` when `∅ ≠ F ∩ M ⊆ ri F`"*.
     4. [README.md](README.md#L244) says *"**polyhedral annexation** is finite (Theorem VI.3)"* without noting that only Phase II (inner loop) is formalized (unlike `ROADMAP.md` and the module docstring, which explicitly note Phase I/restarts are omitted).
   - **Concrete fix:** Align the three docstrings with the actual Lean signatures and add "(Phase II)" in `README.md`.

10. **Missing stronger forms / API pieces and minor unnecessary typeclass or quantifier restrictions**
    - **Location:** [ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean) and [ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean)
    - **Severity:** missing generality or API
    - **What is wrong:**
      1. `not_forall_one_le_apply_sub` ([ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L145-L153)) cites `[HT, Corollary III.2]`, but does not state its stronger conclusion `Tendsto (fun k ↦ ‖π k‖) atTop atTop` (equivalently, no bounded subsequence of `π`), which follows immediately by passing to a subsequence.
      2. `eventually_add_smul_sub_mem` and `notMem_extremePoints_of_tightSet_subset` ([ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L312-L356)) inherit `[NormedAddCommGroup E] [NormedSpace ℝ E]` from `section Polyhedral`, although their proofs only use `[AddCommGroup E] [Module ℝ E]`.
      3. `quasiconcaveOn_diag` ([ConcaveCuttingPlanes.lean](ConvexAnalysis/ConcaveCuttingPlanes.lean#L516-L526)) only uses `(hF₁ v).convex_ge` and `(hF₂ _).convex_ge`, so it holds under `QuasiconcaveOn ℝ C` on any convex set `C`, not just `ConcaveOn ℝ univ`. Similarly `concaveOn_generatingInf` ([L490](ConvexAnalysis/ConcaveCuttingPlanes.lean#L490-L497)) works on any convex `C`.
      4. `ConcaveOn.exists_lt_of_tendsto` ([ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#L302)) uses `[FiniteDimensional ℝ E]` instead of `[ProperSpace E]` (contrary to `DESIGN.md` section 5 and lines 335/417/435 of the same file).
      5. `exists_mem_relaxedSet_lt` ([ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#L249-L257)) hardcodes the base point `0` in `hlt : f (t • u) < f 0` instead of an arbitrary `x₀` (`f (x₀ + t • u) < f x₀`).
      6. `annexSeq_subset` / `le_of_subset_annexSeq` ([ConcaveSuccessiveApproximation.lean](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#L490-L531)) and `polyhedralUnderestimation_length_le` ([L680-L684](ConvexAnalysis/ConcaveSuccessiveApproximation.lean#L680-L684)) quantify `hz` and `hsucc` over all `k : ℕ` rather than `j < k` (resp. `k + 1 < N`).
      7. Useful bridges for later milestones (e.g., M20 polyhedral theory): `genPolyhedron V U = convexHull ℝ V + (PointedCone.hull ℝ (range U) : Set E)` (connecting to `LinearProgramming.coe_hull_range_eq`), an `IsValidCut` companion to `one_lt_sum_repr_div_of_generating`, and the converse direction of `isMinOn_convexEnvelope_of_isMinOn_weightSet`.
    - **Concrete fix:** Add `tendsto_norm_atTop_of_one_le_apply_sub`, relax the typeclasses/quantifiers above, and add the `genPolyhedron` / `IsValidCut` bridges when convenient.

11. **Minor documentation omissions: weaker-hypotheses entries in `FINDINGS.md`, secondary-citation note, and `ROADMAP.md` exclusions**
    - **Location:** [FINDINGS.md](FINDINGS.md#L517), [ROADMAP.md](ROADMAP.md#L4061-L4065), and both module docstrings
    - **Severity:** citation / documentation
    - **What is wrong:**
      1. Several results are proved under materially weaker hypotheses than in [HT] — notably [HT, Theorem V.4] (`one_lt_sum_repr_div_of_generating`: no (33), no affinity in `v`, no continuity, arbitrary `t'`) and [HT, Proposition VI.1] (`ConcaveOn.le_apply_add_of_forall_le`: any real vector space, no topology) — which are not listed under *"Weaker hypotheses than in the source"* in `FINDINGS.md` (as requested by `AGENTS.md` rule 5 and `package-G.md`).
      2. Neither module docstring states whether `Jacobsen1981`, `Konno1976`, `MajthayWhinston1974`, and `FalkHoffman1976` were consulted directly or cited through [HT] only (cf. `package-G.md`).
      3. `ROADMAP.md` item M18-G does not list [HT, Proposition VI.2] or [HT, Lemma III.2] among the omitted items (though [HT, Section III.3] is noted in `ConcavityCuts.lean` and the coverage table).
    - **Concrete fix:** Add the weaker-hypotheses entries to `FINDINGS.md`, note secondary citations in the `## References` sections if cited only through [HT], and mention Proposition VI.2 / Lemma III.2 in the M18-G "Left out" list in `ROADMAP.md`.
