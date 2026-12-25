### Overall verdict

**No Lean statement in commit `8e69b99` is false or vacuous.** All main definitions, convergence theorems, and counterexamples are mathematically sound, non-vacuous (exercised on concrete data in [verify/NonVacuity.lean](verify/NonVacuity.lean#L15131-L15446)), and faithfully formalize the filter framework of Gonzaga–Karas–Vanti (GKV) together with [NW, Section 15.4].

Below is a numbered list of findings (missing generality/API and documentation mismatches), followed by the requested verification of statements, literature claims, API, and documentation.

---

### Numbered findings

1. **[FilterGlobalConvergence.lean](ConvexAnalysis/FilterGlobalConvergence.lean#L48-L49), [L430–L475](ConvexAnalysis/FilterGlobalConvergence.lean#L430-L475) (`IsFilterRun.exists_forall_isFIteration`, `IsFilterRun.exists_mapClusterPt_mem`, and module docstring)**
   - **Severity:** missing generality or API / documentation
   - **What is wrong:** The module docstring claims "(for the first theorem a compact set of a topological space)", but `variable [PseudoMetricSpace P]` is declared at line 430 before `exists_forall_isFIteration` and `exists_mapClusterPt_mem`, so both Lean theorems actually require `[PseudoMetricSpace P]`. Neither proof uses any metric structure on `P` (only `IsCompact`, `ContinuousOn`, `MapClusterPt`, and `𝓝`; `Metric.mem_nhds_iff` at line 535 is on `ℝ`, not `P`).
   - **Concrete fix:** Declare `variable [TopologicalSpace P] {X S : Set P} {a : P}` before `exists_forall_isFIteration` (L430), and introduce `[PseudoMetricSpace P]` only before `exists_forall_le_sub` (L564).

2. **[FilterGlobalConvergence.lean](ConvexAnalysis/FilterGlobalConvergence.lean#L646-L679) (`IsFilterRun.mem_of_mapClusterPt`) and [TrustRegionFilter.lean](ConvexAnalysis/TrustRegionFilter.lean#L932-L989) (`IsTrustRegionFilterRun.exists_isKKTPoint_of_mapClusterPt`)**
   - **Severity:** missing generality or API / documentation
   - **What is wrong:**
     - Both theorems conclude a property of a *single given* cluster point `a`, yet both require the local efficiency / MFCQ hypothesis at *all* feasible cluster points (`H67 : ∀ a ∈ X, MapClusterPt a atTop x → h a = 0 → a ∉ S → ...` in `mem_of_mapClusterPt`, and the shared `variable hM` in `section Convergence` of `TrustRegionFilter.lean`). In both proofs (`FilterGlobalConvergence.lean:678`, `TrustRegionFilter.lean:989`), `H67` and `hM` are applied *only* to the given point `a`. Thus if a run has a cluster point where MFCQ holds and another where it fails, `exists_isKKTPoint_of_mapClusterPt` unnecessarily refuses to conclude that the former is a KKT point.
     - In `IsFilterRun.mem_of_mapClusterPt`, `hX : IsCompact X` is only used (L661) to obtain `Bornology.IsBounded (f '' X)`, which already follows from `Bornology.IsBounded X` via `hf.isBounded_image`; and the docstring says "every cluster point of the iterates" without noting the explicit `haX : a ∈ X` hypothesis (needed because a `PseudoMetricSpace` need not be Hausdorff, so `X` need not be closed).
   - **Concrete fix:** Weaken `H67` in `IsFilterRun.mem_of_mapClusterPt` to `(H67 : h a = 0 → a ∉ S → ∃ M > 0, ∃ V ∈ 𝓝 a, ∀ k, x k ∈ V → ...)` (and optionally replace `hX : IsCompact X` with `Bornology.IsBounded X`, noting `haX` in the docstring). In `TrustRegionFilter.lean`, move `hM` out of the shared `variable` block so `exists_mapClusterPt_isKKTPoint` keeps the universal `hM` while `exists_isKKTPoint_of_mapClusterPt` takes only `(hM : MFCQAt E c a)` (or `a ∈ feasibleSet E c → MFCQAt E c a`).

3. **[FilterMethods.lean](ConvexAnalysis/FilterMethods.lean#L251-L303) (`tendsto_inf_principal_of_envelope_min`, `tendsto_inf_principal_of_envelopeAcceptable`)**
   - **Severity:** missing generality or API
   - **What is wrong:** Both theorems assume the envelope condition `∀ j ∈ J, ∀ k, j < k → ...` for *all* `k > j` rather than `∀ j ∈ J, ∀ k ∈ J, j < k → ...`, and `BddBelow (range f)` rather than `BddBelow (f '' J)`. The proof (L286–L290) only evaluates `henv` at `k = φ (g (n + 1)) ∈ J` and `f` on `φ ∘ g` (whose range lies in `J`). For filter methods other than GKV (e.g., Fletcher–Leyffer–Toint), acceptability is only checked among iterates entering the filter (`J`). Also, `tendsto_inf_principal_of_slantingEnvelopeAcceptable` is missing even though `tendsto_inf_principal_of_envelope_min` already supports it.
   - **Concrete fix:** Weaken `henv` to `∀ j ∈ J, ∀ k ∈ J, j < k → ...` and `hf` to `BddBelow (f '' J)` (and restrict `h0` to `∀ k ∈ J, 0 ≤ h k` by restricting `r` to indices in `J` or to `ℕ` via `φ`), and add `tendsto_inf_principal_of_slantingEnvelopeAcceptable`.

4. **[TrustRegionFilter.lean](ConvexAnalysis/TrustRegionFilter.lean#L457-L508) (`not_exists_abs_l1Infeasibility_sub_le`, `not_exists_norm_violation_le_add_sq`)**
   - **Severity:** missing generality or API
   - **What is wrong:** Both counterexamples to [GKV, Lemma 3.3] negate a *global* quadratic bound (`∀ d : ℝ` in `not_exists_abs_l1Infeasibility_sub_le`; `∀ d ∈ Icc 0 1` in `not_exists_norm_violation_le_add_sq`), whereas `O(‖d‖²)` is naturally read as a *local* bound (`∃ K, ∃ δ > 0, ∀ d, ‖d‖ ≤ δ → z + d ∈ X → ...`). Both proofs already use arbitrarily small `t > 0` with `z + t ∈ [-1, 0] ⊆ [-1, 1]`. In addition, in `not_exists_norm_violation_le_add_sq`, the second constraint `c 1 y = -1` makes the feasible set empty, and the Lean statement does not prove that `(a, b) ↦ |a| + 2 |a - b|` is a norm on `ℝ²`.
   - **Concrete fix:** Add `∃ δ > 0` and `‖d‖ ≤ δ` (plus `z + d ∈ Icc (-1) 1` in the first theorem), choosing `t = min δ (1 / (|K| + 2))`. For `not_exists_norm_violation_le_add_sq`, consider using `ℝ²` with `c 0 (x, y) = x ≥ 0`, `c 1 (x, y) = y ≥ 0` (nonempty feasible set `[0, ∞)²` satisfying LICQ), `z = (-1, -1)`, `d = (t, 0)`, and explicitly prove the norm axioms for `(a, b) ↦ |a| + 2 |a - b|`.

5. **[TrustRegionFilter.lean](ConvexAnalysis/TrustRegionFilter.lean#L655-L704) (`mul_filterSlack_le_of_not_isFilterAcceptable`, `IsTrustRegionFilterRun.exists_forall_le_sub`)**
   - **Severity:** missing generality or API
   - **What is wrong:**
     - `IsTrustRegionFilterRun.exists_forall_le_sub` (L682) takes the full asymptotic margin hypothesis `hθo : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → θ t ≤ ε * √t`, but uses it only at L701–L703 to derive `θ 0 ≤ 0` (for `filterSlack_pos`).
     - `mul_filterSlack_le_of_not_isFilterAcceptable` (L655–L660) concludes `α * filterSlack ... ≤ (K + 1) * ρ ^ 2`, whereas the proof actually establishes the sharper bound `α * filterSlack ... ≤ K * ρ ^ 2` (the `+ 1` is only needed inside `exists_forall_le_sub` to ensure `K₂ + 1 > 0` before dividing).
   - **Concrete fix:** Replace `hθo` in `IsTrustRegionFilterRun.exists_forall_le_sub` with `(hθ0 : θ 0 ≤ 0)`, and state `mul_filterSlack_le_of_not_isFilterAcceptable` with `K * ρ ^ 2`, widening to `(K₂ + 1) * ρ ^ 2` at the call site (L860).

6. **[TrustRegionFilter.lean](ConvexAnalysis/TrustRegionFilter.lean#L991-L1010) (`IsProjectedGradientStep.exists_forall_acceptable`)**
   - **Severity:** missing generality or API / documentation
   - **What is wrong:**
     - The docstring (L994–L997) states that `hG : ∀ q ∈ G, f z ≤ q.1 ∨ l1Infeasibility E c z < q.2` holds for the run's temporary filter `insert (filterShift α (f (x k), h (x k))) (runFilter ...)` both when `h (x k) ≠ 0` and when `h (x k) = 0`, but no bridge lemma from `IsFilterRun` to `hG` is formalized.
     - Minor wording slip at L994: "every pair of `G` lies strictly above the pair of `z` or has an objective value at least `f z`" — `hG` only requires the *infeasibility* coordinate (not both coordinates) to lie strictly above `h z` (unlike [FINDINGS.md](FINDINGS.md#L634), which states it accurately).
   - **Concrete fix:** Reword L994 to "has infeasibility strictly above `h z` or objective value at least `f z`", and add a short bridge lemma `IsFilterRun.forall_mem_insert_runFilter_le_or_lt` establishing `hG` from `IsFilterRun` (covering both `h (x k) = 0` and `h (x k) ≠ 0`).

7. **[verify/NonVacuity.lean](verify/NonVacuity.lean#L15154-L15163) (key lemma example)**
   - **Severity:** documentation
   - **What is wrong:** The docstring says "for a sequence that uses both alternatives of the envelope condition with `β = 1/2`: `f` alternates between `0` and `1` and `h k = 1 / 2ᵏ`", but the proof uses `fun j k hjk ↦ Or.inr ?_` — *only* the second alternative (`h k ≤ (1 - 1/2) h j`) is ever used.
   - **Concrete fix:** Either update the docstring to match the proof, or use a sequence where the first alternative is genuinely needed (e.g., `h (2m) = h (2m + 1) = (1 / 2) ^ m`, `f (2m) = (1 / 2) ^ m`, `f (2m + 1) = 0`).

---

### Detailed review by focus area

#### 1. Statements, generality, and non-vacuity

- **Dominance, filters, envelopes, filter updates ([FilterMethods.lean](ConvexAnalysis/FilterMethods.lean)):**
  - `IsFilterAcceptable`, `IsParetoFilter` (`IsAntichain (· ≤ ·) F`, properly handling reflexivity of dominance in NW Definition 15.2 (a)–(b)), and `filterInsert` are accurate. `IsParetoFilter.filterInsert` and `isFilterAcceptable_filterInsert_iff` are exact and hold in full generality.
  - `EnvelopeAcceptable`, `SlantingEnvelopeAcceptable`, `SlantingEnvelopeAcceptable.envelopeAcceptable`, `SlantingEnvelopeAcceptable.of_le`, `exists_envelopeAcceptable_not_of_le`, and `filterShift` are all correct. (Minor: `SlantingEnvelopeAcceptable.envelopeAcceptable` does not even need `β ≤ 1`, though the docstring mentions `β ∈ [0, 1]`; `β ≤ 1` is where `β (1 - β) ≥ 0`.)
  - `not_isFilterAcceptable_maratos` and `not_envelopeAcceptable_maratos` cleanly follow from `maratos_lt` in `MeritFunctions.lean`.
  - **Key lemma & counterexamples:** `tendsto_zero_of_envelopeAcceptable`, `tendsto_zero_of_slantingEnvelopeAcceptable`, and `tendsto_zero_of_forall_mem_filterSeq` are all correct and proved via Ramsey's theorem (`exists_increasing_or_nonincreasing_subseq`) without upper bounds on `f` or `h` and (for the first two) for all `β > 0`. (See Finding 3 for strengthening the `J`-indexed variants.) All three counterexamples (`exists_isFilterAcceptable_not_tendsto`, `exists_envelopeAcceptable_not_tendsto`, `exists_filterSeq_not_tendsto`) were checked by hand and are completely valid; in particular, in `exists_filterSeq_not_tendsto`, every odd step `2m + 1` dominates all previous pairs and collapses `filterSeq` to the singleton `{(2 / 2^(2m+1), (1 - β) / 2^(2m+1))}`, against which the next even step `(2 / 2^(2m+2), 1)` satisfies `f (2m+2) = 1 / 2^(2m+1) ≤ 2 / 2^(2m+1) - β (1 - β) / 2^(2m+1)` while keeping `h (2m+2) = 1` infinitely often.

- **`IsFilterRun` and abstract convergence ([FilterGlobalConvergence.lean](ConvexAnalysis/FilterGlobalConvergence.lean)):**
  - `filterSlack` and its lemmas (`le_filterSlack_iff`, `filterSlack_pos`, `filterSlack_le_one`, `filterSlack_anti`, `IsFilterAcceptable.le_filterSlack`) are correct. Keeping dominated shifted pairs in `runFilter` does not alter either acceptability or `filterSlack`.
  - `IsFilterRun` faithfully models GKV's two-phase filter algorithm. Note that `optimality_acceptable` requires `f (x (k + 1)) < f (x k)` whenever `h (x k) = 0`, which corresponds to assuming the run is infinite (does not terminate at a feasible KKT point), and `feasibility_*` assumes the restoration phase succeeds in every iteration; both are explicitly documented.
  - `IsFilterRun.tendsto_infeasibility`, `le_add_div_mul`, `exists_tendsto_objective`, `tendsto_infeasibility_atTop`, `exists_mapClusterPt_mem`, `exists_forall_le_sub`, `mem_of_mapClusterPt`, and `min_sq_margin` all have sound proofs and valid hypotheses (modulo Findings 1 and 2).

- **`IsTrustRegionFilterRun`, `IsProjectedGradientStep`, generalized Cauchy decrease, KKT convergence ([TrustRegionFilter.lean](ConvexAnalysis/TrustRegionFilter.lean)):**
  - **`IsTrustRegionFilterRun` fidelity and assumed vs. constructed steps:** Faithfully models GKV's two-phase filter method with trust-region optimality phase (Algorithm 3.2), with fixed halving `r k / 2 ^ i` of the trust-region radius (a special case if GKV allow variable shrinking factors in `[γ₁, γ₂]`) and weak boundary acceptance/rejection (`≤` / `≥` at `η * pred`, covering strict tests as well). Using the uniform bound `β` in `generalizedCauchyDecrease` (instead of `‖B k‖`) weakens the step hypothesis and avoids `0 / 0` when `B k = 0`, matching `DESIGN.md`.
    - *Assumed in the run/theorem hypotheses:* existence of feasibility-phase points `z k` with `h (z k) < (1 - α) h (x k)`, filter acceptability, `z k ∈ X`, and `‖z k - x k‖ ≤ C h (x k)` (H5); existence of an infinite run (no finite termination).
    - *Constructed / proved separately:* existence of `p k` (`exists_isProjectedGradientStep`), existence of trial steps `d` achieving `generalizedCauchyDecrease 1 β` (`IsProjectedGradientStep.exists_generalizedCauchyDecrease_le`), and termination of the inner trust-region loop when `p k ≠ 0` (`IsProjectedGradientStep.exists_forall_acceptable`).
  - **`IsProjectedGradientStep` and `generalizedCauchyDecrease`:** Correctly defined (`z + d` nearest in `L` to `z - g`, descent rate `φ = -⟪g, d⟫ / ‖d‖ ≥ ‖d‖`). `eq_zero_iff_exists_isKKTPoint` (no CQ needed) and `MFCQAt.exists_forall_le_norm_projectedGradientStep` (via `exists_tendsto_forall_inner_eq_zero`, avoiding continuity of the projection map) are clean and completely sound.
  - **`exists_mapClusterPt_isKKTPoint` and `exists_isKKTPoint_of_mapClusterPt`:**
    - No hidden hypotheses lurk in `IsTrustRegionFilterRun` beyond the standard run assumptions noted above (infinite run, restoration success, fixed halving `r k / 2 ^ i`). Note that no upper bound on `r k` and no symmetry of `B k` or convexity of `X` are needed.
    - All explicit hypotheses of `exists_mapClusterPt_isKKTPoint` are genuinely needed; in `exists_isKKTPoint_of_mapClusterPt`, `hM` is over-quantified (Finding 2).
    - The conclusion `∃ lam, IsKKTPoint E f c a lam` is the exact KKT condition for equality (`i ∈ E`, `c i a = 0`) and inequality (`i ∉ E`, `c i a ≥ 0`, `lam i ≥ 0`, `lam i * c i a = 0`) constraints in the library's sign convention.
    - Non-vacuity: [verify/NonVacuity.lean](verify/NonVacuity.lean#L15165-L15446) constructs a genuine, non-constant `IsTrustRegionFilterRun` on `ℝ²` with an infeasible start, an `h`-iteration at `k = 0`, and a rejected trial step in every iteration, applying both convergence theorems (with `θ = 0` and `θ t = min (t ^ 2) (1 / 4)`), as well as `exists_forall_acceptable` at a feasible point. (Minor: the run uses `E = Set.univ`, equality constraint only, though inequality constraints are tested in `not_exists_abs_l1Infeasibility_sub_le`.)

#### 2. Literature claims in `FINDINGS.md` and docstrings

- **GKV Lemma 3.3 ([FINDINGS.md](FINDINGS.md#L240-L252), [TrustRegionFilter.lean](ConvexAnalysis/TrustRegionFilter.lean#L59-L63)):**
  - *Recomputed counterexample 1 (`not_exists_abs_l1Infeasibility_sub_le`):* On `ℝ` with `c(y) = y ≥ 0`, `L(-1) = [-1, ∞)`. For `d = t ∈ [0, 1]`, `-1 + t ∈ L(-1) ∩ [-1, 1]`, `h(-1) = 1`, `h(-1 + t) = 1 - t`, so `|h(-1 + t) - h(-1)| = t`, which cannot be `≤ K t²` for small `t > 0` (first-order decrease). The upper bound `h(z + d) ≤ h(z) + m L ‖d‖²` holds for `ℓ₁` (`l1Infeasibility_le_add_mul_sq_of_mem_linearizedSet`), because for `i ∉ E`, `y ∈ L(z)` only prevents linearized violations from *increasing*, not from *decreasing*.
  - *Recomputed counterexample 2 (`not_exists_norm_violation_le_add_sq`):* On `ℝ` with `c₀(y) = y ≥ 0`, `c₁(y) = -1 ≥ 0`, and norm `N(a, b) = |a| + 2 |a - b|` (confirmed to satisfy all norm axioms on `ℝ²` via the invertible linear map `(a, b) ↦ (a, 2(a - b))` composed with `‖·‖₁`), at `z = -1` and `d = t ∈ [0, 1]`, `-1 + t ∈ L(-1)`, `v(-1) = (-1, -1)` (`N = 1`), `v(-1 + t) = (-1 + t, -1)` (`N = (1 - t) + 2t = 1 + t`), giving a first-order *increase* `N(v(z + t)) - N(v(z)) = t`. (See Finding 4 for strengthening both Lean statements to local `O(‖d‖²)` and a feasible 2D problem.)
  - *Fairness:* The entry is fair and measured: it explicitly states that it checked the April 2003 Optimization Online preprint (journal version unavailable), emphasizes that Lemma 3.5 only uses the upper bound, and confirms that the convergence theorems hold for `ℓ₁` (and monotone norms).
  - **Unverified (needs the paper):** The exact text and numbering of GKV Lemma 3.3, equation (1.2) (whether arbitrary norms vs. monotone/`ℓ_p` norms are allowed), Lemma 3.5, and whether the published 2004 SIAM J. Optim. version corrected Lemma 3.3.

- **GKV Algorithm 3.2 termination gap ([FINDINGS.md](FINDINGS.md#L631-L636), [TrustRegionFilter.lean](ConvexAnalysis/TrustRegionFilter.lean#L64-L68)):**
  - *Mathematical check:* At a feasible iterate `h(x_k) = 0`, `z_k = x_k`, and the temporary filter entry `(f(x_k) - α h(x_k), (1 - α) h(x_k)) = (f(x_k), 0)` dominates `(f(z_k), h(z_k)) = (f(x_k), 0)` under closed-orthant dominance (`≤`). Thus `(f(z_k), h(z_k))` lies on the boundary of (hence inside) the forbidden region `F̄_k`, so a purely topological open-complement argument from `z_k ∉ F̄_k` fails at feasible iterates. The actual reason the loop terminates (`IsProjectedGradientStep.exists_forall_acceptable`) is that small trial steps strictly decrease `f` (escaping `(f(x_k), 0)`) while staying below the strictly positive infeasibility of every permanent filter entry.
  - *Fairness:* Fair — placed under "Gaps and slips in proofs" and clearly states that termination still holds.
  - **Unverified (needs the paper):** The exact wording on p. 14 of the preprint ("by construction", `z_k ∉ F̄_k`), whether `F̄_k` is closed or open in GKV's definition, and the exact statements/hypotheses of GKV Theorems 2.7, 4.3, 4.5, Lemmas 1.1, 2.5, 2.8, 2.9, 3.1, 3.4, 4.2, and Facts 2.2–2.4, as well as the exact constant convention in [NW, (15.33)].

#### 3. API, duplication, and names

- **Deduplication:** Extracting `continuousAt_l1Infeasibility` into [PenaltyMethods.lean](ConvexAnalysis/PenaltyMethods.lean#L223-L226) and reusing it in [LineSearchSQP.lean](ConvexAnalysis/LineSearchSQP.lean#L666) and [TrustRegionFilter.lean](ConvexAnalysis/TrustRegionFilter.lean#L720) is clean. `predictedReduction` builds directly on `quadraticModel` and `quadraticModel_zero_sub_quadraticModel` from `TrustRegion.lean`; `abs_sub_sub_inner_le_of_segment`, `inner_apply_self_le_of_norm_le`, `exists_isKKTPoint_of_forall_linearizedCone`, and `exists_inner_eq_of_linearIndependent` are all properly reused.
- **No problematic duplication:** `exists_tendsto_forall_inner_eq_zero` and `exists_lipschitzOnWith_of_isCompact_of_hasGradientAt` do not duplicate existing library lemmas and are useful general helpers.
- **`IsProjectedGradientStep` vs. `IsProxAt (convexIndicator L)`:** `IsProjectedGradientStep L g z d` is mathematically equivalent to `IsProxAt (convexIndicator L) (z + d) (z - g)` from `Prox.lean`, but keeping it as a lightweight 2-field structure avoids importing `EReal`/`ConvexFun`/`Prox` into the smooth NLP stack. This is a sensible design choice; adding `IsProjectedGradientStep.eq` (uniqueness for convex `L`) could be helpful for later packages.
- **Names & conventions:** Follow Mathlib and `DESIGN.md` conventions (`IsFilterAcceptable`, `IsParetoFilter`, `IsFilterRun`, `IsTrustRegionFilterRun`, `IsProjectedGradientStep`, `filterInsert`, `filterShift`, `filterSeq`, `filterSlack`, `runFilter`, `linearizedSet`, `predictedReduction`, `projectedDescentRate`, `generalizedCauchyDecrease`). All lines in the three new Lean files are ≤ 100 characters.

#### 4. Documentation, citations, `ROADMAP.md`, and `README.md`

- Module docstring sections (`# Title`, `## Main definitions`, `## Main statements`, `## Implementation notes`, `## References`, `## Tags`) follow Mathlib/AGENTS guidelines, and all backticked Lean names exist.
- The only docstring overclaims found are Finding 1 (`FilterGlobalConvergence.lean` claiming `[TopologicalSpace P]` for `exists_mapClusterPt_mem` while the Lean theorem requires `[PseudoMetricSpace P]`), Finding 2 (`mem_of_mapClusterPt` docstring omitting `haX : a ∈ X`), Finding 6 (minor wording slip in `exists_forall_acceptable`), and Finding 7 (`NonVacuity.lean` key lemma example claiming both envelope alternatives are used).
- [docs/references.bib](docs/references.bib#L2236-L2245) adds `GonzagaKarasVanti2004` properly formatted and linked from all three files (exact DOI/page numbers: standard for SIAM J. Optim. 14(3), 2004; exact preprint numbering marked unverified above).
- [ROADMAP.md](ROADMAP.md#L4433-L4462) and [README.md](README.md#L91-L93) accurately summarize what was formalized, what was left out, the Mathlib/optlib search, and the non-vacuity run. (If Finding 2 is applied, [FINDINGS.md](FINDINGS.md#L889-L896) can also note that `exists_isKKTPoint_of_mapClusterPt` needs MFCQ only at the given cluster point `a`.)
