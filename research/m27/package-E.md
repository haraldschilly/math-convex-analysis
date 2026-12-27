# M27-E. Semialgebraic functions have the KL property

Needs packages A and D. Sources: Attouch, Bolte and Svaiter (2013), Section 2 and Examples 5.4, 5.5; Bolte, Daniilidis and Lewis (2007).
Rules as for package A. Compare with `SemialgebraicKL` in PaperLib, which has the theorem already: no claim of novelty.
Files: `SemialgebraicKL.lean`, an example in `Examples/`.

0. **First**: two translations from `EReal` to `ℝ`, for `f : H → EReal`, `H` a finite-dimensional inner product space, with
   semialgebraic epigraph `IsSemialgebraic {p : H × ℝ | f p.1 ≤ p.2}`. The review of package C proved both in Lean on top of package C;
   they are not in the library yet.
   - The graph over the reals: `IsSemialgebraic {p : H × ℝ | f p.1 = p.2}`.
   - The Fréchet subdifferential: `IsSemialgebraic {p : H × H | p.2 ∈ frechetSubdifferential f p.1}`.
   Way: `(r : EReal) ≤ a ↔ ∀ s : ℝ, a ≤ s → r ≤ s` removes `EReal`; name the epigraph and the graph as abstract sets
   `E G : Set (H × ℝ)`; then each description is one call of `semialg`. The infima in `ℝ` of package C are `0` where they do not exist.
1. **Theorem**: a function `f : H → EReal`, `H` a finite-dimensional inner product space, with semialgebraic epigraph has at each point
   with a limiting subgradient a KL exponent in `[0, 1)`. Not needed: `f` nowhere `⊥`, lower semicontinuity, coordinates.
   **A complete proof is in the appendix of `review-D-claude.md`** (`curve_lemma` and `main`, to be placed after the proofs of item 0
   below); the exponent is `1 - 1 / (2N)` with `N` from `exists_norm_sub_le_sub`, or `0`. `curve_lemma` does not need finite dimension.
   Two changes adapt it to the state after the fix round of package D; with them it compiles:
   `ConvexAnalysis.nhdsGT_le_cofinite 0` in place of `nhdsGT_le_cofinite 0` (now `protected`), and the pattern
   `⟨L, hL, -, N, hN, b, hb, hγc, hLc, hLL, hLN⟩` for `exists_norm_sub_le_sub` (new third component `Tendsto L (𝓝[>] 0) (𝓝 0)`).
   Proof plan in `survey.md`, Section 2: a semialgebraic curve of nearly minimal
   subgradients, growth of its coordinates, and the curve lemma, which avoids derivatives of the curve; then the limit from
   Fréchet to limiting subgradients.
2. Closure rules for semialgebraic extended-valued functions and instances: `ℓ⁰`, `ℓ¹`, bounded rank, spheres, polynomial constraints.
3. Corollaries for the proximal gradient method and PALM with the rates of package A, with hypotheses a user can check.
4. Witnesses: sparse least squares with a cardinality constraint, a matrix factorization.

## Checked proofs of item 0

They compile on the state of the library after the fix round of package C; names and place are up to package E.

```lean
import ConvexAnalysis.Semialgebraic.Examples
import ConvexAnalysis.LimitingSubdifferential
open ConvexAnalysis Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem le_iff_forall_real {a : EReal} {r : ℝ} : (r : EReal) ≤ a ↔ ∀ s : ℝ, a ≤ s → r ≤ s := by
  refine ⟨fun h s hs ↦ EReal.coe_le_coe_iff.1 (h.trans hs), fun h ↦ ?_⟩
  induction a with
  | bot => exact absurd (h (r - 1) bot_le) (by linarith)
  | coe a => exact EReal.coe_le_coe_iff.2 (h a le_rfl)
  | top => exact le_top

theorem isSemialgebraic_graph {f : H → EReal} (hf : IsSemialgebraic {p : H × ℝ | f p.1 ≤ p.2}) :
    IsSemialgebraic {p : H × ℝ | f p.1 = p.2} := by
  obtain ⟨E, hE⟩ : ∃ E : Set (H × ℝ), ∀ x (t : ℝ), f x ≤ t ↔ (x, t) ∈ E :=
    ⟨{p | f p.1 ≤ p.2}, fun _ _ ↦ Iff.rfl⟩
  have hf' : IsSemialgebraic E := by
    simp only [hE] at hf
    exact hf
  have : IsSemialgebraic {p : H × ℝ | (p.1, p.2) ∈ E ∧ ∀ s, (p.1, s) ∈ E → p.2 ≤ s} := by semialg
  simpa only [← hE, ← le_iff_forall_real, ← le_antisymm_iff] using this

theorem isSemialgebraic_frechet {f : H → EReal} (hf : IsSemialgebraic {p : H × ℝ | f p.1 ≤ p.2}) :
    IsSemialgebraic {p : H × H | p.2 ∈ frechetSubdifferential f p.1} := by
  obtain ⟨E, hE⟩ : ∃ E : Set (H × ℝ), ∀ x (t : ℝ), f x ≤ t ↔ (x, t) ∈ E :=
    ⟨{p | f p.1 ≤ p.2}, fun _ _ ↦ Iff.rfl⟩
  have hf' : IsSemialgebraic E := by
    simp only [hE] at hf
    exact hf
  have hg := isSemialgebraic_graph hf
  obtain ⟨G, hG⟩ : ∃ G : Set (H × ℝ), ∀ x (t : ℝ), f x = t ↔ (x, t) ∈ G :=
    ⟨{p | f p.1 = p.2}, fun _ _ ↦ Iff.rfl⟩
  have hg' : IsSemialgebraic G := by
    simp only [hG] at hg
    exact hg
  have : IsSemialgebraic {p : H × H | ∃ t, (p.1, t) ∈ G ∧ ∀ ε > 0, ∃ δ > 0, ∀ y, dist y p.1 < δ →
      ∀ s, (y, s) ∈ E → t + (⟪y - p.1, p.2⟫_ℝ - ε * ‖y - p.1‖) ≤ s} := by semialg
  refine (congrArg _ (ext fun p ↦ ?_)).mp this
  simp only [mem_ofPred_eq, ← hG, ← hE, mem_frechetSubdifferential,
    hasFrechetSubgradientAt_iff, Metric.eventually_nhds_iff, ← le_iff_forall_real]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [mem_effectiveDomain, ht]
    exact ⟨EReal.coe_lt_top t, EReal.bot_lt_coe t, by exact_mod_cast h⟩
  · rintro ⟨h1, h2, h⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, f p.1 = t := ⟨_, (EReal.coe_toReal h1.ne h2.ne').symm⟩
    exact ⟨t, ht, by rw [ht] at h; exact_mod_cast h⟩
```
