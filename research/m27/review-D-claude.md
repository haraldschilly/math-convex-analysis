# Review of M27-D

Commit e7e82772. No theorem is wrong, vacuous or weaker than its docstring says. Package D is enough for package E: I proved E's main theorem in Lean from it, without `sorry` (see the appendix). The findings concern prose and convenience only.

## Findings

**1. The description of `linePick` is false for sets that are not bounded below and contain `0`** (`Choice.lean`, docstring of `linePick` and "Implementation notes").
- **What the text says:** the docstring says the pick is "the point `-1` if `A` is the whole line". The module docstring says that if `A` is not bounded below, the point at distance `1` from the end of the half-line is chosen.
- **What happens:** the first test is `sInf A ∈ A`, and `sInf A = 0` by convention for such `A`. So if `0 ∈ A`, the pick is `0`. On a copy of the private definition, Lean confirms that the pick is `0` for `univ` and `0` for `Iio 5`, not `-1` and `4`.
- **Effect:** `linePick_mem` and all public theorems are unaffected.
- **Proposal:** correct the text, for example "`0` if `A` is not bounded below and contains `0`, because `sInf A = 0` by convention; otherwise the point at distance `1` …", and drop the remark on the whole line. Alternatively, test `BddBelow A` first; then the present text is right, but the proofs need a small change.
- For the whole line the pick then agrees with Kurdyka's, which is also `0`. For `(-∞, 5)` it differs (Kurdyka takes `4`). "With other points in some cases" stays true.

**2. The comparison with PaperLib and TauCeti is wrong in one place and incomplete in others** (checked at PaperLib a83cc06 and TauCeti c564c68).
- **Wrong:** `Choice.lean` says "Both work in coordinates `Fin n → ℝ`". TauCeti works in `Fin n → R` for a linearly ordered abelian group `R` (`exists_definableMapOn_section`).
- **PaperLib's curve selection is missing** in `Choice.lean` and in `ROADMAP.md`. It is in `PaperLib/ModelTheory/OMinimality/Closure/CurveSelection.lean`: `exists_definable_curve_selection` and `exists_continuousOn_definable_curve_selection`. As written, the reader concludes that only TauCeti has it.
- **PaperLib's choice is described too narrowly.** Besides structures on `ℝ`, `Closure/Selector.lean` has `exists_definableMap_skolem` for densely ordered o-minimal expansions of 2-divisible ordered abelian groups.
- **PaperLib's monotonicity too** (`OneVariable.lean`): `exists_strictMono_partition_Ioo_of_isDefinable₁On` covers general densely ordered o-minimal structures, not only semialgebraic functions.
- **Proposal for `Choice.lean`:** "TauCeti and PaperLib have definable choice for general fibres and curve selection in o-minimal structures on ordered groups; both work in coordinates, not in vector spaces." Adapt `ROADMAP.md` and `OneVariable.lean` in the same way.

**3. The brief of package E can be updated** (`research/m27/package-E.md`).
- With a semialgebraic epigraph as hypothesis, "nowhere `⊥`" is not needed, and neither is lower semicontinuity. The space can be any finite-dimensional inner product space.
- The appendix has the proof. Package E mainly has to add the calculus, the examples and the corollaries for algorithms.

**4. Growth is stated only for `t → a+`** (minor). Limits and the two alternatives hold at all ends, growth and `L` only at a right-hand neighbourhood.
- `ROADMAP.md` says this correctly, but the module docstring does not say how to get the other ends.
- I derived `|h t| ^ N ≤ a - t` for `t → a-` and `|h t| ^ N ≤ t⁻¹` for `t → ∞` by substitution, each in a few lines.
- **Proposal:** one sentence in "Implementation notes" (substitute `-t` or `t⁻¹`), or the two corollaries. Package E does not need them.

**5. The properties of `L` that a user expects are not mentioned** (minor). `exists_norm_sub_le_sub` does not list that `L` is monotone, nonnegative and tends to `0`. All three follow from the conclusion; the limit took me about 15 lines.
- **Proposal:** say so in the docstring, or add `Tendsto L (𝓝[>] a) (𝓝 0)` to the conclusion, since the proof already has it as `hL0`.

**6. At `a = 0` the bounds read `≤ t - 0`** (cosmetic). This is visible in the example for `(√t, t)` in `NonVacuity.lean`. `simpa` removes it.

## What package E needs

| Step | Statement used | Status |
|---|---|---|
| Values just above `f z` occur always or never | `eventually_nhdsGT_or` | present |
| Curve of nearly minimal subgradients | `exists_isSemialgebraicFun_lt_sInf_add` | present |
| The curve converges | `exists_tendsto_of_norm_le` | present |
| Length and growth | `exists_norm_sub_le_sub` | present, sufficient as stated |
| The infimum is semialgebraic | `IsSemialgebraicFun.sInf_image` | present (package C) |
| Fréchet subgradients suffice | `hasKLExponentAtWith_iff_frechet` | present (package A) |
| `EReal` to `ℝ`, graph, Fréchet subdifferential | item 0 of the brief | **missing**, proofs in the brief |
| Curve lemma | `b - a ≤ M * (L b - L a)` | **missing**, proof in the appendix |

No lemma of package D is missing. The only awkward point is known from the review of C: `semialg` needs names for the graph, the subdifferential and the infimum (`obtain ⟨m, hm, hm'⟩ …`).

## Checked and found correct

- **Ends and filters.** The instance `TendstoIxxClass Icc l l` was found automatically at all four ends. `hl` is one named lemma each time: `nhdsGT_le_cofinite`, `nhdsLT_le_cofinite`, `atTop_le_cofinite`, `atBot_le_cofinite`.
- **Functions on a subset.**
  - The limit at `b-` of a function given only on `(a, b)` follows from `isSemialgebraicFun_indicator` in three lines.
  - In the monotonicity theorem for subsets, continuity is claimed at points of `s` for the function on all of `ℝ`. This is right, because the finite set `s \ interior s` goes into `Z`, so values outside `s` do not matter.
- **Growth bound.** I checked the argument with the dominant monomial and the exponent `K + 1`, including the case `h t = 0`. The real-exponent form `|h t| ≤ t ^ α` with `α > 0` follows directly.
- **Length bound.** `L s ≥ 0` makes `L t` a bound for the length on `(a, t]`, as the docstring says.
- **Choice.**
  - Open and unbounded fibres: tested with a fresh example. Empty fibres get one common value without meaning, as stated.
  - The claim on `W` is right: if `W` has infinite dimension, `univ ⊆ V × W` is semialgebraic, but no map `V → W` is. I checked this in Lean.
  - The convention for the infimum in `exists_isSemialgebraicFun_lt_sInf_add` is described correctly.
- **Kurdyka.** Lemma 2, Proposition 1, Section 1 and the pages agree with the Numdam text.
  - "Part of" and "variant of" are right, and so are the remarks on `C¹` in both places.
  - The bibliographic data agree with Crossref.
  - The phrases stand where the index of cited results reads them (by reading `site/book_index.py`, not by running it).
- **oka.** The commit, the four files, the authors and the license are right. The list of adapted arguments matches the source. oka has choice only for compact fibres over the line, and nothing in `Choice.lean` comes from it.
- **Mathlib.** A text search of the pinned Mathlib finds no semialgebraic sets or o-minimality. Searches of the open pull requests find none on the topic. The four pull requests named are open and about model theory.
- **Prose.** I found no close paraphrase of Kurdyka and no claim of novelty.
- **Checks run.**
  - `verify/check_sources.sh`: OK.
  - `verify/NonVacuity.lean` with warnings as errors: no messages.
  - `verify/Vacuity.lean` for the two modules: 43 theorems, 0 hits.
  - Axioms of `exists_curve_of_mem_closure`, of `exists_norm_sub_le_sub` and of the theorem in the appendix: only the three standard ones.

## Not checked

- The full build with `--wfail`, `verify/Axioms.lean`, the website checks and con-leche.
- Bochnak–Coste–Roy (cited by chapter only).
- TauCeti and PaperLib were read, not compiled.
- During the review a commit "M27-D: review by Gemini" appeared on `main`; I did not read it.

## Appendix: main theorem of package E

This compiles after `le_iff_forall_real`, `isSemialgebraic_graph` and `isSemialgebraic_frechet` from item 0 of the brief, with the same `variable` line and `import ConvexAnalysis`. The exponent is `1 - 1 / (2N)`, with `N` from `exists_norm_sub_le_sub`, or `0` if no value just above `f z` has a Fréchet subgradient near `z`. The names are provisional. `curve_lemma` does not need `[FiniteDimensional ℝ H]`; the linter asks to `omit` it.

<details>
<summary>Lean code</summary>

```lean
theorem curve_lemma {f : H → EReal} {γ : ℝ → H} {L : ℝ → ℝ} {a b M r : ℝ} (hab : a ≤ b)
    (hM : 0 ≤ M) (hγ : ContinuousOn γ (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hfγ : ∀ s ∈ Icc a b, f (γ s) = (r + s : ℝ))
    (hγL : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖γ t - γ s‖ ≤ L t - L s)
    (hv : ∀ s ∈ Icc a b, ∃ v, ‖v‖ ≤ M ∧ HasFrechetSubgradientAt f v (γ s)) :
    b - a ≤ M * (L b - L a) := by
  suffices h : ∀ ε > 0, b - a ≤ (M + ε) * (L b - L a) by
    have h1 : Tendsto (fun ε ↦ (M + ε) * (L b - L a)) (𝓝[>] 0) (𝓝 ((M + 0) * (L b - L a))) :=
      ((by fun_prop : Continuous fun ε : ℝ ↦ (M + ε) * (L b - L a)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [add_zero] at h1
    exact ge_of_tendsto h1 (mem_of_superset self_mem_nhdsWithin fun ε hε ↦ h ε hε)
  intro ε hε
  set g : ℝ → ℝ := fun s ↦ (M + ε) * (L b - L s) - (b - s)
  have hg : ContinuousOn g (Icc a b) := by fun_prop
  suffices h : ∀ s ∈ Icc a b, 0 ≤ g s by have := h a ⟨le_rfl, hab⟩; simp only [g] at this; linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨s₀, hs₀, hneg⟩ := hcon
  -- the first point after `s₀` at which `g` is nonnegative
  set T := Icc s₀ b ∩ {s | 0 ≤ g s}
  have hTc : IsClosed T := (hg.mono (Icc_subset_Icc_left hs₀.1)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici
  have hbT : b ∈ T := ⟨⟨hs₀.2, le_rfl⟩, by simp [g]⟩
  have hbd : BddBelow T := ⟨s₀, fun s hs ↦ hs.1.1⟩
  have hm := hTc.csInf_mem ⟨b, hbT⟩ hbd
  set m := sInf T
  have hmI : m ∈ Icc a b := ⟨hs₀.1.trans hm.1.1, hm.1.2⟩
  have hs₀m : s₀ < m := hm.1.1.lt_of_ne fun h ↦ hneg.not_ge (h ▸ hm.2)
  obtain ⟨v, hvM, hv⟩ := hv m hmI
  have h1 := (hasFrechetSubgradientAt_iff_of_eq_coe (hfγ m hmI)).1 hv ε hε
  have h2 : Tendsto γ (𝓝[Icc a b] m) (𝓝 (γ m)) := hγ m hmI
  have h3 : 𝓝[Ioo s₀ m] m ≤ 𝓝[Icc a b] m := nhdsWithin_mono _ fun s hs ↦
    ⟨hs₀.1.trans hs.1.le, hs.2.le.trans hmI.2⟩
  have : (𝓝[Ioo s₀ m] m).NeBot := right_nhdsWithin_Ioo_neBot hs₀m
  obtain ⟨s, hs, hsI⟩ := (((h2.mono_left h3).eventually h1).and self_mem_nhdsWithin).exists
  have hsI' : s ∈ Icc a b := ⟨hs₀.1.trans hsI.1.le, hsI.2.le.trans hmI.2⟩
  rw [hfγ s hsI', EReal.coe_le_coe_iff] at hs
  have h4 := hγL s hsI' m hmI hsI.2.le
  rw [norm_sub_rev] at h4
  have h5 := neg_le_of_abs_le (abs_real_inner_le_norm (γ s - γ m) v)
  have h6 : ‖γ s - γ m‖ * ‖v‖ ≤ ‖γ s - γ m‖ * M := by gcongr
  have h7 : (M + ε) * ‖γ s - γ m‖ ≤ (M + ε) * (L m - L s) := by gcongr
  have h8 : s ∈ T := by
    refine ⟨⟨hsI.1.le, hsI'.2⟩, ?_⟩
    have := hm.2
    simp only [mem_ofPred_eq, g] at this ⊢
    nlinarith
  exact (csInf_le hbd h8).not_gt hsI.2

theorem main {f : H → EReal} (hf : IsSemialgebraic {p : H × ℝ | f p.1 ≤ p.2}) {z : H}
    (hz : (limitingSubdifferential f z).Nonempty) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ HasKLExponentAt f z θ := by
  classical
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
  have hG := isSemialgebraic_graph hf
  have hF := isSemialgebraic_frechet hf
  obtain ⟨G, hG'⟩ : ∃ G : Set (H × ℝ), ∀ x (t : ℝ), f x = t ↔ (x, t) ∈ G :=
    ⟨{p | f p.1 = p.2}, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨F, hF'⟩ : ∃ F : Set (H × H), ∀ x v, v ∈ frechetSubdifferential f x ↔ (x, v) ∈ F :=
    ⟨{p | p.2 ∈ frechetSubdifferential f p.1}, fun _ _ ↦ Iff.rfl⟩
  have hG1 : IsSemialgebraic G := by simp only [hG'] at hG; exact hG
  have hF1 : IsSemialgebraic F := by simp only [hF'] at hF; exact hF
  let C (t : ℝ) : Set (H × H) := {p | ‖p.1 - z‖ ≤ 1 ∧ (p.1, r + t) ∈ G ∧ (p.1, p.2) ∈ F}
  have hC : IsSemialgebraic {q : ℝ × (H × H) | q.2 ∈ C q.1} := by
    simp only [C, mem_ofPred_eq]; semialg
  have hne : IsSemialgebraic {t : ℝ | ∃ w, w ∈ C t} := by semialg
  rcases hne.eventually_nhdsGT_or 0 with hE | hE
  swap
  · -- no Fréchet subgradients at values just above `f z`
    obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hE
    refine ⟨0, le_rfl, one_pos, 1, hasKLExponentAtWith_iff_frechet.2 ⟨hz, one_pos, η, hη, ?_⟩⟩
    filter_upwards [Metric.closedBall_mem_nhds z one_pos] with x hx h1 h2 u hu
    exfalso
    obtain ⟨s, hs⟩ := hu.exists_coe
    rw [hs, hr] at h1 h2
    norm_cast at h1 h2
    refine hsub (show s - r ∈ Ioo 0 η from ⟨by linarith, by linarith⟩) ⟨(x, u), ?_, ?_, ?_⟩
    · simpa [dist_eq_norm] using hx
    · rw [← hG', hs]; congr 1; ring
    · exact (hF' _ _).1 hu
  obtain ⟨g, hg, hgC⟩ := IsSemialgebraic.exists_isSemialgebraicFun_lt_sInf_add hC
    (f := fun _ p ↦ ‖p.2‖) (ε := fun t ↦ t) (by fun_prop) (by fun_prop)
  have hγ : IsSemialgebraicFun fun t ↦ (g t).1 := hg.fst
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ C t ∧ ‖(g t).2‖ < sInf ((fun p ↦ ‖p.2‖) '' C t) + t := by
    filter_upwards [hE, self_mem_nhdsWithin] with t h1 h2 using hgC t h1 h2
  obtain ⟨q, hq⟩ := hγ.exists_tendsto_of_norm_le (nhdsGT_le_cofinite 0) (C := ‖z‖ + 1)
    (hgood.mono fun t ht ↦ by
      have h1 := ht.1.1
      have h2 := norm_le_norm_add_norm_sub' (g t).1 z
      linarith)
  obtain ⟨L, hL, N, hN, b, hb, hγc, hLc, hLL, hLN⟩ := hγ.exists_norm_sub_le_sub hq
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ → ℝ, IsSemialgebraicFun m ∧
      ∀ t, sInf ((fun p : H × H ↦ ‖p.2‖) '' C t) = m t :=
    ⟨_, IsSemialgebraicFun.sInf_image (f := fun _ p ↦ ‖p.2‖) (by fun_prop) hC, fun _ ↦ rfl⟩
  simp only [hm'] at hgood
  have hm0 (t) : 0 ≤ m t := by
    rw [← hm']; exact Real.sInf_nonneg (by rintro _ ⟨p, -, rfl⟩; exact norm_nonneg _)
  have hmle (t) (p) (hp : p ∈ C t) : m t ≤ ‖p.2‖ := by
    rw [← hm']
    exact csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; exact norm_nonneg _⟩ ⟨p, hp, rfl⟩
  have hS : IsSemialgebraic {t | m t ^ (2 * N) < t ^ (2 * N - 1)} := by semialg
  have hNr : (0 : ℝ) < 2 * N := by positivity
  rcases hS.eventually_nhdsGT_or 0 with hbad | hbad
  · -- contradiction by the curve lemma on `[t / 2, t]`
    exfalso
    obtain ⟨b', hb', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hbad.and hgood)
    obtain ⟨w, hw0, hw1, hw2⟩ : ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧ w ^ (2 * N) < min b b' := by
      have h1 : Tendsto (fun w : ℝ ↦ w ^ (2 * N)) (𝓝[>] 0) (𝓝 0) := by
        simpa [hN.ne'] using ((continuous_pow (2 * N)).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
      obtain ⟨w, h2, h3, h4⟩ := ((h1.eventually_lt_const (lt_min hb hb')).and
        ((Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
      exact ⟨w, h3, h4, h2⟩
    set t := w ^ (2 * N)
    have ht : 0 < t := by positivity
    have hI : ∀ s ∈ Icc (t / 2) t, s ∈ Ioo 0 b ∧ s ∈ Ioo 0 b' := fun s hs ↦
      ⟨⟨by linarith [hs.1], hs.2.trans_lt (hw2.trans_le (min_le_left _ _))⟩,
        ⟨by linarith [hs.1], hs.2.trans_lt (hw2.trans_le (min_le_right _ _))⟩⟩
    have htw : t = w ^ (2 * N - 1) * w := by
      rw [← pow_succ, show 2 * N - 1 + 1 = 2 * N by omega]
    have hp : 0 < w ^ (2 * N - 1) := by positivity
    have hcl := curve_lemma (f := f) (γ := fun t ↦ (g t).1) (L := L) (a := t / 2) (b := t)
      (M := 2 * w ^ (2 * N - 1)) (r := r) (by linarith) (by positivity)
      (hγc.mono fun s hs ↦ (hI s hs).1) (hLc.mono fun s hs ↦ (hI s hs).1)
      (fun s hs ↦ (hG' _ _).2 (hsub (hI s hs).2).2.1.2.1)
      (fun s hs s' hs' h ↦ hLL s (hI s hs).1 s' (hI s' hs').1 h) fun s hs ↦ by
        have h1 := hsub (hI s hs).2
        refine ⟨(g s).2, ?_, (hF' _ _).2 h1.2.1.2.2⟩
        have h2 : m s < w ^ (2 * N - 1) := by
          refine lt_of_pow_lt_pow_left₀ (2 * N) hp.le (h1.1.trans_le ?_)
          have h3 : (w ^ (2 * N - 1)) ^ (2 * N) = t ^ (2 * N - 1) := by
            simp only [t, ← pow_mul, mul_comm]
          rw [h3]
          exact pow_le_pow_left₀ (by linarith [hs.1]) hs.2 _
        have h3 := h1.2.2
        have h4 : t ≤ w ^ (2 * N - 1) := by rw [htw]; nlinarith
        linarith [hs.2]
    have h5 : L t ≤ w ^ 2 := by
      refine le_of_pow_le_pow_left₀ hN.ne' (by positivity) ?_
      rw [← pow_mul]
      simpa using (hLN t (hI t ⟨by linarith, le_rfl⟩).1).2
    have h6 : 0 ≤ L (t / 2) :=
      (norm_nonneg _).trans (hLN _ (hI _ ⟨le_rfl, by linarith⟩).1).1
    have h7 : 2 * w ^ (2 * N - 1) * (L t - L (t / 2)) ≤ 2 * w ^ (2 * N - 1) * w ^ 2 := by
      gcongr; linarith
    nlinarith [mul_pos hp hw0]
  · obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hbad
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    refine ⟨((2 * N - 1 : ℕ) : ℝ) / (2 * N), by positivity, ?_, 1,
      hasKLExponentAtWith_iff_frechet.2 ⟨hz, one_pos, η, hη, ?_⟩⟩
    · rw [div_lt_one hNr]
      have : 2 * N - 1 < 2 * N := by omega
      exact_mod_cast this
    filter_upwards [Metric.closedBall_mem_nhds z one_pos] with x hx h1 h2 u hu
    obtain ⟨s, hs⟩ := hu.exists_coe
    rw [hs, hr] at h1 h2 ⊢
    norm_cast at h1 h2
    simp only [EReal.toReal_coe]
    have ht : s - r ∈ Ioo 0 η := ⟨by linarith, by linarith⟩
    have hxC : (x, u) ∈ C (s - r) := by
      refine ⟨by simpa [dist_eq_norm] using hx, ?_, (hF' _ _).1 hu⟩
      rw [← hG', hs]; congr 1; ring
    have h3 : (s - r) ^ (2 * N - 1) ≤ m (s - r) ^ (2 * N) := by simpa using hsub ht
    have h4 : (s - r) ^ (2 * N - 1) ≤ ‖u‖ ^ (2 * N) :=
      h3.trans (pow_le_pow_left₀ (hm0 _) (hmle _ _ hxC) _)
    rw [one_mul, div_eq_mul_inv, Real.rpow_mul ht.1.le, Real.rpow_natCast]
    refine Real.rpow_inv_le_iff_of_pos (by have := ht.1; positivity) (norm_nonneg _) hNr |>.2 ?_
    exact_mod_cast h4
```

</details>
