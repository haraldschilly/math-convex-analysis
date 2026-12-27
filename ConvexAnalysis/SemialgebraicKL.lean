/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Semialgebraic.Choice
public import ConvexAnalysis.Semialgebraic.Extended
public import ConvexAnalysis.KLExponent

/-!
# Semialgebraic functions have the Kurdyka–Łojasiewicz property

A semialgebraic function `f : H → EReal` on a finite-dimensional real inner product space, possibly
nonsmooth and nonconvex, satisfies a Łojasiewicz inequality
`(f x - f z) ^ θ ≤ 4 ‖u‖`, `u ∈ ∂_L f x`, near each point `z` where it is finite, with an exponent
`θ < 1`. Hence it is a Kurdyka–Łojasiewicz function, and the convergence theorems and the rates of
`KurdykaLojasiewicz.lean`, `PALM.lean` and `KLRates.lean` apply to it; see
`SemialgebraicDescent.lean`. Lower semicontinuity is not assumed, and `f` may have the value `⊥`.

The theorem gives the existence of an exponent and no way to compute it. Exponents
for special classes are in `KLExponent.lean`, `KLCalculus.lean` and `KLPolyhedral.lean`.

## Main statements

* `ConvexAnalysis.IsSemialgebraicEReal.exists_hasKLExponentAt`: **a semialgebraic function has a KL
  exponent in `[0, 1)` at each point of the domain of its limiting subdifferential**
  (variant of [BDLS, Corollary 16][BolteDaniilidisLewisShiota2007]). The form
  `ConvexAnalysis.IsSemialgebraicEReal.exists_hasKLExponentAt_one_sub_inv` has `θ = 1 - 1/N` with a
  positive integer `N`.
* `ConvexAnalysis.IsSemialgebraicEReal.isKLFunction`: **semialgebraic functions are KL functions**.
* `ConvexAnalysis.IsSemialgebraicEReal.exists_forall_rpow_le`: the inequality for all points of a
  bounded set with values just above a fixed level `r`, with one exponent, for limiting
  subgradients; `ConvexAnalysis.IsSemialgebraicEReal.exists_eventually_rpow_le`: the
  inequality near each point where `f` is finite, also without a subgradient there.
* `ConvexAnalysis.sub_le_mul_sub_of_hasFrechetSubgradientAt`: **the curve lemma**: along a curve of
  finite length on which `f` has Fréchet subgradients of norm at most `M`, the values of `f` grow by
  at most `M` times the length.

## Implementation notes

**Proof.** Let `m t` be the infimum of `‖u‖` over the Fréchet subgradients at points `x` of a ball
with `f x = r + t`. Semialgebraic choice gives a semialgebraic curve `γ` of such points with
subgradients of norm less than `m t + t`. By the growth theorem for semialgebraic functions of one
variable the curve has a length function `L` with `L t ^ N ≤ t`. If `(4 m t) ^ N < t ^ (N - 1)` for
all small `t`, then the curve lemma on `[t / 2, t]` bounds the increase `t / 2` of the values by
less than itself. As the condition on `t` is semialgebraic, it fails for all small `t`. A closure
argument (`ConvexAnalysis.rpow_le_of_eventually_frechet`) replaces Fréchet by limiting
subgradients.

The curve lemma needs no derivative of the curve and no chain rule for `f ∘ γ`, only the inequality
of a Fréchet subgradient at each point. The proof in [BDLS][BolteDaniilidisLewisShiota2007] uses
stratifications of the graph and Kurdyka's theorem [Kurdyka, Theorem 1][Kurdyka1998] on the strata.

**Use.** For a function given by a term, state the fact that it is semialgebraic on its own,
`have hf : IsSemialgebraicEReal fun x ↦ … := by fun_prop (disch := semialg)`, and then use
`hf.isKLFunction`. With the proof written in place of `hf`, the tactic runs before the function is
known, and it can fail.

**History.** [BDL, Theorem 3.1][BolteDaniilidisLewis2007] is the result for subanalytic functions
that are continuous on a closed domain. [BDLS][BolteDaniilidisLewisShiota2007] treats lower
semicontinuous functions and o-minimal structures. [BST, Theorem 5.1][BolteSabachTeboulle2014] and
[ABS, Section 2][AttouchBolteSvaiter2013] quote the result for semialgebraic functions.

**Other formalizations.** PaperLib (commit a83cc06) has the theorem already: `SemialgebraicKL.lean`
proves it with a power function as desingularizing function for functions on `Fin n → ℝ` that are
never `⊥`, `DefinableKL.lean` for functions definable in any o-minimal structure, with a power
function if the structure is polynomially bounded. These results are more general than those here in
the class of functions; for other normed spaces they are stated along a linear equivalence with
`Fin n → ℝ`. Mathlib, optlib and ReasBook have no such theorem. Nothing is adapted.

## References

* [J. Bolte, A. Daniilidis, A. Lewis, *The Łojasiewicz inequality for nonsmooth subanalytic
  functions with applications to subgradient dynamical systems*][BolteDaniilidisLewis2007],
  SIAM J. Optim. 17 (2007), 1205–1223.
* [J. Bolte, A. Daniilidis, A. Lewis, M. Shiota, *Clarke subgradients of stratifiable
  functions*][BolteDaniilidisLewisShiota2007], SIAM J. Optim. 18 (2007), 556–572, Section 4.
* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex and
  nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494, Theorem 5.1.
* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 2.2.
* [K. Kurdyka, *On gradients of functions definable in o-minimal structures*][Kurdyka1998],
  Ann. Inst. Fourier 48 (1998), 769–783.

## Tags

Kurdyka–Łojasiewicz inequality, semialgebraic function, Łojasiewicz exponent, curve selection
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The curve lemma.** Let `γ` be a continuous curve on `[a, b]` with a length function `L`,
`‖γ t - γ s‖ ≤ L t - L s` for `s ≤ t`, let `f` be real valued on it, `f (γ s) = φ s` with `φ`
continuous, and let `f` have at each `γ s`, `a < s ≤ b`, a Fréchet subgradient of norm at most `M`.
Then `φ b - φ a ≤ M (L b - L a)`. Neither the curve nor `f` is assumed to be differentiable, and `H`
may have any dimension. -/
theorem sub_le_mul_sub_of_hasFrechetSubgradientAt {f : H → EReal} {γ : ℝ → H} {φ L : ℝ → ℝ}
    {a b M : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (hL : ContinuousOn L (Icc a b)) (hfγ : ∀ s ∈ Icc a b, f (γ s) = φ s)
    (hγL : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖γ t - γ s‖ ≤ L t - L s)
    (hv : ∀ s ∈ Ioc a b, ∃ v, ‖v‖ ≤ M ∧ HasFrechetSubgradientAt f v (γ s)) :
    φ b - φ a ≤ M * (L b - L a) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hM : 0 ≤ M := let ⟨v, h, _⟩ := hv b ⟨hab', le_rfl⟩; (norm_nonneg v).trans h
  suffices h : ∀ ε > 0, φ b - φ a ≤ (M + ε) * (L b - L a) by
    have h1 : Tendsto (fun ε ↦ (M + ε) * (L b - L a)) (𝓝[>] 0) (𝓝 ((M + 0) * (L b - L a))) :=
      ((by fun_prop : Continuous fun ε : ℝ ↦ (M + ε) * (L b - L a)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [add_zero] at h1
    exact ge_of_tendsto h1 (mem_of_superset self_mem_nhdsWithin fun ε hε ↦ h ε hε)
  intro ε hε
  set g : ℝ → ℝ := fun s ↦ (M + ε) * (L b - L s) - (φ b - φ s)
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
  obtain ⟨v, hvM, hv⟩ := hv m ⟨hs₀.1.trans_lt hs₀m, hmI.2⟩
  -- the subgradient inequality at `γ m` for `γ s` with `s < m` contradicts the choice of `m`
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

/-- **The inequality before roots are taken.** For a semialgebraic function `f` there is an `N ≥ 1`
such that for all small `t > 0` the inequality `t ^ (N - 1) ≤ (4 ‖u‖) ^ N` holds for the Fréchet
subgradients `u` of `f` at the points `x` of the ball of radius `R` with value `f x = r + t`. The
number `N` depends on `f`, `R` and `r`. -/
theorem IsSemialgebraicEReal.exists_eventually_pow_le [FiniteDimensional ℝ H] {f : H → EReal}
    (hf : IsSemialgebraicEReal f) (R r : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x u, ‖x‖ ≤ R → f x = (r + t : ℝ) →
      HasFrechetSubgradientAt f u x → t ^ (N - 1) ≤ (4 * ‖u‖) ^ N := by
  classical
  let C (t : ℝ) : Set (H × H) :=
    {p | ‖p.1‖ ≤ R ∧ f p.1 = (r + t : ℝ) ∧ HasFrechetSubgradientAt f p.2 p.1}
  have hC : IsSemialgebraic {q : ℝ × (H × H) | q.2 ∈ C q.1} := by
    have := hf.isSemialgebraic_hasFrechetSubgradientAt
    obtain ⟨F, hF⟩ : ∃ F : Set (H × H), ∀ x u, HasFrechetSubgradientAt f u x ↔ (x, u) ∈ F :=
      ⟨{p | HasFrechetSubgradientAt f p.2 p.1}, fun _ _ ↦ Iff.rfl⟩
    simp only [hF] at this
    have hF1 : IsSemialgebraic F := this
    simp only [C, hF, mem_ofPred_eq]
    semialg
  have hne : IsSemialgebraic {t : ℝ | ∃ w, w ∈ C t} := by semialg
  rcases hne.eventually_nhdsGT_or 0 with hE | hE
  swap
  · -- no Fréchet subgradients at values just above `r`
    exact ⟨1, one_pos, hE.mono fun t ht x u h1 h2 h3 ↦ absurd ⟨(x, u), h1, h2, h3⟩ ht⟩
  -- a semialgebraic curve of subgradients of nearly minimal norm
  obtain ⟨g, hg, hgC⟩ := IsSemialgebraic.exists_isSemialgebraicFun_lt_sInf_add hC
    (f := fun _ p ↦ ‖p.2‖) (ε := fun t ↦ t) (by fun_prop) (by fun_prop)
  have hγ : IsSemialgebraicFun fun t ↦ (g t).1 := hg.fst
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ C t ∧ ‖(g t).2‖ < sInf ((fun p ↦ ‖p.2‖) '' C t) + t := by
    filter_upwards [hE, self_mem_nhdsWithin] with t h1 h2 using hgC t h1 h2
  obtain ⟨q, hq⟩ := hγ.exists_tendsto_of_norm_le (ConvexAnalysis.nhdsGT_le_cofinite 0)
    (hgood.mono fun t ht ↦ ht.1.1)
  obtain ⟨L, hL, -, N, hN, b, hb, hγc, hLc, hLL, hLN⟩ := hγ.exists_norm_sub_le_sub hq
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ → ℝ, IsSemialgebraicFun m ∧
      ∀ t, sInf ((fun p : H × H ↦ ‖p.2‖) '' C t) = m t :=
    ⟨_, IsSemialgebraicFun.sInf_image (f := fun _ p ↦ ‖p.2‖) (by fun_prop) hC, fun _ ↦ rfl⟩
  simp only [hm'] at hgood
  have hm0 (t) : 0 ≤ m t := by
    rw [← hm']; exact Real.sInf_nonneg (by rintro _ ⟨p, -, rfl⟩; exact norm_nonneg _)
  have hmle (t) (p) (hp : p ∈ C t) : m t ≤ ‖p.2‖ := by
    rw [← hm']
    exact csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; exact norm_nonneg _⟩ ⟨p, hp, rfl⟩
  have hS : IsSemialgebraic {t | (4 * m t) ^ N < t ^ (N - 1)} := by semialg
  refine ⟨N, hN, ?_⟩
  rcases hS.eventually_nhdsGT_or 0 with hbad | hgd
  swap
  · refine hgd.mono fun t ht x u h1 h2 h3 ↦ (not_lt.1 ht).trans ?_
    have := hm0 t
    gcongr
    exact hmle t (x, u) ⟨h1, h2, h3⟩
  -- contradiction by the curve lemma on `[t / 2, t]`, `t = w ^ N`
  exfalso
  obtain ⟨b', hb', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hbad.and hgood)
  obtain ⟨w, hw0, hw1, hw2⟩ : ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧ w ^ N < min b b' := by
    have h1 : Tendsto (fun w : ℝ ↦ w ^ N) (𝓝[>] 0) (𝓝 0) := by
      simpa [hN.ne'] using ((continuous_pow N).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    obtain ⟨w, h2, h3, h4⟩ := ((h1.eventually_lt_const (lt_min hb hb')).and
      ((Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
    exact ⟨w, h3, h4, h2⟩
  set t := w ^ N
  have ht : 0 < t := by positivity
  have hI : ∀ s ∈ Icc (t / 2) t, s ∈ Ioo 0 b ∧ s ∈ Ioo 0 b' := fun s hs ↦
    ⟨⟨by linarith [hs.1], hs.2.trans_lt (hw2.trans_le (min_le_left _ _))⟩,
      ⟨by linarith [hs.1], hs.2.trans_lt (hw2.trans_le (min_le_right _ _))⟩⟩
  have htw : t = w ^ (N - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel hN]
  have hp : 0 < w ^ (N - 1) := by positivity
  have hcl := sub_le_mul_sub_of_hasFrechetSubgradientAt (f := f) (γ := fun t ↦ (g t).1)
    (φ := fun s ↦ r + s) (L := L) (a := t / 2) (b := t) (M := w ^ (N - 1) / 4 + t) (by linarith)
    (hγc.mono fun s hs ↦ (hI s hs).1) (by fun_prop) (hLc.mono fun s hs ↦ (hI s hs).1)
    (fun s hs ↦ (hsub (hI s hs).2).2.1.2.1)
    (fun s hs s' hs' h ↦ hLL s (hI s hs).1 s' (hI s' hs').1 h) fun s hs ↦ by
      have hs := Ioc_subset_Icc_self hs
      have h1 := hsub (hI s hs).2
      refine ⟨(g s).2, ?_, h1.2.1.2.2⟩
      have h2 : 4 * m s < w ^ (N - 1) := by
        refine lt_of_pow_lt_pow_left₀ N hp.le (h1.1.trans_le ?_)
        have h3 : (w ^ (N - 1)) ^ N = t ^ (N - 1) := by simp only [t, ← pow_mul, mul_comm]
        rw [h3]
        exact pow_le_pow_left₀ (by linarith [hs.1]) hs.2 _
      linarith [hs.2, h1.2.2]
  have h5 : L t ≤ w := le_of_pow_le_pow_left₀ hN.ne' hw0.le (by
    simpa using (hLN t (hI t ⟨by linarith, le_rfl⟩).1).2)
  have h6 : 0 ≤ L (t / 2) := (norm_nonneg _).trans (hLN _ (hI _ ⟨le_rfl, by linarith⟩).1).1
  have h7 : (w ^ (N - 1) / 4 + t) * (L t - L (t / 2)) ≤ (w ^ (N - 1) / 4 + t) * w := by
    gcongr; linarith
  nlinarith

section KL

variable [FiniteDimensional ℝ H] {f : H → EReal} {z : H}

/-- **The Łojasiewicz inequality on a bounded set at a fixed level.** For a semialgebraic function
`f`, a bounded set `S` and a level `r` there are `N ≥ 1` and `η > 0` such that
`(f x - r) ^ (1 - 1/N) ≤ 4 ‖u‖` for all `x ∈ S` with `r < f x < r + η` and all limiting subgradients
`u` of `f` at `x`. The set need not be closed, and `r` need not be a value of `f`. The exponent
depends on `S` and `r`. -/
theorem IsSemialgebraicEReal.exists_forall_rpow_le (hf : IsSemialgebraicEReal f)
    {S : Set H} (hS : Bornology.IsBounded S) (r : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∃ η > 0, ∀ x ∈ S, (r : EReal) < f x → f x < (r + η : ℝ) →
      ∀ u ∈ limitingSubdifferential f x, ((f x).toReal - r) ^ (1 - (N : ℝ)⁻¹) ≤ 4 * ‖u‖ := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  obtain ⟨N, hN, h⟩ := hf.exists_eventually_pow_le (R + 1) r
  obtain ⟨η, hη, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨N, hN, η, hη, fun x hx h1 h2 u hu ↦ rpow_le_of_eventually_frechet ?_ h1 h2 hu⟩
  -- the inequality for Fréchet subgradients at the points near `x`
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy h1 h2 u hu
  obtain ⟨s, hs⟩ := hu.exists_coe
  rw [hs, EReal.coe_lt_coe_iff] at h1 h2
  have hy' : ‖y‖ ≤ R + 1 := by
    have h3 := norm_le_norm_add_norm_sub x y
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
    linarith [hR x hx]
  have h3 := h (show s - r ∈ Ioo 0 η from ⟨by linarith, by linarith⟩) y u hy'
    (by rw [hs]; congr 1; ring) hu
  have ht : 0 < s - r := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : 1 - (N : ℝ)⁻¹ = ((N - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ := by
    rw [Nat.cast_sub hN]; field_simp; simp
  rw [hs, EReal.toReal_coe, e, Real.rpow_mul ht.le, Real.rpow_natCast]
  refine (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) hN').2 ?_
  exact_mod_cast h3

/-- **The Łojasiewicz inequality at every point where `f` is finite** (more general than
[BST, Theorem 5.1][BolteSabachTeboulle2014]): without lower semicontinuity and without a subgradient
at `z`. The definition of a KL exponent asks in addition for a limiting subgradient at `z`. -/
theorem IsSemialgebraicEReal.exists_eventually_rpow_le (hf : IsSemialgebraicEReal f) {r : ℝ}
    (hr : f z = r) : ∃ N : ℕ, 0 < N ∧ ∃ η > 0, ∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) →
      ∀ u ∈ limitingSubdifferential f x,
        ((f x).toReal - (f z).toReal) ^ (1 - (N : ℝ)⁻¹) ≤ 4 * ‖u‖ := by
  obtain ⟨N, hN, η, hη, h⟩ := hf.exists_forall_rpow_le (Metric.isBounded_ball (x := z) (r := 1)) r
  refine ⟨N, hN, η, hη, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z one_pos] with x hx h1 h2 u hu
  rw [hr] at h1 h2 ⊢
  exact h x hx h1 h2 u hu

/-- A semialgebraic function has at each point of the domain of its limiting subdifferential a KL
exponent of the form `1 - 1/N` with a positive integer `N`. It is `0` for `N = 1`. -/
theorem IsSemialgebraicEReal.exists_hasKLExponentAt_one_sub_inv (hf : IsSemialgebraicEReal f)
    (hz : (limitingSubdifferential f z).Nonempty) :
    ∃ N : ℕ, 0 < N ∧ HasKLExponentAt f z (1 - (N : ℝ)⁻¹) := by
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
  obtain ⟨N, hN, η, hη, h⟩ := hf.exists_eventually_rpow_le hr
  exact ⟨N, hN, 4, hz, by norm_num, η, hη, h⟩

/-- **A semialgebraic function has a KL exponent `θ ∈ [0, 1)` at each point of the domain of its
limiting subdifferential** (variant of
[BDLS, Corollary 16][BolteDaniilidisLewisShiota2007]). The source treats lower semicontinuous
globally subanalytic functions, a larger class, and Clarke subgradients, of which there are more, on
both sides of the value `f z`; here `f` need not be lower semicontinuous, and only values above
`f z` occur. The exponent depends on the point, and the theorem gives no value for it. -/
theorem IsSemialgebraicEReal.exists_hasKLExponentAt (hf : IsSemialgebraicEReal f)
    (hz : (limitingSubdifferential f z).Nonempty) : ∃ θ ∈ Ico (0 : ℝ) 1, HasKLExponentAt f z θ := by
  obtain ⟨N, hN, h⟩ := hf.exists_hasKLExponentAt_one_sub_inv hz
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨_, ⟨sub_nonneg.2 (inv_le_one_of_one_le₀ hN'), sub_lt_self _ (by positivity)⟩, h⟩

/-- **Semialgebraic functions are Kurdyka–Łojasiewicz functions**
[BST, Theorem 5.1][BolteSabachTeboulle2014]. Lower semicontinuity is not needed. If `f` is given by
a term, prove `hf` first, with `have hf : IsSemialgebraicEReal f := by fun_prop (disch := semialg)`;
see the implementation notes. -/
theorem IsSemialgebraicEReal.isKLFunction (hf : IsSemialgebraicEReal f) : IsKLFunction f :=
  fun _ hz ↦ let ⟨_, hθ, h⟩ := hf.exists_hasKLExponentAt hz; h.hasKLPropertyAt hθ.1 hθ.2

end KL

end ConvexAnalysis
