/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Algorithms
public import ConvexAnalysis.PositiveSpanning

/-!
# Pattern search

Global convergence of pattern search [NW, Section 9.3][NW], a method that uses only function values:
poll the points `x + γ p` for the directions `p` of a pattern `D`, move to a point that is
better by more than `ρ γ`, and contract the step size `γ` if there is none. An unsuccessful poll
bounds the gradient at `x` by a multiple of the step size and of `ρ γ / γ`, so small steps at
unsuccessful polls give small gradients.

## Main definitions

* `ConvexAnalysis.IsUnsuccessfulPoll f ρ D x γ`: no `x + γ p`, `p ∈ D`, is better than `x` by more
  than `ρ γ`.
* `ConvexAnalysis.IsPatternSearchRun f ρ D θ x γ`: a run of [NW, Algorithm 9.2][NW] without the
  stopping test.

## Main statements

* `ConvexAnalysis.exists_isPatternSearchRun`: runs exist.
* `ConvexAnalysis.IsUnsuccessfulPoll.norm_gradient_le`: **the gradient after an unsuccessful poll**:
  `‖f' x‖ ≤ (ρ γ / (γ βmin) + L γ βmax / 2) / δ` for an `L`-Lipschitz gradient near `x`.
* `ConvexAnalysis.IsPatternSearchRun.tendsto_stepSize`,
  `ConvexAnalysis.IsPatternSearchRun.frequently_isUnsuccessfulPoll_and_lt`: the step sizes, for `f`
  bounded below along the iterates.
* `ConvexAnalysis.IsPatternSearchRun.frequently_norm_gradient_lt`: **`liminf ‖∇f (x k)‖ = 0`**, for
  a uniformly continuous gradient, `f` bounded below along the iterates and a bound on the
  expansion or on the contraction factors; with bounded expansion factors the gradients tend to `0`
  along the unsuccessful polls
  (`ConvexAnalysis.IsPatternSearchRun.tendsto_gradient_of_isUnsuccessfulPoll`).
* `ConvexAnalysis.IsPatternSearchRun.exists_mapClusterPt_gradient_eq_zero`,
  `ConvexAnalysis.IsPatternSearchRun.exists_isMinOn_tendsto`: for a compact level set, a continuous
  gradient and the same step size rules, a stationary accumulation point and, for convex `f`,
  convergence of `f (x k)` to the minimum.
* `ConvexAnalysis.IsPatternSearchRun.exists_mapClusterPt_of_coordinateDirections`,
  `ConvexAnalysis.IsUnsuccessfulPoll.norm_gradient_le_of_coordinateDirections`: **coordinate
  search** with all `2 n` directions `±eᵢ`.
* `ConvexAnalysis.exists_isPatternSearchRun_quarter_le`: **a run with gradients bounded away
  from `0`** if neither the expansion nor the contraction factors are bounded.

## Implementation notes

NW state no convergence theorem for Algorithm 9.2; they remark that global convergence can be
proved for certain methods of this type. As printed, the algorithm asks for expansion factors
`φ k ≥ 1` and contraction factors `0 < θ k ≤ θ_max < 1`. The convergence theorems need one more
bound, either `φ k ≤ Φ` or `θ k ≥ η > 0`, written `γ (k + 1) ≤ Φ γ k` and `η γ k ≤ γ (k + 1)` for
all `k`; the counterexample shows that one of them is needed. This concerns the infinite run,
without the stopping test, and is a remark on the algorithm, not an error in a theorem of the book.
With a tolerance `γ_tol > 0` the algorithm stops on the run of the counterexample, since a
subsequence of the step sizes tends to `0`; but the contraction to the last step size follows a
failed poll with step size `1`, so a small final step size does not show that the gradient is
small. In the survey of [Dzahini et al.][DzahiniRinaldiRoyerZeffiro2025] both factors are
constants.

The decrease function `ρ` is only used at positive step sizes, where it has to be monotone and
positive, with `ρ t / t → 0` as `t ↓ 0`. NW's `ρ` is increasing; if this is meant strictly, then
positivity follows (`ConvexAnalysis.pos_of_strictMonoOn_of_tendsto_div`). The choice `ρ = 0`, simple
decrease, is not covered; its theory needs iterates on a lattice.

The conditions (9.21) and (9.22) on the directions are asked of the elements of `D k` with lengths
in `[βmin, βmax]`, so `D k` may contain further directions of any length, as NW allow. For a fixed
finite positive spanning set in finite dimension they hold by
`ConvexAnalysis.exists_cosineMeasureGe_of_finite`. The proof of the gradient bound and of
convergence along unsuccessful polls is the standard one, as in the survey (Lemma 2.1, Proposition
2.1, Theorem 3.1). For the step sizes, sufficient decrease makes the successful steps small from
some index on. With bounded expansion the step size after a small successful step is still small,
so the step sizes tend to `0`. With bounded contraction the step size after an unsuccessful poll
with `γ k ≥ ε` is at least `η ε`, too large for a success, so the next poll is unsuccessful as
well; this cannot go on for ever, since each of these polls multiplies the step size by at most
`θ < 1`.

Left out: convergence of the whole sequence `∇f (x k)` with complete polling (Theorem 3.2 of the
survey), complexity bounds, simple decrease on a lattice, constraints, nonsmooth functions.

Mathlib has no pattern search or other derivative-free method, and no open Mathlib PR proposes one
(searched on 2026-12-26 for pattern search, direct search, derivative-free, cosine measure).

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 9.3
  (Algorithm 9.2, (9.21)–(9.23)).
* [K. J. Dzahini, F. Rinaldi, C. W. Royer, D. Zeffiro, *Direct-search methods in the year 2025:
  theoretical guarantees and algorithmic paradigms*][DzahiniRinaldiRoyerZeffiro2025],
  Sections 2.3 and 3.1 (numbers of arXiv:2403.05322v2).
* [T. G. Kolda, R. M. Lewis, V. Torczon, *Optimization by direct search: new perspectives on some
  classical and modern methods*][KoldaLewisTorczon2003], the survey NW refer to.

## Tags

pattern search, direct search, generating set search, coordinate search, derivative-free
optimization, sufficient decrease, global convergence
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Runs -/

section Run

variable {f : H → ℝ} {ρ : ℝ → ℝ} {D : ℕ → Set H} {θ : ℝ} {x : ℕ → H} {γ : ℕ → ℝ}

/-- The poll at `x` with the directions `D` and the step size `γ` is **unsuccessful**: no point
`x + γ p`, `p ∈ D`, improves `f` by more than `ρ γ`. -/
def IsUnsuccessfulPoll (f : H → ℝ) (ρ : ℝ → ℝ) (D : Set H) (x : H) (γ : ℝ) : Prop :=
  ∀ p ∈ D, f x - ρ γ ≤ f (x + γ • p)

/-- A run of **pattern search** ([NW, Algorithm 9.2][NW] without the stopping test) for `f` with
the decrease function `ρ`, the direction sets `D k` and the bound `θ` on the contraction factors
(NW's `θ_max`), with iterates `x k` and step sizes `γ k`. In each iteration either some `p ∈ D k`
has `f (x k + γ k p) < f (x k) - ρ (γ k)`, the next iterate is such a point and the step size does
not decrease; or the poll is unsuccessful, the iterate stays, and the step size is multiplied by a
factor in `(0, θ]`. The index starts at `0`, like NW's data `x₀`, `γ₀`; the loop printed from
`k = 1` is corrected to `k = 0` in the authors' errata. As in NW, the predicate puts no upper bound
on the expansion of the step size and no positive lower bound on the contraction. -/
structure IsPatternSearchRun (f : H → ℝ) (ρ : ℝ → ℝ) (D : ℕ → Set H) (θ : ℝ) (x : ℕ → H)
    (γ : ℕ → ℝ) : Prop where
  /-- The first step size is positive. -/
  pos_zero : 0 < γ 0
  /-- Each iteration is a successful step or an unsuccessful poll. -/
  step : ∀ k, (∃ p ∈ D k, f (x k + γ k • p) < f (x k) - ρ (γ k) ∧ x (k + 1) = x k + γ k • p ∧
      γ k ≤ γ (k + 1)) ∨
    (IsUnsuccessfulPoll f ρ (D k) (x k) (γ k) ∧ x (k + 1) = x k ∧ 0 < γ (k + 1) ∧
      γ (k + 1) ≤ θ * γ k)

/-- **Runs of pattern search exist** for all data with `γ₀ > 0` and `0 < θ ≤ 1`: keep the step size
after a success and multiply it by `θ` otherwise. This run satisfies both step size rules of the
convergence theorems, `γ (k + 1) ≤ 1 * γ k` and `θ * γ k ≤ γ (k + 1)`. -/
theorem exists_isPatternSearchRun (f : H → ℝ) (ρ : ℝ → ℝ) (D : ℕ → Set H) (x₀ : H) {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ x γ, x 0 = x₀ ∧ γ 0 = γ₀ ∧ IsPatternSearchRun f ρ D θ x γ ∧
      ∀ k, γ (k + 1) ≤ γ k ∧ θ * γ k ≤ γ (k + 1) := by
  have hnext : ∀ (k : ℕ) (s : H × {t : ℝ // 0 < t}), ∃ s' : H × {t : ℝ // 0 < t},
      ((∃ p ∈ D k, f (s.1 + s.2.1 • p) < f s.1 - ρ s.2.1 ∧ s'.1 = s.1 + s.2.1 • p ∧
          s'.2.1 = s.2.1) ∨
        (IsUnsuccessfulPoll f ρ (D k) s.1 s.2.1 ∧ s'.1 = s.1 ∧ s'.2.1 = θ * s.2.1)) := by
    intro k s
    by_cases h : ∃ p ∈ D k, f (s.1 + s.2.1 • p) < f s.1 - ρ s.2.1
    · obtain ⟨p, hp, hlt⟩ := h
      exact ⟨(s.1 + s.2.1 • p, s.2), .inl ⟨p, hp, hlt, rfl, rfl⟩⟩
    · push Not at h
      exact ⟨(s.1, ⟨θ * s.2.1, mul_pos hθ s.2.2⟩), .inr ⟨h, rfl, rfl⟩⟩
  choose F hF using hnext
  let s : ℕ → H × {t : ℝ // 0 < t} := fun k ↦ Nat.rec (x₀, ⟨γ₀, hγ₀⟩) F k
  have hs : ∀ k, s (k + 1) = F k (s k) := fun k ↦ rfl
  refine ⟨fun k ↦ (s k).1, fun k ↦ (s k).2.1, rfl, rfl, ⟨hγ₀, fun k ↦ ?_⟩, fun k ↦ ?_⟩
  · rcases hF k (s k) with ⟨p, hp, hlt, h1, h2⟩ | ⟨hu, h1, h2⟩
    · exact .inl ⟨p, hp, hlt, h1, h2.ge⟩
    · exact .inr ⟨hu, h1, (s (k + 1)).2.2, h2.le⟩
  · have hpos := (s k).2.2
    have hle : θ * (s k).2.1 ≤ (s k).2.1 := mul_le_of_le_one_left hpos.le hθ1
    rcases hF k (s k) with ⟨-, -, -, -, h2⟩ | ⟨-, -, h2⟩ <;> rw [← hs] at h2 <;>
      simp only [h2]
    · exact ⟨le_rfl, hle⟩
    · exact ⟨hle, le_rfl⟩

namespace IsPatternSearchRun

variable (h : IsPatternSearchRun f ρ D θ x γ)

include h

/-- The step sizes are positive. -/
theorem pos (k : ℕ) : 0 < γ k := by
  induction k with
  | zero => exact h.pos_zero
  | succ k ih =>
    rcases h.step k with ⟨-, -, -, -, hle⟩ | ⟨-, -, hpos, -⟩
    · exact ih.trans_le hle
    · exact hpos

/-- The function values do not increase, if `ρ` is nonnegative at positive step sizes. -/
theorem antitone (hρ : ∀ t > 0, 0 ≤ ρ t) : Antitone fun k ↦ f (x k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases h.step k with ⟨p, -, hlt, hx, -⟩ | ⟨-, hx, -⟩
  · rw [hx]
    linarith [hρ _ (h.pos k)]
  · rw [hx]

/-- The successful step sizes tend to `0`: for every `ε > 0`, every poll with a large index and a
step size at least `ε` is unsuccessful. -/
private theorem eventually_lt_or_isUnsuccessfulPoll (hmono : MonotoneOn ρ (Ioi 0))
    (hρ : ∀ t > 0, 0 < ρ t) (hbdd : BddBelow (range fun k ↦ f (x k))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (γ k < ε ∧ γ k ≤ γ (k + 1)) ∨
      (IsUnsuccessfulPoll f ρ (D k) (x k) (γ k) ∧ γ (k + 1) ≤ θ * γ k) := by
  have hlim := tendsto_atTop_ciInf (h.antitone fun t ht ↦ (hρ t ht).le) hbdd
  have hdiff := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hdiff
  filter_upwards [hdiff.eventually_lt_const (hρ ε hε)] with k hk
  rcases h.step k with ⟨p, -, hlt, hx, hle⟩ | ⟨hu, -, -, hle⟩
  · refine .inl ⟨?_, hle⟩
    by_contra! hεγ
    have := hmono hε (h.pos k) hεγ
    simp only [Function.comp_apply, hx] at hk
    linarith
  · exact .inr ⟨hu, hle⟩

/-- If from some index on every poll is unsuccessful, the step sizes become arbitrarily small. -/
private theorem exists_lt_of_forall_ge (hθ : θ < 1) {N : ℕ}
    (hN : ∀ k ≥ N, γ (k + 1) ≤ θ * γ k) {ε : ℝ} (hε : 0 < ε) : ∃ k ≥ N, γ k < ε := by
  have hθ0 : 0 ≤ θ := by
    have h1 := (h.pos (N + 1)).trans_le (hN N le_rfl)
    exact (pos_of_mul_pos_left h1 (h.pos N).le).le
  have hle : ∀ m, γ (N + m) ≤ θ ^ m * γ N := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc γ (N + (m + 1)) ≤ θ * γ (N + m) := hN (N + m) (by omega)
        _ ≤ θ * (θ ^ m * γ N) := by gcongr
        _ = θ ^ (m + 1) * γ N := by ring
  have hlim : Tendsto (fun m : ℕ ↦ θ ^ m * γ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ).mul_const (γ N)
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨N + m, by omega, (hle m).trans_lt hm⟩

/-- **Infinitely many polls are unsuccessful**, if `ρ` is monotone and positive on `(0, ∞)` and the
function values are bounded below along the iterates. No bound on the contraction factors is
needed. -/
theorem frequently_isUnsuccessfulPoll (hmono : MonotoneOn ρ (Ioi 0)) (hρ : ∀ t > 0, 0 < ρ t)
    (hbdd : BddBelow (range fun k ↦ f (x k))) :
    ∃ᶠ k in atTop, IsUnsuccessfulPoll f ρ (D k) (x k) (γ k) := by
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hge : ∀ k ≥ N, γ N ≤ γ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rcases h.step k with ⟨-, -, -, -, hle⟩ | ⟨hu, -⟩
      · exact ih.trans hle
      · exact absurd hu (hN k hk)
  obtain ⟨k, hk, hkN⟩ := ((h.eventually_lt_or_isUnsuccessfulPoll hmono hρ hbdd
    (h.pos N)).and (eventually_ge_atTop N)).exists
  rcases hk with ⟨hlt, -⟩ | ⟨hu, -⟩
  · exact hlt.not_ge (hge k hkN)
  · exact hN k hkN hu

/-- **The step sizes tend to `0`** if the expansion factors are bounded, `γ (k + 1) ≤ Φ γ k`: for
contraction factors at most `θ < 1`, `ρ` monotone and positive on `(0, ∞)` and function values
bounded below. The contraction factors may be arbitrarily small. For a fixed expansion factor see
[Dzahini–Rinaldi–Royer–Zeffiro, Lemma 3.1][DzahiniRinaldiRoyerZeffiro2025]. -/
theorem tendsto_stepSize (hθ : θ < 1) (hmono : MonotoneOn ρ (Ioi 0)) (hρ : ∀ t > 0, 0 < ρ t)
    (hbdd : BddBelow (range fun k ↦ f (x k))) {Φ : ℝ} (hΦ : ∀ k, γ (k + 1) ≤ Φ * γ k) :
    Tendsto γ atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun k ↦ ha.trans (h.pos k), fun ε hε ↦ ?_⟩
  set Ψ := max Φ 1
  have hΨ : 0 < Ψ := lt_max_of_lt_right one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h.eventually_lt_or_isUnsuccessfulPoll hmono hρ hbdd (div_pos hε hΨ))
  have hle : ε / Ψ ≤ ε := div_le_self hε.le (le_max_right _ _)
  obtain ⟨m, hmN, hm⟩ : ∃ m ≥ N, γ m < ε := by
    by_contra! hc
    obtain ⟨k, hk, hlt⟩ := h.exists_lt_of_forall_ge hθ (N := N) (fun k hk ↦ by
      rcases hN k hk with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact absurd (h1.trans_le hle) (hc k hk).not_gt
      · exact h1) hε
    exact hlt.not_ge (hc k hk)
  refine eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact hm
  | succ k hk ih =>
    rcases hN k (hmN.trans hk) with ⟨h1, -⟩ | ⟨-, h1⟩
    · calc γ (k + 1) ≤ Φ * γ k := hΦ k
        _ ≤ Ψ * γ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (h.pos k).le
        _ < Ψ * (ε / Ψ) := by gcongr
        _ = ε := by field_simp
    · exact (h1.trans (mul_le_of_le_one_left (h.pos k).le hθ.le)).trans_lt ih

/-- **Unsuccessful polls with arbitrarily small step sizes** occur infinitely often if the expansion
factors are bounded above (`γ (k + 1) ≤ Φ γ k` for all `k`) or the contraction factors are bounded
below (`η γ k ≤ γ (k + 1)` for all `k`, with some `η > 0`); one of the two is enough. Further
hypotheses: contraction factors at most `θ < 1`, `ρ` monotone and positive on `(0, ∞)`, function
values bounded below. With neither bound the statement fails
(`ConvexAnalysis.exists_isPatternSearchRun_quarter_le`). -/
theorem frequently_isUnsuccessfulPoll_and_lt (hθ : θ < 1) (hmono : MonotoneOn ρ (Ioi 0))
    (hρ : ∀ t > 0, 0 < ρ t) (hbdd : BddBelow (range fun k ↦ f (x k)))
    (hrule : (∃ Φ, ∀ k, γ (k + 1) ≤ Φ * γ k) ∨ ∃ η > 0, ∀ k, η * γ k ≤ γ (k + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, IsUnsuccessfulPoll f ρ (D k) (x k) (γ k) ∧ γ k < ε := by
  rcases hrule with ⟨Φ, hΦ⟩ | ⟨η, hη, hηγ⟩
  · exact (h.frequently_isUnsuccessfulPoll hmono hρ hbdd).and_eventually
      ((h.tendsto_stepSize hθ hmono hρ hbdd hΦ).eventually_lt_const hε)
  refine frequently_atTop.2 fun N₀ ↦ ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (h.eventually_lt_or_isUnsuccessfulPoll hmono hρ hbdd (mul_pos hη hε))
  obtain ⟨m, hm, hum⟩ := frequently_atTop.1 (h.frequently_isUnsuccessfulPoll hmono hρ hbdd)
    (max N₀ N₁)
  by_contra! hc
  -- all polls from `m` on are unsuccessful, so the step sizes tend to `0`
  have hall : ∀ k ≥ m, IsUnsuccessfulPoll f ρ (D k) (x k) (γ k) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact hum
    | succ k hk ih =>
      rcases hN₁ (k + 1) (by omega) with ⟨h1, -⟩ | ⟨h1, -⟩
      · have h2 := (hηγ k).trans_lt h1
        exact absurd (lt_of_mul_lt_mul_left h2 hη.le) (hc k (by omega) ih).not_gt
      · exact h1
  by_cases hθ' : ∀ k ≥ m, γ (k + 1) ≤ θ * γ k
  · obtain ⟨k, hk, hlt⟩ := h.exists_lt_of_forall_ge hθ hθ' hε
    exact hlt.not_ge (hc k (by omega) (hall k hk))
  · push Not at hθ'
    obtain ⟨k, hk, hlt⟩ := hθ'
    rcases h.step k with ⟨p, hp, hlt', -⟩ | ⟨-, -, -, hle⟩
    · exact hlt'.not_ge (hall k hk p hp)
    · exact hlt.not_ge hle

end IsPatternSearchRun

end Run

/-- A decrease function as in [NW, Algorithm 9.2][NW], strictly increasing with `ρ t / t → 0` as
`t ↓ 0`, is positive on `(0, ∞)`. The convergence theorems ask for a monotone `ρ` that is positive
on `(0, ∞)`, which is weaker than strict monotonicity. -/
theorem pos_of_strictMonoOn_of_tendsto_div {ρ : ℝ → ℝ} (hmono : StrictMonoOn ρ (Ioi 0))
    (hρ : Tendsto (fun t ↦ ρ t / t) (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) : 0 < ρ t := by
  have h0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    have h1 := hρ.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_mul_cancel₀ _ (ne_of_gt hs)
  have hhalf : 0 ≤ ρ (t / 2) := by
    refine le_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with s hs
    exact (hmono hs.1 (half_pos ht) hs.2).le
  exact hhalf.trans_lt (hmono (half_pos ht) ht (half_lt_self ht))

/-! ### The gradient after an unsuccessful poll -/

section Gradient

/-- If `-⟪g, p⟫ ≤ c + e ‖p‖` for the directions `p` of length at least `βmin` in a set of cosine
measure at least `δ`, then `‖g‖ ≤ (c / βmin + e) / δ`. -/
private theorem norm_le_div_of_cosineMeasureGe {s : Set H} {δ βmin c e : ℝ} {g : H} (hδ : 0 < δ)
    (hβ : 0 < βmin) (hs : CosineMeasureGe s δ) (hlen : ∀ p ∈ s, βmin ≤ ‖p‖) (hc : 0 ≤ c)
    (he : 0 ≤ e) (h : ∀ p ∈ s, -⟪g, p⟫_ℝ ≤ c + e * ‖p‖) : ‖g‖ ≤ (c / βmin + e) / δ := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [norm_zero]
    positivity
  obtain ⟨p, hp, hp0, hle⟩ := hs (-g) (neg_ne_zero.2 hg)
  have hpn := norm_pos_iff.2 hp0
  rw [inner_neg_left, norm_neg] at hle
  have h1 : ‖g‖ * δ * ‖p‖ ≤ (c / ‖p‖ + e) * ‖p‖ := by
    rw [add_mul, div_mul_cancel₀ _ hpn.ne']
    linarith [h p hp]
  rw [le_div_iff₀ hδ]
  refine (le_of_mul_le_mul_right h1 hpn).trans ?_
  gcongr
  exact hlen p hp

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {ρ : ℝ → ℝ} {D : Set H} {x : H}
  {γ δ βmin βmax : ℝ}

/-- **The gradient after an unsuccessful poll** ([Dzahini–Rinaldi–Royer–Zeffiro, Proposition
2.1][DzahiniRinaldiRoyerZeffiro2025]): if no `x + γ p`, `p ∈ D`, improves `f` by more than `ρ γ`,
the directions `p ∈ D` with `βmin ≤ ‖p‖ ≤ βmax` have cosine measure at least `δ > 0`, and the
gradient `f'` is `L`-Lipschitz on the closed ball around `x` with radius `γ βmax`, then
`‖f' x‖ ≤ (ρ γ / (γ βmin) + L γ βmax / 2) / δ`, for `γ > 0`, `ρ γ ≥ 0` and `0 < βmin ≤ βmax`. The
set `D` may contain further directions of any length. -/
theorem IsUnsuccessfulPoll.norm_gradient_le {L : ℝ} (hu : IsUnsuccessfulPoll f ρ D x γ)
    (hγ : 0 < γ) (hργ : 0 ≤ ρ γ) (hδ : 0 < δ) (hβ : 0 < βmin) (hβ' : βmin ≤ βmax) (hL0 : 0 ≤ L)
    (hD : CosineMeasureGe {p ∈ D | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ)
    (hf' : ∀ y ∈ Metric.closedBall x (γ * βmax),
      HasGradientWithinAt f (f' y) (Metric.closedBall x (γ * βmax)) y)
    (hL : ∀ y ∈ Metric.closedBall x (γ * βmax), ∀ z ∈ Metric.closedBall x (γ * βmax),
      ‖f' y - f' z‖ ≤ L * ‖y - z‖) :
    ‖f' x‖ ≤ (ρ γ / (γ * βmin) + L * γ * βmax / 2) / δ := by
  have hβ0 : 0 < βmax := hβ.trans_le hβ'
  rw [← div_div]
  refine norm_le_div_of_cosineMeasureGe hδ hβ hD (fun p hp ↦ hp.2.1) (by positivity)
    (by positivity) fun p hp ↦ ?_
  have hmem : x + γ • p ∈ Metric.closedBall x (γ * βmax) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hγ.le]
    exact mul_le_mul_of_nonneg_left hp.2.2 hγ.le
  have hx := Metric.mem_closedBall_self (x := x) (by positivity : 0 ≤ γ * βmax)
  have h1 := Convex.descent_lemma (convex_closedBall x _) hf' (fun z hz ↦ hL z hz x hx) hx hmem
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le] at h1
  have h2 := hu p hp.1
  have h3 : -⟪f' x, p⟫_ℝ * γ ≤ (ρ γ / γ + L * γ * ‖p‖ ^ 2 / 2) * γ := by
    rw [add_mul, div_mul_cancel₀ _ hγ.ne']
    linarith
  refine (le_of_mul_le_mul_right h3 hγ).trans ?_
  have h4 : L * γ * ‖p‖ * ‖p‖ ≤ L * γ * βmax * ‖p‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.2.2 (by positivity)) (norm_nonneg p)
  linarith

/-- **The gradient after an unsuccessful poll, for a continuous gradient**: as
`ConvexAnalysis.IsUnsuccessfulPoll.norm_gradient_le`, with a bound `‖f' y - f' x‖ ≤ ω` on the closed
ball around `x` with radius `γ βmax` in place of a Lipschitz constant:
`‖f' x‖ ≤ (ρ γ / (γ βmin) + ω) / δ`. -/
theorem IsUnsuccessfulPoll.norm_gradient_le_of_norm_sub_le {ω : ℝ}
    (hu : IsUnsuccessfulPoll f ρ D x γ) (hγ : 0 < γ) (hργ : 0 ≤ ρ γ) (hδ : 0 < δ) (hβ : 0 < βmin)
    (hω : 0 ≤ ω) (hD : CosineMeasureGe {p ∈ D | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ)
    (hf' : ∀ y ∈ Metric.closedBall x (γ * βmax),
      HasGradientWithinAt f (f' y) (Metric.closedBall x (γ * βmax)) y)
    (hmod : ∀ y ∈ Metric.closedBall x (γ * βmax), ‖f' y - f' x‖ ≤ ω) :
    ‖f' x‖ ≤ (ρ γ / (γ * βmin) + ω) / δ := by
  rw [← div_div]
  refine norm_le_div_of_cosineMeasureGe hδ hβ hD (fun p hp ↦ hp.2.1) (by positivity) hω
    fun p hp ↦ ?_
  have hmem : x + γ • p ∈ Metric.closedBall x (γ * βmax) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hγ.le]
    exact mul_le_mul_of_nonneg_left hp.2.2 hγ.le
  have hr : 0 ≤ γ * βmax := mul_nonneg hγ.le ((norm_nonneg p).trans hp.2.2)
  have h1 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := InnerProductSpace.toDual ℝ H (f' x)) (C := ω)
    (fun y hy ↦ (hf' y hy).hasFDerivWithinAt)
    (fun y hy ↦ by rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hmod y hy)
    (convex_closedBall x (γ * βmax)) (Metric.mem_closedBall_self hr) hmem
  rw [add_sub_cancel_left, InnerProductSpace.toDual_apply_apply, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hγ.le] at h1
  have h2 := hu p hp.1
  have h3 : -⟪f' x, p⟫_ℝ * γ ≤ (ρ γ / γ + ω * ‖p‖) * γ := by
    rw [add_mul, div_mul_cancel₀ _ hγ.ne']
    linarith [(Real.le_norm_self _).trans h1]
  exact le_of_mul_le_mul_right h3 hγ

end Gradient

/-! ### Global convergence -/

section Convergence

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {ρ : ℝ → ℝ} {D : ℕ → Set H} {x : ℕ → H}
  {γ : ℕ → ℝ} {θ δ βmin βmax : ℝ}

/-- For a gradient that is uniformly continuous at the iterates, unsuccessful polls with small step
sizes have small gradients. -/
private theorem exists_forall_norm_gradient_lt (hf' : ∀ y, HasGradientAt f (f' y) y)
    (huc : ∀ ε > 0, ∃ r > 0, ∀ k y, ‖y - x k‖ ≤ r → ‖f' y - f' (x k)‖ ≤ ε)
    (hρ : ∀ t > 0, 0 ≤ ρ t) (hρ0 : Tendsto (fun t ↦ ρ t / t) (𝓝[>] 0) (𝓝 0)) (hδ : 0 < δ)
    (hβ : 0 < βmin) (hD : ∀ k, CosineMeasureGe {p ∈ D k | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ k, 0 < γ k → γ k < r → IsUnsuccessfulPoll f ρ (D k) (x k) (γ k) →
      ‖f' (x k)‖ < ε := by
  obtain ⟨r, hr, hrε⟩ := huc (δ * ε / 3) (by positivity)
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ t / t < βmin * (δ * ε / 3) :=
    hρ0.eventually_lt_const (by positivity)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * βmax < r := by
    have : Continuous fun t : ℝ ↦ t * βmax := by fun_prop
    exact ((this.tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds).eventually_lt_const hr
  obtain ⟨s, hs, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and h2)
  refine ⟨s, hs, fun k hk hks hu ↦ ?_⟩
  obtain ⟨h3, h4⟩ := hsub ⟨hk, hks⟩
  refine (hu.norm_gradient_le_of_norm_sub_le hk (hρ _ hk) hδ hβ (ω := δ * ε / 3) (by positivity)
    (hD k) (fun y _ ↦ hasGradientWithinAt_iff_hasFDerivWithinAt.2
      (hasGradientAt_iff_hasFDerivAt.1 (hf' y)).hasFDerivWithinAt) fun y hy ↦
      hrε k y ((mem_closedBall_iff_norm.1 hy).trans h4.le)).trans_lt ?_
  rw [div_lt_iff₀ hδ, ← div_div]
  have h5 : ρ (γ k) / γ k / βmin < δ * ε / 3 := by
    rw [div_lt_iff₀ hβ]
    linarith
  have : 0 < δ * ε := by positivity
  linarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A uniformly continuous map is uniformly continuous at the iterates. -/
private theorem exists_forall_norm_sub_le_of_uniformContinuous (huc : UniformContinuous f') :
    ∀ ε > 0, ∃ r > 0, ∀ k y, ‖y - x k‖ ≤ r → ‖f' y - f' (x k)‖ ≤ ε := fun ε hε ↦ by
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  refine ⟨r / 2, half_pos hr, fun k y hy ↦ ?_⟩
  rw [← dist_eq_norm] at hy ⊢
  exact (h (hy.trans_lt (half_lt_self hr))).le

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A continuous map is uniformly continuous at the iterates if these lie in a compact set. -/
private theorem exists_forall_norm_sub_le_of_isCompact {K : Set H} (hK : IsCompact K)
    (hxK : ∀ k, x k ∈ K) (hc : Continuous f') :
    ∀ ε > 0, ∃ r > 0, ∀ k y, ‖y - x k‖ ≤ r → ‖f' y - f' (x k)‖ ≤ ε := fun ε hε ↦ by
  obtain ⟨r, hr, h⟩ := Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt f'
    (fun a _ ↦ hc.continuousAt) (Metric.dist_mem_uniformity hε))
  refine ⟨r / 2, half_pos hr, fun k y hy ↦ ?_⟩
  have h1 : dist (x k) y < r := by
    rw [dist_comm, dist_eq_norm]
    exact hy.trans_lt (half_lt_self hr)
  have h2 : dist (f' (x k)) (f' y) < ε := h h1 (hxK k)
  rw [dist_comm, dist_eq_norm] at h2
  exact h2.le

namespace IsPatternSearchRun

/-- **The gradients at the unsuccessful polls tend to `0`** if the expansion factors are bounded:
for a run of pattern search with `γ (k + 1) ≤ Φ γ k`, contraction factors at most `θ < 1`, a
decrease function `ρ` that is monotone and positive on `(0, ∞)` with `ρ t / t → 0` as `t ↓ 0`,
function values bounded below along the iterates, a uniformly continuous gradient, and directions
in `D k` with lengths in `[βmin, βmax]`, `βmin > 0`, and cosine measure at least `δ > 0`,
independent of `k`. In every real Hilbert space. The analogue of
[Dzahini–Rinaldi–Royer–Zeffiro, Theorem 3.1][DzahiniRinaldiRoyerZeffiro2025]. -/
theorem tendsto_gradient_of_isUnsuccessfulPoll (h : IsPatternSearchRun f ρ D θ x γ) (hθ : θ < 1)
    (hmono : MonotoneOn ρ (Ioi 0)) (hρ : ∀ t > 0, 0 < ρ t)
    (hρ0 : Tendsto (fun t ↦ ρ t / t) (𝓝[>] 0) (𝓝 0)) (hbdd : BddBelow (range fun k ↦ f (x k)))
    {Φ : ℝ} (hΦ : ∀ k, γ (k + 1) ≤ Φ * γ k) (hf' : ∀ y, HasGradientAt f (f' y) y)
    (huc : UniformContinuous f') (hδ : 0 < δ) (hβ : 0 < βmin)
    (hD : ∀ k, CosineMeasureGe {p ∈ D k | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ) :
    Tendsto (fun k ↦ f' (x k)) (atTop ⊓ 𝓟 {k | IsUnsuccessfulPoll f ρ (D k) (x k) (γ k)})
      (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, hrε⟩ := exists_forall_norm_gradient_lt (D := D) (γ := γ) hf'
    (exists_forall_norm_sub_le_of_uniformContinuous (x := x) huc) (fun t ht ↦ (hρ t ht).le) hρ0 hδ
    hβ hD hε
  rw [eventually_inf_principal]
  filter_upwards [(h.tendsto_stepSize hθ hmono hρ hbdd hΦ).eventually_lt_const hr] with k hk hu
  rw [dist_zero_right]
  exact hrε k (h.pos k) hk hu

/-- **Global convergence of pattern search**: `liminf ‖∇f (x k)‖ = 0`, that is, for every `ε > 0`
infinitely many iterates have `‖f' (x k)‖ < ε`. Hypotheses: contraction factors at most `θ < 1`;
expansion factors bounded above or contraction factors bounded below by a positive constant
(`hrule`); a decrease function `ρ` that is monotone and positive on `(0, ∞)` with `ρ t / t → 0` as
`t ↓ 0`; function values bounded below along the iterates; a uniformly continuous gradient (for
example a Lipschitz one, `LipschitzWith.uniformContinuous`); and for all `k` directions in `D k`
with lengths in `[βmin, βmax]`, `βmin > 0`, and cosine measure at least `δ > 0` (conditions (9.21),
(9.22) of [NW, Section 9.3][NW], which `D k` may violate in further directions). In every real
Hilbert space. NW state no convergence theorem; without `hrule` the conclusion fails
(`ConvexAnalysis.exists_isPatternSearchRun_quarter_le`). -/
theorem frequently_norm_gradient_lt (h : IsPatternSearchRun f ρ D θ x γ) (hθ : θ < 1)
    (hmono : MonotoneOn ρ (Ioi 0)) (hρ : ∀ t > 0, 0 < ρ t)
    (hρ0 : Tendsto (fun t ↦ ρ t / t) (𝓝[>] 0) (𝓝 0)) (hbdd : BddBelow (range fun k ↦ f (x k)))
    (hrule : (∃ Φ, ∀ k, γ (k + 1) ≤ Φ * γ k) ∨ ∃ η > 0, ∀ k, η * γ k ≤ γ (k + 1))
    (hf' : ∀ y, HasGradientAt f (f' y) y) (huc : UniformContinuous f') (hδ : 0 < δ)
    (hβ : 0 < βmin) (hD : ∀ k, CosineMeasureGe {p ∈ D k | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ)
    {ε : ℝ} (hε : 0 < ε) : ∃ᶠ k in atTop, ‖f' (x k)‖ < ε := by
  obtain ⟨r, hr, hrε⟩ := exists_forall_norm_gradient_lt (D := D) (γ := γ) hf'
    (exists_forall_norm_sub_le_of_uniformContinuous (x := x) huc) (fun t ht ↦ (hρ t ht).le) hρ0 hδ
    hβ hD hε
  exact (h.frequently_isUnsuccessfulPoll_and_lt hθ hmono hρ hbdd hrule hr).mono
    fun k hk ↦ hrε k (h.pos k) hk.2 hk.1

/-- **Pattern search has a stationary accumulation point** if the level set
`{y | f y ≤ f (x 0)}` is compact. The gradient only needs to be continuous, and boundedness below
follows; the other hypotheses are those of
`ConvexAnalysis.IsPatternSearchRun.frequently_norm_gradient_lt`. -/
theorem exists_mapClusterPt_gradient_eq_zero (h : IsPatternSearchRun f ρ D θ x γ) (hθ : θ < 1)
    (hmono : MonotoneOn ρ (Ioi 0)) (hρ : ∀ t > 0, 0 < ρ t)
    (hρ0 : Tendsto (fun t ↦ ρ t / t) (𝓝[>] 0) (𝓝 0))
    (hrule : (∃ Φ, ∀ k, γ (k + 1) ≤ Φ * γ k) ∨ ∃ η > 0, ∀ k, η * γ k ≤ γ (k + 1))
    (hf' : ∀ y, HasGradientAt f (f' y) y) (hc : Continuous f')
    (hK : IsCompact {y | f y ≤ f (x 0)}) (hδ : 0 < δ) (hβ : 0 < βmin)
    (hD : ∀ k, CosineMeasureGe {p ∈ D k | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ) :
    ∃ z, MapClusterPt z atTop x ∧ f' z = 0 := by
  have hanti := h.antitone fun t ht ↦ (hρ t ht).le
  have hxK : ∀ k, x k ∈ {y | f y ≤ f (x 0)} := fun k ↦ hanti (Nat.zero_le k)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hf' y)).continuousAt
  have hbdd : BddBelow (range fun k ↦ f (x k)) :=
    (hK.image hfc).bddBelow.mono (range_subset_iff.2 fun k ↦ mem_image_of_mem f (hxK k))
  -- the filter of the indices with small gradients
  set F : Filter ℕ := atTop ⊓ comap (fun k ↦ ‖f' (x k)‖) (𝓝 0)
  have hF : F.NeBot := by
    refine (atTop_basis.inf ((nhds_basis_Ioo_pos (0 : ℝ)).comap _)).neBot_iff.2 ?_
    rintro ⟨N, ε⟩ ⟨-, hε⟩
    obtain ⟨r, hr, hrε⟩ := exists_forall_norm_gradient_lt (D := D) (γ := γ) hf'
      (exists_forall_norm_sub_le_of_isCompact hK hxK hc) (fun t ht ↦ (hρ t ht).le) hρ0 hδ hβ hD hε
    obtain ⟨k, hk, hu, hlt⟩ := frequently_atTop.1
      (h.frequently_isUnsuccessfulPoll_and_lt hθ hmono hρ hbdd hrule hr) N
    refine ⟨k, hk, ?_, ?_⟩
    · simp only at hε ⊢
      linarith [norm_nonneg (f' (x k))]
    · simpa using hrε k (h.pos k) hlt hu
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt (f := F) (u := x)
    (tendsto_principal.2 (.of_forall hxK))
  refine ⟨z, hz.mono inf_le_left, norm_eq_zero.1 ?_⟩
  have h1 : MapClusterPt ‖f' z‖ F fun k ↦ ‖f' (x k)‖ :=
    hz.continuousAt_comp (f := fun y ↦ ‖f' y‖) hc.norm.continuousAt
  have h2 : Tendsto (fun k ↦ ‖f' (x k)‖) F (𝓝 0) := tendsto_comap.mono_left inf_le_right
  exact (eq_of_nhds_neBot (h1.neBot.mono (inf_le_inf_left _ h2)))

/-- **Pattern search on a convex function**: if `f` is convex with a continuous gradient and the
level set `{y | f y ≤ f (x 0)}` is compact, then `f` has a minimizer `z` and `f (x k) → f z`, under
the hypotheses of `ConvexAnalysis.IsPatternSearchRun.exists_mapClusterPt_gradient_eq_zero` on the
run. -/
theorem exists_isMinOn_tendsto (h : IsPatternSearchRun f ρ D θ x γ) (hθ : θ < 1)
    (hmono : MonotoneOn ρ (Ioi 0)) (hρ : ∀ t > 0, 0 < ρ t)
    (hρ0 : Tendsto (fun t ↦ ρ t / t) (𝓝[>] 0) (𝓝 0))
    (hrule : (∃ Φ, ∀ k, γ (k + 1) ≤ Φ * γ k) ∨ ∃ η > 0, ∀ k, η * γ k ≤ γ (k + 1))
    (hf : ConvexOn ℝ univ f) (hf' : ∀ y, HasGradientAt f (f' y) y) (hc : Continuous f')
    (hK : IsCompact {y | f y ≤ f (x 0)}) (hδ : 0 < δ) (hβ : 0 < βmin)
    (hD : ∀ k, CosineMeasureGe {p ∈ D k | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ) :
    ∃ z, IsMinOn f univ z ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hz0⟩ := h.exists_mapClusterPt_gradient_eq_zero hθ hmono hρ hρ0 hrule hf' hc hK hδ
    hβ hD
  have hmin : ∀ y, f z ≤ f y := fun y ↦ by
    have := ConvexOn.add_hasGradientAt_le hf (mem_univ z) (mem_univ y) (hf' z)
    simpa [hz0] using this
  refine ⟨z, fun y _ ↦ hmin y, ?_⟩
  have hlim := tendsto_atTop_ciInf (h.antitone fun t ht ↦ (hρ t ht).le)
    ⟨f z, forall_mem_range.2 fun k ↦ hmin (x k)⟩
  have h1 : MapClusterPt (f z) atTop fun k ↦ f (x k) :=
    hz.continuousAt_comp (f := f) (hasGradientAt_iff_hasFDerivAt.1 (hf' z)).continuousAt
  rwa [← eq_of_nhds_neBot (h1.neBot.mono (inf_le_inf_left _ hlim))] at hlim

end IsPatternSearchRun

/-! ### Coordinate search -/

section CoordinateSearch

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H)

omit [CompleteSpace H] in
/-- The conditions on the directions for sets `D k` that contain all coordinate directions. -/
private theorem cosineMeasureGe_of_coordinateDirections_subset [Nonempty ι] {s : Set H}
    (hs : coordinateDirections b ⊆ s) :
    CosineMeasureGe {p ∈ s | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 1} (1 / √(Fintype.card ι)) :=
  ((cosineMeasureGe_coordinateDirections_iff b).2 le_rfl).mono (fun _ hp ↦
    ⟨hs hp, (norm_eq_one_of_mem_coordinateDirections b hp).ge,
      (norm_eq_one_of_mem_coordinateDirections b hp).le⟩) le_rfl

/-- **The gradient after an unsuccessful poll of all `2 n` coordinate directions**: for a gradient
that is `L`-Lipschitz on the closed ball around `x` with radius `γ > 0`, and `ρ γ ≥ 0`,
`‖f' x‖ ≤ √n (ρ γ / γ + L γ / 2)`. -/
theorem IsUnsuccessfulPoll.norm_gradient_le_of_coordinateDirections {s : Set H} {x : H} {γ L : ℝ}
    (hu : IsUnsuccessfulPoll f ρ s x γ) (hs : coordinateDirections b ⊆ s) (hγ : 0 < γ)
    (hργ : 0 ≤ ρ γ) (hf' : ∀ y ∈ Metric.closedBall x γ,
      HasGradientWithinAt f (f' y) (Metric.closedBall x γ) y)
    (hL : ∀ y ∈ Metric.closedBall x γ, ∀ z ∈ Metric.closedBall x γ,
      ‖f' y - f' z‖ ≤ L * ‖y - z‖) :
    ‖f' x‖ ≤ √(Fintype.card ι) * (ρ γ / γ + L * γ / 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : ‖f' x‖ ^ 2 = 0 := by simpa using (b.sum_sq_inner_left (f' x)).symm
    rw [pow_eq_zero_iff two_ne_zero] at this
    simp [this]
  have hL0 : 0 ≤ L := by
    obtain ⟨i⟩ := hι
    have h1 := (norm_nonneg _).trans (hL (x + γ • b i) (by simp [norm_smul, abs_of_pos hγ]) x
      (Metric.mem_closedBall_self hγ.le))
    rw [add_sub_cancel_left, norm_smul, b.norm_eq_one, mul_one, Real.norm_of_nonneg hγ.le] at h1
    exact nonneg_of_mul_nonneg_left h1 hγ
  have hn : (0 : ℝ) < √(Fintype.card ι) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  have h1 := hu.norm_gradient_le hγ hργ (one_div_pos.2 hn) one_pos le_rfl hL0
    (cosineMeasureGe_of_coordinateDirections_subset b hs) (by simpa using hf') (by simpa using hL)
  rw [mul_one, mul_one, div_div_eq_mul_div, div_one] at h1
  linarith

/-- **Coordinate search with all `2 n` directions** `±eᵢ` has a stationary accumulation point: for a
run of pattern search with `D k ⊇ {±eᵢ}` for all `k` (for example `D k = {±eᵢ}`), a continuous
gradient and a compact level set `{y | f y ≤ f (x 0)}`, under the hypotheses of
`ConvexAnalysis.IsPatternSearchRun.frequently_norm_gradient_lt` on `θ`, `ρ` and the step size
rules. This is not the cyclic coordinate descent method, which polls one line at a time and need not
converge. -/
theorem IsPatternSearchRun.exists_mapClusterPt_of_coordinateDirections
    (h : IsPatternSearchRun f ρ D θ x γ) (hDb : ∀ k, coordinateDirections b ⊆ D k) (hθ : θ < 1)
    (hmono : MonotoneOn ρ (Ioi 0)) (hρ : ∀ t > 0, 0 < ρ t)
    (hρ0 : Tendsto (fun t ↦ ρ t / t) (𝓝[>] 0) (𝓝 0))
    (hrule : (∃ Φ, ∀ k, γ (k + 1) ≤ Φ * γ k) ∨ ∃ η > 0, ∀ k, η * γ k ≤ γ (k + 1))
    (hf' : ∀ y, HasGradientAt f (f' y) y) (hc : Continuous f')
    (hK : IsCompact {y | f y ≤ f (x 0)}) : ∃ z, MapClusterPt z atTop x ∧ f' z = 0 := by
  have := b.toBasis.finiteDimensional_of_finite
  obtain ⟨δ, βmin, βmax, hδ, hβ, -, hD, -⟩ := exists_cosineMeasureGe_of_finite
    ((finite_range b).union (finite_range fun i ↦ -b i)) (hull_coordinateDirections b)
  exact h.exists_mapClusterPt_gradient_eq_zero hθ hmono hρ hρ0 hrule hf' hc hK hδ hβ fun k ↦
    hD.mono (fun p hp ↦ ⟨hDb k hp.1, hp.2⟩) le_rfl

end CoordinateSearch

end Convergence

/-! ### The step size rules are needed -/

/-- **Pattern search without a bound on the step size factors can fail**: for `f y = y² / 2` on
`ℝ`, `ρ t = t² / 2` and the directions `±1`, there is a run in the sense of [NW, Algorithm 9.2][NW]
(without the stopping test), with contraction factors at most `1/8` and expansion factors at least
`1`, whose iterates satisfy `x k ≥ 1/4`, so that the gradients `f' (x k) = x k` stay away from `0`.
Polls with step size `1` fail, the step size is contracted to `(1/2)^(j + 3)`, one short step
succeeds, and the step size is expanded to `1` again; the steps have the sum `1/4`. All hypotheses
of `ConvexAnalysis.IsPatternSearchRun.frequently_norm_gradient_lt` except the rule on the step
sizes hold: the cosine measure of `{1, -1}` is `1`. -/
theorem exists_isPatternSearchRun_quarter_le :
    CosineMeasureGe ({1, -1} : Set ℝ) 1 ∧
    ∃ x γ : ℕ → ℝ, IsPatternSearchRun (fun y : ℝ ↦ y ^ 2 / 2) (fun t ↦ t ^ 2 / 2)
      (fun _ ↦ {1, -1}) (1 / 8) x γ ∧ ∀ k, 1 / 4 ≤ x k := by
  constructor
  · intro v _
    rcases le_total 0 v with hv | hv
    · exact ⟨1, by simp, one_ne_zero, by simp [abs_of_nonneg hv]⟩
    · exact ⟨-1, by simp, by norm_num, by simp [abs_of_nonpos hv]⟩
  refine ⟨fun k ↦ 1 / 4 + (1 / 2) ^ (k / 2 + 2),
    fun k ↦ if Even k then 1 else (1 / 2) ^ (k / 2 + 3),
    ⟨by simp, fun k ↦ ?_⟩, fun k ↦ by simp⟩
  have hle : ∀ j : ℕ, (1 / 2 : ℝ) ^ j ≤ 1 := fun j ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hpos : ∀ j : ℕ, 0 < (1 / 2 : ℝ) ^ j := fun j ↦ by positivity
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · right
    have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : 2 * j / 2 = j := by omega
    have h3 : ¬ Even (2 * j + 1) := by simp
    simp only [h1, h2, h3, even_two_mul, ite_true, ite_false, IsUnsuccessfulPoll]
    have := hle j
    have := hpos j
    refine ⟨?_, trivial, by positivity, ?_⟩
    · rintro p (rfl | rfl) <;> simp only [pow_add, smul_eq_mul] <;> nlinarith
    · rw [pow_add]
      linarith
  · left
    have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have h3 : ¬ Even (2 * j + 1) := by simp
    have h4 : Even (2 * j + 1 + 1) := by simp [Nat.even_add_one]
    simp only [h1, h2, h3, h4, ite_true, ite_false]
    have := hle j
    have := hpos j
    refine ⟨-1, by simp, ?_, ?_, hle _⟩
    · simp only [pow_add, smul_eq_mul]
      nlinarith
    · simp only [pow_add, smul_eq_mul]
      ring

end ConvexAnalysis
