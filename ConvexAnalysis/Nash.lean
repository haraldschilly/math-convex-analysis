/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Kakutani

/-!
# Nash equilibria of finite games

## Main definitions

* `ConvexAnalysis.mixedStrategies S`: the probability vectors on a finite set `S`.
* `ConvexAnalysis.expectedPayoff u σ i`: the expected payoff of player `i` in a finite game with
  payoffs `u`, when the players use the mixed strategies `σ` independently.
* `ConvexAnalysis.bestResponses u σ i`: the mixed strategies of player `i` that maximize their
  expected payoff when the others play `σ`.
* `ConvexAnalysis.IsNashEquilibrium u σ`: no player gains by deviating unilaterally from `σ`.

## Main results

* `ConvexAnalysis.exists_isNashEquilibrium`: **Nash's theorem**. Every finite game has a Nash
  equilibrium in mixed strategies, by Kakutani's theorem for the best-response correspondence.
* `ConvexAnalysis.expectedPayoff_update_eq_sum_single`: the expected payoff is linear in the
  strategy of each player.
* `ConvexAnalysis.isNashEquilibrium_iff_forall_mem_bestResponses` and
  `ConvexAnalysis.isNashEquilibrium_iff_forall_single`: `σ` is a Nash equilibrium iff every
  player plays a best response, iff no player gains by deviating to a pure strategy;
  `ConvexAnalysis.isNashEquilibrium_single_iff` for pure equilibria, and the indifference
  principle `ConvexAnalysis.IsNashEquilibrium.expectedPayoff_update_single_eq`.
* `ConvexAnalysis.exists_isFixedPt_stdSimplex`: Brouwer's theorem for `Convexity.StdSimplex`.

## Implementation notes

Mixed strategies are a set of vectors, `mixedStrategies S ⊆ S → ℝ`, so that the mixed profiles
form a compact convex subset of the finite-dimensional space `∀ i, S i → ℝ`. This is by
definition the set `stdSimplex ℝ S` of Mathlib, deprecated since 2026-08-29; its replacement,
the structure `Convexity.StdSimplex` of finitely supported weights, has the same points
(`mixedStrategies_eq_range_weights`). A pure strategy `a` is the vector `Pi.single a 1`.

Mathlib has Sion's minimax theorem (`Mathlib/Topology/Sion.lean`), and the open Mathlib PR
#39393 proposes von Neumann's minimax theorem for matrix games (`Matrix.exists_mixedNash` in
`Mathlib/GameTheory/MatrixGame.lean`), the case of two players with zero-sum payoffs; this
file does not depend on either.

## References

* J. Nash, *Equilibrium points in n-person games*, Proc. Natl. Acad. Sci. USA 36 (1950), 48–49.
-/

@[expose] public section

open Set Function

namespace ConvexAnalysis

/-! ### Mixed strategies -/

section MixedStrategies

/-- The **mixed strategies** on a finite set `S` of pure strategies: the probability vectors
`p : S → ℝ`, with `p s ≥ 0` and `∑ s, p s = 1`. -/
def mixedStrategies (S : Type*) [Fintype S] : Set (S → ℝ) :=
  {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}

variable {S : Type*} [Fintype S]

/-- The mixed strategies form a convex set. -/
theorem convex_mixedStrategies : Convex ℝ (mixedStrategies S) := by
  refine fun p hp q hq a b ha hb hab ↦ ⟨fun s ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp.1 s)) (mul_nonneg hb (hq.1 s))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

theorem isClosed_mixedStrategies : IsClosed (mixedStrategies S) := by
  have : mixedStrategies S = (⋂ s, {p | 0 ≤ p s}) ∩ {p | ∑ s, p s = 1} := by
    ext p
    simp [mixedStrategies]
  rw [this]
  exact (isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem mixedStrategies_subset_Icc : mixedStrategies S ⊆ Icc 0 1 :=
  fun _ hp ↦ ⟨hp.1, fun s ↦
    (Finset.single_le_sum (fun s _ ↦ hp.1 s) (Finset.mem_univ s)).trans_eq hp.2⟩

/-- The mixed strategies form a compact set. -/
theorem isCompact_mixedStrategies : IsCompact (mixedStrategies S) :=
  isCompact_Icc.of_isClosed_subset isClosed_mixedStrategies mixedStrategies_subset_Icc

/-- A pure strategy, as a mixed strategy. -/
theorem single_mem_mixedStrategies [DecidableEq S] (a : S) : Pi.single a 1 ∈ mixedStrategies S :=
  ⟨fun s ↦ by by_cases h : s = a <;> simp [h], by simp⟩

theorem mixedStrategies_nonempty [Nonempty S] : (mixedStrategies S).Nonempty := by
  classical
  exact ⟨_, single_mem_mixedStrategies (Classical.arbitrary S)⟩

/-- The mixed strategies are the points of Mathlib's standard simplex `Convexity.StdSimplex`. -/
theorem mixedStrategies_eq_range_weights :
    mixedStrategies S = range (fun p ↦ p.weights : Convexity.StdSimplex ℝ S → S → ℝ) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext p
  simp [mixedStrategies]

theorem mixedStrategies_nonempty_iff : (mixedStrategies S).Nonempty ↔ Nonempty S := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun _ ↦ mixedStrategies_nonempty⟩
  by_contra h
  rw [not_nonempty_iff] at h
  have := hp.2
  simp at this

/-- Brouwer's fixed point theorem for Mathlib's standard simplex `Convexity.StdSimplex ℝ S`. -/
theorem exists_isFixedPt_stdSimplex [Nonempty S]
    {f : Convexity.StdSimplex ℝ S → Convexity.StdSimplex ℝ S} (hf : Continuous f) :
    ∃ x, IsFixedPt f x := by
  have hR := (mixedStrategies_eq_range_weights (S := S)).symm
  exact exists_isFixedPt_of_homeomorph (K := range (fun p ↦ p.weights :
      Convexity.StdSimplex ℝ S → S → ℝ))
    (hR ▸ isCompact_mixedStrategies) (hR ▸ convex_mixedStrategies)
    (hR ▸ mixedStrategies_nonempty)
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ S).toHomeomorph hf

end MixedStrategies

/-! ### Finite games and Nash equilibria -/

section Nash

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]

/-- The **expected payoff** of player `i` in the finite game with payoffs `u i : (∀ j, S j) → ℝ`,
when every player `j` plays the mixed strategy `σ j`, independently of the others. -/
def expectedPayoff (u : ι → (∀ i, S i) → ℝ) (σ : ∀ i, S i → ℝ) (i : ι) : ℝ :=
  ∑ s : ∀ j, S j, (∏ j, σ j (s j)) * u i s

/-- The **best responses** of player `i` to the mixed profile `σ`: the mixed strategies of `i`
that maximize the expected payoff of `i` when the other players keep their strategies. -/
def bestResponses (u : ι → (∀ i, S i) → ℝ) (σ : ∀ i, S i → ℝ) (i : ι) : Set (S i → ℝ) :=
  {τ ∈ mixedStrategies (S i) | ∀ ρ ∈ mixedStrategies (S i),
    expectedPayoff u (update σ i ρ) i ≤ expectedPayoff u (update σ i τ) i}

/-- A mixed profile `σ` is a **Nash equilibrium** of the finite game with payoffs `u` if every
`σ i` is a mixed strategy and no player `i` can raise their expected payoff by changing their
own strategy alone. -/
def IsNashEquilibrium (u : ι → (∀ i, S i) → ℝ) (σ : ∀ i, S i → ℝ) : Prop :=
  (∀ i, σ i ∈ mixedStrategies (S i)) ∧
    ∀ i, ∀ τ ∈ mixedStrategies (S i), expectedPayoff u (update σ i τ) i ≤ expectedPayoff u σ i

theorem IsNashEquilibrium.mem_mixedStrategies {u : ι → (∀ i, S i) → ℝ} {σ : ∀ i, S i → ℝ}
    (h : IsNashEquilibrium u σ) (i : ι) : σ i ∈ mixedStrategies (S i) :=
  h.1 i

theorem IsNashEquilibrium.expectedPayoff_update_le {u : ι → (∀ i, S i) → ℝ}
    {σ : ∀ i, S i → ℝ} (h : IsNashEquilibrium u σ) (i : ι) {τ : S i → ℝ}
    (hτ : τ ∈ mixedStrategies (S i)) : expectedPayoff u (update σ i τ) i ≤ expectedPayoff u σ i :=
  h.2 i τ hτ

variable (u : ι → (∀ i, S i) → ℝ)

/-- The expected payoff is continuous in the mixed profile. -/
theorem continuous_expectedPayoff (i : ι) : Continuous fun σ ↦ expectedPayoff u σ i := by
  unfold expectedPayoff
  fun_prop

/-- The expected payoff is linear in the strategy of each single player `k`. -/
theorem expectedPayoff_update (σ : ∀ i, S i → ℝ) (i k : ι) (ρ : S k → ℝ) :
    expectedPayoff u (update σ k ρ) i =
      ∑ s : ∀ j, S j, ρ (s k) * ((∏ j ∈ Finset.univ.erase k, σ j (s j)) * u i s) := by
  unfold expectedPayoff
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), update_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The expected payoff is linear in the strategy `ρ` of each single player `k`: a combination
of the payoffs of the pure strategies `Pi.single a 1` with the weights `ρ a`. -/
theorem expectedPayoff_update_eq_sum_single [∀ i, DecidableEq (S i)] (σ : ∀ i, S i → ℝ)
    (i k : ι) (ρ : S k → ℝ) :
    expectedPayoff u (update σ k ρ) i =
      ∑ a, ρ a * expectedPayoff u (update σ k (Pi.single a 1)) i := by
  simp only [expectedPayoff_update, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Pi.single_apply, ← mul_assoc]

/-- The mixed extension agrees with the game on pure profiles. -/
theorem expectedPayoff_single [∀ i, DecidableEq (S i)] (s : ∀ j, S j) (i : ι) :
    expectedPayoff u (fun j ↦ Pi.single (s j) 1) i = u i s := by
  unfold expectedPayoff
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hts
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  · simp

/-- The best responses form a convex set, since the expected payoff is linear in the strategy of
the player. -/
theorem convex_bestResponses (σ : ∀ i, S i → ℝ) (i : ι) : Convex ℝ (bestResponses u σ i) := by
  refine fun τ hτ τ' hτ' a b ha hb hab ↦
    ⟨convex_mixedStrategies hτ.1 hτ'.1 ha hb hab, fun ρ hρ ↦ ?_⟩
  have h : expectedPayoff u (update σ i (a • τ + b • τ')) i =
      a * expectedPayoff u (update σ i τ) i + b * expectedPayoff u (update σ i τ') i := by
    simp only [expectedPayoff_update, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  calc expectedPayoff u (update σ i ρ) i
      = a * expectedPayoff u (update σ i ρ) i + b * expectedPayoff u (update σ i ρ) i := by
        rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hτ.2 ρ hρ) ha)
        (mul_le_mul_of_nonneg_left (hτ'.2 ρ hρ) hb)

/-- Every player has a best response, by compactness of the mixed strategies. -/
theorem bestResponses_nonempty (σ : ∀ i, S i → ℝ) (i : ι) [Nonempty (S i)] :
    (bestResponses u σ i).Nonempty := by
  obtain ⟨τ, hτ, hmax⟩ := isCompact_mixedStrategies.exists_isMaxOn mixedStrategies_nonempty
    ((continuous_expectedPayoff u i).comp (continuous_const.update i continuous_id)).continuousOn
  exact ⟨τ, hτ, fun ρ hρ ↦ hmax hρ⟩

/-- The graph of the best-response correspondence of player `i` is closed. -/
theorem isClosed_setOf_mem_bestResponses (i : ι) :
    IsClosed {p : (∀ i, S i → ℝ) × (S i → ℝ) | p.2 ∈ bestResponses u p.1 i} := by
  have : {p : (∀ i, S i → ℝ) × (S i → ℝ) | p.2 ∈ bestResponses u p.1 i} =
      {p | p.2 ∈ mixedStrategies (S i)} ∩ ⋂ ρ ∈ mixedStrategies (S i),
        {p | expectedPayoff u (update p.1 i ρ) i ≤ expectedPayoff u (update p.1 i p.2) i} := by
    ext p
    simp [bestResponses]
  rw [this]
  refine (isClosed_mixedStrategies.preimage continuous_snd).inter
    (isClosed_biInter fun ρ _ ↦ isClosed_le ?_ ?_)
  · exact (continuous_expectedPayoff u i).comp (continuous_fst.update i continuous_const)
  · exact (continuous_expectedPayoff u i).comp (continuous_fst.update i continuous_snd)

/-- `σ` is a Nash equilibrium iff every player plays a best response to `σ`. -/
theorem isNashEquilibrium_iff_forall_mem_bestResponses {σ : ∀ i, S i → ℝ} :
    IsNashEquilibrium u σ ↔ ∀ i, σ i ∈ bestResponses u σ i := by
  simp only [IsNashEquilibrium, bestResponses, mem_ofPred_eq, update_eq_self]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- `σ` is a Nash equilibrium iff no player gains by deviating to a pure strategy. -/
theorem isNashEquilibrium_iff_forall_single [∀ i, DecidableEq (S i)] {σ : ∀ i, S i → ℝ} :
    IsNashEquilibrium u σ ↔ (∀ i, σ i ∈ mixedStrategies (S i)) ∧
      ∀ i (a : S i), expectedPayoff u (update σ i (Pi.single a 1)) i ≤ expectedPayoff u σ i := by
  refine ⟨fun h ↦ ⟨h.1, fun i a ↦ h.2 i _ (single_mem_mixedStrategies a)⟩,
    fun h ↦ ⟨h.1, fun i τ hτ ↦ ?_⟩⟩
  rw [expectedPayoff_update_eq_sum_single]
  calc ∑ a, τ a * expectedPayoff u (update σ i (Pi.single a 1)) i
      ≤ ∑ a, τ a * expectedPayoff u σ i :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h.2 i a) (hτ.1 a)
    _ = expectedPayoff u σ i := by rw [← Finset.sum_mul, hτ.2, one_mul]

/-- **Nash's theorem**: every finite game has a Nash equilibrium in mixed strategies. -/
theorem exists_isNashEquilibrium [∀ i, Nonempty (S i)] : ∃ σ, IsNashEquilibrium u σ := by
  obtain ⟨σ, -, hσ⟩ := exists_mem_self_of_isClosed_graph
    (K := univ.pi fun i ↦ mixedStrategies (S i))
    (Φ := fun σ ↦ univ.pi fun i ↦ bestResponses u σ i)
    (isCompact_univ_pi fun _ ↦ isCompact_mixedStrategies)
    (convex_pi fun _ _ ↦ convex_mixedStrategies)
    (univ_pi_nonempty_iff.2 fun _ ↦ mixedStrategies_nonempty)
    (fun _ _ ↦ pi_mono fun i _ ↦ sep_subset _ _)
    (fun σ _ ↦ univ_pi_nonempty_iff.2 fun i ↦ bestResponses_nonempty u σ i)
    (fun σ _ ↦ convex_pi fun i _ ↦ convex_bestResponses u σ i)
    (by
      have : {p : (∀ i, S i → ℝ) × (∀ i, S i → ℝ) |
          p.1 ∈ univ.pi (fun i ↦ mixedStrategies (S i)) ∧
            p.2 ∈ univ.pi fun i ↦ bestResponses u p.1 i} =
          {p | p.1 ∈ univ.pi (fun i ↦ mixedStrategies (S i))} ∩
            ⋂ i, (fun p ↦ (p.1, p.2 i)) ⁻¹'
              {q : (∀ i, S i → ℝ) × (S i → ℝ) | q.2 ∈ bestResponses u q.1 i} := by
        ext p
        simp
      rw [this]
      exact ((isClosed_set_pi fun i _ ↦ isClosed_mixedStrategies).preimage continuous_fst).inter
        (isClosed_iInter fun i ↦ (isClosed_setOf_mem_bestResponses u i).preimage
          (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))
  exact ⟨σ, (isNashEquilibrium_iff_forall_mem_bestResponses u).2 fun i ↦ hσ i (mem_univ i)⟩

/-- The hypothesis of `exists_isNashEquilibrium` is necessary: a player without pure strategies
has no mixed strategy. -/
theorem exists_isNashEquilibrium_iff : (∃ σ, IsNashEquilibrium u σ) ↔ ∀ i, Nonempty (S i) :=
  ⟨fun ⟨_, h⟩ i ↦ mixedStrategies_nonempty_iff.1 ⟨_, h.1 i⟩,
    fun _ ↦ exists_isNashEquilibrium u⟩

/-- Nash's theorem with profiles in Mathlib's `Convexity.StdSimplex`. -/
theorem exists_isNashEquilibrium_stdSimplex [∀ i, Nonempty (S i)] :
    ∃ σ : ∀ i, Convexity.StdSimplex ℝ (S i), IsNashEquilibrium u fun i ↦ ⇑(σ i).weights := by
  obtain ⟨σ, h⟩ := exists_isNashEquilibrium u
  have hσ : ∀ i, ∃ τ : Convexity.StdSimplex ℝ (S i), ⇑τ.weights = σ i := fun i ↦ by
    have := h.1 i
    rwa [mixedStrategies_eq_range_weights] at this
  choose τ hτ using hσ
  refine ⟨τ, ?_⟩
  rwa [show (fun i ↦ ⇑(τ i).weights) = σ from funext hτ]

omit [Fintype ι] [∀ i, Fintype (S i)] in
private theorem update_fun_single [∀ i, DecidableEq (S i)] (s : ∀ j, S j) (i : ι) (a : S i) :
    update (fun j ↦ (Pi.single (s j) 1 : S j → ℝ)) i (Pi.single a 1) =
      fun j ↦ Pi.single (update s i a j) 1 :=
  funext fun j ↦ (apply_update (fun j (b : S j) ↦ (Pi.single b (1 : ℝ) : S j → ℝ)) s i a j).symm

/-- A pure profile is a Nash equilibrium iff no player gains by a pure deviation. -/
theorem isNashEquilibrium_single_iff [∀ i, DecidableEq (S i)] (s : ∀ j, S j) :
    IsNashEquilibrium u (fun j ↦ Pi.single (s j) 1) ↔
      ∀ i (a : S i), u i (update s i a) ≤ u i s := by
  rw [isNashEquilibrium_iff_forall_single]
  simp only [update_fun_single, expectedPayoff_single]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ single_mem_mixedStrategies _, h⟩⟩

/-- **Indifference principle**: at a Nash equilibrium, every pure strategy played with positive
probability is a best response. -/
theorem IsNashEquilibrium.expectedPayoff_update_single_eq [∀ i, DecidableEq (S i)]
    {σ : ∀ i, S i → ℝ} (h : IsNashEquilibrium u σ) {i : ι} {a : S i} (ha : 0 < σ i a) :
    expectedPayoff u (update σ i (Pi.single a 1)) i = expectedPayoff u σ i := by
  refine le_antisymm (h.2 i _ (single_mem_mixedStrategies a)) (not_lt.1 fun hlt ↦ ?_)
  have hsum := expectedPayoff_update_eq_sum_single u σ i i (σ i)
  rw [update_eq_self] at hsum
  have hlt' : ∑ b, σ i b * expectedPayoff u (update σ i (Pi.single b 1)) i <
      ∑ b, σ i b * expectedPayoff u σ i :=
    Finset.sum_lt_sum (fun b _ ↦ mul_le_mul_of_nonneg_left
        (h.2 i _ (single_mem_mixedStrategies b)) ((h.1 i).1 b))
      ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left hlt ha⟩
  rw [← Finset.sum_mul, (h.1 i).2, one_mul, ← hsum] at hlt'
  exact lt_irrefl _ hlt'

end Nash

end ConvexAnalysis
