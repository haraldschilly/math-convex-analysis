/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ProxActivation
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Lipschitz certificates for layered networks

A layered (feed-forward) network maps `x₀ ∈ H 0` to `x_m ∈ H m` by the layers
`x_{k+1} = R k (W k x_k + b k)`, with bounded linear weights `W k : H k →L[ℝ] H (k + 1)`, biases
`b k` and activation operators `R k`. If every `R k` is nonexpansive, the network is Lipschitz
with constant `∏ ‖W k‖`. Combettes and Pesquet [CombettesPesquet2020b] sharpen this when the
activation operators are averaged, `R k = (1 - α k) id + α k Q k` with nonexpansive `Q k`: the
network is Lipschitz with a constant `θ` that mixes the norms of compositions of consecutive
weights, weighted by the averagedness constants, and lies between `‖W_{m-1} ∘ ⋯ ∘ W_0‖` and
`∏ ‖W k‖`. Proximal activations (`ConvexAnalysis.IsProx`) are `1 / 2`-averaged.

## Main definitions

* `ConvexAnalysis.layer W b R`: one layer `x ↦ R (W x + b)`.
* `ConvexAnalysis.layeredNetwork W b R n`: the network `T_{n-1} ∘ ⋯ ∘ T_0 : H 0 → H n` of the
  layers `T_k = layer (W k) (b k) (R k)`; `ConvexAnalysis.layeredNetworkFrom W b R k j` is the
  part `T_{k+j-1} ∘ ⋯ ∘ T_k : H k → H (k + j)`, and
  `ConvexAnalysis.layeredNetworkFrom_layeredNetwork` splits the network there.
* `ConvexAnalysis.linearNetwork W n`: the composition `W (n - 1) ∘ ⋯ ∘ W 0` of the weights.
* `ConvexAnalysis.networkLipschitzBound W α n L`: the constant `θ` for the network of `n` layers
  followed by a bounded linear map `L`, by the recursion `θ (0, L) = ‖L‖` and
  `θ (n + 1, L) = (1 - α n) θ (n, L ∘ W n) + α n ‖L‖ θ (n, W n)`.
* `ConvexAnalysis.bernoulliWeight α n J` and `ConvexAnalysis.blockNormProd W n L J`: the weights
  `β_J = ∏_{j ∈ J} α j ∏_{j < n, j ∉ J} (1 - α j)` and the products of the norms of the blocks of
  `L ∘ W (n - 1) ∘ ⋯ ∘ W 0` cut after the weights `W j`, `j ∈ J`, of
  [CombettesPesquet2020b, (4.2), (4.3)][CombettesPesquet2020b].

## Main statements

* `ConvexAnalysis.norm_layeredNetwork_sub_le`: **[CombettesPesquet2020b, Theorem 4.2]
  [CombettesPesquet2020b]**, if `R k` is `α k`-averaged (`ConvexAnalysis.IsNormAveraged`) for
  `k < n` and `R n` is nonexpansive, then the network of `n + 1` layers is Lipschitz with
  constant `θ_{n+1} = networkLipschitzBound W α n (W n)`, which depends only on `α k`, `k < n`.
  The induction proves more: `L ∘ layeredNetwork W b R n` is Lipschitz with constant
  `networkLipschitzBound W α n L` for every bounded linear `L`
  (`ConvexAnalysis.norm_apply_layeredNetwork_sub_le`).
* `ConvexAnalysis.networkLipschitzBound_eq_sum`: the closed form
  [CombettesPesquet2020b, (4.4)][CombettesPesquet2020b],
  `θ (n, L) = ∑_{J ⊆ {0, …, n - 1}} β_J σ_J`.
* [CombettesPesquet2020b, Proposition 4.3 (i)–(iv)][CombettesPesquet2020b]:
  `‖L ∘ W (n - 1) ∘ ⋯ ∘ W 0‖ ≤ θ (n, L) ≤ ‖L‖ ∏ ‖W k‖`
  (`ConvexAnalysis.norm_comp_linearNetwork_le_networkLipschitzBound`,
  `ConvexAnalysis.networkLipschitzBound_le_norm_mul_prod`), with equality on the left for
  translations as activations, `α ≡ 0` (`ConvexAnalysis.networkLipschitzBound_of_forall_eq_zero`),
  and on the right for `α ≡ 1` (`ConvexAnalysis.networkLipschitzBound_of_forall_eq_one`); for
  firmly nonexpansive activations `θ (n, L) = 2⁻ⁿ ∑_J σ_J`
  (`ConvexAnalysis.networkLipschitzBound_half`).
* `ConvexAnalysis.networkLipschitzBound_mono`: [CombettesPesquet2020b, Proposition 4.5]
  [CombettesPesquet2020b], `θ` is increasing in each averagedness constant;
  `ConvexAnalysis.networkLipschitzBound_congr`: it depends only on `α k` for `k < n`.
* `ConvexAnalysis.networkLipschitzBound_lt_norm_mul_norm`,
  `ConvexAnalysis.exists_networkLipschitzBound_eq_half`: the bound is strictly smaller than
  `∏ ‖W k‖` for two layers with `α 0 < 1` and `‖W 1 ∘ W 0‖ < ‖W 1‖ ‖W 0‖`; on
  `EuclideanSpace ℝ (Fin 2)` a nilpotent weight gives half the product.
* `ConvexAnalysis.isNormAveraged_euclideanSpace`, `ConvexAnalysis.isNormAveraged_pi`:
  [CombettesPesquet2020b, Example 3.4][CombettesPesquet2020b], `α`-averaged functions on `ℝ`
  applied coordinatewise are `α`-averaged on `EuclideanSpace ℝ ι`, and on `ι → ℝ` with the
  sup norm.
* `ConvexAnalysis.norm_layeredNetwork_sub_le_of_isAveraged`,
  `ConvexAnalysis.norm_layeredNetwork_sub_le_of_isFirmlyNonexpansive`,
  `ConvexAnalysis.norm_layeredNetwork_sub_le_of_isProx`: the theorem for averaged activation
  operators in the sense of `ConvexAnalysis.IsAveraged`, for firmly nonexpansive ones (`α ≡ 1 / 2`)
  and for proximal activation operators.

## Implementation notes

The spaces form a family `H : ℕ → Type u`, numbered from `0` as in [CombettesPesquet2020b], but
the layers are numbered from `0` as well: `W k`, `b k`, `R k` and `α k` are the `W_{k+1}`,
`b_{k+1}`, `R_{k+1}` and `α_{k+1}` of [CombettesPesquet2020b]. Its `θ_m` for `m ≥ 1` layers is
`networkLipschitzBound W α (m - 1) (W (m - 1))`, and its subsets `J ⊆ {1, …, m - 1}` are the
subsets of `Finset.range (m - 1)` shifted by one.

[CombettesPesquet2020b] defines `θ_m` by the sum (4.4) and proves the theorem by an induction
whose step replaces `W_{m-1}` by `W_m ∘ W_{m-1}`. Here `θ` is defined by that recursion, for a
network followed by any bounded linear map `L : H n →L[ℝ] K`; the sum is a theorem. Averagedness
enters as `ConvexAnalysis.IsNormAveraged`, the inequality
`‖(R x - R y) - (1 - α) (x - y)‖ ≤ α ‖x - y‖` with `α ∈ [0, 1]`. For `α ∈ (0, 1]` it says that
`R = (1 - α) id + α Q` with a nonexpansive `Q`, as in [CombettesPesquet2020b]; for `α = 0` it
says that `R` is a translation `x ↦ x + c`, slightly more than the identity of
[CombettesPesquet2020b]. It needs no inner product, so the results hold in normed spaces, and for
any `α k ∈ [0, 1]` and any `L`; in inner product spaces it follows from `ConvexAnalysis.IsAveraged`
(`ConvexAnalysis.IsAveraged.isNormAveraged`).

The sharper constants of [CombettesPesquet2020b, Section 5][CombettesPesquet2020b] for separable
activation operators (a supremum over diagonal operators with entries in `[1 - 2 α, 1]`) and the
recursion [CombettesPesquet2020b, Proposition 4.3 (v)][CombettesPesquet2020b] are not formalized.

Mathlib has no averaged operators or neural networks, and no open pull request on them (searched
on 2026-12-02).

## References

The numbers of results of [CombettesPesquet2020b] are those of its arXiv version 1903.01014.

* [P. L. Combettes, J.-C. Pesquet, *Lipschitz certificates for layered network structures driven
  by averaged activation operators*][CombettesPesquet2020b], SIAM J. Math. Data Sci. 2 (2020),
  Sections 1, 3 and 4; arXiv:1903.01014.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Section 4.5.

## Tags

neural network, Lipschitz constant, averaged operator, activation operator, robustness
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

universe u

section Layer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- One **layer** `x ↦ R (W x + b)` of a network, with weight `W`, bias `b` and activation
operator `R` [CombettesPesquet2020b, (1.3)][CombettesPesquet2020b]. -/
def layer (W : E →L[ℝ] F) (b : F) (R : F → F) (x : E) : F :=
  R (W x + b)

/-- The unfolding of `ConvexAnalysis.layer`. -/
theorem layer_apply (W : E →L[ℝ] F) (b : F) (R : F → F) (x : E) :
    layer W b R x = R (W x + b) :=
  rfl

/-- A layer with a nonexpansive activation operator is `‖W‖`-Lipschitz. -/
theorem norm_layer_sub_le {W : E →L[ℝ] F} {b : F} {R : F → F} (hR : LipschitzWith 1 R)
    (x y : E) : ‖layer W b R x - layer W b R y‖ ≤ ‖W‖ * ‖x - y‖ := by
  have h := hR.dist_le_mul (W x + b) (W y + b)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
    ← map_sub] at h
  exact h.trans (W.le_opNorm _)

/-- A layer with a nonexpansive activation operator is `‖W‖`-Lipschitz. -/
theorem lipschitzWith_layer {W : E →L[ℝ] F} {b : F} {R : F → F} (hR : LipschitzWith 1 R) :
    LipschitzWith ‖W‖₊ (layer W b R) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
    exact norm_layer_sub_le hR x y

end Layer

section Normed

variable {H : ℕ → Type u} [∀ n, NormedAddCommGroup (H n)] [∀ n, NormedSpace ℝ (H n)]

/-- The **layered network** `T_{n-1} ∘ ⋯ ∘ T_0 : H 0 → H n` of the layers
`T_k = layer (W k) (b k) (R k)`, `T_k x = R k (W k x + b k)`
[CombettesPesquet2020b, Model 1.1][CombettesPesquet2020b]. -/
def layeredNetwork (W : ∀ n, H n →L[ℝ] H (n + 1)) (b : ∀ n, H (n + 1))
    (R : ∀ n, H (n + 1) → H (n + 1)) : ∀ n, H 0 → H n
  | 0 => id
  | n + 1 => fun x ↦ layer (W n) (b n) (R n) (layeredNetwork W b R n x)

/-- The layers `k, …, k + j - 1` of the network, `T_{k+j-1} ∘ ⋯ ∘ T_k : H k → H (k + j)`. -/
def layeredNetworkFrom (W : ∀ n, H n →L[ℝ] H (n + 1)) (b : ∀ n, H (n + 1))
    (R : ∀ n, H (n + 1) → H (n + 1)) (k : ℕ) : ∀ j, H k → H (k + j)
  | 0 => id
  | j + 1 => fun x ↦ layer (W (k + j)) (b (k + j)) (R (k + j)) (layeredNetworkFrom W b R k j x)

/-- The purely linear network `W (n - 1) ∘ ⋯ ∘ W 0 : H 0 →L[ℝ] H n`. -/
noncomputable def linearNetwork (W : ∀ n, H n →L[ℝ] H (n + 1)) : ∀ n, H 0 →L[ℝ] H n
  | 0 => ContinuousLinearMap.id ℝ (H 0)
  | n + 1 => (W n).comp (linearNetwork W n)

/-- The **Lipschitz bound** of [CombettesPesquet2020b, Theorem 4.2][CombettesPesquet2020b] for the
network of `n` layers followed by a bounded linear map `L : H n →L[ℝ] K`:
`θ (0, L) = ‖L‖` and `θ (n + 1, L) = (1 - α n) θ (n, L ∘ W n) + α n ‖L‖ θ (n, W n)`. The
constant `θ_m` of [CombettesPesquet2020b] for `m` layers is
`networkLipschitzBound W α (m - 1) (W (m - 1))`; its closed form
[CombettesPesquet2020b, (4.4)][CombettesPesquet2020b] is
`ConvexAnalysis.networkLipschitzBound_eq_sum`. -/
noncomputable def networkLipschitzBound (W : ∀ n, H n →L[ℝ] H (n + 1)) (α : ℕ → ℝ) :
    (n : ℕ) → {K : Type u} → [NormedAddCommGroup K] → [NormedSpace ℝ K] → (H n →L[ℝ] K) → ℝ
  | 0, _, _, _, L => ‖L‖
  | n + 1, _, _, _, L =>
    (1 - α n) * networkLipschitzBound W α n (L.comp (W n)) +
      α n * ‖L‖ * networkLipschitzBound W α n (W n)

variable {W : ∀ n, H n →L[ℝ] H (n + 1)} {b : ∀ n, H (n + 1)} {R : ∀ n, H (n + 1) → H (n + 1)}
  {α : ℕ → ℝ} {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The network of no layers is the identity. -/
@[simp]
theorem layeredNetwork_zero : layeredNetwork W b R 0 = id := rfl

/-- One more layer:
`layeredNetwork W b R (n + 1) = layer (W n) (b n) (R n) ∘ layeredNetwork W b R n`. -/
@[simp]
theorem layeredNetwork_succ (n : ℕ) (x : H 0) :
    layeredNetwork W b R (n + 1) x = layer (W n) (b n) (R n) (layeredNetwork W b R n x) := rfl

/-- The part of no layers is the identity. -/
@[simp]
theorem layeredNetworkFrom_zero (k : ℕ) : layeredNetworkFrom W b R k 0 = id := rfl

/-- One more layer of the part starting at layer `k`. -/
@[simp]
theorem layeredNetworkFrom_succ (k j : ℕ) (x : H k) :
    layeredNetworkFrom W b R k (j + 1) x =
      layer (W (k + j)) (b (k + j)) (R (k + j)) (layeredNetworkFrom W b R k j x) := rfl

/-- **Splitting a network**: the layers `k, …, k + j - 1` applied after the first `k` layers give
the first `k + j` layers. -/
theorem layeredNetworkFrom_layeredNetwork (k j : ℕ) (x : H 0) :
    layeredNetworkFrom W b R k j (layeredNetwork W b R k x) = layeredNetwork W b R (k + j) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layeredNetworkFrom_succ, ih]
    rfl

/-- The linear network of no layers is the identity. -/
@[simp]
theorem linearNetwork_zero : linearNetwork W 0 = ContinuousLinearMap.id ℝ (H 0) := rfl

/-- One more layer of the linear network. -/
@[simp]
theorem linearNetwork_succ (n : ℕ) : linearNetwork W (n + 1) = (W n).comp (linearNetwork W n) :=
  rfl

/-- The layered network with identity activations and zero biases is the linear network. -/
theorem layeredNetwork_id_zero (n : ℕ) (x : H 0) :
    layeredNetwork W (fun _ ↦ 0) (fun _ ↦ id) n x = linearNetwork W n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [layer_apply, ih]

/-- The bound for no layers is `‖L‖`. -/
@[simp]
theorem networkLipschitzBound_zero (L : H 0 →L[ℝ] K) : networkLipschitzBound W α 0 L = ‖L‖ := rfl

/-- The recursion of `ConvexAnalysis.networkLipschitzBound`. -/
theorem networkLipschitzBound_succ (n : ℕ) (L : H (n + 1) →L[ℝ] K) :
    networkLipschitzBound W α (n + 1) L =
      (1 - α n) * networkLipschitzBound W α n (L.comp (W n)) +
        α n * ‖L‖ * networkLipschitzBound W α n (W n) :=
  rfl

/-- The bound for `n` layers depends only on `α k` for `k < n`. -/
theorem networkLipschitzBound_congr {α' : ℕ → ℝ} :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K),
      (∀ k < n, α k = α' k) → networkLipschitzBound W α n L = networkLipschitzBound W α' n L
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, L, h => by
    have h' : ∀ k < n, α k = α' k := fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    rw [networkLipschitzBound_succ, networkLipschitzBound_succ, h n (Nat.lt_succ_self n),
      networkLipschitzBound_congr n (L.comp (W n)) h', networkLipschitzBound_congr n (W n) h']

/-- The Lipschitz bound is nonnegative. -/
theorem networkLipschitzBound_nonneg :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K),
      (∀ k < n, α k ∈ Icc 0 1) → 0 ≤ networkLipschitzBound W α n L
  | 0, _, _, _, L, _ => norm_nonneg L
  | n + 1, _, _, _, L, hα => by
    have hα' : ∀ k < n, α k ∈ Icc 0 1 := fun k hk ↦ hα k (Nat.lt_succ_of_lt hk)
    have han := hα n (Nat.lt_succ_self n)
    rw [networkLipschitzBound_succ]
    have h1 := networkLipschitzBound_nonneg n (L.comp (W n)) hα'
    have h2 := networkLipschitzBound_nonneg n (W n) hα'
    have := han.1
    have := norm_nonneg L
    have : 0 ≤ 1 - α n := by linarith [han.2]
    positivity

/-- Submultiplicativity: `θ (n, A ∘ L) ≤ ‖A‖ θ (n, L)`. -/
theorem networkLipschitzBound_comp_le :
    ∀ (n : ℕ) {K K' : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup K']
      [NormedSpace ℝ K'] (A : K →L[ℝ] K') (L : H n →L[ℝ] K), (∀ k < n, α k ∈ Icc 0 1) →
      networkLipschitzBound W α n (A.comp L) ≤ ‖A‖ * networkLipschitzBound W α n L
  | 0, _, _, _, _, _, _, A, L, _ => A.opNorm_comp_le L
  | n + 1, _, _, _, _, _, _, A, L, hα => by
    have hα' : ∀ k < n, α k ∈ Icc 0 1 := fun k hk ↦ hα k (Nat.lt_succ_of_lt hk)
    have han := hα n (Nat.lt_succ_self n)
    rw [networkLipschitzBound_succ, networkLipschitzBound_succ, A.comp_assoc]
    have h1 := networkLipschitzBound_comp_le n A (L.comp (W n)) hα'
    have h2 := A.opNorm_comp_le L
    have h3 := networkLipschitzBound_nonneg (W := W) n (W n) hα'
    have h4 : 0 ≤ 1 - α n := by linarith [han.2]
    nlinarith [mul_le_mul_of_nonneg_left h1 h4, mul_le_mul_of_nonneg_right h2 (mul_nonneg han.1 h3)]

/-- The general form of [CombettesPesquet2020b, Theorem 4.2][CombettesPesquet2020b]: if the
activation operators `R k`, `k < n`, are `α k`-averaged in norm form, then the network of `n`
layers followed by a bounded linear `L` is Lipschitz with constant
`networkLipschitzBound W α n L`. -/
theorem norm_apply_layeredNetwork_sub_le :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K),
      (∀ k < n, IsNormAveraged (α k) (R k)) → ∀ x y : H 0,
      ‖L (layeredNetwork W b R n x) - L (layeredNetwork W b R n y)‖ ≤
        networkLipschitzBound W α n L * ‖x - y‖
  | 0, _, _, _, L, _, x, y => by
    rw [networkLipschitzBound_zero, ← map_sub]
    exact L.le_opNorm _
  | n + 1, _, _, _, L, hR, x, y => by
    have hR' : ∀ k < n, IsNormAveraged (α k) (R k) := fun k hk ↦ hR k (Nat.lt_succ_of_lt hk)
    have hRn := hR n (Nat.lt_succ_self n)
    have ih₁ := norm_apply_layeredNetwork_sub_le n (L.comp (W n)) hR' x y
    have ih₂ := norm_apply_layeredNetwork_sub_le n (W n) hR' x y
    simp only [ContinuousLinearMap.comp_apply] at ih₁
    rw [layeredNetwork_succ, layeredNetwork_succ, layer_apply, layer_apply]
    set p := layeredNetwork W b R n x
    set q := layeredNetwork W b R n y
    have huv : W n p + b n - (W n q + b n) = W n p - W n q := add_sub_add_right_eq_sub _ _ _
    have e : L (R n (W n p + b n)) - L (R n (W n q + b n)) =
        L (R n (W n p + b n) - R n (W n q + b n) - (1 - α n) • (W n p - W n q)) +
          (1 - α n) • (L (W n p) - L (W n q)) := by
      simp only [map_sub, map_smul]
      abel
    have hd := hRn.norm_sub_sub_smul_le (W n p + b n) (W n q + b n)
    rw [huv] at hd
    have h1 : 0 ≤ 1 - α n := by linarith [hRn.1.2]
    have hL := L.le_opNorm (R n (W n p + b n) - R n (W n q + b n) - (1 - α n) • (W n p - W n q))
    rw [e, networkLipschitzBound_succ]
    calc _ ≤ ‖L‖ * (α n * ‖W n p - W n q‖) + (1 - α n) * ‖L (W n p) - L (W n q)‖ := by
          refine (norm_add_le _ _).trans (add_le_add (hL.trans ?_) ?_)
          · exact mul_le_mul_of_nonneg_left hd (norm_nonneg L)
          · rw [norm_smul, Real.norm_of_nonneg h1]
      _ ≤ ‖L‖ * (α n * (networkLipschitzBound W α n (W n) * ‖x - y‖)) +
            (1 - α n) * (networkLipschitzBound W α n (L.comp (W n)) * ‖x - y‖) := by
          gcongr
          exact hRn.1.1
      _ = _ := by ring

/-- **Lipschitz certificate** [CombettesPesquet2020b, Theorem 4.2][CombettesPesquet2020b]: if the
activation operators `R k`, `k < n`, are `α k`-averaged in norm form and `R n` is nonexpansive,
then the network of `n + 1` layers is Lipschitz with constant
`θ_{n+1} = networkLipschitzBound W α n (W n)`. This holds in normed spaces and for
`α k ∈ [0, 1]`; [CombettesPesquet2020b] states it in Hilbert spaces. -/
theorem norm_layeredNetwork_sub_le (n : ℕ) (hR : ∀ k < n, IsNormAveraged (α k) (R k))
    (hRn : LipschitzWith 1 (R n)) (x y : H 0) :
    ‖layeredNetwork W b R (n + 1) x - layeredNetwork W b R (n + 1) y‖ ≤
      networkLipschitzBound W α n (W n) * ‖x - y‖ := by
  have h := hRn.dist_le_mul (W n (layeredNetwork W b R n x) + b n)
    (W n (layeredNetwork W b R n y) + b n)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub] at h
  rw [layeredNetwork_succ, layeredNetwork_succ, layer_apply, layer_apply]
  exact h.trans (norm_apply_layeredNetwork_sub_le n (W n) hR x y)

/-- The Lipschitz certificate as `LipschitzWith`. -/
theorem lipschitzWith_layeredNetwork (n : ℕ) (hR : ∀ k < n, IsNormAveraged (α k) (R k))
    (hRn : LipschitzWith 1 (R n)) :
    LipschitzWith (networkLipschitzBound W α n (W n)).toNNReal (layeredNetwork W b R (n + 1)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _
      (networkLipschitzBound_nonneg n (W n) fun k hk ↦ (hR k hk).1)]
    exact norm_layeredNetwork_sub_le n hR hRn x y

/-- The lower bound of [CombettesPesquet2020b, Proposition 4.3 (i)][CombettesPesquet2020b]:
`‖L ∘ W (n - 1) ∘ ⋯ ∘ W 0‖ ≤ θ (n, L)`, the Lipschitz constant of the purely linear network. -/
theorem norm_comp_linearNetwork_le_networkLipschitzBound :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K),
      (∀ k < n, α k ∈ Icc 0 1) → ‖L.comp (linearNetwork W n)‖ ≤ networkLipschitzBound W α n L
  | 0, _, _, _, L, _ => by simp
  | n + 1, _, _, _, L, hα => by
    have hα' : ∀ k < n, α k ∈ Icc 0 1 := fun k hk ↦ hα k (Nat.lt_succ_of_lt hk)
    have han := hα n (Nat.lt_succ_self n)
    rw [networkLipschitzBound_succ, linearNetwork_succ, ← L.comp_assoc]
    have h1 := norm_comp_linearNetwork_le_networkLipschitzBound n (L.comp (W n)) hα'
    have h2 := norm_comp_linearNetwork_le_networkLipschitzBound n (W n) hα'
    have h3 : ‖(L.comp (W n)).comp (linearNetwork W n)‖ ≤
        ‖L‖ * ‖(W n).comp (linearNetwork W n)‖ := by
      rw [L.comp_assoc]
      exact L.opNorm_comp_le _
    have h4 : 0 ≤ 1 - α n := by linarith [han.2]
    nlinarith [mul_le_mul_of_nonneg_left h1 h4, mul_le_mul_of_nonneg_left h3 han.1,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg han.1 (norm_nonneg L))]

/-- The upper bound of [CombettesPesquet2020b, Proposition 4.3 (i)][CombettesPesquet2020b]:
`θ (n, L) ≤ ‖L‖ ∏ ‖W k‖`, the classical bound for nonexpansive activation operators. -/
theorem networkLipschitzBound_le_norm_mul_prod :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K),
      (∀ k < n, α k ∈ Icc 0 1) →
        networkLipschitzBound W α n L ≤ ‖L‖ * ∏ k ∈ Finset.range n, ‖W k‖
  | 0, _, _, _, L, _ => by simp
  | n + 1, _, _, _, L, hα => by
    have hα' : ∀ k < n, α k ∈ Icc 0 1 := fun k hk ↦ hα k (Nat.lt_succ_of_lt hk)
    have han := hα n (Nat.lt_succ_self n)
    rw [networkLipschitzBound_succ, Finset.prod_range_succ]
    have h1 := networkLipschitzBound_le_norm_mul_prod n (L.comp (W n)) hα'
    have h2 := networkLipschitzBound_le_norm_mul_prod n (W n) hα'
    have h3 := L.opNorm_comp_le (W n)
    have hP : 0 ≤ ∏ k ∈ Finset.range n, ‖W k‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have h4 : 0 ≤ 1 - α n := by linarith [han.2]
    nlinarith [mul_le_mul_of_nonneg_left h1 h4, mul_le_mul_of_nonneg_right h3 hP,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg han.1 (norm_nonneg L))]

/-- For the network of `m = n + 1` layers: `‖W n ∘ ⋯ ∘ W 0‖ ≤ θ_{n+1} ≤ ∏_{k ≤ n} ‖W k‖`
[CombettesPesquet2020b, Proposition 4.3 (i)][CombettesPesquet2020b]. -/
theorem norm_linearNetwork_le_networkLipschitzBound_le_prod (n : ℕ)
    (hα : ∀ k < n, α k ∈ Icc 0 1) :
    ‖linearNetwork W (n + 1)‖ ≤ networkLipschitzBound W α n (W n) ∧
      networkLipschitzBound W α n (W n) ≤ ∏ k ∈ Finset.range (n + 1), ‖W k‖ :=
  ⟨norm_comp_linearNetwork_le_networkLipschitzBound n (W n) hα, by
    rw [Finset.prod_range_succ, mul_comm]
    exact networkLipschitzBound_le_norm_mul_prod n (W n) hα⟩

/-- Translations as activations, `α k = 0` for `k < n`, give the norm of the linear network
[CombettesPesquet2020b, Proposition 4.3 (ii)][CombettesPesquet2020b] (there `R k = id`). -/
theorem networkLipschitzBound_of_forall_eq_zero :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K),
      (∀ k < n, α k = 0) → networkLipschitzBound W α n L = ‖L.comp (linearNetwork W n)‖
  | 0, _, _, _, L, _ => by simp
  | n + 1, _, _, _, L, hα => by
    rw [networkLipschitzBound_succ, hα n (Nat.lt_succ_self n),
      networkLipschitzBound_of_forall_eq_zero n _ fun k hk ↦ hα k (Nat.lt_succ_of_lt hk),
      linearNetwork_succ, L.comp_assoc]
    ring

/-- Merely nonexpansive activations, `α k = 1` for `k < n`, give the classical bound
`‖L‖ ∏ ‖W k‖` [CombettesPesquet2020b, Proposition 4.3 (iii)][CombettesPesquet2020b]. -/
theorem networkLipschitzBound_of_forall_eq_one :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K),
      (∀ k < n, α k = 1) → networkLipschitzBound W α n L = ‖L‖ * ∏ k ∈ Finset.range n, ‖W k‖
  | 0, _, _, _, L, _ => by simp
  | n + 1, _, _, _, L, hα => by
    have hα' : ∀ k < n, α k = 1 := fun k hk ↦ hα k (Nat.lt_succ_of_lt hk)
    rw [networkLipschitzBound_succ, hα n (Nat.lt_succ_self n),
      networkLipschitzBound_of_forall_eq_one n (L.comp (W n)) hα',
      networkLipschitzBound_of_forall_eq_one n (W n) hα', Finset.prod_range_succ]
    ring

/-- **Monotonicity in the averagedness constants** [CombettesPesquet2020b, Proposition 4.5]
[CombettesPesquet2020b]: if `α k ≤ α' k` for `k < n`, then `θ_α (n, L) ≤ θ_{α'} (n, L)`. -/
theorem networkLipschitzBound_mono {α' : ℕ → ℝ} :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K),
      (∀ k < n, α k ∈ Icc 0 1) → (∀ k < n, α' k ∈ Icc 0 1) → (∀ k < n, α k ≤ α' k) →
      networkLipschitzBound W α n L ≤ networkLipschitzBound W α' n L
  | 0, _, _, _, _, _, _, _ => le_rfl
  | n + 1, _, _, _, L, hα, hα', hle => by
    have hα₁ : ∀ k < n, α k ∈ Icc 0 1 := fun k hk ↦ hα k (Nat.lt_succ_of_lt hk)
    have hα₁' : ∀ k < n, α' k ∈ Icc 0 1 := fun k hk ↦ hα' k (Nat.lt_succ_of_lt hk)
    have hle₁ : ∀ k < n, α k ≤ α' k := fun k hk ↦ hle k (Nat.lt_succ_of_lt hk)
    have han := hα n (Nat.lt_succ_self n)
    rw [networkLipschitzBound_succ, networkLipschitzBound_succ]
    have h1 := networkLipschitzBound_mono n (L.comp (W n)) hα₁ hα₁' hle₁
    have h2 := networkLipschitzBound_mono n (W n) hα₁ hα₁' hle₁
    have h3 := networkLipschitzBound_comp_le (W := W) n L (W n) hα₁'
    have h4 : 0 ≤ 1 - α n := by linarith [han.2]
    nlinarith [mul_le_mul_of_nonneg_left h1 h4,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg han.1 (norm_nonneg L)),
      mul_le_mul_of_nonneg_right (hle n (Nat.lt_succ_self n)) (sub_nonneg.2 h3)]

/-- The weight `β_J = ∏_{j ∈ J} α j ∏_{j < n, j ∉ J} (1 - α j)` of a subset `J ⊆ {0, …, n - 1}`
[CombettesPesquet2020b, (4.3)][CombettesPesquet2020b], the probability of `J` for independent
Bernoulli variables with parameters `α j`. -/
noncomputable def bernoulliWeight (α : ℕ → ℝ) (n : ℕ) (J : Finset ℕ) : ℝ :=
  (∏ j ∈ J, α j) * ∏ j ∈ Finset.range n \ J, (1 - α j)

/-- The product `σ_J` of the norms of the blocks of `L ∘ W (n - 1) ∘ ⋯ ∘ W 0` cut after the
weights `W j`, `j ∈ J` [CombettesPesquet2020b, (4.2)][CombettesPesquet2020b]: for
`J ∩ {0, …, n - 1} = {j₁ < ⋯ < j_k}` it is
`‖L ∘ W (n - 1) ∘ ⋯ ∘ W (j_k + 1)‖ ‖W j_k ∘ ⋯ ∘ W (j_{k-1} + 1)‖ ⋯ ‖W j₁ ∘ ⋯ ∘ W 0‖`.
It is defined by recursion on `n`. -/
noncomputable def blockNormProd (W : ∀ n, H n →L[ℝ] H (n + 1)) :
    (n : ℕ) → {K : Type u} → [NormedAddCommGroup K] → [NormedSpace ℝ K] → (H n →L[ℝ] K) →
      Finset ℕ → ℝ
  | 0, _, _, _, L, _ => ‖L‖
  | n + 1, _, _, _, L, J =>
    if n ∈ J then ‖L‖ * blockNormProd W n (W n) J else blockNormProd W n (L.comp (W n)) J

/-- Elements `m ≥ n` of `J` do not change `σ_J` for a network of `n` layers. -/
theorem blockNormProd_insert_of_le :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K)
      (J : Finset ℕ) {m : ℕ}, n ≤ m → blockNormProd W n L (insert m J) = blockNormProd W n L J
  | 0, _, _, _, L, J, m, _ => rfl
  | n + 1, _, _, _, L, J, m, hm => by
    have hnm : n ≠ m := by omega
    simp only [blockNormProd, Finset.mem_insert, hnm, false_or,
      blockNormProd_insert_of_le n _ J (show n ≤ m by omega)]

/-- **The closed form of the Lipschitz bound** [CombettesPesquet2020b, (4.4)]
[CombettesPesquet2020b]: `θ (n, L) = ∑_{J ⊆ {0, …, n - 1}} β_J σ_J`. -/
theorem networkLipschitzBound_eq_sum :
    ∀ (n : ℕ) {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : H n →L[ℝ] K),
      networkLipschitzBound W α n L =
        ∑ J ∈ (Finset.range n).powerset, bernoulliWeight α n J * blockNormProd W n L J
  | 0, _, _, _, L => by simp [bernoulliWeight, blockNormProd]
  | n + 1, _, _, _, L => by
    have hn : n ∉ Finset.range n := Finset.notMem_range_self
    rw [networkLipschitzBound_succ, networkLipschitzBound_eq_sum n, networkLipschitzBound_eq_sum n,
      Finset.range_add_one,
      Finset.sum_powerset_insert hn, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hnJ : n ∉ J := fun h ↦ hn (Finset.mem_powerset.1 hJ h)
      have e : Finset.range (n + 1) \ J = insert n (Finset.range n \ J) := by
        rw [Finset.range_add_one]
        exact Finset.insert_sdiff_of_notMem _ hnJ
      rw [bernoulliWeight, bernoulliWeight, e,
        Finset.prod_insert (fun h ↦ hn (Finset.mem_sdiff.1 h).1)]
      simp only [blockNormProd, hnJ, ite_false]
      ring
    · refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hnJ : n ∉ J := fun h ↦ hn (Finset.mem_powerset.1 hJ h)
      have e : Finset.range (n + 1) \ insert n J = Finset.range n \ J := by
        rw [Finset.range_add_one, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hn]
      rw [bernoulliWeight, bernoulliWeight, e, Finset.prod_insert hnJ]
      simp only [blockNormProd, Finset.mem_insert, true_or, ite_true,
        blockNormProd_insert_of_le n (W n) J le_rfl]
      ring

/-- Firmly nonexpansive activations, `α k = 1 / 2` for `k < n`: `θ (n, L) = 2⁻ⁿ ∑_J σ_J`
[CombettesPesquet2020b, Proposition 4.3 (iv)][CombettesPesquet2020b]. -/
theorem networkLipschitzBound_half (n : ℕ) (L : H n →L[ℝ] K) (hα : ∀ k < n, α k = 1 / 2) :
    networkLipschitzBound W α n L =
      (1 / 2) ^ n * ∑ J ∈ (Finset.range n).powerset, blockNormProd W n L J := by
  rw [networkLipschitzBound_congr (α' := fun _ ↦ (1 / 2 : ℝ)) n L hα,
    networkLipschitzBound_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJn : J ⊆ Finset.range n := Finset.mem_powerset.1 hJ
  simp only [bernoulliWeight, Finset.prod_const, Finset.card_sdiff_of_subset hJn,
    Finset.card_range]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' (by
    simpa using Finset.card_le_card hJn)]

/-- For two layers, the bound `θ_2 = (1 - α 0) ‖W 1 ∘ W 0‖ + α 0 ‖W 1‖ ‖W 0‖` is strictly
smaller than `‖W 1‖ ‖W 0‖` if `α 0 < 1` and `‖W 1 ∘ W 0‖ < ‖W 1‖ ‖W 0‖`. -/
theorem networkLipschitzBound_lt_norm_mul_norm (hα0 : α 0 < 1)
    (hW : ‖(W 1).comp (W 0)‖ < ‖W 1‖ * ‖W 0‖) :
    networkLipschitzBound W α 1 (W 1) < ‖W 1‖ * ‖W 0‖ := by
  rw [networkLipschitzBound_succ, networkLipschitzBound_zero, networkLipschitzBound_zero]
  nlinarith [mul_lt_mul_of_pos_left hW (sub_pos.2 hα0)]

end Normed

/-- **The bound can be half the product of the norms**: on `EuclideanSpace ℝ (Fin 2)`, the
nilpotent weight `N x = x₀ e₁` satisfies `N ∘ N = 0`, so for firmly nonexpansive activations
(such as ReLU) the bound for two layers is `‖N‖² / 2 < ‖N‖²`. -/
theorem exists_networkLipschitzBound_eq_half :
    ∃ W : ∀ n, (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) n →L[ℝ]
        (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) (n + 1),
      networkLipschitzBound W (fun _ ↦ 1 / 2) 1 (W 1) = ‖W 1‖ * ‖W 0‖ / 2 ∧
        networkLipschitzBound W (fun _ ↦ 1 / 2) 1 (W 1) < ‖W 1‖ * ‖W 0‖ := by
  set N : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1)
  have hNN : N.comp N = 0 := by
    ext x i
    simp [N]
  have hN : N ≠ 0 := fun h ↦ by
    have := congrArg (fun T ↦ T (EuclideanSpace.single 0 1) 1) h
    simp [N] at this
  have hpos := norm_pos_iff.2 hN
  refine ⟨fun _ ↦ N, ?_, networkLipschitzBound_lt_norm_mul_norm (by norm_num) ?_⟩
  · rw [networkLipschitzBound_succ, networkLipschitzBound_zero, networkLipschitzBound_zero]
    simp only [hNN, norm_zero]
    ring
  · simp only [hNN, norm_zero]
    positivity

section Separable

variable {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ} {a : ℝ}

/-- **Separable averaged activation operators** [CombettesPesquet2020b, Example 3.4]
[CombettesPesquet2020b]: `a`-averaged functions `φ i` on `ℝ` applied coordinatewise give an
`a`-averaged map on `EuclideanSpace ℝ ι` (in [CombettesPesquet2020b] for an orthonormal basis of
a separable Hilbert space, with `φ i 0 = 0`, which is not needed in finite dimension). -/
theorem isNormAveraged_euclideanSpace (ha : a ∈ Icc 0 1) (hφ : ∀ i, IsNormAveraged a (φ i)) :
    IsNormAveraged a fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ φ i (x i) := by
  refine ⟨ha, fun x y ↦ ?_⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg ha.1 (norm_nonneg _))
    two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow]
  have := pow_le_pow_left₀ (norm_nonneg _) ((hφ i).2 (x i) (y i)) 2
  simpa using this

/-- [CombettesPesquet2020b, Example 3.4][CombettesPesquet2020b] for the sup norm: `a`-averaged
functions `φ i` on `ℝ` applied coordinatewise give an `a`-averaged map on `ι → ℝ` with the sup
norm, the setting of `ℓ∞` certificates and interval bound propagation. -/
theorem isNormAveraged_pi (ha : a ∈ Icc 0 1) (hφ : ∀ i, IsNormAveraged a (φ i)) :
    IsNormAveraged a fun (x : ι → ℝ) i ↦ φ i (x i) := by
  refine ⟨ha, fun x y ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg ha.1 (norm_nonneg _))).2 fun i ↦ ?_
  calc _ = ‖φ i (x i) - φ i (y i) - (1 - a) • (x i - y i)‖ := rfl
    _ ≤ a * ‖x i - y i‖ := (hφ i).2 _ _
    _ ≤ a * ‖x - y‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) ha.1

end Separable

section Hilbert

variable {H : ℕ → Type u} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
  {W : ∀ n, H n →L[ℝ] H (n + 1)} {b : ∀ n, H (n + 1)} {R : ∀ n, H (n + 1) → H (n + 1)}
  {α : ℕ → ℝ}

/-- [CombettesPesquet2020b, Theorem 4.2][CombettesPesquet2020b] for `α k`-averaged activation
operators in the sense of `ConvexAnalysis.IsAveraged` (so `α k ∈ (0, 1)`), `k < n`, and a
nonexpansive `R n`. -/
theorem norm_layeredNetwork_sub_le_of_isAveraged (n : ℕ) (hR : ∀ k < n, IsAveraged (α k) (R k))
    (hRn : LipschitzWith 1 (R n)) (x y : H 0) :
    ‖layeredNetwork W b R (n + 1) x - layeredNetwork W b R (n + 1) y‖ ≤
      networkLipschitzBound W α n (W n) * ‖x - y‖ :=
  norm_layeredNetwork_sub_le n (fun k hk ↦ (hR k hk).isNormAveraged) hRn x y

/-- [CombettesPesquet2020b, Theorem 4.2][CombettesPesquet2020b] for firmly nonexpansive activation
operators: the constant is `θ` with `α ≡ 1 / 2`, which is
`2⁻ⁿ ∑_J σ_J` (`ConvexAnalysis.networkLipschitzBound_half`). -/
theorem norm_layeredNetwork_sub_le_of_isFirmlyNonexpansive (n : ℕ)
    (hR : ∀ k ≤ n, IsFirmlyNonexpansive (R k)) (x y : H 0) :
    ‖layeredNetwork W b R (n + 1) x - layeredNetwork W b R (n + 1) y‖ ≤
      networkLipschitzBound W (fun _ ↦ 1 / 2) n (W n) * ‖x - y‖ :=
  norm_layeredNetwork_sub_le_of_isAveraged n (fun k hk ↦ (hR k hk.le).isAveraged)
    (hR n le_rfl).lipschitzWith x y

/-- [CombettesPesquet2020b, Theorem 4.2][CombettesPesquet2020b] for proximal activation operators
(`ConvexAnalysis.IsProx`, for instance `ConvexAnalysis.IsProxActivation`), which are firmly
nonexpansive: the setting of [CombettesPesquet2020a][CombettesPesquet2020a]. -/
theorem norm_layeredNetwork_sub_le_of_isProx (n : ℕ) (hR : ∀ k ≤ n, IsProx (R k)) (x y : H 0) :
    ‖layeredNetwork W b R (n + 1) x - layeredNetwork W b R (n + 1) y‖ ≤
      networkLipschitzBound W (fun _ ↦ 1 / 2) n (W n) * ‖x - y‖ :=
  norm_layeredNetwork_sub_le_of_isFirmlyNonexpansive n
    (fun k hk ↦ (hR k hk).isFirmlyNonexpansive) x y

end Hilbert

end ConvexAnalysis
