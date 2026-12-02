/-
Copyright (b) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.NonsmoothBackprop
import ConvexAnalysis.IntervalTactic

/-!
# Robustness of small networks by interval bound propagation

A classifier `N : ℝⁿ → ℝᵐ` (the class of `x` is the largest output) is **robust** at `x₀` with
radius `ε` if every `x` with `‖x - x₀‖∞ ≤ ε` gets the class of `x₀`. This file proves such
statements for the layered networks of `ConvexAnalysis.LipschitzCertificate` with matrix weights
and rational data, by computations that the kernel checks with `decide +kernel`, in two ways:

* **interval bound propagation** (IBP) [GowalEtAl2018, Section 3][GowalEtAl2018]: the box
  `[l, u]` of inputs is pushed through the layers, an affine layer by
  `[A⁺ l + A⁻ u + b, A⁺ u + A⁻ l + b]` (`A⁺ = max A 0`, `A⁻ = min A 0` entrywise; equivalent to
  the midpoint–radius form [GowalEtAl2018, (6)][GowalEtAl2018], since
  `A μ - |A| r = A⁺ (μ - r) + A⁻ (μ + r)`) and a monotone activation by its values at the corners
  [GowalEtAl2018, (7)][GowalEtAl2018], and the margin of the logits is bounded below on the box of
  the last hidden layer;
* **a Lipschitz bound**: the bound of [CombettesPesquet2020b, Theorem 4.2][CombettesPesquet2020b]
  (`ConvexAnalysis.norm_apply_layeredNetwork_sub_le`) for the sup norm, computed from the
  maximal absolute row sums of the weight matrices, against the margin at `x₀`.

It also gives the matrix form of the backpropagation of `ConvexAnalysis.NonsmoothBackprop`: for
weights `x ↦ A k x`, the Jacobian product is the matrix `diag (d (n-1)) A (n-1) ⋯ diag (d 0) A 0`.

## Main definitions

* `ConvexAnalysis.matrixWeightPi A`: the weights `x ↦ A k x` on `ι k → ℝ` with the sup norm (on
  `EuclideanSpace ℝ (ι k)` they are `ConvexAnalysis.matrixWeight A` of
  `ConvexAnalysis.NonsmoothBackprop`).
* `ConvexAnalysis.matrixNetwork A b τ n`: the network of the layers `x ↦ (τ k i ((A k x + b k) i))ᵢ`
  over any ring, computable over `ℚ`; `ConvexAnalysis.jacobianMatrix A d n`: the matrix
  `diag (d (n-1)) A (n-1) ⋯ diag (d 0) A 0`.
* `ConvexAnalysis.mulVecBox`, `ConvexAnalysis.ibpLayer`, `ConvexAnalysis.ibp A b τ n B`: the
  image box of a matrix, one step of IBP, and **interval bound propagation** through `n` layers.
* `ConvexAnalysis.ibpRobustTest`: the robustness test by IBP, with the last linear layer elided
  into the margin [GowalEtAl2018, (9)][GowalEtAl2018].
* `ConvexAnalysis.rowSumNorm`, `ConvexAnalysis.matrixLipschitzBound`,
  `ConvexAnalysis.lipschitzRobustTest`: the maximal absolute row sum, the Lipschitz bound of
  Combettes and Pesquet with it in place of operator norms, and the robustness test by this bound.
* `ConvexAnalysis.ToyClassifier.network`, `ConvexAnalysis.ToyClassifier.networkPi`: a toy
  classifier `ℝ² → ℝ²` with a hidden layer of three ReLU neurons, on `EuclideanSpace ℝ (Fin 2)`
  and on `Fin 2 → ℝ` (`ConvexAnalysis.ToyClassifier.networkPi_ofLp`).

## Main statements

* `ConvexAnalysis.layeredNetwork_matrixWeightPi`, `ConvexAnalysis.ofLp_layeredNetwork_matrixWeight`:
  the layered networks with matrix weights are `ConvexAnalysis.matrixNetwork`.
* `ConvexAnalysis.jacobianProduct_matrixWeight`, `ConvexAnalysis.backprop_matrixWeight`,
  `ConvexAnalysis.jacobianMatrix_succ_apply`: **the matrix form of backpropagation**, with the
  pre-activations of the forward pass and explicit entries.
* `ConvexAnalysis.mulVec_mem_mulVecBox`, `ConvexAnalysis.matrixNetwork_mem_ibp`,
  `ConvexAnalysis.image_matrixNetwork_subset_ibp`, `ConvexAnalysis.ofLp_layeredNetwork_mem_ibp`:
  **soundness of IBP**: the propagated box contains the image of the input box under the network,
  for monotone activations, over any linearly ordered ring, in particular over `ℝ`.
* `ConvexAnalysis.matrixNetwork_ratCast`, `ConvexAnalysis.ibp_ratCast`,
  `ConvexAnalysis.matrixNetwork_mem_ibp_ratCast`: with rational data, the forward pass and IBP over
  `ℚ` are those over `ℝ`, for activations that agree on `ℚ` (ReLU `max · 0` is exact over `ℚ`).
* `ConvexAnalysis.matrixNetwork_lt_of_ibpRobustTest`,
  `ConvexAnalysis.layeredNetwork_lt_of_ibpRobustTest`: **soundness of the IBP robustness test**.
* `ConvexAnalysis.norm_mulVecLin_eq`, `ConvexAnalysis.networkLipschitzBound_matrixWeightPi`,
  `ConvexAnalysis.layeredNetwork_lt_of_lipschitzRobustTest`: the operator norm for the sup norms
  is the maximal absolute row sum, the matrix Lipschitz bound is that of Combettes and Pesquet,
  and **soundness of the Lipschitz robustness test**.
* `ConvexAnalysis.ToyClassifier.network_one_lt_zero`: **the toy classifier is robust** at
  `x₀ = (1/2, -1/4)` with radius `0.37`, by IBP; `ConvexAnalysis.ToyClassifier.network_tie`: not
  with radius `3/8`; `ConvexAnalysis.ToyClassifier.network_one_lt_zero_by_lipschitz`
  (`ConvexAnalysis.ToyClassifier.networkPi_one_lt_zero` for `networkPi`): robust with radius `1/6`
  by the Lipschitz bound `33/4`; `ConvexAnalysis.ToyClassifier.network_one_lt_zero_by_dyadicBound`:
  radius `0.37` again, by the tactic `dyadic_bound` of `ConvexAnalysis.IntervalTactic`.

## Implementation notes

* Rational, not dyadic, arithmetic. Affine layers and ReLU are exact over `ℚ`, so the tests compute
  the exact IBP box of the rational data, and the soundness proofs need no rounding:
  `ConvexAnalysis.ibp_ratCast` shows that IBP over `ℚ` is IBP over `ℝ` with the cast data. The
  dyadic intervals of `ConvexAnalysis.IntervalDyadic` are needed for `exp`, `log`, `√`, where
  results must be rounded; for deep networks the bit lengths of exact rationals grow with every
  layer, and outward rounding to dyadics would be needed there.
* Kernel evaluation. The tests are `Bool`s computed by `decide +kernel` (rational arithmetic, sums
  over `Finset.univ` of `Fin n`); the toy classifier's IBP test takes `0.02`–`0.04` seconds of
  kernel time and its Lipschitz test about `0.03` seconds; the failing tests (IBP at radius `3/8`,
  the Lipschitz test at radius `2/11`) take `0.04`–`0.06` seconds. The boxes are functions, not
  arrays: each entry of a layer re-evaluates the entries of the previous layer that it uses, so
  without sharing the cost can grow like the product of the widths of the layers. For a few small
  layers this is not measurable; deeper networks would need the boxes materialized as vectors
  (lists or arrays) after each layer, with a lemma that the two agree.
* Robustness balls. [GowalEtAl2018][GowalEtAl2018] take the open ball `‖x - x₀‖∞ < ε`; the
  statements here use the closed ball `‖x - x₀‖∞ ≤ ε` (the box `[x₀ - ε, x₀ + ε]`), which is
  stronger for the same `ε`.
* The last layer. The robustness theorems ask for a common strictly increasing activation `g` in
  the last layer (the identity for logits): the order of the outputs is then that of the
  pre-activations, on which the margin is bounded.
* The Lipschitz route. `ConvexAnalysis.matrixLipschitzBound` follows the recursion of
  `ConvexAnalysis.networkLipschitzBound` with matrices and the maximal absolute row sum, the
  operator norm for the sup norms (`ConvexAnalysis.norm_mulVecLin_eq`, from Mathlib's
  `Matrix.linfty_opNorm_eq_opNorm`), so it is the bound itself. It is applied to the hidden
  layers followed by the difference of two rows of the last weight, the elision of the last layer
  as in IBP. For the toy classifier it certifies the radius
  `1/6` (any radius below `2/11`), against `0.37` by IBP: IBP is local, the Lipschitz bound global.
* The second route, `dyadic_bound`. The reification of `ConvexAnalysis.IntervalTactic` handles
  `max` and `min` as `(s + t ± |s - t|) / 2` with `|·| = √(·²)`, so the tactic proves the bound
  on the explicit margin `ConvexAnalysis.ToyClassifier.network_sub_eq` directly, by dyadic branch
  and bound (about `1.25` seconds of kernel time with up to `3000` boxes, against `0.04` seconds
  for IBP). It works on a closed expression in the input coordinates, which the tactic cannot read
  off a `ConvexAnalysis.layeredNetwork` of matrices on `WithLp` spaces; the mean value form fails
  at the kinks (`√` has no derivative at `0`), so only natural extensions on bisected boxes apply.
* Not done: interval enclosures of the backpropagation Jacobians
  `ConvexAnalysis.backpropJacobians` over a box, with the mean value inequality
  `ConvexAnalysis.IsConservativeMap.norm_sub_le`, which would give local Lipschitz constants that
  are valid at the kinks of ReLU (it needs bounds on the Euclidean operator norm of interval
  matrices, or a sup-norm form of the mean value inequality); linear relaxations (CROWN), and
  training.
* Related work. TorchLean [GeorgeEtAl2026][GeorgeEtAl2026] is a Lean 4 framework for neural
  networks with a PyTorch-style API, whose models are programs with a common computation-graph
  representation. It proves interval bound propagation sound for its graph semantics (its
  Section 2.4) and checks IBP and CROWN/LiRPA-style certificates with a checker of the same shape
  as the tests here; its checks run as compiled code, with runtime floating point numbers for
  the VNN-COMP benchmarks. Here the tests are stated for this library's
  `ConvexAnalysis.layeredNetwork` (the networks of the Lipschitz certificates, of backpropagation
  at kinks and of conservative fields) and run in the kernel, by `decide +kernel` on exact
  rationals. Searches on 2026-12-02 (Mathlib `5a27f5e`): Mathlib has no neural
  networks; no Mathlib pull request matches "interval bound propagation", "ReLU" or "robustness
  certificate", and "neural network" only finds the closed #42404 (TorchLean in the list of
  downstream repositories) and an unrelated one.

## References

* [S. Gowal, K. Dvijotham, R. Stanforth, R. Bunel, C. Qin, J. Uesato, R. Arandjelović, T. Mann,
  P. Kohli, *On the effectiveness of interval bound propagation for training verifiably robust
  models*][GowalEtAl2018], arXiv:1810.12715, 2018 (version 4, 2019), Section 3, (5)–(9).
* [P. L. Combettes, J.-C. Pesquet, *Lipschitz certificates for layered network structures driven
  by averaged activation operators*][CombettesPesquet2020b], SIAM J. Math. Data Sci. 2 (2020),
  Theorem 4.2 (numbered as in arXiv:1903.01014).
* [R. J. George, J. Cruden, W. Adkisson, X. Zhong, H. Zhang, A. Anandkumar, *TorchLean:
  Formalizing neural networks in Lean*][GeorgeEtAl2026], arXiv:2602.22631, 2026.

## Tags

neural network, robustness, interval bound propagation, Lipschitz certificate, ReLU,
backpropagation, verified computation, computer-assisted proof
-/

@[expose] public section

open Set Matrix

namespace ConvexAnalysis

universe u

/-! ### Boxes under affine maps -/

section Box

variable {K : Type*} [Ring K] [LinearOrder K] {m n : Type*} [Fintype n]

/-- The lower bound `∑ⱼ (max aⱼ 0 · lⱼ + min aⱼ 0 · uⱼ)` of `a ⬝ᵥ x` over the box `[l, u]`. -/
def dotLowerBound (a l u : n → K) : K :=
  ∑ j, (max (a j) 0 * l j + min (a j) 0 * u j)

/-- The upper bound `∑ⱼ (max aⱼ 0 · uⱼ + min aⱼ 0 · lⱼ)` of `a ⬝ᵥ x` over the box `[l, u]`. -/
def dotUpperBound (a l u : n → K) : K :=
  ∑ j, (max (a j) 0 * u j + min (a j) 0 * l j)

/-- **The image box of a matrix**: the box `[A⁺ l + A⁻ u, A⁺ u + A⁻ l]` with `A⁺ = max A 0` and
`A⁻ = min A 0` entrywise (`ConvexAnalysis.mulVecBox_fst`, `ConvexAnalysis.mulVecBox_snd`), which
contains `A x` for every `x` in the box `B = (l, u)`. -/
def mulVecBox (A : Matrix m n K) (B : (n → K) × (n → K)) : (m → K) × (m → K) :=
  (fun i ↦ dotLowerBound (A i) B.1 B.2, fun i ↦ dotUpperBound (A i) B.1 B.2)

/-- The lower corner of the image box is `A⁺ l + A⁻ u`. -/
theorem mulVecBox_fst (A : Matrix m n K) (B : (n → K) × (n → K)) :
    (mulVecBox A B).1 = A.map (max · 0) *ᵥ B.1 + A.map (min · 0) *ᵥ B.2 := by
  ext i
  simp [mulVecBox, dotLowerBound, mulVec, dotProduct, Finset.sum_add_distrib]

/-- The upper corner of the image box is `A⁺ u + A⁻ l`. -/
theorem mulVecBox_snd (A : Matrix m n K) (B : (n → K) × (n → K)) :
    (mulVecBox A B).2 = A.map (max · 0) *ᵥ B.2 + A.map (min · 0) *ᵥ B.1 := by
  ext i
  simp [mulVecBox, dotUpperBound, mulVec, dotProduct, Finset.sum_add_distrib]

/-- **One step of interval bound propagation** through the layer `x ↦ (τ i ((A x + b) i))ᵢ`: the
image box of `A`, shifted by `b`, with `τ i` applied to both corners. -/
def ibpLayer (A : Matrix m n K) (b : m → K) (τ : m → K → K) (B : (n → K) × (n → K)) :
    (m → K) × (m → K) :=
  (fun i ↦ τ i ((mulVecBox A B).1 i + b i), fun i ↦ τ i ((mulVecBox A B).2 i + b i))

/-- `a x = max a 0 · x + min a 0 · x`. -/
private theorem mul_eq_max_mul_add_min_mul (a x : K) : a * x = max a 0 * x + min a 0 * x := by
  rw [← add_mul, max_add_min, add_zero]

variable [IsOrderedRing K]

/-- The lower bound of a linear functional over a box. -/
theorem dotLowerBound_le_dotProduct {a l u x : n → K} (hx : x ∈ Icc l u) :
    dotLowerBound a l u ≤ a ⬝ᵥ x := by
  rw [dotLowerBound, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_eq_max_mul_add_min_mul (a j) (x j)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 j) (le_max_right _ _))
    (mul_le_mul_of_nonpos_left (hx.2 j) (min_le_right _ _))

/-- The upper bound of a linear functional over a box. -/
theorem dotProduct_le_dotUpperBound {a l u x : n → K} (hx : x ∈ Icc l u) :
    a ⬝ᵥ x ≤ dotUpperBound a l u := by
  rw [dotUpperBound, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_eq_max_mul_add_min_mul (a j) (x j)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) (le_max_right _ _))
    (mul_le_mul_of_nonpos_left (hx.1 j) (min_le_right _ _))

/-- **Soundness of the image box**: `x ∈ [l, u]` implies `A x ∈ [A⁺ l + A⁻ u, A⁺ u + A⁻ l]`. -/
theorem mulVec_mem_mulVecBox (A : Matrix m n K) {B : (n → K) × (n → K)} {x : n → K}
    (hx : x ∈ Icc B.1 B.2) : A *ᵥ x ∈ Icc (mulVecBox A B).1 (mulVecBox A B).2 :=
  ⟨fun _ ↦ dotLowerBound_le_dotProduct hx, fun _ ↦ dotProduct_le_dotUpperBound hx⟩

/-- A layer with monotone activations maps the box `B` into `ibpLayer A b τ B`. -/
theorem mem_ibpLayer {A : Matrix m n K} {b : m → K} {τ : m → K → K} (hτ : ∀ i, Monotone (τ i))
    {B : (n → K) × (n → K)} {x : n → K} (hx : x ∈ Icc B.1 B.2) :
    (fun i ↦ τ i ((A *ᵥ x) i + b i)) ∈ Icc (ibpLayer A b τ B).1 (ibpLayer A b τ B).2 := by
  have h := mulVec_mem_mulVecBox A hx
  exact ⟨fun i ↦ hτ i (add_le_add (h.1 i) le_rfl), fun i ↦ hτ i (add_le_add (h.2 i) le_rfl)⟩

end Box

/-! ### Networks of matrices and interval bound propagation -/

section Network

variable {K : Type*} [Ring K] {ι : ℕ → Type u} [∀ k, Fintype (ι k)]
  {A : ∀ k, Matrix (ι (k + 1)) (ι k) K} {b : ∀ k, ι (k + 1) → K} {τ : ∀ k, ι (k + 1) → K → K}

/-- The network of the layers `x ↦ (τ k i ((A k x + b k) i))ᵢ` on `ι k → K`, with matrices `A k`,
biases `b k` and scalar activations `τ k i`. For `K = ℝ` it is
`ConvexAnalysis.layeredNetwork` with the weights `ConvexAnalysis.matrixWeightPi A`
(`ConvexAnalysis.layeredNetwork_matrixWeightPi`) or, on Euclidean spaces,
`ConvexAnalysis.matrixWeight A` (`ConvexAnalysis.ofLp_layeredNetwork_matrixWeight`); for
`K = ℚ` it is computable. -/
def matrixNetwork (A : ∀ k, Matrix (ι (k + 1)) (ι k) K) (b : ∀ k, ι (k + 1) → K)
    (τ : ∀ k, ι (k + 1) → K → K) : ∀ n, (ι 0 → K) → ι n → K
  | 0 => id
  | n + 1 => fun x i ↦ τ n i ((A n *ᵥ matrixNetwork A b τ n x) i + b n i)

/-- The network of no layers is the identity. -/
@[simp]
theorem matrixNetwork_zero : matrixNetwork A b τ 0 = id := rfl

/-- One more layer of the network. -/
theorem matrixNetwork_succ (n : ℕ) (x : ι 0 → K) :
    matrixNetwork A b τ (n + 1) x = fun i ↦ τ n i ((A n *ᵥ matrixNetwork A b τ n x) i + b n i) :=
  rfl

section Jacobian

variable [∀ k, DecidableEq (ι k)]

/-- **The Jacobian product in matrix form**: `diag (d (n-1)) A (n-1) ⋯ diag (d 0) A 0`, the
matrix of `ConvexAnalysis.jacobianProduct (ConvexAnalysis.matrixWeight A) d n`
(`ConvexAnalysis.jacobianProduct_matrixWeight`). -/
def jacobianMatrix (A : ∀ k, Matrix (ι (k + 1)) (ι k) K) (d : ∀ k, ι (k + 1) → K) :
    ∀ n, Matrix (ι n) (ι 0) K
  | 0 => 1
  | n + 1 => diagonal (d n) * A n * jacobianMatrix A d n

/-- The Jacobian matrix of no layers is the identity matrix. -/
@[simp]
theorem jacobianMatrix_zero (d : ∀ k, ι (k + 1) → K) : jacobianMatrix A d 0 = 1 := rfl

/-- One more layer of the Jacobian matrix. -/
theorem jacobianMatrix_succ (d : ∀ k, ι (k + 1) → K) (n : ℕ) :
    jacobianMatrix A d (n + 1) = diagonal (d n) * A n * jacobianMatrix A d n := rfl

/-- The entries of the Jacobian matrix: `J_{n+1} i j = d n i * ∑ₘ A n i m * J_n m j`. -/
theorem jacobianMatrix_succ_apply (d : ∀ k, ι (k + 1) → K) (n : ℕ) (i : ι (n + 1)) (j : ι 0) :
    jacobianMatrix A d (n + 1) i j = d n i * ∑ m, A n i m * jacobianMatrix A d n m j := by
  rw [jacobianMatrix_succ, Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply]

end Jacobian

variable [LinearOrder K]

/-- **Interval bound propagation** [GowalEtAl2018, Section 3][GowalEtAl2018]: the box of layer
`n` obtained from the input box `B` by `n` steps `ConvexAnalysis.ibpLayer`. -/
def ibp (A : ∀ k, Matrix (ι (k + 1)) (ι k) K) (b : ∀ k, ι (k + 1) → K)
    (τ : ∀ k, ι (k + 1) → K → K) : ∀ n, (ι 0 → K) × (ι 0 → K) → (ι n → K) × (ι n → K)
  | 0 => id
  | n + 1 => fun B ↦ ibpLayer (A n) (b n) (τ n) (ibp A b τ n B)

/-- Interval bound propagation through no layers. -/
@[simp]
theorem ibp_zero : ibp A b τ 0 = id := rfl

/-- One more step of interval bound propagation. -/
theorem ibp_succ (n : ℕ) (B : (ι 0 → K) × (ι 0 → K)) :
    ibp A b τ (n + 1) B = ibpLayer (A n) (b n) (τ n) (ibp A b τ n B) :=
  rfl

variable [IsOrderedRing K]

/-- **Soundness of interval bound propagation**: if the activations of the first `n` layers are
monotone, the output of the network of `n` layers at a point `x` of the box `B` lies in the box
`ibp A b τ n B`. -/
theorem matrixNetwork_mem_ibp {n : ℕ} (hτ : ∀ k < n, ∀ i, Monotone (τ k i))
    {B : (ι 0 → K) × (ι 0 → K)} {x : ι 0 → K} (hx : x ∈ Icc B.1 B.2) :
    matrixNetwork A b τ n x ∈ Icc (ibp A b τ n B).1 (ibp A b τ n B).2 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact mem_ibpLayer (hτ n n.lt_succ_self) (ih fun k hk ↦ hτ k (Nat.lt_succ_of_lt hk))

/-- **Interval bound propagation encloses the image of the input box.** -/
theorem image_matrixNetwork_subset_ibp {n : ℕ} (hτ : ∀ k < n, ∀ i, Monotone (τ k i))
    (B : (ι 0 → K) × (ι 0 → K)) :
    matrixNetwork A b τ n '' Icc B.1 B.2 ⊆ Icc (ibp A b τ n B).1 (ibp A b τ n B).2 := by
  rintro _ ⟨x, hx, rfl⟩
  exact matrixNetwork_mem_ibp hτ hx

end Network

/-! ### Rational data -/

section Rat

variable {ι : ℕ → Type u} [∀ k, Fintype (ι k)] {n' : Type*} [Fintype n']

/-- The lower bound of a linear functional over a box commutes with `ℚ → ℝ`. -/
theorem ratCast_dotLowerBound (a l u : n' → ℚ) :
    ((dotLowerBound a l u : ℚ) : ℝ) =
      dotLowerBound (fun j ↦ (a j : ℝ)) (fun j ↦ (l j : ℝ)) (fun j ↦ (u j : ℝ)) := by
  simp [dotLowerBound]

/-- The upper bound of a linear functional over a box commutes with `ℚ → ℝ`. -/
theorem ratCast_dotUpperBound (a l u : n' → ℚ) :
    ((dotUpperBound a l u : ℚ) : ℝ) =
      dotUpperBound (fun j ↦ (a j : ℝ)) (fun j ↦ (l j : ℝ)) (fun j ↦ (u j : ℝ)) := by
  simp [dotUpperBound]

variable (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℚ) (b : ∀ k, ι (k + 1) → ℚ)
  (τ : ∀ k, ι (k + 1) → ℚ → ℚ) (σ : ∀ k, ι (k + 1) → ℝ → ℝ)

/-- The network with rational data, evaluated at a rational point, is the rational network:
`ℚ → ℝ` commutes with the forward pass when `σ k i q = τ k i q` on rationals (ReLU
`max · 0` is exact over `ℚ`). -/
theorem matrixNetwork_ratCast {n : ℕ} (hστ : ∀ k < n, ∀ i (q : ℚ), σ k i q = τ k i q)
    (x : ι 0 → ℚ) :
    matrixNetwork (fun k ↦ (A k).map (↑)) (fun k i ↦ (b k i : ℝ)) σ n (fun j ↦ (x j : ℝ)) =
      fun i ↦ ((matrixNetwork A b τ n x i : ℚ) : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matrixNetwork_succ, ih fun k hk ↦ hστ k (Nat.lt_succ_of_lt hk)]
    funext i
    rw [matrixNetwork_succ, ← hστ n n.lt_succ_self, Rat.cast_add]
    congr 2
    have h := RingHom.map_mulVec (Rat.castHom ℝ) (A n) (matrixNetwork A b τ n x) i
    simp only [Rat.coe_castHom] at h
    rw [h]
    rfl

/-- Interval bound propagation with rational data and rational boxes commutes with `ℚ → ℝ`. -/
theorem ibp_ratCast {n : ℕ} (hστ : ∀ k < n, ∀ i (q : ℚ), σ k i q = τ k i q) (l u : ι 0 → ℚ) :
    ibp (fun k ↦ (A k).map (↑)) (fun k i ↦ (b k i : ℝ)) σ n
        (fun j ↦ (l j : ℝ), fun j ↦ (u j : ℝ)) =
      (fun i ↦ ((ibp A b τ n (l, u)).1 i : ℝ), fun i ↦ ((ibp A b τ n (l, u)).2 i : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ibp_succ, ih fun k hk ↦ hστ k (Nat.lt_succ_of_lt hk), ibp_succ]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [ibpLayer, mulVecBox]
      rw [← hστ n n.lt_succ_self, Rat.cast_add, ratCast_dotLowerBound]
      rfl
    · simp only [ibpLayer, mulVecBox]
      rw [← hστ n n.lt_succ_self, Rat.cast_add, ratCast_dotUpperBound]
      rfl

/-- **Soundness of interval bound propagation with rational data**: the real network with the
rational weights and biases maps every real point of the rational box `[l, u]` into the box
computed over `ℚ` by `ibp A b τ n (l, u)`. -/
theorem matrixNetwork_mem_ibp_ratCast {n : ℕ} (hσ : ∀ k < n, ∀ i, Monotone (σ k i))
    (hστ : ∀ k < n, ∀ i (q : ℚ), σ k i q = τ k i q) {l u : ι 0 → ℚ} {x : ι 0 → ℝ}
    (hx : ∀ j, (l j : ℝ) ≤ x j ∧ x j ≤ u j) :
    matrixNetwork (fun k ↦ (A k).map (↑)) (fun k i ↦ (b k i : ℝ)) σ n x ∈
      Icc (fun i ↦ ((ibp A b τ n (l, u)).1 i : ℝ)) (fun i ↦ ((ibp A b τ n (l, u)).2 i : ℝ)) := by
  have h := matrixNetwork_mem_ibp (A := fun k ↦ (A k).map (↑)) (b := fun k i ↦ (b k i : ℝ))
    (B := (fun j ↦ (l j : ℝ), fun j ↦ (u j : ℝ))) hσ ⟨fun j ↦ (hx j).1, fun j ↦ (hx j).2⟩
  rwa [ibp_ratCast A b τ σ hστ] at h

end Rat

/-! ### Matrix weights on Euclidean spaces and on `ι → ℝ` -/

section Weights

variable {ι : ℕ → Type u} [∀ k, Fintype (ι k)]

/-- The weight `x ↦ A k x` on `ι k → ℝ` with the sup norm. -/
noncomputable def matrixWeightPi (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ) (k : ℕ) :
    (ι k → ℝ) →L[ℝ] (ι (k + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap (A k).mulVecLin

/-- The unfolding of `ConvexAnalysis.matrixWeightPi`. -/
theorem matrixWeightPi_apply (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ) (k : ℕ) (x : ι k → ℝ) :
    matrixWeightPi A k x = A k *ᵥ x :=
  rfl

/-- **The layered network on `ι k → ℝ` with matrix weights** is `ConvexAnalysis.matrixNetwork`. -/
theorem layeredNetwork_matrixWeightPi (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ)
    (b : ∀ k, ι (k + 1) → ℝ) (σ : ∀ k, ι (k + 1) → ℝ → ℝ) (n : ℕ) :
    layeredNetwork (H := fun k ↦ ι k → ℝ) (matrixWeightPi A) b (fun k y i ↦ σ k i (y i)) n =
      matrixNetwork A b σ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [layeredNetwork_succ, ih]
    rfl

variable [∀ k, DecidableEq (ι k)]

/-- **The layered network on Euclidean spaces with matrix weights** has the coordinates of
`ConvexAnalysis.matrixNetwork`. -/
theorem ofLp_layeredNetwork_matrixWeight (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ)
    (b : ∀ k, ι (k + 1) → ℝ) (σ : ∀ k, ι (k + 1) → ℝ → ℝ) (n : ℕ) (x : EuclideanSpace ℝ (ι 0)) :
    WithLp.ofLp (layeredNetwork (matrixWeight A) (fun k ↦ WithLp.toLp 2 (b k))
        (fun k ↦ separableActivation (σ k)) n x) = matrixNetwork A b σ n (WithLp.ofLp x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layeredNetwork_succ, matrixNetwork_succ, ← ih]
    rfl

/-- **Soundness of interval bound propagation for the layered network on Euclidean spaces**:
with matrix weights and monotone activations of the first `n` layers, the output of the network
at a point of the box `B` lies in the box `ibp A b σ n B`. -/
theorem ofLp_layeredNetwork_mem_ibp {A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ}
    {b : ∀ k, ι (k + 1) → ℝ} {σ : ∀ k, ι (k + 1) → ℝ → ℝ} {n : ℕ}
    (hσ : ∀ k < n, ∀ i, Monotone (σ k i)) {B : (ι 0 → ℝ) × (ι 0 → ℝ)}
    {x : EuclideanSpace ℝ (ι 0)} (hx : WithLp.ofLp x ∈ Icc B.1 B.2) :
    WithLp.ofLp (layeredNetwork (matrixWeight A) (fun k ↦ WithLp.toLp 2 (b k))
        (fun k ↦ separableActivation (σ k)) n x) ∈ Icc (ibp A b σ n B).1 (ibp A b σ n B).2 := by
  rw [ofLp_layeredNetwork_matrixWeight]
  exact matrixNetwork_mem_ibp hσ hx

/-- The pre-activations of the network with matrix weights: `A n x_n + b n`. -/
theorem ofLp_preactivation_matrixWeight (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ)
    (b : ∀ k, ι (k + 1) → ℝ) (σ : ∀ k, ι (k + 1) → ℝ → ℝ) (n : ℕ) (x : EuclideanSpace ℝ (ι 0)) :
    WithLp.ofLp (preactivation (matrixWeight A) (fun k ↦ WithLp.toLp 2 (b k)) σ n x) =
      A n *ᵥ matrixNetwork A b σ n (WithLp.ofLp x) + b n := by
  rw [← ofLp_layeredNetwork_matrixWeight]
  rfl

/-- The Jacobian product of matrix weights applied to a vector is the Jacobian matrix applied to
its coordinates. -/
theorem ofLp_jacobianProduct_matrixWeight (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ)
    (d : ∀ k, ι (k + 1) → ℝ) (n : ℕ) (v : EuclideanSpace ℝ (ι 0)) :
    WithLp.ofLp (jacobianProduct (matrixWeight A) d n v) =
      jacobianMatrix A d n *ᵥ WithLp.ofLp v := by
  induction n with
  | zero =>
    rw [jacobianMatrix_zero, one_mulVec]
    rfl
  | succ n ih =>
    change WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (d n))
      (matrixWeight A n (jacobianProduct (matrixWeight A) d n v))) = _
    rw [ofLp_toEuclideanCLM, ofLp_matrixWeight_apply, ih, jacobianMatrix_succ, mulVec_mulVec,
      mulVec_mulVec]

/-- **The matrix form of the Jacobian product**: for the weights `x ↦ A k x`,
`ConvexAnalysis.jacobianProduct` is the linear map of the matrix
`diag (d (n-1)) A (n-1) ⋯ diag (d 0) A 0`. -/
theorem jacobianProduct_matrixWeight (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ)
    (d : ∀ k, ι (k + 1) → ℝ) (n : ℕ) :
    jacobianProduct (matrixWeight A) d n =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (jacobianMatrix A d n)) :=
  ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦
    congrFun (ofLp_jacobianProduct_matrixWeight A d n v) i

/-- **The matrix form of backpropagation**: for the weights `x ↦ A k x` and biases `b k`,
`ConvexAnalysis.backprop` is the linear map of the matrix
`diag (d (n-1)) A (n-1) ⋯ diag (d 0) A 0` with `d k i = σ' k i (y_k i)` at the pre-activations
`y_k = A k x_k + b k` of the forward pass (`ConvexAnalysis.matrixNetwork`); its entries are given
by `ConvexAnalysis.jacobianMatrix_succ_apply`. -/
theorem backprop_matrixWeight (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ) (b : ∀ k, ι (k + 1) → ℝ)
    (σ σ' : ∀ k, ι (k + 1) → ℝ → ℝ) (n : ℕ) (x : EuclideanSpace ℝ (ι 0)) :
    backprop (matrixWeight A) (fun k ↦ WithLp.toLp 2 (b k)) σ σ' n x =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (jacobianMatrix A
        (fun k i ↦ σ' k i ((A k *ᵥ matrixNetwork A b σ k (WithLp.ofLp x)) i + b k i)) n)) := by
  rw [backprop, jacobianProduct_matrixWeight]
  congr 4
  funext k i
  exact congrArg (σ' k i) (congrFun (ofLp_preactivation_matrixWeight A b σ k x) i)

end Weights

/-! ### Robustness certificates by interval bound propagation -/

section RobustIBP

variable {ι : ℕ → Type u} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- **The robustness test by interval bound propagation**, for a network of `n` layers with
rational data followed by a linear layer `z ↦ A n z + b n` (the logits): for every class
`j ≠ y`, the lower bound of the margin `(A n y - A n j) ⬝ᵥ z + (b n y - b n j)` over the box
`ibp A b τ n (l, u)` of the last hidden layer is positive. The margin is bounded through the
difference of the two rows, not through the boxes of the two logits (the elision of the last
layer of [GowalEtAl2018, (9)][GowalEtAl2018]). -/
def ibpRobustTest (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℚ) (b : ∀ k, ι (k + 1) → ℚ)
    (τ : ∀ k, ι (k + 1) → ℚ → ℚ) (n : ℕ) (l u : ι 0 → ℚ) (y : ι (n + 1)) : Bool :=
  decide (∀ j, j ≠ y → 0 < dotLowerBound (A n y - A n j) (ibp A b τ n (l, u)).1
    (ibp A b τ n (l, u)).2 + (b n y - b n j))

variable (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℚ) (b : ∀ k, ι (k + 1) → ℚ)
  (τ : ∀ k, ι (k + 1) → ℚ → ℚ) (σ : ∀ k, ι (k + 1) → ℝ → ℝ)

/-- **Soundness of the robustness test**: if `ibpRobustTest A b τ n l u y` returns `true`, then
at every real point of the box `[l, u]` the real network (monotone activations `σ k` that agree
with `τ k` on `ℚ`, a common strictly increasing activation `g` in the last layer, for logits the
identity) assigns the class `y` a larger output than every other class. -/
theorem matrixNetwork_lt_of_ibpRobustTest {n : ℕ} (hσ : ∀ k < n, ∀ i, Monotone (σ k i))
    (hστ : ∀ k < n, ∀ i (q : ℚ), σ k i q = τ k i q) {g : ℝ → ℝ} (hg : StrictMono g)
    (hσn : ∀ i, σ n i = g) {l u : ι 0 → ℚ} {y : ι (n + 1)}
    (h : ibpRobustTest A b τ n l u y = true) {x : ι 0 → ℝ}
    (hx : ∀ j, (l j : ℝ) ≤ x j ∧ x j ≤ u j) {j : ι (n + 1)} (hj : j ≠ y) :
    matrixNetwork (fun k ↦ (A k).map (↑)) (fun k i ↦ (b k i : ℝ)) σ (n + 1) x j <
      matrixNetwork (fun k ↦ (A k).map (↑)) (fun k i ↦ (b k i : ℝ)) σ (n + 1) x y := by
  have ht := of_decide_eq_true h j hj
  have hz := matrixNetwork_mem_ibp_ratCast A b τ σ hσ hστ hx
  set z := matrixNetwork (fun k ↦ (A k).map (↑)) (fun k i ↦ (b k i : ℝ)) σ n x
  have hlow := dotLowerBound_le_dotProduct (a := fun m ↦ ((A n y - A n j) m : ℝ)) hz
  have hcast : (0 : ℝ) < ((dotLowerBound (A n y - A n j) (ibp A b τ n (l, u)).1
      (ibp A b τ n (l, u)).2 + (b n y - b n j) : ℚ) : ℝ) := by exact_mod_cast ht
  rw [Rat.cast_add, ratCast_dotLowerBound] at hcast
  have e : (fun m ↦ ((A n y - A n j) m : ℝ)) ⬝ᵥ z =
      ((A n).map (↑) *ᵥ z) y - ((A n).map (↑) *ᵥ z) j := by
    simp [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [matrixNetwork_succ]
  simp only [hσn]
  push_cast at hcast
  exact hg (by linarith)

/-- **Soundness of the robustness test** for the network
`ConvexAnalysis.layeredNetwork` with the weights `ConvexAnalysis.matrixWeight` on Euclidean
spaces. -/
theorem layeredNetwork_lt_of_ibpRobustTest {n : ℕ} (hσ : ∀ k < n, ∀ i, Monotone (σ k i))
    (hστ : ∀ k < n, ∀ i (q : ℚ), σ k i q = τ k i q) {g : ℝ → ℝ} (hg : StrictMono g)
    (hσn : ∀ i, σ n i = g) {l u : ι 0 → ℚ} {y : ι (n + 1)} (h : ibpRobustTest A b τ n l u y = true)
    {x : EuclideanSpace ℝ (ι 0)} (hx : ∀ j, (l j : ℝ) ≤ x j ∧ x j ≤ u j) {j : ι (n + 1)}
    (hj : j ≠ y) :
    layeredNetwork (matrixWeight fun k ↦ (A k).map (↑)) (fun k ↦ WithLp.toLp 2 fun i ↦ (b k i : ℝ))
        (fun k ↦ separableActivation (σ k)) (n + 1) x j <
      layeredNetwork (matrixWeight fun k ↦ (A k).map (↑))
        (fun k ↦ WithLp.toLp 2 fun i ↦ (b k i : ℝ)) (fun k ↦ separableActivation (σ k)) (n + 1)
        x y := by
  have := matrixNetwork_lt_of_ibpRobustTest A b τ σ hσ hστ hg hσn h (x := WithLp.ofLp x) hx hj
  rw [← ofLp_layeredNetwork_matrixWeight] at this
  exact this

end RobustIBP

/-! ### Robustness certificates by a Lipschitz bound -/

section RowSumNorm

variable {K : Type*} [Ring K] [LinearOrder K] {m n : Type*} [Fintype m] [Fintype n]

/-- The maximal absolute row sum `max_i ∑_j |A i j|` of a matrix (`0` for a matrix without rows),
the operator norm for the sup norms on `n → ℝ` and `m → ℝ`
(`ConvexAnalysis.norm_mulVecLin_eq`). -/
def rowSumNorm (A : Matrix m n K) : K :=
  Finset.univ.fold max 0 fun i ↦ ∑ j, |A i j|

/-- The maximal absolute row sum is nonnegative. -/
theorem rowSumNorm_nonneg (A : Matrix m n K) : 0 ≤ rowSumNorm A :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

/-- Each absolute row sum is at most the maximal one. -/
theorem sum_abs_le_rowSumNorm (A : Matrix m n K) (i : m) : ∑ j, |A i j| ≤ rowSumNorm A :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

/-- **The norm of `x ↦ A x` for the sup norms is the maximal absolute row sum**, from Mathlib's
`Matrix.linfty_opNorm_eq_opNorm` and `Matrix.linfty_opNorm_def` (with the norm
`Matrix.linftyOpNormedAddCommGroup` on matrices). -/
theorem norm_mulVecLin_eq (A : Matrix m n ℝ) :
    ‖LinearMap.toContinuousLinearMap A.mulVecLin‖ = rowSumNorm A := by
  let := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  have hrow : ∀ i, ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) = ∑ j, |A i j| := fun i ↦ by
    simp [Real.norm_eq_abs]
  have h : ‖LinearMap.toContinuousLinearMap A.mulVecLin‖ =
      ((Finset.univ.sup fun i ↦ ∑ j, ‖A i j‖₊ : NNReal) : ℝ) :=
    (Matrix.linfty_opNorm_eq_opNorm A).symm.trans (Matrix.linfty_opNorm_def A)
  rw [h]
  refine le_antisymm ?_ ((Finset.fold_max_le _).2 ⟨NNReal.coe_nonneg _, fun i _ ↦ ?_⟩)
  · have : (Finset.univ.sup fun i ↦ ∑ j, ‖A i j‖₊) ≤ ⟨rowSumNorm A, rowSumNorm_nonneg A⟩ :=
      Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.1 ((hrow i).trans_le (sum_abs_le_rowSumNorm A i))
    exact this
  · rw [← hrow]
    exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i ↦ ∑ j, ‖A i j‖₊) (Finset.mem_univ i))

/-- The maximal absolute row sum commutes with `ℚ → ℝ`. -/
theorem ratCast_rowSumNorm (A : Matrix m n ℚ) :
    ((rowSumNorm A : ℚ) : ℝ) = rowSumNorm (A.map (↑)) := by
  rw [rowSumNorm, ← Finset.fold_hom (m := (Rat.cast : ℚ → ℝ)) fun x y ↦ Rat.cast_max x y]
  simp [rowSumNorm]

end RowSumNorm

section Lipschitz

/-! The widths are types `ι k : Type` (universe `0`), not `Type u`: the bound of Combettes and
Pesquet `ConvexAnalysis.networkLipschitzBound` takes the final linear map `L : H n →L[ℝ] K` with
`K` in the universe of the spaces `H k`, and here `K = Fin 1 → ℝ` or `ι (k + 1) → ℝ`. -/

variable {K : Type*} [Ring K] [LinearOrder K] {ι : ℕ → Type} [∀ k, Fintype (ι k)]

/-- **The Lipschitz bound of Combettes and Pesquet in matrix form**: the recursion of
`ConvexAnalysis.networkLipschitzBound`,
`θ (n + 1, L) = (1 - α n) θ (n, L A n) + α n ‖L‖ θ (n, A n)` and `θ (0, L) = ‖L‖`, with the
maximal absolute row sum `ConvexAnalysis.rowSumNorm` in place of the operator norms; for the sup
norms it is `networkLipschitzBound` (`ConvexAnalysis.networkLipschitzBound_matrixWeightPi`), and
it is computable for rational data. The recursion evaluates `2ⁿ` products. -/
def matrixLipschitzBound (A : ∀ k, Matrix (ι (k + 1)) (ι k) K) (α : ℕ → K) :
    (n : ℕ) → {p : Type} → [Fintype p] → Matrix p (ι n) K → K
  | 0, _, _, L => rowSumNorm L
  | n + 1, _, _, L =>
    (1 - α n) * matrixLipschitzBound A α n (L * A n) +
      α n * rowSumNorm L * matrixLipschitzBound A α n (A n)

/-- **The matrix Lipschitz bound is the Lipschitz bound of Combettes and Pesquet** of the network
with the weights `ConvexAnalysis.matrixWeightPi A` on `ι k → ℝ` with the sup norm, followed by
`x ↦ L x`. -/
theorem networkLipschitzBound_matrixWeightPi (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ)
    (α : ℕ → ℝ) :
    ∀ (n : ℕ) {p : Type} [Fintype p] (L : Matrix p (ι n) ℝ),
      networkLipschitzBound (H := fun k ↦ ι k → ℝ) (matrixWeightPi A) α n
        (LinearMap.toContinuousLinearMap L.mulVecLin) = matrixLipschitzBound A α n L
  | 0, _, _, L => norm_mulVecLin_eq L
  | n + 1, _, _, L => by
    have e : (LinearMap.toContinuousLinearMap L.mulVecLin).comp (matrixWeightPi A n) =
        LinearMap.toContinuousLinearMap (L * A n).mulVecLin := by
      ext1 x
      exact mulVec_mulVec x L (A n)
    rw [networkLipschitzBound_succ, e, matrixLipschitzBound,
      networkLipschitzBound_matrixWeightPi A α n (L * A n), norm_mulVecLin_eq L]
    exact congrArg (fun t ↦ (1 - α n) * matrixLipschitzBound A α n (L * A n) +
      α n * rowSumNorm L * t) (networkLipschitzBound_matrixWeightPi A α n (A n))

/-- The matrix Lipschitz bound commutes with `ℚ → ℝ`. -/
theorem ratCast_matrixLipschitzBound (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℚ) (α : ℕ → ℚ) :
    ∀ (n : ℕ) {p : Type} [Fintype p] (L : Matrix p (ι n) ℚ),
      ((matrixLipschitzBound A α n L : ℚ) : ℝ) =
        matrixLipschitzBound (fun k ↦ (A k).map (↑)) (fun k ↦ (α k : ℝ)) n (L.map (↑))
  | 0, _, _, L => ratCast_rowSumNorm L
  | n + 1, _, _, L => by
    have e : (L * A n).map (Rat.cast : ℚ → ℝ) = L.map Rat.cast * (A n).map Rat.cast :=
      Matrix.map_mul (f := Rat.castHom ℝ)
    rw [matrixLipschitzBound, matrixLipschitzBound, Rat.cast_add, Rat.cast_mul, Rat.cast_mul,
      Rat.cast_mul, Rat.cast_sub, Rat.cast_one, ratCast_matrixLipschitzBound A α n,
      ratCast_matrixLipschitzBound A α n, ratCast_rowSumNorm, e]

variable [∀ k, DecidableEq (ι k)]

/-- **The robustness test by a Lipschitz bound**, for a network of `n` layers with rational data
followed by a linear layer `z ↦ A n z + b n` (the logits): for every class `j ≠ y`, the margin
`(A n y - A n j) ⬝ᵥ z₀ + (b n y - b n j)` at the output `z₀` of the hidden layers at `x₀`
exceeds `θ ε`, where `θ` is the matrix Lipschitz bound of the hidden layers followed by the row
`A n y - A n j`. -/
def lipschitzRobustTest (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℚ) (b : ∀ k, ι (k + 1) → ℚ)
    (τ : ∀ k, ι (k + 1) → ℚ → ℚ) (α : ℕ → ℚ) (n : ℕ) (x₀ : ι 0 → ℚ) (ε : ℚ) (y : ι (n + 1)) :
    Bool :=
  decide (∀ j, j ≠ y → matrixLipschitzBound A α n (Matrix.of fun _ : Fin 1 ↦ A n y - A n j) * ε <
    (A n y - A n j) ⬝ᵥ matrixNetwork A b τ n x₀ + (b n y - b n j))

/-- **Soundness of the Lipschitz robustness test**: if `lipschitzRobustTest A b τ α n x₀ ε y`
returns `true`, the activations of the first `n` layers are `α k`-averaged
([CombettesPesquet2020b, Theorem 4.2][CombettesPesquet2020b], with
`ConvexAnalysis.isNormAveraged_pi` for the sup norm) and agree with `τ k` on `ℚ`, and the last
layer has a common strictly increasing activation `g` (for logits the identity), then every `x`
with `‖x - x₀‖ ≤ ε` in the sup norm is assigned the class `y` by the layered network on
`ι k → ℝ`. -/
theorem layeredNetwork_lt_of_lipschitzRobustTest (A : ∀ k, Matrix (ι (k + 1)) (ι k) ℚ)
    (b : ∀ k, ι (k + 1) → ℚ) (τ : ∀ k, ι (k + 1) → ℚ → ℚ) (σ : ∀ k, ι (k + 1) → ℝ → ℝ)
    {α : ℕ → ℚ} {n : ℕ} (hα : ∀ k < n, (α k : ℝ) ∈ Icc 0 1)
    (hσ : ∀ k < n, ∀ i, IsNormAveraged (α k) (σ k i))
    (hστ : ∀ k < n, ∀ i (q : ℚ), σ k i q = τ k i q) {g : ℝ → ℝ} (hg : StrictMono g)
    (hσn : ∀ i, σ n i = g) {x₀ : ι 0 → ℚ} {ε : ℚ} {y : ι (n + 1)}
    (h : lipschitzRobustTest A b τ α n x₀ ε y = true)
    {x : ι 0 → ℝ} (hx : ‖x - fun i ↦ (x₀ i : ℝ)‖ ≤ ε) {j : ι (n + 1)} (hj : j ≠ y) :
    layeredNetwork (H := fun k ↦ ι k → ℝ) (matrixWeightPi fun k ↦ (A k).map (↑))
        (fun k i ↦ (b k i : ℝ)) (fun k z i ↦ σ k i (z i)) (n + 1) x j <
      layeredNetwork (H := fun k ↦ ι k → ℝ) (matrixWeightPi fun k ↦ (A k).map (↑))
        (fun k i ↦ (b k i : ℝ)) (fun k z i ↦ σ k i (z i)) (n + 1) x y := by
  have ht := of_decide_eq_true h j hj
  set a : ι n → ℚ := A n y - A n j
  set Lq : Matrix (Fin 1) (ι n) ℚ := Matrix.of fun _ ↦ a
  set L := LinearMap.toContinuousLinearMap (Lq.map (Rat.cast : ℚ → ℝ)).mulVecLin
  have hR : ∀ k < n, IsNormAveraged (α k : ℝ) fun (z : ι (k + 1) → ℝ) i ↦ σ k i (z i) :=
    fun k hk ↦ isNormAveraged_pi (hα k hk) (hσ k hk)
  have hlip := norm_apply_layeredNetwork_sub_le (H := fun k ↦ ι k → ℝ)
    (W := matrixWeightPi fun k ↦ (A k).map (↑)) (b := fun k i ↦ (b k i : ℝ)) n L hR x
    (fun i ↦ (x₀ i : ℝ))
  have hθ := networkLipschitzBound_matrixWeightPi (fun k ↦ (A k).map (↑)) (fun k ↦ (α k : ℝ)) n
    (Lq.map (Rat.cast : ℚ → ℝ))
  rw [← ratCast_matrixLipschitzBound] at hθ
  have h₀ := networkLipschitzBound_nonneg (W := matrixWeightPi fun k ↦ (A k).map (↑)) n L hα
  rw [layeredNetwork_matrixWeightPi, matrixNetwork_ratCast A b τ σ hστ] at hlip
  rw [layeredNetwork_matrixWeightPi]
  set z := matrixNetwork (fun k ↦ (A k).map (↑)) (fun k i ↦ (b k i : ℝ)) σ n x
  set z₀ := matrixNetwork A b τ n x₀
  have hcomp : ∀ w : ι n → ℝ, L w 0 = (fun m ↦ (a m : ℝ)) ⬝ᵥ w := fun w ↦ rfl
  have h1 : |(fun m ↦ (a m : ℝ)) ⬝ᵥ z - (fun m ↦ (a m : ℝ)) ⬝ᵥ fun i ↦ (z₀ i : ℝ)| ≤
      ((matrixLipschitzBound A α n Lq : ℚ) : ℝ) * ε := by
    rw [← hcomp, ← hcomp]
    calc _ = ‖(L z - L fun i ↦ (z₀ i : ℝ)) 0‖ := rfl
      _ ≤ ‖L z - L fun i ↦ (z₀ i : ℝ)‖ := norm_le_pi_norm _ 0
      _ ≤ _ := hlip
      _ ≤ _ := mul_le_mul hθ.le hx (norm_nonneg _) (h₀.trans hθ.le)
  have hcast : ((matrixLipschitzBound A α n Lq * ε : ℚ) : ℝ) <
      ((a ⬝ᵥ z₀ + (b n y - b n j) : ℚ) : ℝ) := by exact_mod_cast ht
  have e₀ : ((a ⬝ᵥ z₀ : ℚ) : ℝ) = (fun m ↦ (a m : ℝ)) ⬝ᵥ fun i ↦ (z₀ i : ℝ) := by
    simp [dotProduct]
  have e : (fun m ↦ (a m : ℝ)) ⬝ᵥ z = ((A n).map (↑) *ᵥ z) y - ((A n).map (↑) *ᵥ z) j := by
    simp [a, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [Rat.cast_add, e₀, Rat.cast_mul] at hcast
  rw [matrixNetwork_succ]
  simp only [hσn]
  push_cast at hcast
  exact hg (by linarith [(abs_le.1 h1).1])

end Lipschitz

/-! ### A toy classifier -/

namespace ToyClassifier

/-- The widths `2, 3, 2, 2, …` of the toy classifier. -/
abbrev width : ℕ → ℕ
  | 1 => 3
  | _ => 2

/-- The weights of the toy classifier: `[[1, -1], [-1, 1], [1/2, 1/2]]`, then
`[[1, -1, 1/2], [-1, 1, 1/4]]`. -/
def weight : ∀ k, Matrix (Fin (width (k + 1))) (Fin (width k)) ℚ
  | 0 => !![1, -1; -1, 1; 1 / 2, 1 / 2]
  | 1 => !![1, -1, 1 / 2; -1, 1, 1 / 4]
  | _ + 2 => 0

/-- The biases of the toy classifier: `(0, 0, -1/4)`, then `0`. -/
def bias : ∀ k, Fin (width (k + 1)) → ℚ
  | 0 => ![0, 0, -1 / 4]
  | _ + 1 => 0

/-- The activations of the toy classifier over `ℚ`: ReLU in the hidden layer, the identity in
the output layer. -/
def activation : ∀ k, Fin (width (k + 1)) → ℚ → ℚ
  | 0 => fun _ t ↦ max t 0
  | _ + 1 => fun _ t ↦ t

/-- The activations of the toy classifier over `ℝ`: ReLU in the hidden layer, the identity in
the output layer. -/
noncomputable def realActivation : ∀ k, Fin (width (k + 1)) → ℝ → ℝ
  | 0 => fun _ t ↦ max t 0
  | _ + 1 => fun _ t ↦ t

/-- **The toy classifier** `ℝ² → ℝ²` on Euclidean spaces: a hidden layer of three ReLU neurons and
two outputs (logits). -/
noncomputable def network : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  layeredNetwork (matrixWeight (ι := fun k ↦ Fin (width k)) fun k ↦ (weight k).map (↑))
    (fun k ↦ WithLp.toLp 2 fun i ↦ (bias k i : ℝ)) (fun k ↦ separableActivation (realActivation k))
    2

/-- The toy classifier on `Fin 2 → ℝ` with the sup norm. -/
noncomputable def networkPi : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  layeredNetwork (H := fun k ↦ Fin (width k) → ℝ)
    (matrixWeightPi (ι := fun k ↦ Fin (width k)) fun k ↦ (weight k).map (↑))
    (fun k i ↦ (bias k i : ℝ)) (fun k z i ↦ realActivation k i (z i)) 2

/-- The input point `x₀ = (1/2, -1/4)`, classified as `0`. -/
def center : Fin 2 → ℚ := ![1 / 2, -1 / 4]

/-- The activations of the hidden layer are monotone. -/
theorem monotone_realActivation : ∀ k < 1, ∀ i, Monotone (realActivation k i)
  | 0, _, _ => fun _ _ h ↦ max_le_max h le_rfl

/-- The activations of the hidden layer agree with their rational versions on `ℚ`. -/
theorem realActivation_ratCast : ∀ k < 1, ∀ i (q : ℚ), realActivation k i q = activation k i q
  | 0, _, _, q => by simp [realActivation, activation]

/-- **The toy classifier is robust at `x₀` with radius `0.37` in the sup norm**: every input `x`
with `|x i - x₀ i| ≤ 0.37` is classified as `0`, by interval bound propagation over `ℚ`
(`ConvexAnalysis.ibpRobustTest`) evaluated by the kernel in about `0.04` seconds. IBP is exact
on this network: the lower bound of the margin over the box of radius `ε < 3/8` is `3/2 - 4 ε`,
so the test succeeds for every `ε < 3/8` (`0.37` is a chosen radius) and fails at `3/8`; no
radius `≥ 3/8` has the property (`ConvexAnalysis.ToyClassifier.network_tie`). -/
theorem network_one_lt_zero (x : EuclideanSpace ℝ (Fin 2))
    (hx : ∀ i, |x i - center i| ≤ 37 / 100) : network x 1 < network x 0 :=
  layeredNetwork_lt_of_ibpRobustTest (ι := fun k ↦ Fin (width k)) weight bias activation
    realActivation (n := 1) monotone_realActivation realActivation_ratCast (g := id)
    strictMono_id (fun _ ↦ rfl) (l := fun i ↦ center i - 37 / 100)
    (u := fun i ↦ center i + 37 / 100) (y := 0) (by decide +kernel)
    (fun i ↦ by have := abs_le.1 (hx i); push_cast; constructor <;> linarith) (j := 1)
    (by decide)

/-- ReLU, the activation of the hidden layer, is `1/2`-averaged (firmly nonexpansive). -/
theorem isNormAveraged_realActivation :
    ∀ k < 1, ∀ i, IsNormAveraged ((1 / 2 : ℚ) : ℝ) (realActivation k i)
  | 0, _, _ => by
    rw [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num]
    exact isProxActivation_relu.isFirmlyNonexpansive.isAveraged.isNormAveraged

/-- The two forms of the toy classifier agree: `networkPi` on the coordinates of `x` is the
coordinates of `network x`. -/
theorem networkPi_ofLp (x : EuclideanSpace ℝ (Fin 2)) :
    networkPi (WithLp.ofLp x) = WithLp.ofLp (network x) := by
  rw [networkPi, network, layeredNetwork_matrixWeightPi, ofLp_layeredNetwork_matrixWeight]

/-- **The toy classifier is robust at `x₀` with radius `1/6` in the sup norm, by its Lipschitz
bound**, stated for `networkPi` on `Fin 2 → ℝ`: the bound `θ = 33/4` of
[CombettesPesquet2020b, Theorem 4.2][CombettesPesquet2020b] for the hidden layer followed by the
difference of the two output rows (`α = 1/2` for ReLU), and the margin `3/2` at `x₀`, certify
every radius below `3/2 / θ = 2/11` (`ConvexAnalysis.lipschitzRobustTest`, evaluated by the
kernel in about `0.03` seconds). The product of the norms of the two factors,
`17/4 · 2 = 17/2`, is a weaker bound. -/
theorem networkPi_one_lt_zero (x : Fin 2 → ℝ) (hx : ‖x - fun i ↦ (center i : ℝ)‖ ≤ 1 / 6) :
    networkPi x 1 < networkPi x 0 :=
  layeredNetwork_lt_of_lipschitzRobustTest (ι := fun k ↦ Fin (width k)) weight bias activation
    realActivation (α := fun _ ↦ 1 / 2) (n := 1) (fun _ _ ↦ by norm_num)
    isNormAveraged_realActivation realActivation_ratCast (g := id) strictMono_id (fun _ ↦ rfl)
    (x₀ := center) (ε := 1 / 6) (y := 0) (by decide +kernel) (hx.trans_eq (by norm_num))
    (j := 1) (by decide)

/-- **The Lipschitz certificate for `network`**: every input `x` with `|x i - x₀ i| ≤ 1/6` is
classified as `0`, the statement of `ConvexAnalysis.ToyClassifier.network_one_lt_zero` with the
radius of the Lipschitz bound (`ConvexAnalysis.ToyClassifier.networkPi_one_lt_zero`). -/
theorem network_one_lt_zero_by_lipschitz (x : EuclideanSpace ℝ (Fin 2))
    (hx : ∀ i, |x i - center i| ≤ 1 / 6) : network x 1 < network x 0 := by
  have h := networkPi_one_lt_zero (WithLp.ofLp x)
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by simpa [Real.norm_eq_abs] using hx i)
  rw [networkPi_ofLp] at h
  exact h

/-! The tests at the limits, evaluated by the kernel: the Lipschitz bound is `33/4`, the
Lipschitz test fails at the radius `2/11` and the IBP test at `3/8`. -/

example : matrixLipschitzBound (ι := fun k ↦ Fin (width k)) weight (fun _ ↦ (1 / 2 : ℚ)) 1
    (Matrix.of fun _ : Fin 1 ↦ weight 1 0 - weight 1 1) = 33 / 4 := by
  decide +kernel

example : lipschitzRobustTest (ι := fun k ↦ Fin (width k)) weight bias activation (fun _ ↦ 1 / 2)
    1 center (2 / 11) 0 = false := by
  decide +kernel

example : ibpRobustTest (ι := fun k ↦ Fin (width k)) weight bias activation 1
    (fun i ↦ center i - 3 / 8) (fun i ↦ center i + 3 / 8) 0 = false := by
  decide +kernel

/-- The margin of the toy classifier as an explicit expression in the input. -/
theorem network_sub_eq (x : EuclideanSpace ℝ (Fin 2)) :
    network x 0 - network x 1 =
      2 * max (x 0 - x 1) 0 - 2 * max (x 1 - x 0) 0 + max ((x 0 + x 1) / 2 - 1 / 4) 0 / 4 := by
  have h := ofLp_layeredNetwork_matrixWeight (ι := fun k ↦ Fin (width k))
    (fun k ↦ (weight k).map (Rat.cast : ℚ → ℝ)) (fun k i ↦ (bias k i : ℝ)) realActivation 2 x
  rw [network, h]
  simp only [matrixNetwork_succ, matrixNetwork_zero, id_eq, mulVec, dotProduct]
  -- The sums run over `Fin (width 1)` and `Fin (width 0)`, which are `Fin 3` and `Fin 2` only up
  -- to unfolding `width`; `rw` and `simp` do not see this, `erw` does.
  erw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [weight, bias, realActivation, map_apply]
  erw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  ring_nf

/-- **The radius `3/8` is not certified by any method**: at `(1/8, 1/8)`, at distance `3/8` from
`x₀` in the sup norm, the two outputs are equal. -/
theorem network_tie : network (WithLp.toLp 2 ![1 / 8, 1 / 8]) 0 =
    network (WithLp.toLp 2 ![1 / 8, 1 / 8]) 1 := by
  rw [← sub_eq_zero, network_sub_eq]
  norm_num

/-- **The statement of `ConvexAnalysis.ToyClassifier.network_one_lt_zero` by `dyadic_bound`**:
the tactic proves the bound on the explicit margin
`ConvexAnalysis.ToyClassifier.network_sub_eq` over the box by dyadic branch and bound, with ReLU
written as `max t 0 = (t + |t|) / 2`; the kernel checks it in about `1.25` seconds. -/
theorem network_one_lt_zero_by_dyadicBound (x : EuclideanSpace ℝ (Fin 2))
    (hx : ∀ i, |x i - center i| ≤ 37 / 100) : network x 1 < network x 0 := by
  have key : ∀ z : Fin 2 → ℝ, z ∈ Icc ![13 / 100, -62 / 100] ![87 / 100, 12 / 100] →
      0 < 2 * max (z 0 - z 1) 0 - 2 * max (z 1 - z 0) 0 + max ((z 0 + z 1) / 2 - 1 / 4) 0 / 4 := by
    dyadic_bound (maxBoxes := 3000)
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  simp only [center] at h0 h1
  norm_num at h0 h1
  have := key (WithLp.ofLp x) ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
    fun i ↦ by fin_cases i <;> simp <;> linarith⟩
  rw [← sub_pos, network_sub_eq]
  exact this

end ToyClassifier

end ConvexAnalysis
