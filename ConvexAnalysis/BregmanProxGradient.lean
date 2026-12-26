/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.AcceleratedVariants
public import ConvexAnalysis.LegendreFunction
public import ConvexAnalysis.MirrorDescent

/-!
# The Bregman proximal gradient method and relative smoothness

The proximal gradient method for `F = f + g` replaces `f` by its linearization at `x k` plus
`‖x - x k‖² / (2 t)`. The method of this file, called the non-Euclidean proximal gradient method in
[Beck, Section 10.9.2][Beck], takes the Bregman distance `B(x, x k)` of a function `w` in place of
the half squared norm. Its analysis needs no norm: it suffices that `f` is smooth **relative** to
`w`, that is, `D_f (x, y) ≤ L B(x, y)` for the Bregman distances of `f` and `w`
([Bauschke, Bolte and Teboulle][BauschkeBolteTeboulle2017], [Lu, Freund and
Nesterov][LuFreundNesterov2018]).
An `L`-Lipschitz derivative and a strongly convex `w` are a special case.

## Main statements

Throughout, `C` is a set of a real normed space (the domain of `g`, in general of `F`), and the
steps are mirror steps with the derivative of `f`,
`IsMirrorStep C g w' (t k) (f' (x k)) (x k) (x (k + 1))`.

* `ConvexAnalysis.convexOn_const_mul_sub_iff`: `L w - f` is convex on `C` iff
  `D_f (x, y) ≤ L B(x, y)` on `C`, **the descent lemma for relative smoothness**
  [BauschkeBolteTeboulle2017, Lemma 1][BauschkeBolteTeboulle2017]; an `L`-Lipschitz derivative and a
  `σ`-strongly convex `w` give the constant `L / σ`
  (`ConvexAnalysis.Convex.bregmanDist_le_div_mul_bregmanDist`).
* `ConvexAnalysis.IsMirrorStep.mul_add_sub_add_le`: the **inequality of one step**, for all `f`,
  `g`, `w` and without convexity or differentiability.
* `ConvexAnalysis.bregmanProxGrad_antitone`, `ConvexAnalysis.bregmanProxGrad_sub_le`: the values
  `F (x k)` are nonincreasing, and `F (x N) - F u ≤ B(u, x 0) / ∑ t k` for every `u ∈ C`
  [Beck, Theorem 10.81][Beck]. With constant steps `1 / L` the bound is `L B(u, x 0) / N`
  (`ConvexAnalysis.bregmanProxGrad_sub_le_of_const`), with backtracking (procedure B5)
  `ConvexAnalysis.bregmanProxGrad_sub_le_of_backtrack` and
  `ConvexAnalysis.bregmanProxGrad_sub_le_of_backtrack_norm`.
* **Linear rates** if `f` is also strongly convex relative to `w`, `μ B(x, y) ≤ D_f (x, y)`:
  `ConvexAnalysis.bregmanProxGrad_pow_sub_one_mul_le`,
  `ConvexAnalysis.bregmanProxGrad_sub_le_div_pow_sub_one` and
  `ConvexAnalysis.bregmanProxGrad_sub_le_sub_mul_div`
  [LuFreundNesterov2018, Theorem 3.1][LuFreundNesterov2018],
  `ConvexAnalysis.bregmanProxGrad_sub_le_pow` and, for the distance to a minimizer,
  `ConvexAnalysis.bregmanProxGrad_bregmanDist_le_pow`.
* `ConvexAnalysis.bregmanProxGrad_exists_tendsto`: **the iterates converge** to a minimizer in
  finite dimension, for a closed set `C` and a strongly convex `w` with a continuity property of `B`
  at the minimizers.
* `ConvexAnalysis.IsLegendre.exists_forall_isMirrorStep`,
  `ConvexAnalysis.IsLegendre.exists_forall_isMirrorStep_of_isCofinite`: **runs exist** for Legendre
  functions `ω` without strong convexity; on a normed space, if the functions that the steps
  minimize have bounded sublevel sets,
  `ConvexAnalysis.IsEssentiallySmooth.exists_forall_isMirrorStep_of_isBounded`.

Concrete methods, with explicit steps, are in `BregmanProxGradientExamples.lean`.

## Implementation notes

**Relative smoothness is an inequality** between Bregman distances, not a predicate, as smoothness
is elsewhere in the library. The rates use it only at the pairs `(x (k + 1), x k)`, in the form
`t k D_f (x (k + 1), x k) ≤ B(x (k + 1), x k)`, which also covers backtracking. The equivalent
conditions with `L w - f` are for a convex set with derivatives at all its points, for instance an
open convex one.

**Hypotheses.** `f` and `w` are convex on `C` and have derivatives within `C` at the iterates. Beck
assumes `f` closed and convex with an `L`-Lipschitz gradient on the interior of its domain, which
contains `dom g`, and `ω + δ_(dom g)` `1`-strongly convex; strong convexity of `w` is used only for
the Lipschitz condition. `g` is any function on `C`, since its convexity is used only for the
existence of the steps, and `u` is any point of `C`, not only a minimizer.

**The steps are well defined.** Beck derives this from his Lemma 9.7, which is false as stated
(`ConvexAnalysis.exists_isMinOn_add_subdifferential_eq_empty`). His claim in Section 10.9.2 is true:
it is made for `x k ∈ dom g ∩ dom ∂ω`, and this point is the common point that the lemma lacks. It
is `ConvexAnalysis.exists_forall_isMirrorStep_mem_interior` with `G k y = f' y`, and
`ConvexAnalysis.IsEssentiallySmooth.exists_forall_isMirrorStep`. His assumptions do not imply that a
start in `dom g ∩ dom ∂ω` exists: for `ω x = x log x` and `g = δ_{0}` this set is empty.

**Longer steps.** Bauschke, Bolte and Teboulle allow steps up to `(1 + α) / L`, where `α ∈ [0, 1]`
is the symmetry coefficient of `w`; their rate is for steps `(1 + α) / (2 L) ≤ 1 / L`. The steps
beyond `1 / L` are not formalized.

**Not formalized**: the dual averaging scheme of Lu, Freund and Nesterov; accelerated and stochastic
methods.

**Related work.** Mathlib has no Bregman distances, no relative smoothness and no proximal gradient
method, and no pull request proposes them (searched on 2026-12-26 for Bregman, relative smoothness,
proximal gradient). optlib proves the proximal gradient method in the Euclidean case. ReasBook
(branch `v4.30.0`, `Chap10/Theorem_10_72.lean`) proves [Beck, Theorem 10.81][Beck] on
finite-dimensional inner product spaces, with the norm of the inner product, for minimizers and both
step rules; it has no relative smoothness. Nothing is adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], MOS-SIAM Series on Optimization, SIAM,
  2017, Section 10.9.2.
* [H. H. Bauschke, J. Bolte, M. Teboulle, *A descent lemma beyond Lipschitz gradient continuity:
  first-order methods revisited and applications*][BauschkeBolteTeboulle2017], Math. Oper. Res. 42,
  2017 (the numbers are those of the authors' version).
* [H. Lu, R. M. Freund, Yu. Nesterov, *Relatively smooth convex optimization by first-order methods,
  and applications*][LuFreundNesterov2018], SIAM J. Optim. 28, 2018 (the numbers are those of
  arXiv:1610.05708v3).

## Tags

Bregman distance, proximal gradient method, mirror descent, relative smoothness, NoLips, linear
convergence, backtracking
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace Gradient

namespace ConvexAnalysis

section RelativeSmoothness

/-! ### Relative smoothness -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f w : E → ℝ}
  {f' w' : E → StrongDual ℝ E} {L μ σ : ℝ} {x y : E}

/-- The Bregman distance of a linear combination `a w + b f`. -/
theorem bregmanDist_const_mul_add (a b : ℝ) (w f : E → ℝ) (w' f' : E → StrongDual ℝ E) (x y : E) :
    bregmanDist (fun z ↦ a * w z + b * f z) (fun z ↦ a • w' z + b • f' z) x y =
      a * bregmanDist w w' x y + b * bregmanDist f f' x y := by
  simp only [bregmanDist, add_apply, smul_apply, smul_eq_mul]
  ring

/-- **The descent lemma for relative smoothness**
[BauschkeBolteTeboulle2017, Lemma 1][BauschkeBolteTeboulle2017], also in
[LuFreundNesterov2018, Proposition 1.1][LuFreundNesterov2018]: if `f` and `w` have derivatives
within the convex set `C` at all its points, then `L w - f` is convex on `C` iff
`f x ≤ f y + f' y (x - y) + L B(x, y)`, that is `D_f (x, y) ≤ L B(x, y)`, for all `x, y ∈ C`.
Neither function needs to be convex. -/
theorem convexOn_const_mul_sub_iff (hC : Convex ℝ C)
    (hf' : ∀ y ∈ C, HasFDerivWithinAt f (f' y) C y)
    (hw' : ∀ y ∈ C, HasFDerivWithinAt w (w' y) C y) :
    ConvexOn ℝ C (fun z ↦ L * w z - f z) ↔
      ∀ x ∈ C, ∀ y ∈ C, bregmanDist f f' x y ≤ L * bregmanDist w w' x y := by
  have e : (fun z ↦ L * w z - f z) = fun z ↦ L * w z + (-1) * f z := by
    funext z
    ring
  rw [e, convexOn_iff_forall_bregmanDist_nonneg (w := fun z ↦ L * w z + (-1) * f z) hC
    fun y hy ↦ ((hw' y hy).const_mul L).add ((hf' y hy).const_mul (-1))]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [bregmanDist_const_mul_add]
  constructor <;> intro h <;> linarith

/-- **Relative strong convexity** [LuFreundNesterov2018, Proposition 1.1][LuFreundNesterov2018]: if
`f` and `w` have derivatives within the convex set `C` at all its points, then `f - μ w` is convex
on `C` iff `μ B(x, y) ≤ D_f (x, y)` for all `x, y ∈ C`. -/
theorem convexOn_sub_const_mul_iff (hC : Convex ℝ C)
    (hf' : ∀ y ∈ C, HasFDerivWithinAt f (f' y) C y)
    (hw' : ∀ y ∈ C, HasFDerivWithinAt w (w' y) C y) :
    ConvexOn ℝ C (fun z ↦ f z - μ * w z) ↔
      ∀ x ∈ C, ∀ y ∈ C, μ * bregmanDist w w' x y ≤ bregmanDist f f' x y := by
  have e : (fun z ↦ f z - μ * w z) = fun z ↦ (-μ) * w z + 1 * f z := by
    funext z
    ring
  rw [e, convexOn_iff_forall_bregmanDist_nonneg (w := fun z ↦ (-μ) * w z + 1 * f z) hC
    fun y hy ↦ ((hw' y hy).const_mul (-μ)).add ((hf' y hy).const_mul 1)]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [bregmanDist_const_mul_add]
  constructor <;> intro h <;> linarith

/-- The descent lemma in terms of the Bregman distance: `D_f (x, y) ≤ L / 2 ‖x - y‖²` for `x, y` in
the convex set `C`, if `f` has an `L`-Lipschitz derivative within `C`. -/
theorem Convex.bregmanDist_le_of_lipschitz (hC : Convex ℝ C)
    (hf' : ∀ y ∈ C, HasFDerivWithinAt f (f' y) C y)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hx : x ∈ C) (hy : y ∈ C) :
    bregmanDist f f' x y ≤ L / 2 * ‖x - y‖ ^ 2 := by
  have h := Convex.descent_lemma_fderiv hC hf' (fun z hz ↦ hL z hz y hy) hy hx
  rw [bregmanDist]
  linarith

/-- **A Lipschitz derivative gives relative smoothness**: if `f` has an `L`-Lipschitz derivative
within the convex set `C`, `L ≥ 0`, and `w` is `σ`-strongly convex on `C`, `σ > 0`, for the same
norm, then `D_f (x, y) ≤ L / σ B(x, y)`. -/
theorem Convex.bregmanDist_le_div_mul_bregmanDist (hw : StrongConvexOn C σ w) (hσ : 0 < σ)
    (hf' : ∀ y ∈ C, HasFDerivWithinAt f (f' y) C y) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hx : x ∈ C) (hy : y ∈ C)
    (hw' : HasFDerivWithinAt w (w' y) C y) :
    bregmanDist f f' x y ≤ L / σ * bregmanDist w w' x y := by
  refine (Convex.bregmanDist_le_of_lipschitz hw.1 hf' hL hx hy).trans ?_
  have h := mul_le_mul_of_nonneg_left (StrongConvexOn.le_bregmanDist hw hx hy hw')
    (div_nonneg hL0 hσ.le)
  refine le_trans (le_of_eq ?_) h
  field_simp

end RelativeSmoothness

section Method

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f g w : E → ℝ}
  {f' w' : E → StrongDual ℝ E} {L μ σ s : ℝ}

/-! ### The inequality of one step and the sublinear rate -/

/-- **The inequality of one Bregman proximal gradient step**, more general than
[BauschkeBolteTeboulle2017, Lemma 5][BauschkeBolteTeboulle2017] (it keeps the term `t D_f (u, x)`
and needs no convexity) and used in the proof of [Beck, Theorem 10.81][Beck]: for a mirror step from
`x` to `x'` with the functional `f' x` and the additional term `g`, and every `u ∈ C`,
`t (F x' - F u) + t D_f (u, x) + (B(x', x) - t D_f (x', x)) ≤ B(u, x) - B(u, x')`, `F = f + g`. It
holds for all functions and maps. For convex `f` the second term is nonnegative, and the third is if
`f` is smooth relative to `w` and `t ≤ 1 / L`. -/
theorem IsMirrorStep.mul_add_sub_add_le {t : ℝ} {x x' u : E}
    (hs : IsMirrorStep C g w' t (f' x) x x') (hu : u ∈ C) :
    t * (f x' + g x' - (f u + g u)) + t * bregmanDist f f' u x +
        (bregmanDist w w' x' x - t * bregmanDist f f' x' x) ≤
      bregmanDist w w' u x - bregmanDist w w' u x' := by
  have h1 := hs.2 u hu
  have h2 := bregmanDist_add_bregmanDist_sub w w' x' x u
  have h3 : f' x (u - x') = f' x (u - x) - f' x (x' - x) := by
    rw [← map_sub]
    congr 1
    abel
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at h1 h2
  rw [h3] at h1
  have h4 : bregmanDist f f' u x = f u - f x - f' x (u - x) := rfl
  have h5 : bregmanDist f f' x' x = f x' - f x - f' x (x' - x) := rfl
  rw [h4, h5]
  linarith

/-- **One step does not increase the value** [Beck, Theorem 10.81 (a)][Beck]: let `w` be
convex on `C` with derivative `w' x'` within `C` at the new point `x'`, `x ∈ C`, `t > 0` and
`t D_f (x', x) ≤ B(x', x)`. Then `F x' ≤ F x`. No convexity of `f` or `g` is needed. -/
theorem IsMirrorStep.add_le_add {t : ℝ} {x x' : E} (hs : IsMirrorStep C g w' t (f' x) x x')
    (hw : ConvexOn ℝ C w) (hx : x ∈ C) (hw' : HasFDerivWithinAt w (w' x') C x') (ht : 0 < t)
    (hdesc : t * bregmanDist f f' x' x ≤ bregmanDist w w' x' x) : f x' + g x' ≤ f x + g x := by
  have h1 := hs.mul_add_sub_add_le (f := f) (w := w) hx
  have h2 := ConvexOn.bregmanDist_nonneg hw hx hs.1 hw'
  rw [bregmanDist_self, bregmanDist_self] at h1
  have h3 : t * (f x' + g x' - (f x + g x)) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right h3 ht]

variable {t : ℕ → ℝ} {x : ℕ → E} {u : E} {N : ℕ}

/-- **The values are nonincreasing** [Beck, Theorem 10.81 (a)][Beck], over the first `N`
steps: `F (x j) ≤ F (x i)` for `i ≤ j ≤ N`. -/
theorem bregmanProxGrad_antitone (hw : ConvexOn ℝ C w) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C g w' (t k) (f' (x k)) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (ht : ∀ k < N, 0 < t k)
    (hdesc : ∀ k < N, t k * bregmanDist f f' (x (k + 1)) (x k) ≤ bregmanDist w w' (x (k + 1)) (x k))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : f (x j) + g (x j) ≤ f (x i) + g (x i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hk : k < N := hj
    exact ((hx k hk).add_le_add hw (mem_of_forall_isMirrorStep hx0 hx k hk.le) (hw' _ hj) (ht k hk)
      (hdesc k hk)).trans (ih hk.le)

/-- **The rate of the Bregman proximal gradient method** [Beck, Theorem 10.81 (b)][Beck], for
arbitrary steps: let `f` and `w` be convex on `C` with derivatives within `C` at the iterates,
`x 0 ∈ C`, `t k > 0` and `t k D_f (x (k + 1), x k) ≤ B(x (k + 1), x k)` for `k < N`, `0 < N`. Then
`F (x N) - F u ≤ B(u, x 0) / ∑_{k < N} t k` for every `u ∈ C`. [Beck] has constant steps or
backtracking, a strongly convex `ω` and a minimizer `u`. -/
theorem bregmanProxGrad_sub_le (hf : ConvexOn ℝ C f) (hw : ConvexOn ℝ C w) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C g w' (t k) (f' (x k)) (x k) (x (k + 1)))
    (hf' : ∀ k < N, HasFDerivWithinAt f (f' (x k)) C (x k))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (ht : ∀ k < N, 0 < t k)
    (hdesc : ∀ k < N, t k * bregmanDist f f' (x (k + 1)) (x k) ≤ bregmanDist w w' (x (k + 1)) (x k))
    (hu : u ∈ C) (hN : 0 < N) :
    f (x N) + g (x N) - (f u + g u) ≤ bregmanDist w w' u (x 0) / ∑ k ∈ range N, t k := by
  have hmem := mem_of_forall_isMirrorStep hx0 hx
  rw [le_div_iff₀' (sum_pos (fun k hk ↦ ht k (Finset.mem_range.1 hk)) ⟨0, Finset.mem_range.2 hN⟩),
    sum_mul]
  have h1 : ∀ k ∈ range N, t k * (f (x N) + g (x N) - (f u + g u)) ≤
      bregmanDist w w' u (x k) - bregmanDist w w' u (x (k + 1)) := fun k hk ↦ by
    have hk := Finset.mem_range.1 hk
    have h2 := (hx k hk).mul_add_sub_add_le (f := f) (w := w) hu
    have h3 := mul_nonneg (ht k hk).le
      (ConvexOn.bregmanDist_nonneg hf hu (hmem k hk.le) (hf' k hk))
    have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_right (bregmanProxGrad_antitone hw hx0 hx hw'
      ht hdesc (Nat.succ_le_of_lt hk) le_rfl) (f u + g u)) (ht k hk).le
    linarith [hdesc k hk]
  refine (sum_le_sum h1).trans ?_
  rw [sum_range_sub' fun k ↦ bregmanDist w w' u (x k)]
  linarith [ConvexOn.bregmanDist_nonneg hw hu (hmem N le_rfl) (hw' N le_rfl)]

/-- `ConvexAnalysis.bregmanProxGrad_sub_le` for steps with the lower bound `s > 0`:
`F (x N) - F u ≤ B(u, x 0) / (s N)`. -/
theorem bregmanProxGrad_sub_le_of_le (hf : ConvexOn ℝ C f) (hw : ConvexOn ℝ C w) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C g w' (t k) (f' (x k)) (x k) (x (k + 1)))
    (hf' : ∀ k < N, HasFDerivWithinAt f (f' (x k)) C (x k))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (hs : 0 < s) (ht : ∀ k < N, s ≤ t k)
    (hdesc : ∀ k < N, t k * bregmanDist f f' (x (k + 1)) (x k) ≤ bregmanDist w w' (x (k + 1)) (x k))
    (hu : u ∈ C) (hN : 0 < N) :
    f (x N) + g (x N) - (f u + g u) ≤ bregmanDist w w' u (x 0) / (s * N) := by
  refine (bregmanProxGrad_sub_le hf hw hx0 hx hf' hw' (fun k hk ↦ hs.trans_le (ht k hk)) hdesc hu
    hN).trans ?_
  refine div_le_div_of_nonneg_left (ConvexOn.bregmanDist_nonneg hw hu hx0 (hw' 0 (Nat.zero_le N)))
    (by positivity) ?_
  have h := sum_le_sum fun k hk ↦ ht k (Finset.mem_range.1 hk)
  rw [sum_const, card_range, nsmul_eq_mul] at h
  linarith

/-- **The rate with constant steps under relative smoothness**
[LuFreundNesterov2018, Theorem 3.1][LuFreundNesterov2018], case `μ = 0`, and
[Beck, Theorem 10.81][Beck] with the step `1 / L`: if `D_f (y, z) ≤ L B(y, z)` on `C`, `L > 0`, then
the steps `t k = 1 / L` give `F (x N) - F u ≤ L B(u, x 0) / N` for every `u ∈ C`. For Beck's
Lipschitz condition see `ConvexAnalysis.Convex.bregmanDist_le_div_mul_bregmanDist`. The inequality
is used only at points `z` where `w` has a derivative. -/
theorem bregmanProxGrad_sub_le_of_const (hf : ConvexOn ℝ C f) (hw : ConvexOn ℝ C w) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C g w' L⁻¹ (f' (x k)) (x k) (x (k + 1)))
    (hf' : ∀ k < N, HasFDerivWithinAt f (f' (x k)) C (x k))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (hL0 : 0 < L)
    (hL : ∀ y ∈ C, ∀ z ∈ C, HasFDerivWithinAt w (w' z) C z →
      bregmanDist f f' y z ≤ L * bregmanDist w w' y z) (hu : u ∈ C) (hN : 0 < N) :
    f (x N) + g (x N) - (f u + g u) ≤ L * bregmanDist w w' u (x 0) / N := by
  have hmem := mem_of_forall_isMirrorStep hx0 hx
  refine (bregmanProxGrad_sub_le_of_le (t := fun _ ↦ L⁻¹) hf hw hx0 hx hf' hw' (inv_pos.2 hL0)
    (fun _ _ ↦ le_rfl) (fun k hk ↦ ?_) hu hN).trans_eq (by field_simp)
  rw [inv_mul_le_iff₀ hL0]
  exact hL _ (hmem _ hk) _ (hmem k hk.le) (hw' k hk.le)

/-! ### Backtracking -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A run with backtracking from the previous step: if the test `P y τ` holds for `y ∈ D` and
`τ ≤ min s δ`, and the steps `V τ` with `τ ≤ s` map `D` into itself, then all iterates lie in `D`,
all step sizes in `[min s (β δ), s]`, and each step satisfies its test. The test needs the domain
and conversely, so `ConvexAnalysis.backtrack_spec` is applied inside one induction. -/
private theorem backtrack_run_spec {D : Set E} {V : ℝ → E → E} {P : E → ℝ → Prop} {β δ : ℝ}
    (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (hV : ∀ τ, 0 < τ → τ ≤ s → ∀ y ∈ D, V τ y ∈ D)
    (hP : ∀ y ∈ D, ∀ τ, 0 < τ → τ ≤ s → τ ≤ δ → P y τ) (hx0 : x 0 ∈ D)
    (hx : ∀ k, x (k + 1) = V (t k) (x k)) (ht0 : t 0 = backtrack (P (x 0)) s β)
    (ht : ∀ k, t (k + 1) = backtrack (P (x (k + 1))) (t k) β) (k : ℕ) :
    x k ∈ D ∧ min s (β * δ) ≤ t k ∧ t k ≤ s ∧ P (x k) (t k) := by
  have hm : 0 < min s (β * δ) := lt_min hs (by positivity)
  -- one search, from the first trial step `r ≤ s`
  have hone : ∀ r, 0 < r → r ≤ s → ∀ y ∈ D, P y (backtrack (P y) r β) ∧
      min r (β * δ) ≤ backtrack (P y) r β ∧ backtrack (P y) r β ≤ r := fun r hr hrs y hy ↦ by
    have e : backtrack (P y) r β = backtrack (fun τ ↦ τ ≤ r → P y τ) r β := by
      have h : ∀ i : ℕ, (r * β ^ i ≤ r → P y (r * β ^ i)) ↔ P y (r * β ^ i) := fun i ↦
        ⟨fun h ↦ h (mul_le_of_le_one_right hr.le (pow_le_one₀ hβ0.le hβ1.le)), fun h _ ↦ h⟩
      simp only [backtrack, h]
    obtain ⟨h1, h2, h3⟩ := backtrack_spec (P := fun τ ↦ τ ≤ r → P y τ) hr hβ0 hβ1 hδ
      fun τ hτ hτδ hτr ↦ hP y hy τ hτ (hτr.trans hrs) hτδ
    rw [e]
    exact ⟨h1 h3, h2, h3⟩
  induction k with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := hone s hs le_rfl _ hx0
    rw [← ht0] at h1 h2 h3
    exact ⟨hx0, h2, h3, h1⟩
  | succ k ih =>
    have hk := hm.trans_le ih.2.1
    have hmem : x (k + 1) ∈ D := hx k ▸ hV _ hk ih.2.2.1 _ ih.1
    obtain ⟨h1, h2, h3⟩ := hone _ hk ih.2.2.1 _ hmem
    rw [← ht k] at h1 h2 h3
    exact ⟨hmem, (le_min ih.2.1 (min_le_right _ _)).trans h2, h3.trans ih.2.2.1, h1⟩

/-- **Backtracking under relative smoothness**: let `V τ y` be a mirror step from `y` with step size
`τ`, for all `τ ∈ (0, s]` and `y` in a set `D ⊆ C` that the steps do not leave and where `f` and `w`
have derivatives within `C`. Let the steps `t k` be found by backtracking, each from the previous
one and the first from `s > 0`, with the factor `β ∈ (0, 1)` and the test
`τ D_f (V τ (x k), x k) ≤ B(V τ (x k), x k)`, and `x (k + 1) = V (t k) (x k)`. If
`D_f (y, z) ≤ L B(y, z)` for `y, z ∈ D`, then `F (x N) - F u ≤ B(u, x 0) / (min s (β / L) N)` for
every `u ∈ C`. The constant `L` is not used by the method. -/
theorem bregmanProxGrad_sub_le_of_backtrack (hf : ConvexOn ℝ C f) (hw : ConvexOn ℝ C w) {D : Set E}
    (hDC : D ⊆ C) {V : ℝ → E → E}
    (hV : ∀ τ, 0 < τ → τ ≤ s → ∀ y ∈ D, V τ y ∈ D ∧ IsMirrorStep C g w' τ (f' y) y (V τ y))
    (hf' : ∀ y ∈ D, HasFDerivWithinAt f (f' y) C y) (hw' : ∀ y ∈ D, HasFDerivWithinAt w (w' y) C y)
    (hL0 : 0 < L) (hL : ∀ y ∈ D, ∀ z ∈ D, bregmanDist f f' y z ≤ L * bregmanDist w w' y z)
    {β : ℝ} (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) (hx0 : x 0 ∈ D)
    (hx : ∀ k, x (k + 1) = V (t k) (x k))
    (ht0 : t 0 = backtrack (fun τ ↦ τ * bregmanDist f f' (V τ (x 0)) (x 0) ≤
      bregmanDist w w' (V τ (x 0)) (x 0)) s β)
    (ht : ∀ k, t (k + 1) = backtrack (fun τ ↦ τ * bregmanDist f f' (V τ (x (k + 1))) (x (k + 1)) ≤
      bregmanDist w w' (V τ (x (k + 1))) (x (k + 1))) (t k) β) (hu : u ∈ C) (hN : 0 < N) :
    f (x N) + g (x N) - (f u + g u) ≤ bregmanDist w w' u (x 0) / (min s (β / L) * N) := by
  have hm : 0 < min s (β * L⁻¹) := lt_min hs (by positivity)
  have key := backtrack_run_spec
    (P := fun y τ ↦ τ * bregmanDist f f' (V τ y) y ≤ bregmanDist w w' (V τ y) y) hs hβ0 hβ1
    (inv_pos.2 hL0) (fun τ hτ hτs y hy ↦ (hV τ hτ hτs y hy).1) (fun y hy τ hτ hτs hτL ↦ ?_) hx0 hx
    ht0 ht
  swap
  · have h1 := hL _ (hV τ hτ hτs y hy).1 y hy
    have h2 := ConvexOn.bregmanDist_nonneg hw (hDC (hV τ hτ hτs y hy).1) (hDC hy) (hw' y hy)
    have h3 : τ * L ≤ 1 := by rwa [← le_div_iff₀ hL0, one_div]
    calc τ * bregmanDist f f' (V τ y) y ≤ τ * (L * bregmanDist w w' (V τ y) y) :=
          mul_le_mul_of_nonneg_left h1 hτ.le
      _ = τ * L * bregmanDist w w' (V τ y) y := by ring
      _ ≤ _ := mul_le_of_le_one_left h2 h3
  rw [div_eq_mul_inv β L]
  exact bregmanProxGrad_sub_le_of_le hf hw (hDC hx0)
    (fun k _ ↦ hx k ▸ (hV _ (hm.trans_le (key k).2.1) (key k).2.2.1 _ (key k).1).2)
    (fun k _ ↦ hf' _ (key k).1)
    (fun k _ ↦ hw' _ (key k).1) hm (fun k _ ↦ (key k).2.1)
    (fun k _ ↦ by rw [hx k]; exact (key k).2.2.2) hu hN

/-- **Backtracking with the norm** [Beck, Theorem 10.81][Beck] with procedure B5: as
`ConvexAnalysis.bregmanProxGrad_sub_le_of_backtrack`, for `w` `σ`-strongly convex on `C`, `σ > 0`,
an `L`-Lipschitz derivative of `f` within `C`, and the test
`D_f (V τ (x k), x k) ≤ σ / (2 τ) ‖V τ (x k) - x k‖²`. Then
`F (x N) - F u ≤ B(u, x 0) / (min s (β σ / L) N)`. Beck has `σ = 1` and searches for `Lₖ = 1 / t k`
with the first trial Lipschitz constant `1 / s` (he calls it `s`) and the factor `η = 1 / β`, so
`1 / min s (β / L)` is his `α L = max (η L) (1 / s)`. -/
theorem bregmanProxGrad_sub_le_of_backtrack_norm (hf : ConvexOn ℝ C f) (hw : StrongConvexOn C σ w)
    (hσ : 0 < σ) {D : Set E} (hDC : D ⊆ C) {V : ℝ → E → E}
    (hV : ∀ τ, 0 < τ → τ ≤ s → ∀ y ∈ D, V τ y ∈ D ∧ IsMirrorStep C g w' τ (f' y) y (V τ y))
    (hf' : ∀ y ∈ C, HasFDerivWithinAt f (f' y) C y) (hw' : ∀ y ∈ D, HasFDerivWithinAt w (w' y) C y)
    (hL0 : 0 < L) (hL : ∀ y ∈ C, ∀ z ∈ C, ‖f' y - f' z‖ ≤ L * ‖y - z‖)
    {β : ℝ} (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) (hx0 : x 0 ∈ D)
    (hx : ∀ k, x (k + 1) = V (t k) (x k))
    (ht0 : t 0 = backtrack (fun τ ↦ bregmanDist f f' (V τ (x 0)) (x 0) ≤
      σ / (2 * τ) * ‖V τ (x 0) - x 0‖ ^ 2) s β)
    (ht : ∀ k, t (k + 1) = backtrack (fun τ ↦ bregmanDist f f' (V τ (x (k + 1))) (x (k + 1)) ≤
      σ / (2 * τ) * ‖V τ (x (k + 1)) - x (k + 1)‖ ^ 2) (t k) β) (hu : u ∈ C) (hN : 0 < N) :
    f (x N) + g (x N) - (f u + g u) ≤ bregmanDist w w' u (x 0) / (min s (β * σ / L) * N) := by
  have hδ : 0 < σ / L := div_pos hσ hL0
  have hm : 0 < min s (β * (σ / L)) := lt_min hs (by positivity)
  have hwc := (hw.strictConvexOn hσ).convexOn
  have key := backtrack_run_spec
    (P := fun y τ ↦ bregmanDist f f' (V τ y) y ≤ σ / (2 * τ) * ‖V τ y - y‖ ^ 2) hs hβ0 hβ1 hδ
    (fun τ hτ hτs y hy ↦ (hV τ hτ hτs y hy).1) (fun y hy τ hτ hτs hτL ↦ ?_) hx0 hx ht0 ht
  swap
  · refine (Convex.bregmanDist_le_of_lipschitz hw.1 hf' hL (hDC (hV τ hτ hτs y hy).1)
      (hDC hy)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [le_div_iff₀ hL0] at hτL
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith
  rw [mul_div_assoc]
  refine bregmanProxGrad_sub_le_of_le hf hwc (hDC hx0)
    (fun k _ ↦ hx k ▸ (hV _ (hm.trans_le (key k).2.1) (key k).2.2.1 _ (key k).1).2)
    (fun k _ ↦ hf' _ (hDC (key k).1)) (fun k _ ↦ hw' _ (key k).1) hm (fun k _ ↦ (key k).2.1)
    (fun k _ ↦ ?_) hu hN
  have htk := hm.trans_le (key k).2.1
  have h1 := mul_le_mul_of_nonneg_left (key k).2.2.2 htk.le
  have h2 := StrongConvexOn.le_bregmanDist hw (hDC (key (k + 1)).1) (hDC (key k).1)
    (hw' _ (key k).1)
  rw [← hx k] at h1
  refine h1.trans (le_trans (le_of_eq ?_) h2)
  field_simp

/-! ### Linear rates under relative strong convexity -/

/-- One step with step size `1 / L` under relative smoothness and relative strong convexity:
`F x' - F u ≤ (L - μ) B(u, x) - L B(u, x')`. -/
theorem IsMirrorStep.add_sub_le_of_relative {x x' u : E}
    (hs : IsMirrorStep C g w' L⁻¹ (f' x) x x') (hL0 : 0 < L) (hu : u ∈ C)
    (hL : bregmanDist f f' x' x ≤ L * bregmanDist w w' x' x)
    (hμ : μ * bregmanDist w w' u x ≤ bregmanDist f f' u x) :
    f x' + g x' - (f u + g u) ≤ (L - μ) * bregmanDist w w' u x - L * bregmanDist w w' u x' := by
  have h := mul_le_mul_of_nonneg_left (hs.mul_add_sub_add_le (f := f) (w := w) hu) hL0.le
  rw [mul_add, mul_add, mul_sub L (bregmanDist w w' x' x), ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ hL0.ne', one_mul, one_mul, one_mul, mul_sub] at h
  linarith

/-- **The distance to a minimizer decreases at a linear rate**: let `f` be `L`-smooth and
`μ`-strongly convex relative to `w` (the inequalities are used at the iterates only), `μ ≤ L`,
`0 < L`, and `t k = 1 / L`. The rate is linear for `μ > 0`; `0 ≤ μ` is not needed. If `u ∈ C` with
`F u ≤ F (x k)` for `1 ≤ k ≤ N`, then `B(u, x N) ≤ (1 - μ / L)ᴺ B(u, x 0)`. -/
theorem bregmanProxGrad_bregmanDist_le_pow
    (hx : ∀ k < N, IsMirrorStep C g w' L⁻¹ (f' (x k)) (x k) (x (k + 1))) (hL0 : 0 < L) (hμL : μ ≤ L)
    (hL : ∀ k < N, bregmanDist f f' (x (k + 1)) (x k) ≤ L * bregmanDist w w' (x (k + 1)) (x k))
    (hu : u ∈ C) (hμ : ∀ k < N, μ * bregmanDist w w' u (x k) ≤ bregmanDist f f' u (x k))
    (hmin : ∀ k < N, f u + g u ≤ f (x (k + 1)) + g (x (k + 1))) :
    bregmanDist w w' u (x N) ≤ (1 - μ / L) ^ N * bregmanDist w w' u (x 0) := by
  have hq : 0 ≤ 1 - μ / L := sub_nonneg.2 ((div_le_one hL0).2 hμL)
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := (hx N N.lt_succ_self).add_sub_le_of_relative hL0 hu (hL N N.lt_succ_self)
      (hμ N N.lt_succ_self)
    have h2 := hmin N N.lt_succ_self
    have h3 := ih (fun k hk ↦ hx k (hk.trans N.lt_succ_self))
      (fun k hk ↦ hL k (hk.trans N.lt_succ_self)) (fun k hk ↦ hμ k (hk.trans N.lt_succ_self))
      (fun k hk ↦ hmin k (hk.trans N.lt_succ_self))
    have h4 : bregmanDist w w' u (x (N + 1)) ≤ (1 - μ / L) * bregmanDist w w' u (x N) := by
      refine le_of_mul_le_mul_left ?_ hL0
      rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hL0.ne']
      linarith
    rw [pow_succ', mul_assoc]
    exact h4.trans (mul_le_mul_of_nonneg_left h3 hq)

/-- **The linear rate of the values**, the bound (27) after
[LuFreundNesterov2018, Theorem 3.1][LuFreundNesterov2018]: for `f` `L`-smooth and `μ`-strongly
convex relative to `w`, `μ ≤ L`, `0 < L`, `w` convex on `C` and `t k = 1 / L`,
`F (x N) - F u ≤ L (1 - μ / L)ᴺ B(u, x 0)` for every `u ∈ C` and `N ≥ 1`. The rate is linear for
`μ > 0`; `0 ≤ μ` is not needed. The composite term `g` is
in Appendix A.2 there. -/
theorem bregmanProxGrad_sub_le_pow (hw : ConvexOn ℝ C w) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C g w' L⁻¹ (f' (x k)) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (hL0 : 0 < L) (hμL : μ ≤ L)
    (hL : ∀ k < N, bregmanDist f f' (x (k + 1)) (x k) ≤ L * bregmanDist w w' (x (k + 1)) (x k))
    (hu : u ∈ C) (hμ : ∀ k < N, μ * bregmanDist w w' u (x k) ≤ bregmanDist f f' u (x k))
    (hN : 0 < N) :
    f (x N) + g (x N) - (f u + g u) ≤ L * (1 - μ / L) ^ N * bregmanDist w w' u (x 0) := by
  have hmem := mem_of_forall_isMirrorStep hx0 hx
  have hq : 0 ≤ 1 - μ / L := sub_nonneg.2 ((div_le_one hL0).2 hμL)
  have hB0 := ConvexOn.bregmanDist_nonneg hw hu hx0 (hw' 0 (Nat.zero_le N))
  rcases le_or_gt (f (x N) + g (x N) - (f u + g u)) 0 with h0 | h0
  · exact h0.trans (by positivity)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hanti : ∀ k ≤ n + 1, f (x (n + 1)) + g (x (n + 1)) ≤ f (x k) + g (x k) := fun k hk ↦
    bregmanProxGrad_antitone (t := fun _ ↦ L⁻¹) hw hx0 hx hw' (fun _ _ ↦ inv_pos.2 hL0)
      (fun k hk ↦ (inv_mul_le_iff₀ hL0).2 (hL k hk)) hk le_rfl
  have h1 := (hx n n.lt_succ_self).add_sub_le_of_relative hL0 hu (hL n n.lt_succ_self)
    (hμ n n.lt_succ_self)
  have h2 := bregmanProxGrad_bregmanDist_le_pow (N := n)
    (fun k hk ↦ hx k (hk.trans n.lt_succ_self)) hL0 hμL
    (fun k hk ↦ hL k (hk.trans n.lt_succ_self)) hu (fun k hk ↦ hμ k (hk.trans n.lt_succ_self))
    (fun k hk ↦ by linarith [hanti (k + 1) (by omega)])
  have h3 := ConvexOn.bregmanDist_nonneg hw hu (hmem _ le_rfl) (hw' _ le_rfl)
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hL0.le hq)
  have h5 : L * (1 - μ / L) = L - μ := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hL0.ne']
  rw [h5] at h4
  rw [pow_succ', ← mul_assoc, h5, mul_assoc]
  linarith [mul_nonneg hL0.le h3]

/-- **The sharp linear rate** [LuFreundNesterov2018, Theorem 3.1][LuFreundNesterov2018]: for `f`
`L`-smooth and `μ`-strongly convex relative to `w`, `0 ≤ μ < L`, `w` convex on `C` and
`t k = 1 / L`, `((1 + μ / (L - μ))ᴺ - 1) (F (x N) - F u) ≤ μ B(u, x 0)` for every `u ∈ C`. For
`μ = 0` the statement is empty; see `ConvexAnalysis.bregmanProxGrad_sub_le_of_const`. -/
theorem bregmanProxGrad_pow_sub_one_mul_le (hw : ConvexOn ℝ C w) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C g w' L⁻¹ (f' (x k)) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (hμ0 : 0 ≤ μ) (hμL : μ < L)
    (hL : ∀ k < N, bregmanDist f f' (x (k + 1)) (x k) ≤ L * bregmanDist w w' (x (k + 1)) (x k))
    (hu : u ∈ C) (hμ : ∀ k < N, μ * bregmanDist w w' u (x k) ≤ bregmanDist f f' u (x k)) :
    ((1 + μ / (L - μ)) ^ N - 1) * (f (x N) + g (x N) - (f u + g u)) ≤
      μ * bregmanDist w w' u (x 0) := by
  have hL0 : 0 < L := hμ0.trans_lt hμL
  have hd : 0 < L - μ := sub_pos.2 hμL
  set r := 1 + μ / (L - μ) with hr
  have hr0 : 0 < r := by positivity
  have hrL : r * (L - μ) = L := by
    rw [hr]
    field_simp
    ring
  have hrμ : r * μ = L * (r - 1) := by
    rw [← hrL]
    rw [hr]
    field_simp
    ring
  -- the weighted sum of the inequalities, with the last value in place of the others
  have key : ∀ n ≤ N, (r ^ n - 1) * (f (x N) + g (x N) - (f u + g u)) ≤
      μ * (bregmanDist w w' u (x 0) - r ^ n * bregmanDist w w' u (x n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 := (hx n hn).add_sub_le_of_relative hL0 hu (hL n hn) (hμ n hn)
      have h2 := bregmanProxGrad_antitone (t := fun _ ↦ L⁻¹) hw hx0 hx hw'
        (fun _ _ ↦ inv_pos.2 hL0) (fun k hk ↦ (inv_mul_le_iff₀ hL0).2 (hL k hk)) hn le_rfl
      have h3 : f (x N) + g (x N) - (f u + g u) ≤
          (L - μ) * bregmanDist w w' u (x n) - L * bregmanDist w w' u (x (n + 1)) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ r ^ n * (r - 1) by
          have : 0 ≤ r - 1 := by rw [hr]; simp only [add_sub_cancel_left]; positivity
          positivity)
      have h5 : (r - 1) * (L - μ) = μ := by linarith
      have h6 := ih (Nat.le_of_succ_le hn)
      have e1 : r ^ n * (r - 1) *
          ((L - μ) * bregmanDist w w' u (x n) - L * bregmanDist w w' u (x (n + 1))) =
          r ^ n * ((r - 1) * (L - μ)) * bregmanDist w w' u (x n) -
            r ^ n * (L * (r - 1)) * bregmanDist w w' u (x (n + 1)) := by ring
      rw [e1, h5, ← hrμ] at h4
      rw [pow_succ]
      linarith
  refine (key N le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hμ0)
  have := ConvexOn.bregmanDist_nonneg hw hu (mem_of_forall_isMirrorStep hx0 hx N le_rfl)
    (hw' N le_rfl)
  linarith [mul_nonneg (pow_nonneg hr0.le N) this]

/-- **The sharp linear rate, solved for the values**, the first bound of
[LuFreundNesterov2018, Theorem 3.1][LuFreundNesterov2018]: under the hypotheses of
`ConvexAnalysis.bregmanProxGrad_pow_sub_one_mul_le` with `0 < μ < L` and `N ≥ 1`,
`F (x N) - F u ≤ μ B(u, x 0) / ((1 + μ / (L - μ))ᴺ - 1)`. -/
theorem bregmanProxGrad_sub_le_div_pow_sub_one (hw : ConvexOn ℝ C w) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C g w' L⁻¹ (f' (x k)) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (hμ0 : 0 < μ) (hμL : μ < L)
    (hL : ∀ k < N, bregmanDist f f' (x (k + 1)) (x k) ≤ L * bregmanDist w w' (x (k + 1)) (x k))
    (hu : u ∈ C) (hμ : ∀ k < N, μ * bregmanDist w w' u (x k) ≤ bregmanDist f f' u (x k))
    (hN : 0 < N) :
    f (x N) + g (x N) - (f u + g u) ≤
      μ * bregmanDist w w' u (x 0) / ((1 + μ / (L - μ)) ^ N - 1) := by
  have h : 1 < (1 + μ / (L - μ)) ^ N :=
    one_lt_pow₀ (by linarith [div_pos hμ0 (sub_pos.2 hμL)]) hN.ne'
  exact (le_div_iff₀' (sub_pos.2 h)).2
    (bregmanProxGrad_pow_sub_one_mul_le hw hx0 hx hw' hμ0.le hμL hL hu hμ)

/-- **The sublinear rate with the constant `L - μ`**, the second bound of
[LuFreundNesterov2018, Theorem 3.1][LuFreundNesterov2018]: for `f` `L`-smooth and `μ`-strongly
convex relative to `w`, `0 ≤ μ ≤ L`, `0 < L`, `w` convex on `C` and `t k = 1 / L`,
`F (x N) - F u ≤ (L - μ) B(u, x 0) / N` for every `u ∈ C` and `N ≥ 1`. For `μ = 0` the constant is
that of `ConvexAnalysis.bregmanProxGrad_sub_le_of_const`. -/
theorem bregmanProxGrad_sub_le_sub_mul_div (hw : ConvexOn ℝ C w) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C g w' L⁻¹ (f' (x k)) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (hL0 : 0 < L) (hμ0 : 0 ≤ μ)
    (hμL : μ ≤ L)
    (hL : ∀ k < N, bregmanDist f f' (x (k + 1)) (x k) ≤ L * bregmanDist w w' (x (k + 1)) (x k))
    (hu : u ∈ C) (hμ : ∀ k < N, μ * bregmanDist w w' u (x k) ≤ bregmanDist f f' u (x k))
    (hN : 0 < N) :
    f (x N) + g (x N) - (f u + g u) ≤ (L - μ) * bregmanDist w w' u (x 0) / N := by
  have hB : ∀ k ≤ N, 0 ≤ bregmanDist w w' u (x k) := fun k hk ↦
    ConvexOn.bregmanDist_nonneg hw hu (mem_of_forall_isMirrorStep hx0 hx k hk) (hw' k hk)
  have h1 : ∀ k ∈ range N, f (x N) + g (x N) - (f u + g u) ≤
      (L - μ) * bregmanDist w w' u (x k) - (L - μ) * bregmanDist w w' u (x (k + 1)) := fun k hk ↦ by
    have hk := Finset.mem_range.1 hk
    have h2 := (hx k hk).add_sub_le_of_relative hL0 hu (hL k hk) (hμ k hk)
    have h3 := bregmanProxGrad_antitone (t := fun _ ↦ L⁻¹) hw hx0 hx hw'
      (fun _ _ ↦ inv_pos.2 hL0) (fun k hk ↦ (inv_mul_le_iff₀ hL0).2 (hL k hk))
      (Nat.succ_le_of_lt hk) le_rfl
    linarith [mul_nonneg hμ0 (hB (k + 1) hk)]
  have h4 := sum_le_sum h1
  rw [sum_range_sub' fun k ↦ (L - μ) * bregmanDist w w' u (x k), sum_const, card_range,
    nsmul_eq_mul] at h4
  rw [le_div_iff₀' (by exact_mod_cast hN)]
  linarith [mul_nonneg (sub_nonneg.2 hμL) (hB N le_rfl)]

/-! ### Convergence of the iterates -/

/-- **The iterates converge to a minimizer**, a variant of
[BauschkeBolteTeboulle2017, Theorem 2][BauschkeBolteTeboulle2017] for strongly convex `w`: let `C`
be a closed set of a finite-dimensional normed space (a proper space), `F = f + g` lower
semicontinuous on `C` with a minimizer `u` on `C`, `f` convex and `w` `σ`-strongly convex on `C`,
`σ > 0`, with derivatives within `C` at the iterates, and `t k ≥ s > 0` with
`t k D_f (x (k + 1), x k) ≤ B(x (k + 1), x k)`. Suppose that `B(z, x (φ n)) → 0` whenever a
subsequence `x (φ n)` converges to a minimizer `z`. Then `x k` converges to a minimizer of `F` on
`C`.

The last hypothesis is about all minimizers `z ∈ C`. It holds automatically at each `z` where `w`
and `w'` are continuous within `C`, and more generally where `w` is and `w'` is bounded along the
subsequence (`ConvexAnalysis.tendsto_bregmanDist_of_continuousWithinAt`,
`ConvexAnalysis.tendsto_bregmanDist_of_norm_le`). It has to be checked at the other minimizers, for
instance on the boundary of the simplex for the entropy, where it is true although `w'` is
unbounded. -/
theorem bregmanProxGrad_exists_tendsto [ProperSpace E] (hf : ConvexOn ℝ C f)
    (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hC : IsClosed C)
    (hF : LowerSemicontinuousOn (fun y ↦ f y + g y) C) (hx0 : x 0 ∈ C)
    (hx : ∀ k, IsMirrorStep C g w' (t k) (f' (x k)) (x k) (x (k + 1)))
    (hf' : ∀ k, HasFDerivWithinAt f (f' (x k)) C (x k))
    (hw' : ∀ k, HasFDerivWithinAt w (w' (x k)) C (x k)) (hs : 0 < s) (ht : ∀ k, s ≤ t k)
    (hdesc : ∀ k, t k * bregmanDist f f' (x (k + 1)) (x k) ≤ bregmanDist w w' (x (k + 1)) (x k))
    (hu : u ∈ C) (hmin : IsMinOn (fun y ↦ f y + g y) C u)
    (hB : ∀ z ∈ C, IsMinOn (fun y ↦ f y + g y) C z → ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (x ∘ φ) atTop (𝓝 z) →
        Tendsto (fun n ↦ bregmanDist w w' z (x (φ n))) atTop (𝓝 0)) :
    ∃ z ∈ C, IsMinOn (fun y ↦ f y + g y) C z ∧ Tendsto x atTop (𝓝 z) := by
  have hwc := (hw.strictConvexOn hσ).convexOn
  have hmem : ∀ k, x k ∈ C := fun k ↦
    mem_of_forall_isMirrorStep (N := k) hx0 (fun j _ ↦ hx j) k le_rfl
  -- the distance to every minimizer is nonincreasing
  have hfej : ∀ z ∈ C, IsMinOn (fun y ↦ f y + g y) C z →
      Antitone fun k ↦ bregmanDist w w' z (x k) := fun z hz hzm ↦
    antitone_nat_of_succ_le fun k ↦ by
      have h1 := (hx k).mul_add_sub_add_le (f := f) (w := w) hz
      have htk := hs.trans_le (ht k)
      have h2 := mul_nonneg htk.le (sub_nonneg.2 (isMinOn_iff.1 hzm _ (hmem (k + 1))))
      have h3 := mul_nonneg htk.le (ConvexOn.bregmanDist_nonneg hf hz (hmem k) (hf' k))
      linarith [hdesc k]
  have hlow : ∀ z ∈ C, ∀ k, σ / 2 * ‖z - x k‖ ^ 2 ≤ bregmanDist w w' z (x k) := fun z hz k ↦
    StrongConvexOn.le_bregmanDist hw hz (hmem k) (hw' k)
  -- so the iterates are bounded
  obtain ⟨z, hz, φ, hφ, hlim⟩ := ((isCompact_closedBall u
    (√(bregmanDist w w' u (x 0) / (σ / 2)))).inter_left hC).tendsto_subseq (x := x)
      fun k ↦ ⟨hmem k, by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      refine Real.le_sqrt_of_sq_le ((le_div_iff₀' (half_pos hσ)).2 ?_)
      exact (hlow u hu k).trans (hfej u hu hmin (Nat.zero_le k))⟩
  have hzm : IsMinOn (fun y ↦ f y + g y) C z := by
    refine isMinOn_iff.2 fun y hy ↦ le_trans ?_ (isMinOn_iff.1 hmin y hy)
    by_contra! h
    obtain ⟨c, hc1, hc2⟩ := exists_between h
    have h1 : ∀ᶠ n in atTop, c < f (x (φ n)) + g (x (φ n)) :=
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦ hmem _⟩).eventually
        (hF z hz.1 c hc2)
    have h2 : Tendsto (fun n : ℕ ↦ f u + g u + bregmanDist w w' u (x 0) / (s * n)) atTop
        (𝓝 (f u + g u + 0)) := by
      refine tendsto_const_nhds.add (Tendsto.const_div_atTop ?_ _)
      exact tendsto_natCast_atTop_atTop.const_mul_atTop hs
    rw [add_zero] at h2
    obtain ⟨n, h3, h4, h5⟩ := (h1.and (((h2.comp hφ.tendsto_atTop).eventually_lt_const hc1).and
      (hφ.tendsto_atTop.eventually_gt_atTop 0))).exists
    have h6 := bregmanProxGrad_sub_le_of_le (N := φ n) hf hwc hx0 (fun k _ ↦ hx k) (fun k _ ↦ hf' k)
      (fun k _ ↦ hw' k) hs (fun k _ ↦ ht k) (fun k _ ↦ hdesc k) hu h5
    simp only [Function.comp_apply] at h4
    linarith
  refine ⟨z, hz.1, hzm, ?_⟩
  -- `B(z, x k)` is nonincreasing and tends to `0` along a subsequence
  have h1 : Tendsto (fun k ↦ bregmanDist w w' z (x k)) atTop (𝓝 0) :=
    (tendsto_iff_tendsto_subseq_of_antitone (hfej z hz.1 hzm) hφ.tendsto_atTop).2
      (hB z hz.1 hzm φ hφ hlim)
  have h2 : Tendsto (fun k ↦ ‖z - x k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using h1.div_const (σ / 2))
    exact (le_div_iff₀' (half_pos hσ)).2 (hlow z hz.1 k)
  have h3 : Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev z] using h2.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.2 h3

end Method

section Existence

/-! ### Runs for Legendre functions -/

/-- **Runs of the Bregman proximal gradient method without strong convexity on a normed space**: let
`ω` be essentially smooth, lower semicontinuous and strictly convex in the interior of its domain,
on a finite-dimensional normed space, `g` proper, convex and lower semicontinuous, and
`D = dom g ∩ int (dom ω)`. If for all `k` and `y ∈ D` the function `T k y (G k y z + g z) + B(z, y)`
of `z`, which the step from `y` minimizes, has bounded sublevel sets on `dom g ∩ dom ω`, then from
every `x₀ ∈ D` there is a sequence in `D` of mirror steps with the functionals `G k (x k)` and step
sizes `T k (x k)`. This is
`ConvexAnalysis.IsEssentiallySmooth.existsUnique_isMirrorStep_of_isBounded` for a whole run. -/
theorem IsEssentiallySmooth.exists_forall_isMirrorStep_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ω g : E → EReal}
    (hω : IsEssentiallySmooth ω) (hωl : LowerSemicontinuous ω)
    (hs : StrictConvexOn ℝ (interior (effectiveDomain ω)) fun y ↦ (ω y).toReal)
    (hg : ConvexFun g) (hgp : IsProper g) (hgl : LowerSemicontinuous g)
    (G : ℕ → E → StrongDual ℝ E) {T : ℕ → E → ℝ}
    (hT : ∀ k, ∀ y ∈ effectiveDomain g ∩ interior (effectiveDomain ω), 0 < T k y)
    (hb : ∀ k, ∀ y ∈ effectiveDomain g ∩ interior (effectiveDomain ω), ∀ c : ℝ,
      Bornology.IsBounded {z ∈ effectiveDomain g ∩ effectiveDomain ω |
        T k y * (G k y z + (g z).toReal) +
          bregmanDist (fun z ↦ (ω z).toReal) (fderiv ℝ fun z ↦ (ω z).toReal) z y ≤ c}) {x₀ : E}
    (hx₀ : x₀ ∈ effectiveDomain g ∩ interior (effectiveDomain ω)) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ ∀ k, x k ∈ effectiveDomain g ∩ interior (effectiveDomain ω) ∧
      IsMirrorStep (effectiveDomain g ∩ effectiveDomain ω) (fun y ↦ (g y).toReal)
        (fderiv ℝ fun y ↦ (ω y).toReal) (T k (x k)) (G k (x k)) (x k) (x (k + 1)) := by
  set D := effectiveDomain g ∩ interior (effectiveDomain ω)
  have hstep : ∀ k : ℕ, ∀ y : D, ∃ z : D,
      IsMirrorStep (effectiveDomain g ∩ effectiveDomain ω) (fun y ↦ (g y).toReal)
        (fderiv ℝ fun y ↦ (ω y).toReal) (T k y) (G k y) (y : E) z := fun k y ↦ by
    obtain ⟨z, ⟨hz, h⟩, -⟩ := hω.existsUnique_isMirrorStep_of_isBounded hωl hs hg hgp hgl ⟨x₀, hx₀⟩
      (hT k y y.2) (G k y) y (hb k y y.2)
    exact ⟨⟨z, hz⟩, h⟩
  choose S hS using hstep
  exact ⟨fun k ↦ (Nat.rec (⟨x₀, hx₀⟩ : D) S k : D), rfl, fun k ↦ ⟨Subtype.coe_prop _, hS k _⟩⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {ω g : H → EReal} {b : H}

/-- **Runs of the Bregman proximal gradient method for a Legendre function**, without strong
convexity: let `ω` be a Legendre function on a finite-dimensional space, `g` proper, convex and
lower semicontinuous, `b ∈ dom g*` (`b = 0` if `g` is bounded below) and `D = dom g ∩ int (dom ω)`.
If `∇ω y - T k y (G k y + b)` lies in the interior of `dom ω*` for all `k` and `y ∈ D`, then from
every `x₀ ∈ D` there is a sequence in `D` of mirror steps with the functionals `G k (x k)`
(`∇f (x k)` for the proximal gradient method) and step sizes `T k (x k)`. This is
`ConvexAnalysis.IsLegendre.existsUnique_isMirrorStep` for a whole run; for `g = 0` the steps are
`∇ω* (∇ω (x k) - T k (x k) G k (x k))`. -/
theorem IsLegendre.exists_forall_isMirrorStep (hω : IsLegendre ω) (hg : ConvexFun g)
    (hgp : IsProper g) (hgl : LowerSemicontinuous g)
    (hb : b ∈ effectiveDomain (ConvexAnalysis.fenchelConjugate g)) (G : ℕ → H → H) {T : ℕ → H → ℝ}
    (hT : ∀ k, ∀ y ∈ effectiveDomain g ∩ interior (effectiveDomain ω), 0 < T k y)
    (hG : ∀ k, ∀ y ∈ effectiveDomain g ∩ interior (effectiveDomain ω),
      ∇ (fun z ↦ (ω z).toReal) y - T k y • (G k y + b) ∈
        interior (effectiveDomain (ConvexAnalysis.fenchelConjugate ω))) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain g ∩ interior (effectiveDomain ω)) :
    ∃ x : ℕ → H, x 0 = x₀ ∧ ∀ k, x k ∈ effectiveDomain g ∩ interior (effectiveDomain ω) ∧
      IsMirrorStep (effectiveDomain g ∩ effectiveDomain ω) (fun y ↦ (g y).toReal)
        (fderiv ℝ fun y ↦ (ω y).toReal) (T k (x k)) (innerSL ℝ (G k (x k))) (x k) (x (k + 1)) := by
  set D := effectiveDomain g ∩ interior (effectiveDomain ω)
  have hstep : ∀ k : ℕ, ∀ y : D, ∃ z : D,
      IsMirrorStep (effectiveDomain g ∩ effectiveDomain ω) (fun y ↦ (g y).toReal)
        (fderiv ℝ fun y ↦ (ω y).toReal) (T k y) (innerSL ℝ (G k y)) (y : H) z := fun k y ↦ by
    obtain ⟨z, ⟨hz, h⟩, -⟩ := hω.existsUnique_isMirrorStep hg hgp hgl ⟨x₀, hx₀⟩ (hT k y y.2) hb
      (hG k y y.2)
    exact ⟨⟨z, hz⟩, h⟩
  choose S hS using hstep
  exact ⟨fun k ↦ (Nat.rec (⟨x₀, hx₀⟩ : D) S k : D), rfl, fun k ↦ ⟨Subtype.coe_prop _, hS k _⟩⟩

/-- **Runs for a co-finite Legendre function**:
`ConvexAnalysis.IsLegendre.exists_forall_isMirrorStep` without a condition on the functionals and
the steps, since `dom ω*` is the whole space. -/
theorem IsLegendre.exists_forall_isMirrorStep_of_isCofinite (hω : IsLegendre ω) (hc : IsCofinite ω)
    (hg : ConvexFun g) (hgp : IsProper g) (hgl : LowerSemicontinuous g) (G : ℕ → H → H)
    {T : ℕ → H → ℝ} (hT : ∀ k, ∀ y ∈ effectiveDomain g ∩ interior (effectiveDomain ω), 0 < T k y)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain g ∩ interior (effectiveDomain ω)) :
    ∃ x : ℕ → H, x 0 = x₀ ∧ ∀ k, x k ∈ effectiveDomain g ∩ interior (effectiveDomain ω) ∧
      IsMirrorStep (effectiveDomain g ∩ effectiveDomain ω) (fun y ↦ (g y).toReal)
        (fderiv ℝ fun y ↦ (ω y).toReal) (T k (x k)) (innerSL ℝ (G k (x k))) (x k) (x (k + 1)) := by
  obtain ⟨b, hb⟩ := (hgp.isProper_fenchelConjugate hg hgl).nonempty_effectiveDomain
  refine hω.exists_forall_isMirrorStep hg hgp hgl hb G hT (fun k y _ ↦ ?_) hx₀
  rw [(hω.convexFun.isCofinite_iff_effectiveDomain_fenchelConjugate hω.lowerSemicontinuous
    hω.isProper).1 hc, interior_univ]
  exact mem_univ _

end Existence

end ConvexAnalysis
