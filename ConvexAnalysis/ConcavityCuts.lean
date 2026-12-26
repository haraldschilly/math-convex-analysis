/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Concavity cuts

Let `f` be concave and `γ` the best value found so far in the minimization of `f` over a
polyhedron `D`. A cut `L x ≥ 0` is `γ`-valid if it excludes no point of `D` with `f x < γ`
[HT, Definition III.1][HT]. At a vertex `x₀` of `D` with `f x₀ ≥ γ` and edge directions `uᵢ`,
choose `θᵢ > 0` with `f (x₀ + θᵢ uᵢ) ≥ γ`. The superlevel set `{f ≥ γ}` is convex and contains
`x₀` and the points `x₀ + θᵢ uᵢ`, hence the simplex they span. In the coordinates
`x = x₀ + ∑ tᵢ uᵢ` of the cone spanned by the edges, which contains `D`, every point of `D` with
`f x < γ` therefore satisfies `∑ tᵢ / θᵢ > 1`: the inequality `∑ tᵢ / θᵢ ≥ 1` is a `γ`-valid cut,
**Tuy's concavity cut** [HT, Theorem III.1, Corollary III.1][HT].

## Main definitions

* `ConvexAnalysis.IsValidCut γ f D L`: `L x ≥ 0` is a `γ`-valid cut for `(f, D)`,
  [HT, Definition III.1][HT].

## Main statements

* `ConvexAnalysis.Convex.add_sum_smul_mem`: a convex set containing `x₀` and the points
  `x₀ + θᵢ uᵢ` contains every `x₀ + ∑ tᵢ uᵢ` with `tᵢ ≥ 0` and `∑ tᵢ / θᵢ ≤ 1`; and
  `ConvexAnalysis.Convex.add_sum_smul_mem_of_lt_one`, the same when the rays in the directions
  `uᵢ`, `i ∉ I`, stay in the set (`θᵢ = +∞`) and `∑_{i ∈ I} tᵢ / θᵢ < 1`.
* `ConvexAnalysis.ConcaveOn.le_apply_add_sum_smul`,
  `ConvexAnalysis.ConcaveOn.le_apply_add_sum_smul_of_lt_one`: the same for the superlevel sets of
  a concave function, the key step of [HT, Theorem III.1][HT].
* `ConvexAnalysis.isValidCut_concavityCut`: **Tuy's concavity cut** at a nondegenerate vertex
  [HT, Theorem III.1, Corollary III.1][HT], in the coordinates `t = U⁻¹ (x - x₀)` of a basis of
  edge directions: points of `D` with `f x < γ` satisfy `∑ tᵢ / θᵢ > 1`.
* `ConvexAnalysis.isValidCut_concavityCut_of_recession`: the cut (8) of [HT, Section III.1][HT]
  when some `θᵢ = +∞`: `∑_{i ∈ I} tᵢ / θᵢ ≥ 1` is `γ`-valid.
* `ConvexAnalysis.isValidCut_of_le_apply`: the **degenerate case** [HT, Proposition III.1][HT]:
  for a cone with vertex `x₀` spanned by any finite family `uᵢ` and containing `D`, every linear
  functional `π` with `π uᵢ ≥ 1 / θᵢ` (`≥ 0` for `θᵢ = +∞`) gives the `γ`-valid cut
  `π (x - x₀) ≥ 1`.
* `ConvexAnalysis.one_lt_apply_sub_of_lt`, `ConvexAnalysis.isMinOn_of_apply_sub_le_one`: the strict
  form of this cut if all `θᵢ` are finite, and the **sufficient condition for global optimality**
  [HT, Theorem V.1][HT].

## Implementation notes

* `f` is real valued and concave on a convex set `C` that contains `x₀` and the points
  `x₀ + θᵢ uᵢ`, where [HT] takes `f` concave on `ℝⁿ`; `D` need not lie in `C`, since the
  points the cut excludes lie in the simplex spanned by them; the space is any real vector space.
  The cut is stated in the coordinates `tᵢ` of the cone; for a nondegenerate vertex they are the
  coordinates `Basis.repr (x - x₀)` of a basis of edge directions, the form (5)–(6) of [HT]. The
  hyperplane form `e Q⁻¹ (x - x₀) ≥ 1` of [HT, Theorem III.1][HT] is the same inequality
  ([HT, Corollary III.1][HT]).
* HT's proof of Theorem III.1 gives the strict inequality `∑ tᵢ / θᵢ > 1` for points of `D` with
  `f x < γ` (`ConvexAnalysis.one_lt_sum_repr_div_of_lt`); `γ`-validity asks only `≥ 1`. For
  `θᵢ = +∞` (recession directions of `{f ≥ γ}`) [HT]
  writes the cut (8) `∑_{i ∈ I} tᵢ / θᵢ ≥ 1`; its validity is proved here without any continuity
  of `f`, from the strict inequality `∑_{i ∈ I} tᵢ / θᵢ < 1`, which needs only the convexity of
  `{f ≥ γ}`.
* Not formalized: the choice of the largest `θᵢ` ((7) of [HT], the deepest cut of this form,
  [HT, Definitions III.2, III.3][HT]); in the degenerate case Balas's enlargement of `D` and the
  solvability of the system `π uᵢ ≥ 1 / θᵢ` for a pointed cone ([HT, Lemma III.1][HT]; the cut is
  valid for every solution); the convergence of general cutting procedures ([HT, Section III.3][HT];
  the finiteness of cutting algorithms for concave minimization over polytopes is in
  `ConvexAnalysis.ConcaveCuttingPlanes`), the
  cuts for reverse convex constraints ([HT, Section III.4][HT]), generalized concavity cuts
  ([HT, Section III.5][HT]) and cuts using negative edge extensions ([HT, Section III.6][HT]).
* Mathlib has no cutting planes, and no open Mathlib pull request covers them (searched on
  2026-12-03 for "concavity cut", "Tuy cut", "cutting plane"); optlib has none. ReasBook has the
  intersection cuts of integer programming, which are derived from a convex set without integer
  points in its interior (Conforti, Cornuéjols, Zambelli, *Integer Programming*, Section 6.2; branch
  `v4.30.0`); a text search (2026-12-26) found no concavity cuts for concave minimization.

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996,
  Section III.1 (Definition III.1, Theorem III.1, Corollary III.1) and Section III.2
  (Proposition III.1, due to Carvajal-Moreno).
* [H. Tuy, *Concave programming under linear constraints*][Tuy1964], Soviet Math. Dokl. 5 (1964),
  1437–1440.

## Tags

concavity cut, Tuy cut, valid cut, cutting plane, concave minimization, global optimization
-/

@[expose] public section

open Set Finset

namespace ConvexAnalysis

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι]

/-- `L x ≥ 0` is a **`γ`-valid cut** for `(f, D)` [HT, Definition III.1][HT]: it excludes no point
of `D` with `f x < γ`. [HT] asks `L` to be affine; the definition here allows any `L`. -/
def IsValidCut (γ : ℝ) (f : E → ℝ) (D : Set E) (L : E → ℝ) : Prop :=
  ∀ x ∈ D, f x < γ → 0 ≤ L x

omit [AddCommGroup E] [Module ℝ E] in
/-- A valid cut for `(f, D)` is valid for `(f, D')` for every `D' ⊆ D`. -/
theorem IsValidCut.mono {γ : ℝ} {f : E → ℝ} {D D' : Set E} {L : E → ℝ}
    (h : IsValidCut γ f D L) (hD : D' ⊆ D) : IsValidCut γ f D' L :=
  fun x hx ↦ h x (hD hx)

/-- A convex set `G` that contains `x₀` and the points `x₀ + θᵢ uᵢ` (`θᵢ > 0`) contains every point
`x₀ + ∑ tᵢ uᵢ` with `tᵢ ≥ 0` and `∑ tᵢ / θᵢ ≤ 1`: it is the convex combination of `x₀` with weight
`1 - ∑ tᵢ / θᵢ` and of the points `x₀ + θᵢ uᵢ` with weights `tᵢ / θᵢ`. -/
theorem Convex.add_sum_smul_mem {G : Set E} (hG : Convex ℝ G) {x₀ : E} (h₀ : x₀ ∈ G)
    {u : ι → E} {θ t : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hu : ∀ i, x₀ + θ i • u i ∈ G)
    (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i / θ i ≤ 1) : x₀ + ∑ i, t i • u i ∈ G := by
  classical
  set w : Option ι → ℝ := fun o ↦ o.elim (1 - ∑ i, t i / θ i) fun i ↦ t i / θ i
  set z : Option ι → E := fun o ↦ o.elim x₀ fun i ↦ x₀ + θ i • u i
  have hmem := hG.sum_mem (t := Finset.univ) (w := w) (z := z)
    (fun o _ ↦ by
      cases o with
      | none => simpa [w] using hsum
      | some i => exact div_nonneg (ht i) (hθ i).le)
    (by simp [w, Fintype.sum_option])
    (fun o _ ↦ by cases o <;> simp [z, h₀, hu])
  have e : ∑ o, w o • z o = x₀ + ∑ i, t i • u i := by
    simp only [w, z, Fintype.sum_option, Option.elim_none, Option.elim_some, smul_add, smul_smul,
      Finset.sum_add_distrib]
    have h1 : ∀ i, t i / θ i * θ i = t i := fun i ↦ div_mul_cancel₀ _ (hθ i).ne'
    simp only [h1, ← Finset.sum_smul, sub_smul, one_smul]
    abel
  rw [← e]
  exact hmem

/-- A convex set `G` that contains `x₀`, the points `x₀ + θᵢ uᵢ` for `i ∈ I` (`θᵢ > 0`) and the
rays `x₀ + s uᵢ`, `s ≥ 0`, for `i ∉ I` (the case `θᵢ = +∞`) contains every point `x₀ + ∑ tᵢ uᵢ`
with `tᵢ ≥ 0` and `∑_{i ∈ I} tᵢ / θᵢ < 1`. -/
theorem Convex.add_sum_smul_mem_of_lt_one {G : Set E} (hG : Convex ℝ G) {x₀ : E} (h₀ : x₀ ∈ G)
    {u : ι → E} {θ t : ι → ℝ} {I : Finset ι} (hθ : ∀ i ∈ I, 0 < θ i)
    (hu : ∀ i ∈ I, x₀ + θ i • u i ∈ G) (hray : ∀ i ∉ I, ∀ s : ℝ, 0 ≤ s → x₀ + s • u i ∈ G)
    (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i ∈ I, t i / θ i < 1) : x₀ + ∑ i, t i • u i ∈ G := by
  classical
  set μ := ∑ i ∈ I, t i / θ i
  set m : ℝ := ((Iᶜ).card : ℝ)
  -- replace `θᵢ = +∞` by a finite value that is large enough
  set θ' : ι → ℝ := fun i ↦ if i ∈ I then θ i else m * (t i + 1) / (1 - μ)
  have hμ : 0 < 1 - μ := sub_pos.2 hsum
  have hθ' : ∀ i, 0 < θ' i := by
    intro i
    by_cases hi : i ∈ I
    · simp only [θ', hi, ite_true]; exact hθ i hi
    · have hm : 0 < m := by
        simp only [m, Nat.cast_pos, Finset.card_pos]
        exact ⟨i, Finset.mem_compl.2 hi⟩
      simp only [θ', hi, ite_false]
      have := ht i
      positivity
  refine Convex.add_sum_smul_mem hG h₀ hθ' (fun i ↦ ?_) ht ?_
  · by_cases hi : i ∈ I
    · simpa [θ', hi] using hu i hi
    · simpa [θ', hi] using hray i hi _ (hθ' i).le
  · rw [← Finset.sum_add_sum_compl I]
    have h1 : ∑ i ∈ I, t i / θ' i = μ := Finset.sum_congr rfl fun i hi ↦ by simp [θ', hi]
    have h2 : ∑ i ∈ Iᶜ, t i / θ' i ≤ ∑ _i ∈ Iᶜ, (1 - μ) / m := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ∉ I := Finset.mem_compl.1 hi
      have hm : 0 < m := by
        simp only [m, Nat.cast_pos, Finset.card_pos]
        exact ⟨i, hi⟩
      simp only [θ', hi', ite_false]
      have hti := ht i
      rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hm]
      nlinarith
    have h3 : ∑ _i ∈ Iᶜ, (1 - μ) / m ≤ 1 - μ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rcases (Iᶜ).eq_empty_or_nonempty with he | hne
      · simp [he, hμ.le]
      · have hm : 0 < m := by simpa [m] using hne
        rw [mul_div_cancel₀ _ hm.ne']
    linarith

variable {C : Set E} {f : E → ℝ} {γ : ℝ} {x₀ : E} {u : ι → E} {θ t : ι → ℝ}

/-- **The key step of the concavity cut** [HT, Theorem III.1][HT]: if `f` is concave on `C`,
`f x₀ ≥ γ` and `f (x₀ + θᵢ uᵢ) ≥ γ` with `θᵢ > 0` (all these points in `C`), then
`f (x₀ + ∑ tᵢ uᵢ) ≥ γ` for all `tᵢ ≥ 0` with `∑ tᵢ / θᵢ ≤ 1`. -/
theorem ConcaveOn.le_apply_add_sum_smul (hf : ConcaveOn ℝ C f) (h₀ : x₀ ∈ C) (hγ₀ : γ ≤ f x₀)
    (hθ : ∀ i, 0 < θ i) (hC : ∀ i, x₀ + θ i • u i ∈ C) (hγ : ∀ i, γ ≤ f (x₀ + θ i • u i))
    (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i / θ i ≤ 1) : γ ≤ f (x₀ + ∑ i, t i • u i) :=
  (Convex.add_sum_smul_mem (hf.convex_ge γ) ⟨h₀, hγ₀⟩ hθ (fun i ↦ ⟨hC i, hγ i⟩) ht hsum).2

/-- The key step of the concavity cut when some `θᵢ = +∞` ([HT, Section III.1][HT], (8)): if `f`
is concave on `C`, `f x₀ ≥ γ`, `f (x₀ + θᵢ uᵢ) ≥ γ` for `i ∈ I` and `f ≥ γ` on the rays
`x₀ + s uᵢ`, `s ≥ 0`, for `i ∉ I`, then `f (x₀ + ∑ tᵢ uᵢ) ≥ γ` for all `tᵢ ≥ 0` with
`∑_{i ∈ I} tᵢ / θᵢ < 1`. -/
theorem ConcaveOn.le_apply_add_sum_smul_of_lt_one {I : Finset ι} (hf : ConcaveOn ℝ C f)
    (h₀ : x₀ ∈ C) (hγ₀ : γ ≤ f x₀) (hθ : ∀ i ∈ I, 0 < θ i)
    (hC : ∀ i ∈ I, x₀ + θ i • u i ∈ C) (hγ : ∀ i ∈ I, γ ≤ f (x₀ + θ i • u i))
    (hray : ∀ i ∉ I, ∀ s : ℝ, 0 ≤ s → x₀ + s • u i ∈ C ∧ γ ≤ f (x₀ + s • u i))
    (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i ∈ I, t i / θ i < 1) : γ ≤ f (x₀ + ∑ i, t i • u i) :=
  (Convex.add_sum_smul_mem_of_lt_one (hf.convex_ge γ) ⟨h₀, hγ₀⟩ hθ (fun i hi ↦ ⟨hC i hi, hγ i hi⟩)
    (fun i hi s hs ↦ hray i hi s hs) ht hsum).2

/-- **Tuy's concavity cut**, strict form [HT, Theorem III.1, Corollary III.1][HT]: let `f` be
concave on `C`, `f x₀ ≥ γ`, and let the basis `b` of edge directions span a cone with vertex `x₀`
that contains `D` (the coordinates `tᵢ = b.repr (x - x₀) i` are `≥ 0` on `D`). If `θᵢ > 0` and
`f (x₀ + θᵢ bᵢ) ≥ γ`, then every point of `D` with `f x < γ` satisfies `∑ tᵢ / θᵢ > 1`. -/
theorem one_lt_sum_repr_div_of_lt (b : Module.Basis ι ℝ E) {D : Set E} (hf : ConcaveOn ℝ C f)
    (hD : ∀ x ∈ D, ∀ i, 0 ≤ b.repr (x - x₀) i) (h₀ : x₀ ∈ C) (hγ₀ : γ ≤ f x₀)
    (hθ : ∀ i, 0 < θ i) (hC : ∀ i, x₀ + θ i • b i ∈ C) (hγ : ∀ i, γ ≤ f (x₀ + θ i • b i))
    {x : E} (hx : x ∈ D) (hfx : f x < γ) : 1 < ∑ i, b.repr (x - x₀) i / θ i := by
  by_contra! hle
  have hx' : x = x₀ + ∑ i, b.repr (x - x₀) i • b i := by
    rw [b.sum_repr, add_sub_cancel]
  have := ConcaveOn.le_apply_add_sum_smul hf h₀ hγ₀ hθ hC hγ (hD x hx) hle
  rw [← hx'] at this
  linarith

/-- **Tuy's concavity cut** at a nondegenerate vertex [HT, Theorem III.1, Corollary III.1][HT].
Let `f` be concave on `C`, `f x₀ ≥ γ`, and let the basis `b` of edge directions span a cone
with vertex `x₀` that contains `D` (the coordinates `tᵢ = b.repr (x - x₀) i` are `≥ 0` on `D`).
If `θᵢ > 0` and `f (x₀ + θᵢ bᵢ) ≥ γ`, then the cut `∑ tᵢ / θᵢ - 1 ≥ 0` is `γ`-valid for `(f, D)`;
HT's proof gives the strict inequality `∑ tᵢ / θᵢ > 1` for every point of `D` with `f x < γ`
(`ConvexAnalysis.one_lt_sum_repr_div_of_lt`). -/
theorem isValidCut_concavityCut (b : Module.Basis ι ℝ E) {D : Set E} (hf : ConcaveOn ℝ C f)
    (hD : ∀ x ∈ D, ∀ i, 0 ≤ b.repr (x - x₀) i) (h₀ : x₀ ∈ C) (hγ₀ : γ ≤ f x₀)
    (hθ : ∀ i, 0 < θ i) (hC : ∀ i, x₀ + θ i • b i ∈ C) (hγ : ∀ i, γ ≤ f (x₀ + θ i • b i)) :
    IsValidCut γ f D fun x ↦ ∑ i, b.repr (x - x₀) i / θ i - 1 :=
  fun x hx hfx ↦ by linarith [one_lt_sum_repr_div_of_lt b hf hD h₀ hγ₀ hθ hC hγ hx hfx]

/-- **The concavity cut with infinite `θᵢ`** ([HT, Section III.1][HT], (8)): if, in the setting of
`ConvexAnalysis.isValidCut_concavityCut`, `f (x₀ + θᵢ bᵢ) ≥ γ` only for `i ∈ I` and `f ≥ γ` on
the whole rays `x₀ + s bᵢ`, `s ≥ 0`, for `i ∉ I` (the case `θᵢ = +∞`), then
`∑_{i ∈ I} tᵢ / θᵢ ≥ 1` is a `γ`-valid cut. -/
theorem isValidCut_concavityCut_of_recession (b : Module.Basis ι ℝ E) {D : Set E}
    {I : Finset ι} (hf : ConcaveOn ℝ C f) (hD : ∀ x ∈ D, ∀ i, 0 ≤ b.repr (x - x₀) i)
    (h₀ : x₀ ∈ C) (hγ₀ : γ ≤ f x₀) (hθ : ∀ i ∈ I, 0 < θ i) (hC : ∀ i ∈ I, x₀ + θ i • b i ∈ C)
    (hγ : ∀ i ∈ I, γ ≤ f (x₀ + θ i • b i))
    (hray : ∀ i ∉ I, ∀ s : ℝ, 0 ≤ s → x₀ + s • b i ∈ C ∧ γ ≤ f (x₀ + s • b i)) :
    IsValidCut γ f D fun x ↦ ∑ i ∈ I, b.repr (x - x₀) i / θ i - 1 := by
  intro x hx hfx
  by_contra! hlt
  have hx' : x = x₀ + ∑ i, b.repr (x - x₀) i • b i := by
    rw [b.sum_repr, add_sub_cancel]
  have := ConcaveOn.le_apply_add_sum_smul_of_lt_one hf h₀ hγ₀ hθ hC hγ hray (hD x hx) (by linarith)
  rw [← hx'] at this
  linarith

/-- **Valid cuts in the degenerate case** [HT, Proposition III.1][HT]: let `D` lie in the cone
with vertex `x₀` spanned by a finite family `uᵢ` (more than `n` edges at a degenerate vertex), `f`
concave on `C`, `f x₀ ≥ γ`, `θᵢ > 0` with `f (x₀ + θᵢ uᵢ) ≥ γ` for `i ∈ I`, and `f ≥ γ` on the
rays `x₀ + s uᵢ`, `s ≥ 0`, for `i ∉ I` (`θᵢ = +∞`). Every linear functional `π` with
`π uᵢ ≥ 1 / θᵢ` (`≥ 0` for `θᵢ = +∞`, HT's convention `1 / ∞ = 0`; a solution of the system (12)
of [HT]) gives the `γ`-valid cut `π (x - x₀) ≥ 1`. -/
theorem isValidCut_of_le_apply {D : Set E} {I : Finset ι} (hf : ConcaveOn ℝ C f)
    (hD : ∀ x ∈ D, ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ x = x₀ + ∑ i, t i • u i) (h₀ : x₀ ∈ C)
    (hγ₀ : γ ≤ f x₀) (hθ : ∀ i ∈ I, 0 < θ i) (hC : ∀ i ∈ I, x₀ + θ i • u i ∈ C)
    (hγ : ∀ i ∈ I, γ ≤ f (x₀ + θ i • u i))
    (hray : ∀ i ∉ I, ∀ s : ℝ, 0 ≤ s → x₀ + s • u i ∈ C ∧ γ ≤ f (x₀ + s • u i))
    (π : E →ₗ[ℝ] ℝ) (hπ : ∀ i ∈ I, 1 / θ i ≤ π (u i)) (hπ' : ∀ i ∉ I, 0 ≤ π (u i)) :
    IsValidCut γ f D fun x ↦ π (x - x₀) - 1 := by
  intro x hx hfx
  obtain ⟨t, ht, rfl⟩ := hD x hx
  by_contra! hlt
  have hle : ∑ i ∈ I, t i / θ i ≤ π (x₀ + ∑ i, t i • u i - x₀) := by
    rw [add_sub_cancel_left, map_sum]
    simp only [map_smul, smul_eq_mul]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ I) fun i _ hi ↦ mul_nonneg (ht i) (hπ' i hi))
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hπ i hi) (ht i)
  have := ConcaveOn.le_apply_add_sum_smul_of_lt_one hf h₀ hγ₀ hθ hC hγ hray ht (by linarith)
  linarith

/-- **Valid cuts in the degenerate case, strict form** [HT, Theorem V.1, (7)][HT]: if all `θᵢ` are
finite, then every `x ∈ D` with `f x < γ` satisfies `π (x - x₀) > 1` for every linear functional `π`
with `π uᵢ ≥ 1 / θᵢ`. -/
theorem one_lt_apply_sub_of_lt {D : Set E} (hf : ConcaveOn ℝ C f)
    (hD : ∀ x ∈ D, ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ x = x₀ + ∑ i, t i • u i) (h₀ : x₀ ∈ C)
    (hγ₀ : γ ≤ f x₀) (hθ : ∀ i, 0 < θ i) (hC : ∀ i, x₀ + θ i • u i ∈ C)
    (hγ : ∀ i, γ ≤ f (x₀ + θ i • u i)) (π : E →ₗ[ℝ] ℝ) (hπ : ∀ i, 1 / θ i ≤ π (u i)) {x : E}
    (hx : x ∈ D) (hfx : f x < γ) : 1 < π (x - x₀) := by
  obtain ⟨t, ht, rfl⟩ := hD x hx
  by_contra! hle
  have h : ∑ i, t i / θ i ≤ π (x₀ + ∑ i, t i • u i - x₀) := by
    rw [add_sub_cancel_left, map_sum]
    simp only [map_smul, smul_eq_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hπ i) (ht i)
  exact hfx.not_ge (ConcaveOn.le_apply_add_sum_smul hf h₀ hγ₀ hθ hC hγ ht (h.trans hle))

/-- **A sufficient condition for global optimality** [HT, Theorem V.1][HT]: let `D` lie in the cone
with vertex `x₀` spanned by the `uᵢ`, and let `f (x₀ + θᵢ uᵢ) ≥ f x₀`, `θᵢ > 0`. If a linear
functional `π` with `π uᵢ ≥ 1 / θᵢ` satisfies `π (x - x₀) ≤ 1` on `D`, then `x₀` minimizes the
concave function `f` on `D`. -/
theorem isMinOn_of_apply_sub_le_one {D : Set E} (hf : ConcaveOn ℝ C f)
    (hD : ∀ x ∈ D, ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ x = x₀ + ∑ i, t i • u i) (h₀ : x₀ ∈ C)
    (hθ : ∀ i, 0 < θ i) (hC : ∀ i, x₀ + θ i • u i ∈ C)
    (hγ : ∀ i, f x₀ ≤ f (x₀ + θ i • u i)) (π : E →ₗ[ℝ] ℝ) (hπ : ∀ i, 1 / θ i ≤ π (u i))
    (hle : ∀ x ∈ D, π (x - x₀) ≤ 1) : IsMinOn f D x₀ :=
  isMinOn_iff.2 fun x hx ↦ by
    by_contra! hlt
    exact (one_lt_apply_sub_of_lt hf hD h₀ le_rfl hθ hC hγ π hπ hx hlt).not_ge (hle x hx)

end ConvexAnalysis
