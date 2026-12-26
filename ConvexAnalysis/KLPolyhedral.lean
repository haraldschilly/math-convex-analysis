/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.HoffmanBound
public import ConvexAnalysis.IterateConvergence
public import ConvexAnalysis.KLCalculus
public import ConvexAnalysis.KLRates
public import ConvexAnalysis.Lasso
public import ConvexAnalysis.SubgradientExistence
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The exponent 1/2 for polyhedral problems, and linear convergence for the lasso

Functions `x ↦ h (A x) + P x` with a linear map `A`, a locally strongly convex `h` and a polyhedral
convex `P` have the Kurdyka–Łojasiewicz exponent `1 / 2`, although they are not strongly convex if
`A` is not injective [Li–Pong, Corollary 5.1][LiPong2018]. This covers least squares with an
`ℓ¹` term or with linear constraints, and convex quadratic programs. As a consequence, the proximal
gradient method converges linearly for these problems; for the lasso this holds for all data, steps
`γ ‖A‖² < 2` and starting points [Bolte et al., Theorem 25][BolteNguyenPeypouquetSuter2017].

## Main definitions

* `ConvexAnalysis.IsPolyhedralFun P`: `P` is a polyhedral convex function without the value `⊥`,
  closed under sums, maxima and composition with linear maps.
* `ConvexAnalysis.IsLocallyStrongConvexFun h`: `h` is convex and strongly convex near every point of
  its domain.

## Main statements

* `ConvexAnalysis.IsPolyhedralFun.hasKLExponent_comp_add`: **the exponent `1 / 2` for
  `h (A x) + P x`**, and `ConvexAnalysis.hasKLExponent_iInf_comp_add` for minima of finitely many
  such functions [Li–Pong, Corollary 5.1][LiPong2018].
* `ConvexAnalysis.IsPolyhedralFun.hasKLExponent_leastSquares_add`,
  `ConvexAnalysis.IsPolyhedralFun.hasKLExponent_quadratic_add`,
  `ConvexAnalysis.hasKLExponent_iInf_quadratic_add`: least squares and convex quadratics plus
  polyhedral functions, and minima of the latter.
* `ConvexAnalysis.forwardBackward_exists_forall_le_pow`: **linear convergence of the proximal
  gradient method** for convex functions whose sum has the exponent `1 / 2` at its minimizers;
  `ConvexAnalysis.IsPolyhedralFun.leastSquares_exists_forall_le_pow` for least squares plus a
  polyhedral function.
* `ConvexAnalysis.ista_exists_forall_le_pow`: **linear convergence of ISTA for the lasso**, with
  hypotheses only on the data and the step.

## Implementation notes

The proof is direct: strong convexity of `h` and Hoffman's bound give the error bound
`dist (x, argmin F) ≤ c √(F x - F z)` near a minimizer `z`
(`ConvexAnalysis.exists_infDist_le_mul_rpow_of_isPolyhedralFun`), and
`ConvexAnalysis.ConvexFun.hasKLExponentAtWith_of_errorBound` turns it into the exponent.
[LiPong2018] goes through the error bound of Luo and Tseng for the proximal gradient step. At points
that are not critical every exponent is trivial, so no minimizer has to exist.

The finite dimension is needed only for the range of `A`: `H` is any real inner product space in the
results on exponents, and a Hilbert space for minima, where every function must have a
subgradient on its domain. The convergence results are in finite dimension, where the iterates
converge in norm.

The constants of the linear rate are not explicit: the exponent holds with a constant near each
minimizer, and the limit depends on the starting point.

Not formalized: nonconvex quadratics [Li–Pong, Corollary 5.2][LiPong2018], condition (ii) of
[Li–Pong, Corollary 5.1][LiPong2018] (`h` a conjugate of a strongly convex function on a
polyhedron), and the explicit constants of [BolteNguyenPeypouquetSuter2017].

PaperLib (`google-deepmind/formal-papers`, `PolyhedralQuadraticKL.lean`) has the exponent `1 / 2`
for quadratic functions, also nonconvex ones, on polyhedra and on finite unions of polyhedra in
finite-dimensional spaces; the `ℓ¹` term, general `h` and the linear rate of ISTA were not found
there. Nothing is adapted from it. optlib has the sublinear rates of the proximal gradient method
for the lasso. Mathlib has no polyhedral functions and no Kurdyka–Łojasiewicz inequality.

## References

* [G. Li, T. K. Pong, *Calculus of the exponent of Kurdyka–Łojasiewicz inequality and its
  applications to linear convergence of first-order methods*][LiPong2018], Found. Comput. Math. 18
  (2018), 1199–1232; results are cited with the numbers of arXiv:1602.02915v6.
* [J. Bolte, T. P. Nguyen, J. Peypouquet, B. W. Suter, *From error bounds to the complexity of
  first-order descent methods for convex functions*][BolteNguyenPeypouquetSuter2017], Math. Program.
  165 (2017), 471–507; results are cited with the numbers of arXiv:1510.08234v3.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 19 and 23.

## Tags

Kurdyka–Łojasiewicz exponent, polyhedral function, Hoffman bound, error bound, lasso, ISTA, proximal
gradient method, linear convergence, quadratic program
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Polyhedral functions -/

section Polyhedral

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {P Q : H → EReal}

/-- `P : H → [-∞, ∞]` is a **polyhedral convex function** [R, Section 19][R] that never takes the
value `-∞`: it is the maximum of finitely many, at least one, continuous affine functions
`a i x - b i` on the polyhedron `{x | c j x ≤ d j}`, and `⊤` outside. The definition describes the
epigraph, `P x ≤ t ↔ (∀ i, a i x - b i ≤ t) ∧ ∀ j, c j x ≤ d j`, which avoids maxima and cases. The
constant function `⊤` is included. Index types other than `Fin` are allowed by
`ConvexAnalysis.IsPolyhedralFun.of_finite`. -/
def IsPolyhedralFun (P : H → EReal) : Prop :=
  ∃ (m n : ℕ) (a : Fin (m + 1) → H →L[ℝ] ℝ) (b : Fin (m + 1) → ℝ) (c : Fin n → H →L[ℝ] ℝ)
    (d : Fin n → ℝ), ∀ (x : H) (t : ℝ), P x ≤ t ↔ (∀ i, a i x - b i ≤ t) ∧ ∀ j, c j x ≤ d j

/-- A function whose epigraph is given by finitely many inequalities `a i x - b i ≤ t`, at least
one, and `c j x ≤ d j` is polyhedral, for any finite index types. -/
theorem IsPolyhedralFun.of_finite {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]
    (a : ι → H →L[ℝ] ℝ) (b : ι → ℝ) (c : κ → H →L[ℝ] ℝ) (d : κ → ℝ)
    (h : ∀ (x : H) (t : ℝ), P x ≤ t ↔ (∀ i, a i x - b i ≤ t) ∧ ∀ j, c j x ≤ d j) :
    IsPolyhedralFun P := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    exact (f (Classical.arbitrary ι)).elim0)
  exact ⟨m, n, a ∘ f.symm, b ∘ f.symm, c ∘ e.symm, d ∘ e.symm, fun x t ↦ (h x t).trans
    (and_congr (f.symm.surjective.forall) (e.symm.surjective.forall))⟩

namespace IsPolyhedralFun

/-- A polyhedral function never takes the value `⊥`. -/
theorem bot_lt (hP : IsPolyhedralFun P) (x : H) : ⊥ < P x := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  refine bot_lt_iff_ne_bot.2 fun h0 ↦ ?_
  have := ((h x (a 0 x - b 0 - 1)).1 (by simp [h0])).1 0
  linarith

/-- Where a polyhedral function is finite, one of its affine pieces attains it. -/
private theorem exists_eq {m n : ℕ} {a : Fin (m + 1) → H →L[ℝ] ℝ} {b : Fin (m + 1) → ℝ}
    {c : Fin n → H →L[ℝ] ℝ} {d : Fin n → ℝ}
    (h : ∀ (x : H) (t : ℝ), P x ≤ t ↔ (∀ i, a i x - b i ≤ t) ∧ ∀ j, c j x ≤ d j) {x : H}
    (hx : P x < ⊤) : ∃ i, P x = ((a i x - b i : ℝ) : EReal) := by
  obtain ⟨s, hs, -⟩ := EReal.lt_iff_exists_real_btwn.1 hx
  have h1 := (h x s).1 hs.le
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ a i x - b i
  refine ⟨i, le_antisymm ((h x _).2 ⟨hi, h1.2⟩) (le_of_not_gt fun hlt ↦ ?_)⟩
  obtain ⟨t, ht, ht'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  rw [EReal.coe_lt_coe_iff] at ht'
  linarith [((h x t).1 ht.le).1 i]

/-- A polyhedral function is lower semicontinuous. -/
theorem lowerSemicontinuous (hP : IsPolyhedralFun P) : LowerSemicontinuous P := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  intro x y hy
  obtain ⟨t, hyt, htx⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have h1 : IsClosed {x | P x ≤ t} := by
    have : {x | P x ≤ t} = (⋂ i, {x | a i x - b i ≤ t}) ∩ ⋂ j, {x | c j x ≤ d j} := by
      ext x
      simp [h]
    rw [this]
    exact (isClosed_iInter fun i ↦
      isClosed_le ((a i).continuous.sub continuous_const) continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_le (c j).continuous continuous_const)
  filter_upwards [h1.isOpen_compl.mem_nhds (show x ∈ {x | P x ≤ t}ᶜ from not_le.2 htx)] with w hw
  exact hyt.trans (not_le.1 hw)

/-- A polyhedral function is convex. -/
theorem convexFun (hP : IsPolyhedralFun P) : ConvexFun P := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy α β hα hβ hαβ
  simp only [mem_epigraph] at hx hy
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_epigraph]
  rw [h] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e : b i = α * b i + β * b i := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx.1 i) hα, mul_le_mul_of_nonneg_left (hy.1 i) hβ]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e : d j = α * d j + β * d j := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx.2 j) hα, mul_le_mul_of_nonneg_left (hy.2 j) hβ]

/-- The sum of two polyhedral functions is polyhedral [R, Theorem 19.4][R]. -/
theorem add (hP : IsPolyhedralFun P) (hQ : IsPolyhedralFun Q) :
    IsPolyhedralFun fun x ↦ P x + Q x := by
  have hPb := hP.bot_lt
  have hQb := hQ.bot_lt
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  obtain ⟨m', n', a', b', c', d', h'⟩ := hQ
  refine .of_finite (fun i : Fin (m + 1) × Fin (m' + 1) ↦ a i.1 + a' i.2) (fun i ↦ b i.1 + b' i.2)
    (Sum.elim c c') (Sum.elim d d') fun x t ↦ ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hP' : P x < ⊤ := by
      by_contra h0
      rw [not_lt_top_iff.1 h0, EReal.top_add_of_ne_bot (hQb x).ne'] at hx
      exact absurd hx (by simp)
    have hQ' : Q x < ⊤ := by
      by_contra h0
      rw [not_lt_top_iff.1 h0, EReal.add_top_of_ne_bot (hPb x).ne'] at hx
      exact absurd hx (by simp)
    obtain ⟨p, hp⟩ : ∃ p : ℝ, P x = p := ⟨_, (EReal.coe_toReal hP'.ne (hPb x).ne').symm⟩
    obtain ⟨q, hq⟩ : ∃ q : ℝ, Q x = q := ⟨_, (EReal.coe_toReal hQ'.ne (hQb x).ne').symm⟩
    rw [hp, hq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    have h1 := (h x p).1 hp.le
    have h2 := (h' x q).1 hq.le
    refine ⟨fun i ↦ ?_, by rintro (j | j); exacts [h1.2 j, h2.2 j]⟩
    have h3 := h1.1 i.1
    have h4 := h2.1 i.2
    change a i.1 x + a' i.2 x - (b i.1 + b' i.2) ≤ t
    linarith
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ a i x - b i
    obtain ⟨i', hi'⟩ := Finite.exists_max fun i ↦ a' i x - b' i
    have h3 := (h x _).2 ⟨hi, fun j ↦ h2 (.inl j)⟩
    have h4 := (h' x _).2 ⟨hi', fun j ↦ h2 (.inr j)⟩
    refine (add_le_add h3 h4).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have : a i x + a' i' x - (b i + b' i') ≤ t := h1 (i, i')
    linarith

/-- The maximum of two polyhedral functions is polyhedral. -/
theorem sup (hP : IsPolyhedralFun P) (hQ : IsPolyhedralFun Q) :
    IsPolyhedralFun fun x ↦ P x ⊔ Q x := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  obtain ⟨m', n', a', b', c', d', h'⟩ := hQ
  refine .of_finite (Sum.elim a a') (Sum.elim b b') (Sum.elim c c') (Sum.elim d d') fun x t ↦ ?_
  rw [sup_le_iff, h, h']
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  tauto

/-- The composition of a polyhedral function with a continuous linear map is polyhedral, part of
[R, Corollary 19.3.1][R]. -/
theorem comp {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] (hP : IsPolyhedralFun P)
    (A : K →L[ℝ] H) : IsPolyhedralFun fun x ↦ P (A x) := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  exact ⟨m, n, fun i ↦ a i ∘L A, b, fun j ↦ c j ∘L A, d, fun x t ↦ h (A x) t⟩

end IsPolyhedralFun

/-- A continuous affine function `a x - b` is polyhedral. -/
theorem isPolyhedralFun_coe_clm_sub (a : H →L[ℝ] ℝ) (b : ℝ) :
    IsPolyhedralFun fun x ↦ ((a x - b : ℝ) : EReal) :=
  .of_finite (ι := Unit) (κ := Empty) (fun _ ↦ a) (fun _ ↦ b) Empty.elim Empty.elim fun x t ↦ by
    simp only [EReal.coe_le_coe_iff, forall_const, IsEmpty.forall_iff, and_true]

/-- A constant function is polyhedral. -/
theorem isPolyhedralFun_const (r : ℝ) : IsPolyhedralFun fun _ : H ↦ (r : EReal) := by
  simpa using isPolyhedralFun_coe_clm_sub (0 : H →L[ℝ] ℝ) (-r)

/-- A finite sum of polyhedral functions is polyhedral. -/
theorem IsPolyhedralFun.sum {ι : Type*} {s : Finset ι} {P : ι → H → EReal}
    (hP : ∀ i ∈ s, IsPolyhedralFun (P i)) : IsPolyhedralFun fun x ↦ ∑ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyhedralFun_const (H := H) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hP i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hP j (Finset.mem_insert_of_mem hj))

/-- The indicator function of a polyhedron `{x | c j x ≤ d j}` is polyhedral. -/
theorem isPolyhedralFun_convexIndicator {κ : Type*} [Finite κ] (c : κ → H →L[ℝ] ℝ) (d : κ → ℝ) :
    IsPolyhedralFun (convexIndicator {x | ∀ j, c j x ≤ d j}) := by
  refine .of_finite (ι := Unit) (fun _ ↦ 0) (fun _ ↦ 0) c d fun x t ↦ ?_
  by_cases hx : ∀ j, c j x ≤ d j
  · rw [convexIndicator_of_mem (show x ∈ {x | ∀ j, c j x ≤ d j} from hx)]
    simp [hx]
  · rw [convexIndicator_of_notMem (show x ∉ {x | ∀ j, c j x ≤ d j} from hx)]
    simp [hx]

/-- `μ |a x|` is polyhedral, for a continuous linear functional `a` and `μ ≥ 0`. -/
theorem isPolyhedralFun_mul_abs {μ : ℝ} (hμ : 0 ≤ μ) (a : H →L[ℝ] ℝ) :
    IsPolyhedralFun fun x ↦ ((μ * |a x| : ℝ) : EReal) := by
  have h := (isPolyhedralFun_coe_clm_sub (μ • a) 0).sup (isPolyhedralFun_coe_clm_sub (-(μ • a)) 0)
  convert h using 2 with x
  change _ = ((μ * a x - 0 : ℝ) : EReal) ⊔ ((-(μ * a x) - 0 : ℝ) : EReal)
  rw [← EReal.coe_strictMono.monotone.map_sup, sub_zero, sub_zero, ← abs_eq_max_neg, abs_mul,
    abs_of_nonneg hμ]

/-- The `ℓ¹` norm `μ ∑ i, |x i|` with a factor `μ ≥ 0` is polyhedral. -/
theorem isPolyhedralFun_mul_sum_abs {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 ≤ μ) :
    IsPolyhedralFun fun x : EuclideanSpace ℝ ι ↦ ((μ * ∑ i, |x i| : ℝ) : EReal) := by
  have h := IsPolyhedralFun.sum (s := Finset.univ) fun i _ ↦
    isPolyhedralFun_mul_abs hμ (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)
  convert h using 2 with x
  rw [Finset.mul_sum, EReal.coe_finsetSum]
  rfl

end Polyhedral

/-! ### The exponent `1 / 2` -/

section Exponent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K] {h : K → EReal}
  {P : H → EReal} {A : H →L[ℝ] K} {z : H}

/-- **The error bound behind the exponent `1 / 2`**: near a minimizer `z` of `F x = h (A x) + P x`,
with `P` polyhedral and `h` strongly convex near `A z`, `dist (x, [F ≤ F z]) ≤ c √(F x - F z)`.
Strong convexity bounds `‖A x - A z‖²` by a multiple of `F x - F z`, so `x` violates the linear
system `A y = A z`, `P y ≤ P z`, whose solutions are minimizers, by a multiple of `√(F x - F z)`;
Hoffman's bound `ConvexAnalysis.exists_hoffman_of_eq` gives the distance. -/
theorem exists_infDist_le_mul_rpow_of_isPolyhedralFun (hP : IsPolyhedralFun P) (A : H →L[ℝ] K)
    {U : Set K} (hU : U ∈ 𝓝 (A z)) {h₀ : K → ℝ} {μ : ℝ} (hμ : 0 < μ) (hh₀ : StrongConvexOn U μ h₀)
    (hU₀ : ∀ y ∈ U, h y = h₀ y) (hz : IsMinOn (fun x ↦ h (A x) + P x) univ z) (hPz : P z < ⊤) :
    ∃ c > 0, ∀ᶠ x in 𝓝 z, h (A z) + P z < h (A x) + P x →
      h (A x) + P x < h (A z) + P z + ((1 : ℝ) : EReal) →
        infDist x {y | h (A y) + P y ≤ h (A z) + P z} ≤
          c * ((h (A x) + P x).toReal - (h (A z) + P z).toReal) ^ (1 / 2 : ℝ) := by
  have hPb := hP.bot_lt
  have hPc := hP.convexFun
  obtain ⟨m, n, a, b, c, d, hab⟩ := hP
  -- a Lipschitz constant of `h₀` near `A z`
  obtain ⟨L, V, hV, hL⟩ := (hh₀.convexOn (by intro r; positivity)).locallyLipschitzOn_interior
    (mem_interior_iff_mem_nhds.2 hU)
  rw [nhdsWithin_eq_nhds.2 (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU))] at hV
  have hAz : A z ∈ U := mem_of_mem_nhds hU
  -- Hoffman's bound for `A y = A z`, `P y ≤ P z`
  set e := stdOrthonormalBasis ℝ K
  obtain ⟨κ, hκ, hH⟩ := exists_hoffman_of_eq
    (Sum.elim (fun i ↦ (a i : H →ₗ[ℝ] ℝ)) fun j ↦ (c j : H →ₗ[ℝ] ℝ))
    (fun j ↦ (innerₗ K (e j)) ∘ₗ (A : H →ₗ[ℝ] K))
  obtain ⟨p, hp⟩ : ∃ p : ℝ, P z = p := ⟨_, (EReal.coe_toReal hPz.ne (hPb z).ne').symm⟩
  have hFz : h (A z) + P z = ((h₀ (A z) + p : ℝ) : EReal) := by
    rw [hU₀ _ hAz, hp, EReal.coe_add]
  have hpz := (hab z p).1 hp.le
  set D := 1 + (L + 1) * (2 / √μ) with hD
  have hμs : 0 < √μ := Real.sqrt_pos.2 hμ
  have hD0 : 0 < D := by positivity
  refine ⟨κ * D, by positivity, ?_⟩
  filter_upwards [A.continuous.continuousAt.eventually hU, A.continuous.continuousAt.eventually hV]
    with x hxU hxV h1 h2
  have hxU : A x ∈ U := hxU
  have hPx : P x < ⊤ := by
    by_contra h0
    rw [not_lt_top_iff.1 h0, hU₀ _ hxU, EReal.coe_add_top, hFz, ← EReal.coe_add] at h2
    exact absurd h2 (by simp)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, P x = q := ⟨_, (EReal.coe_toReal hPx.ne (hPb x).ne').symm⟩
  have hFx : h (A x) + P x = ((h₀ (A x) + q : ℝ) : EReal) := by
    rw [hU₀ _ hxU, hq, EReal.coe_add]
  rw [hFz, hFx, EReal.coe_lt_coe_iff] at h1
  rw [hFz, hFx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h2
  rw [hFz, hFx, EReal.toReal_coe, EReal.toReal_coe]
  set s := h₀ (A x) + q - (h₀ (A z) + p) with hs
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  -- strong convexity at the midpoint of `x` and `z`
  have h3 : μ / 4 * ‖A x - A z‖ ^ 2 ≤ s := by
    have hmid := hh₀.2 hxU hAz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hmU := hh₀.1 hxU hAz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hPm := hPc.apply_smul_add_smul_le hq.le hp.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmin := isMinOn_iff.1 hz ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z) (mem_univ _)
    simp only [map_add, map_smul] at hmin
    rw [hFz, hU₀ _ hmU] at hmin
    have := hmin.trans (add_le_add_right hPm _)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at this
    simp only [smul_eq_mul] at hmid this
    linarith
  set ρ := s ^ (1 / 2 : ℝ) with hρ
  have hρ2 : ρ ^ 2 = s := by rw [hρ, ← Real.sqrt_eq_rpow, Real.sq_sqrt hs0.le]
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hs0.le _
  have hρ1 : s ≤ ρ := by nlinarith
  have h4 : ‖A x - A z‖ ≤ 2 / √μ * ρ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, div_pow, Real.sq_sqrt hμ.le, hρ2]
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  have h5 : |h₀ (A x) - h₀ (A z)| ≤ L * ‖A x - A z‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul _ hxV _ (mem_of_mem_nhds hV)
  have h6 : q - p ≤ D * ρ := by
    have := neg_le_of_abs_le h5
    have h7 : (L : ℝ) * ‖A x - A z‖ ≤ (L + 1) * (2 / √μ * ρ) := by gcongr; linarith
    rw [hD]
    linarith
  have h8 : ‖A x - A z‖ ≤ D * ρ := by
    have : 1 * (2 / √μ * ρ) ≤ (L + 1) * (2 / √μ * ρ) := by gcongr; linarith [L.coe_nonneg]
    rw [hD]
    linarith
  have hqx := (hab x q).1 hq.le
  obtain ⟨y, hy, hy', hxy⟩ := hH (Sum.elim (fun i ↦ b i + p) d) (fun j ↦ ⟪e j, A z⟫_ℝ)
    ⟨z, by
      rintro (i | j)
      · have := hpz.1 i
        simp only [Sum.elim_inl, ContinuousLinearMap.coe_coe]
        linarith
      · exact hpz.2 j, fun j ↦ rfl⟩ x (D * ρ) (by positivity) (by
      rintro (i | j)
      · have := hqx.1 i
        simp only [Sum.elim_inl, ContinuousLinearMap.coe_coe]
        linarith
      · have := hqx.2 j
        simp only [Sum.elim_inr, ContinuousLinearMap.coe_coe]
        nlinarith) fun j ↦ by
      change |⟪e j, A x⟫_ℝ - ⟪e j, A z⟫_ℝ| ≤ _
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [e.norm_eq_one, one_mul]
      exact h8
  have hAy : A y = A z := e.repr.injective (by
    ext j
    rw [e.repr_apply_apply, e.repr_apply_apply]
    exact hy' j)
  have hPy : P y ≤ p := (hab y p).2 ⟨fun i ↦ by
    have := hy (.inl i)
    simp only [Sum.elim_inl, ContinuousLinearMap.coe_coe] at this
    linarith, fun j ↦ hy (.inr j)⟩
  refine (infDist_le_dist_of_mem (show y ∈ {y | h (A y) + P y ≤ _} from ?_)).trans
    (by rw [dist_eq_norm, mul_assoc]; exact hxy)
  change h (A y) + P y ≤ _
  rw [hAy, hU₀ _ hAz, EReal.coe_add]
  exact add_le_add_right hPy _

/-- **The exponent `1 / 2` for `h (A x) + P x` at one point**, with `P` polyhedral, `A` linear and
`h` convex: it is enough that `h` agrees near `A z` with a real function that is strongly convex
there, and that `z ∈ dom ∂_L`. The space `H` may have infinite dimension, only that of the values of
`A` is finite. See `ConvexAnalysis.IsPolyhedralFun.hasKLExponent_comp_add`. -/
theorem IsPolyhedralFun.hasKLExponentAt_comp_add (hP : IsPolyhedralFun P) (A : H →L[ℝ] K)
    (hh : ConvexFun h) {U : Set K} (hU : U ∈ 𝓝 (A z)) {h₀ : K → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hh₀ : StrongConvexOn U μ h₀) (hU₀ : ∀ y ∈ U, h y = h₀ y)
    (hz : (limitingSubdifferential (fun x ↦ h (A x) + P x) z).Nonempty) :
    HasKLExponentAt (fun x ↦ h (A x) + P x) z (1 / 2) := by
  have hF : ConvexFun fun x ↦ h (A x) + P x :=
    ConvexFun.add_of_bot_lt_right (hh.comp_linearMap (A : H →ₗ[ℝ] K)) hP.convexFun hP.bot_lt
  by_cases hcr : IsCriticalPoint (fun x ↦ h (A x) + P x) z
  · have hmin := hF.isCriticalPoint_iff.1 hcr
    have hPz : P z < ⊤ := by
      by_contra h0
      have := hmin.mem_effectiveDomain
      rw [mem_effectiveDomain, not_lt_top_iff.1 h0, hU₀ _ (mem_of_mem_nhds hU)] at this
      exact absurd this (by simp)
    obtain ⟨c, hc, h1⟩ := exists_infDist_le_mul_rpow_of_isPolyhedralFun hP A hU hμ hh₀ hU₀
      (isMinOn_iff.2 fun y _ ↦ by simpa using hmin.le y) hPz
    refine ⟨c, hF.hasKLExponentAtWith_of_errorBound hz hc one_pos ?_⟩
    convert h1 using 6
    norm_num
  · exact hasKLExponentAt_of_not_isCriticalPoint hz hcr (by norm_num)

/-- `h : K → [-∞, ∞]` is convex and **locally strongly convex on its domain**: every point `w` with
`h w < ⊤` has a neighbourhood on which `h` is real valued and strongly convex, with a modulus that
may depend on `w`. In particular the domain is open. Examples are strongly convex real functions
(`ConvexAnalysis.isLocallyStrongConvexFun_coe_of_strongConvexOn`) and functions that are strongly
convex on every ball (`ConvexAnalysis.isLocallyStrongConvexFun_coe`). This is what the proofs need
of condition (i) of [Li–Pong, Corollary 5.1][LiPong2018], strong convexity on compact convex subsets
of an open domain. -/
structure IsLocallyStrongConvexFun (h : K → EReal) : Prop where
  /-- `h` is convex. -/
  convexFun : ConvexFun h
  /-- Near every point of its domain, `h` is a strongly convex real function. -/
  exists_strongConvexOn : ∀ w ∈ effectiveDomain h, ∃ U ∈ 𝓝 w, ∃ μ > 0, ∃ h₀ : K → ℝ,
    StrongConvexOn U μ h₀ ∧ ∀ y ∈ U, h y = h₀ y

omit [FiniteDimensional ℝ K] in
/-- A real convex function that is strongly convex on every ball around `0`, with a modulus that
depends on the ball, is locally strongly convex. -/
theorem isLocallyStrongConvexFun_coe {h : K → ℝ} (hh : ConvexOn ℝ univ h)
    (hs : ∀ r > 0, ∃ μ > 0, StrongConvexOn (ball 0 r) μ h) :
    IsLocallyStrongConvexFun fun y ↦ (h y : EReal) := by
  refine ⟨convexFun_coe_iff.2 hh, fun w _ ↦ ?_⟩
  obtain ⟨μ, hμ, hμ'⟩ := hs (‖w‖ + 1) (by positivity)
  exact ⟨ball 0 (‖w‖ + 1), isOpen_ball.mem_nhds (by simp), μ, hμ, h, hμ', fun _ _ ↦ rfl⟩

omit [FiniteDimensional ℝ K] in
/-- A strongly convex real function is locally strongly convex. -/
theorem isLocallyStrongConvexFun_coe_of_strongConvexOn {h : K → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hh : StrongConvexOn univ μ h) : IsLocallyStrongConvexFun fun y ↦ (h y : EReal) :=
  ⟨convexFun_coe_iff.2 (hh.convexOn fun r ↦ by positivity), fun _ _ ↦
    ⟨univ, univ_mem, μ, hμ, h, hh, fun _ _ ↦ rfl⟩⟩

/-- **Convex functions `h (A x) + P x` with polyhedral `P` have the exponent `1 / 2`**, the case of
one function in [Li–Pong, Corollary 5.1 (i)][LiPong2018]: `h` is convex and locally strongly convex
on its domain, `A` is a continuous linear map into a finite-dimensional space. The reference assumes
`h` twice continuously differentiable and lower semicontinuous on an open domain, and works in `ℝⁿ`;
`H` may be any real inner product space here. The function `x ↦ h (A x) + P x` need not be strongly
convex, and its minimizers need not be unique. -/
theorem IsPolyhedralFun.hasKLExponent_comp_add (hP : IsPolyhedralFun P)
    (hh : IsLocallyStrongConvexFun h) (A : H →L[ℝ] K) :
    HasKLExponent (fun x ↦ h (A x) + P x) (1 / 2) := fun z hz ↦ by
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
  have hd : A z ∈ effectiveDomain h := by
    by_contra h0
    rw [mem_effectiveDomain, not_lt_top_iff] at h0
    rw [h0, EReal.top_add_of_ne_bot (hP.bot_lt z).ne'] at hr
    exact absurd hr (by simp)
  obtain ⟨U, hU, μ, hμ, h₀, hh₀, hU₀⟩ := hh.exists_strongConvexOn _ hd
  exact hP.hasKLExponentAt_comp_add A hh.convexFun hU hμ hh₀ hU₀ hz

/-- A polyhedral function on a Hilbert space has a subgradient at every point of its domain
[R, Theorem 23.10][R]: the vector of an affine piece that attains the value. -/
theorem IsPolyhedralFun.nonempty_subdifferential [CompleteSpace H] (hP : IsPolyhedralFun P)
    (hz : P z < ⊤) : (subdifferential P z).Nonempty := by
  obtain ⟨m, n, a, b, c, d, hab⟩ := hP
  obtain ⟨i, hi⟩ := exists_eq hab hz
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (a i), ?_⟩
  rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe hi]
  intro y
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, map_sub]
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨t, ht, ht'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  rw [EReal.coe_lt_coe_iff] at ht'
  linarith [((hab y t).1 ht.le).1 i]

/-- `h (A x) + P x` has a subgradient at every point of its domain, for polyhedral `P` and locally
strongly convex `h`. -/
theorem IsPolyhedralFun.nonempty_subdifferential_comp_add [CompleteSpace H]
    (hP : IsPolyhedralFun P) (hh : IsLocallyStrongConvexFun h) (A : H →L[ℝ] K)
    (hz : h (A z) + P z < ⊤) : (subdifferential (fun x ↦ h (A x) + P x) z).Nonempty := by
  have hd : A z ∈ effectiveDomain h := by
    by_contra h0
    rw [mem_effectiveDomain, not_lt_top_iff] at h0
    rw [h0, EReal.top_add_of_ne_bot (hP.bot_lt z).ne'] at hz
    exact absurd hz (by simp)
  obtain ⟨U, hU, μ, hμ, h₀, hh₀, hU₀⟩ := hh.exists_strongConvexOn _ hd
  have hAz := hU₀ _ (mem_of_mem_nhds hU)
  have hPz : P z < ⊤ := by
    by_contra h0
    rw [not_lt_top_iff.1 h0, hAz] at hz
    exact absurd hz (by simp)
  obtain ⟨v, hv⟩ := hP.nonempty_subdifferential hPz
  obtain ⟨w, hw⟩ := hh.convexFun.nonempty_subdifferential_of_mem_interior (x := A z)
    (mem_interior_iff_mem_nhds.2 (mem_of_superset hU fun y hy ↦ by
      rw [mem_effectiveDomain, hU₀ y hy]; exact EReal.coe_lt_top _))
    (by rw [hAz]; exact EReal.bot_lt_coe _)
  exact ⟨_, (HasSubgradientAt.comp_continuousLinearMap A hw).add hv⟩

/-- **Minima of finitely many functions `h i (A i x) + P i x` have the exponent `1 / 2`**
[Li–Pong, Corollary 5.1 (i)][LiPong2018], with polyhedral `P i` and lower semicontinuous, locally
strongly convex `h i`. The reference has the same `h` and `A` for all `i`, a twice continuously
differentiable `h` and a minimum that is continuous on the domain of its subdifferential. -/
theorem hasKLExponent_iInf_comp_add [CompleteSpace H] {ι : Type*} [Finite ι] {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
    [∀ i, FiniteDimensional ℝ (K i)] {h : ∀ i, K i → EReal} {P : ι → H → EReal}
    (hh : ∀ i, IsLocallyStrongConvexFun (h i)) (hlsc : ∀ i, LowerSemicontinuous (h i))
    (hP : ∀ i, IsPolyhedralFun (P i)) (A : ∀ i, H →L[ℝ] K i) :
    HasKLExponent (fun x ↦ ⨅ i, h i (A i x) + P i x) (1 / 2) := by
  refine .iInf (F := fun i x ↦ h i (A i x) + P i x) (fun i ↦ ?_) (fun i x _ hx ↦ ?_)
    fun i ↦ (hP i).hasKLExponent_comp_add (hh i) (A i)
  · exact LowerSemicontinuous.add_ereal ((hlsc i).comp (A i).continuous)
      (hP i).lowerSemicontinuous
  · have hF : ConvexFun fun x ↦ h i (A i x) + P i x := ConvexFun.add_of_bot_lt_right
      ((hh i).convexFun.comp_linearMap (A i : H →ₗ[ℝ] K i)) (hP i).convexFun (hP i).bot_lt
    rw [hF.limitingSubdifferential_eq]
    exact (hP i).nonempty_subdifferential_comp_add (hh i) (A i) hx

/-! ### Least squares and convex quadratics -/

section LeastSquares

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- **Least squares plus a polyhedral function has the exponent `1 / 2`**: `‖A x - b‖² / 2 + P x`,
for example with `P = μ ‖·‖₁` or the indicator of a polyhedron, for every linear map `A` with
finite-dimensional range, injective or not. -/
theorem IsPolyhedralFun.hasKLExponent_leastSquares_add (hP : IsPolyhedralFun P) (A : H →L[ℝ] K)
    [FiniteDimensional ℝ A.range] (b : K) :
    HasKLExponent (fun x ↦ ((‖A x - b‖ ^ 2 / 2 : ℝ) : EReal) + P x) (1 / 2) :=
  hP.hasKLExponent_comp_add (h := fun w : A.range ↦ ((‖(w : K) - b‖ ^ 2 / 2 : ℝ) : EReal))
    (isLocallyStrongConvexFun_coe_of_strongConvexOn one_pos
      (strongConvexOn_norm_sub_sq_div_two A.range.subtypeL b fun v ↦ by simp)) A.rangeRestrict

/-- A positive operator `Q` in finite dimension is `A† A` for a linear map `A` into some `ℝᵐ`, in
the form `‖A x‖² = ⟪Q x, x⟫`. -/
theorem exists_norm_sq_eq_inner_of_isPositive [FiniteDimensional ℝ H] {Q : H →L[ℝ] H}
    (hQ : Q.IsPositive) :
    ∃ (m : ℕ) (A : H →L[ℝ] EuclideanSpace ℝ (Fin m)), ∀ x, ‖A x‖ ^ 2 = ⟪Q x, x⟫_ℝ := by
  obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1 hQ
  refine ⟨m, LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap
    ∘ₗ LinearMap.pi fun i ↦ innerₗ H (u i)), fun x ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [_root_.sum_apply, sum_inner, InnerProductSpace.rankOne_apply,
    real_inner_smul_left, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ ↦ sq ⟪u i, x⟫_ℝ

/-- **A convex quadratic plus a polyhedral function has the exponent `1 / 2`**, special case of
[Li–Pong, Corollary 5.2][LiPong2018] (which also has nonconvex quadratics): `⟪Q x, x⟫ / 2 + P x` for
positive semidefinite `Q`. A linear term is part of `P`. With the indicator of a polyhedron this is
the convex quadratic program. -/
theorem IsPolyhedralFun.hasKLExponent_quadratic_add [FiniteDimensional ℝ H]
    (hP : IsPolyhedralFun P) {Q : H →L[ℝ] H} (hQ : Q.IsPositive) :
    HasKLExponent (fun x ↦ ((⟪Q x, x⟫_ℝ / 2 : ℝ) : EReal) + P x) (1 / 2) := by
  obtain ⟨m, A, hA⟩ := exists_norm_sq_eq_inner_of_isPositive hQ
  simpa only [sub_zero, hA] using hP.hasKLExponent_leastSquares_add A 0

/-- **Minima of finitely many convex quadratics plus polyhedral functions have the exponent
`1 / 2`**, special case of [Li–Pong, Corollary 5.2][LiPong2018]: there the quadratics may be
nonconvex, but the minimum has to be continuous on the domain of its subdifferential. -/
theorem hasKLExponent_iInf_quadratic_add [FiniteDimensional ℝ H] {ι : Type*} [Finite ι]
    {P : ι → H → EReal} (hP : ∀ i, IsPolyhedralFun (P i)) {Q : ι → H →L[ℝ] H}
    (hQ : ∀ i, (Q i).IsPositive) :
    HasKLExponent (fun x ↦ ⨅ i, ((⟪Q i x, x⟫_ℝ / 2 : ℝ) : EReal) + P i x) (1 / 2) := by
  choose m A hA using fun i ↦ exists_norm_sq_eq_inner_of_isPositive (hQ i)
  have hs : ∀ i, StrongConvexOn univ 1 fun y : EuclideanSpace ℝ (Fin (m i)) ↦ ‖y‖ ^ 2 / 2 :=
    fun i ↦ by
      simpa using strongConvexOn_norm_sub_sq_div_two (ContinuousLinearMap.id ℝ _)
        (0 : EuclideanSpace ℝ (Fin (m i))) (m := 1) fun v ↦ by simp
  have h := hasKLExponent_iInf_comp_add (P := P)
    (h := fun i (y : EuclideanSpace ℝ (Fin (m i))) ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
    (fun i ↦ isLocallyStrongConvexFun_coe_of_strongConvexOn one_pos (hs i))
    (fun i ↦ (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous) hP A
  simpa only [hA] using h

end LeastSquares

end Exponent

/-! ### Linear convergence of the proximal gradient method -/

section ForwardBackward

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → ℝ} {f' : H → H} {g : H → EReal} {L γ : ℝ} {x : ℕ → H}

/-- The proximal gradient method for convex `f`, `g` gives descent sequences of `f + g` with
`a = 1 / γ - L / 2`, `b = 1 / γ + L` for every step `γ` with `γ L < 2`, if the iterates converge to
a minimizer. Without convexity of `g`, `ConvexAnalysis.proxGrad_isDescentSeqTo` needs `γ L < 1`. -/
theorem forwardBackward_isDescentSeqTo (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {w : H}
    (hw : IsMinOn (fun y ↦ (f y : EReal) + g y) univ w) (hxw : Tendsto x atTop (𝓝 w)) :
    IsDescentSeqTo (fun y ↦ (f y : EReal) + g y) (γ⁻¹ - L / 2) (γ⁻¹ + L) x w := by
  have hgb := hgp.bot_lt
  have hconv : ConvexFun fun y ↦ (f y : EReal) + g y :=
    ConvexFun.add_of_bot_lt_right (convexFun_coe_iff.2 hf) hg hgb
  have hprox : ∀ k, IsProxAt (fun y ↦ (γ : EReal) * g y) (x (k + 1)) (x k - γ • f' (x k)) :=
    fun k ↦ by
      rw [isProxAt_const_mul_iff_hasSubgradientAt hg hgp hγ]
      exact (hg.prox_const_mul_eq_iff hglsc hgp hγ).1 (hx k).symm
  have h2 := proxGrad_exists_norm_le (γ := fun _ ↦ γ) hf' hL hγ (fun _ ↦ ⟨le_rfl, le_rfl⟩) hgb
    hgp.nonempty_effectiveDomain hprox
  refine ⟨?_, by positivity, fun k ↦ ?_, h2, id, strictMono_id, hxw, ?_⟩
  · have : 0 < γ⁻¹ * (2 - γ * L) := mul_pos (inv_pos.2 hγ) (by linarith)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hγ.ne'] at this
    linarith
  · by_cases hk : g (x k) = ⊤
    · simp only [hk, EReal.coe_add_top, le_top]
    · obtain ⟨s, hs⟩ : ∃ s : ℝ, g (x k) = s := ⟨_, (EReal.coe_toReal hk (hgb _).ne').symm⟩
      obtain ⟨r, hr, h1⟩ := proxGradStep_le_sub_norm_sq hf' hL hg hglsc hgp hγ hs
      rw [← hx k] at hr h1
      simp only [hr, hs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · -- the values converge, by the subgradient inequality at `w`
    choose W hW hWb using h2
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (f w : EReal) + g w = r := by
      obtain ⟨y, hy⟩ := hgp.nonempty_effectiveDomain
      have := (isMinOn_iff.1 hw y (mem_univ y)).trans_lt
        (EReal.add_lt_top (EReal.coe_ne_top _) hy.ne)
      exact ⟨_, (EReal.coe_toReal this.ne (by simp [(hgb w).ne'])).symm⟩
    have hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
      simpa using ((hxw.comp (tendsto_add_atTop_nat 1)).sub hxw).norm
    have hWt : Tendsto (fun k : ℕ ↦ r + ‖w - x (k + 1)‖ * ((γ⁻¹ + L) * ‖x (k + 1) - x k‖)) atTop
        (𝓝 r) := by
      have h3 : Tendsto (fun k ↦ ‖w - x (k + 1)‖) atTop (𝓝 0) := by
        simpa using ((hxw.comp (tendsto_add_atTop_nat 1)).const_sub w).norm
      simpa using (h3.mul (hstep.const_mul (γ⁻¹ + L))).const_add r
    change Tendsto (fun k ↦ (f (x k) : EReal) + g (x k)) atTop (𝓝 ((f w : EReal) + g w))
    rw [hr, ← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (r : EReal))
      tendsto_const_nhds (EReal.tendsto_coe.2 hWt)
      (fun k ↦ hr ▸ isMinOn_iff.1 hw _ (mem_univ _)) fun k ↦ ?_
    have h3 := hW k
    rw [hconv.limitingSubdifferential_eq, mem_subdifferential] at h3
    obtain ⟨t, ht⟩ := h3.exists_coe
    have h4 := (hasSubgradientAt_iff_of_eq_coe (f := fun y ↦ (f y : EReal) + g y) ht).1 h3 w
    simp only [hr, EReal.coe_le_coe_iff] at h4
    change (f (x (k + 1)) : EReal) + g (x (k + 1)) ≤ _
    rw [show (f (x (k + 1)) : EReal) + g (x (k + 1)) = t from ht, EReal.coe_le_coe_iff]
    have h5 := neg_le_of_abs_le (abs_real_inner_le_norm (w - x (k + 1)) (W k))
    have h6 := mul_le_mul_of_nonneg_left (hWb k) (norm_nonneg (w - x (k + 1)))
    linarith

/-- A geometric bound from an index `N` on is one for all indices, with another constant. -/
theorem exists_forall_le_mul_pow_of_add {u : ℕ → ℝ} {C q : ℝ} {N : ℕ} (hq : 0 < q)
    (h : ∀ k, u (N + k) ≤ C * q ^ k) : ∃ C', ∀ k, u k ≤ C' * q ^ k := by
  obtain ⟨M, hM⟩ := ((Set.finite_Iio N).image fun k ↦ u k / q ^ k).bddAbove
  refine ⟨max M (C / q ^ N), fun k ↦ ?_⟩
  have hk : 0 < q ^ k := pow_pos hq k
  rw [← div_le_iff₀ hk]
  rcases lt_or_ge k N with h1 | h1
  · exact (hM ⟨k, h1, rfl⟩).trans (le_max_left _ _)
  · refine le_max_of_le_right ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [div_le_div_iff₀ hk (pow_pos hq N), pow_add]
    calc u (N + j) * q ^ N ≤ C * q ^ j * q ^ N := by
          gcongr
          exact h j
      _ = _ := by ring

/-- **Linear convergence of the proximal gradient method** without strong convexity: let `f` be
convex with an `L`-Lipschitz gradient, `g` proper, convex and lower semicontinuous, `0 < γ` and
`γ L < 2`. If `f + g` has a minimizer, and the exponent `1 / 2` at every minimizer, then the
iterates converge to a minimizer `w` with `‖x k - w‖ ≤ C q ^ k` and `F (x (k + 1)) ≤ F w + C q ^ k`
for all `k` and some `q < 1`. The numbers `C`, `q` depend on the starting point; the constants from
some index on are those of `ConvexAnalysis.IsDescentSeqTo.eventually_forall_le_pow_half`. The value
at `x 0` may be `⊤`, so the bound for the values starts at `x 1`. -/
theorem forwardBackward_exists_forall_le_pow (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {xs : H}
    (hxs : IsMinOn (fun y ↦ (f y : EReal) + g y) univ xs)
    (hKL : ∀ w, IsMinOn (fun y ↦ (f y : EReal) + g y) univ w →
      HasKLExponentAt (fun y ↦ (f y : EReal) + g y) w (1 / 2)) :
    ∃ w, IsMinOn (fun y ↦ (f y : EReal) + g y) univ w ∧ ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k,
      ‖x k - w‖ ≤ C * q ^ k ∧
      (f (x (k + 1)) : EReal) + g (x (k + 1)) ≤
        (f w : EReal) + g w + ((C * q ^ k : ℝ) : EReal) := by
  obtain ⟨w, hw, hxw⟩ := forwardBackward_exists_tendsto hf hf' hL0 hL hg hglsc hgp hγ hγL hx hxs
  obtain ⟨c, hc⟩ := hKL w hw
  have hD := forwardBackward_isDescentSeqTo hf hf' hL0 hL hg hglsc hgp hγ hγL hx hw hxw
  obtain ⟨N, hN, hN1⟩ := ((hD.eventually_forall_le_pow_half hc).and (eventually_ge_atTop 1)).exists
  set p := (1 + (γ⁻¹ - L / 2) / (c * (γ⁻¹ + L)) ^ 2)⁻¹ with hp
  have hpos : 0 < (γ⁻¹ - L / 2) / (c * (γ⁻¹ + L)) ^ 2 :=
    div_pos hD.pos_left (pow_pos (mul_pos hc.pos hD.pos_right) 2)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hq0 : 0 < √p := Real.sqrt_pos.2 hp0
  have hq1 : √p < 1 := by rwa [Real.sqrt_lt' one_pos, one_pow]
  have hpq : p ≤ √p := by
    have := Real.mul_self_sqrt hp0.le
    nlinarith
  set F : H → EReal := fun y ↦ (f y : EReal) + g y
  obtain ⟨C₁, hC₁⟩ := exists_forall_le_mul_pow_of_add (u := fun k ↦ ‖x k - w‖) (N := N) hq0
    fun k ↦ (hN k).2
  -- the values are finite from the first step on
  have hval : ∀ k, ∃ t : ℝ, F (x (k + 1)) = t := fun k ↦
    exists_coe_of_mem_limitingSubdifferential (hD.exists_norm_le k).choose_spec.1
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hc.nonempty.choose_spec
  change F w = r at hr
  have hgap : 0 ≤ (F (x N)).toReal - (F w).toReal := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN1
    obtain ⟨t, ht⟩ := hval M
    have := isMinOn_iff.1 hw (x (M + 1)) (mem_univ _)
    change F w ≤ F (x (M + 1)) at this
    rw [hr, ht, EReal.coe_le_coe_iff] at this
    rw [ht, hr, EReal.toReal_coe, EReal.toReal_coe]
    linarith
  obtain ⟨C₂, hC₂⟩ := exists_forall_le_mul_pow_of_add
    (u := fun k ↦ (F (x k)).toReal - (F w).toReal) (N := N) hq0 fun k ↦ (hN k).1.trans (by
      rw [mul_comm]
      gcongr)
  refine ⟨w, hw, max C₁ (C₂ * √p), √p, ⟨hq0, hq1⟩, fun k ↦
    ⟨(hC₁ k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩⟩
  obtain ⟨t, ht⟩ := hval k
  have h1 := hC₂ (k + 1)
  rw [ht, hr, EReal.toReal_coe, EReal.toReal_coe, pow_succ'] at h1
  have h2 := mul_le_mul_of_nonneg_right (le_max_right C₁ (C₂ * √p)) (pow_nonneg hq0.le k)
  change F (x (k + 1)) ≤ F w + _
  rw [hr, ht, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- **Linear convergence of the proximal gradient method for `‖A x - b‖² / 2 + P x`** with
polyhedral `P`, for every linear map `A`, injective or not, every step `γ > 0` with `γ ‖A‖² < 2` and
every starting point, if there is a minimizer. With the indicator of a polyhedron this is projected
gradient descent for constrained least squares. -/
theorem IsPolyhedralFun.leastSquares_exists_forall_le_pow {P : H → EReal} (hP : IsPolyhedralFun P)
    (A : H →L[ℝ] K) (b : K) (hγ : 0 < γ) (hγA : γ * ‖A‖ ^ 2 < 2)
    (hx : ∀ k, x (k + 1) = proxGradStep (fun y ↦ A.adjoint (A y - b)) P γ (x k)) {xs : H}
    (hPxs : P xs < ⊤)
    (hxs : IsMinOn (fun y ↦ ((‖A y - b‖ ^ 2 / 2 : ℝ) : EReal) + P y) univ xs) :
    ∃ w, IsMinOn (fun y ↦ ((‖A y - b‖ ^ 2 / 2 : ℝ) : EReal) + P y) univ w ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k ∧
        ((‖A (x (k + 1)) - b‖ ^ 2 / 2 : ℝ) : EReal) + P (x (k + 1)) ≤
          ((‖A w - b‖ ^ 2 / 2 : ℝ) : EReal) + P w + ((C * q ^ k : ℝ) : EReal) := by
  refine forwardBackward_exists_forall_le_pow (convexOn_norm_sub_sq_div_two A b)
    (hasGradientAt_norm_sub_sq_div_two A b) (sq_nonneg ‖A‖) (norm_adjoint_apply_sub_sub_le A b)
    hP.convexFun hP.lowerSemicontinuous ⟨hP.bot_lt, xs, hPxs⟩ hγ hγA hx hxs fun w hw ↦ ?_
  refine hP.hasKLExponent_leastSquares_add A b w ⟨0, IsLocalMin.isCriticalPoint
    (Eventually.of_forall fun y ↦ isMinOn_iff.1 hw y (mem_univ y)) ?_ ?_⟩
  · exact (isMinOn_iff.1 hw xs (mem_univ xs)).trans_lt
      (EReal.add_lt_top (EReal.coe_ne_top _) hPxs.ne)
  · exact EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, hP.bot_lt w⟩

section Lasso

variable {ι : Type*} [Fintype ι] (A : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {μ : ℝ}

omit [CompleteSpace K] in
/-- The lasso objective `‖A x - b‖² / 2 + μ ‖x‖₁` with `μ > 0` has a minimizer. -/
theorem exists_isMinOn_lasso (hμ : 0 < μ) :
    ∃ w, IsMinOn (fun y : EuclideanSpace ℝ ι ↦ ‖A y - b‖ ^ 2 / 2 + μ * ∑ i, |y i|) univ w := by
  have hc : Continuous fun y : EuclideanSpace ℝ ι ↦ ‖A y - b‖ ^ 2 / 2 + μ * ∑ i, |y i| := by
    fun_prop
  have ht : Tendsto (fun y : EuclideanSpace ℝ ι ↦ ‖A y - b‖ ^ 2 / 2 + μ * ∑ i, |y i|)
      (cocompact _) atTop := by
    refine tendsto_atTop_mono (fun y ↦ ?_) ((tendsto_norm_cocompact_atTop).const_mul_atTop hμ)
    have h1 : ‖y‖ ≤ ∑ i, |y i| := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, ?_⟩
      simpa only [Real.norm_eq_abs] using
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (y i)
    have := mul_le_mul_of_nonneg_left h1 hμ.le
    have := sq_nonneg ‖A y - b‖
    linarith
  obtain ⟨w, hw⟩ := hc.exists_forall_le ht
  exact ⟨w, isMinOn_iff.2 fun y _ ↦ hw y⟩

/-- **Linear convergence of ISTA for the lasso**, for all data, variant of
[Bolte et al., Theorem 25][BolteNguyenPeypouquetSuter2017]: for every matrix or linear map `A`,
injective or not, every `b`, `μ > 0`, every step `γ > 0` with `γ ‖A‖² < 2` and every starting point,
the iterates `x (k + 1) = S_{γ μ} (x k - γ A† (A x k - b))` (soft thresholding) converge to a
minimizer `w` of `F x = ‖A x - b‖² / 2 + μ ‖x‖₁`, with `‖x k - w‖ ≤ C q ^ k` and
`F (x k) - F w ≤ C q ^ k` for all `k`, for some `q < 1`. The reference allows variable steps and has
explicit constants in terms of a Hoffman constant; here `C` and `q` are not explicit and may depend
on the starting point. Compare the sublinear rate `ConvexAnalysis.ista_rate_lasso`, whose constant
is explicit. -/
theorem ista_exists_forall_le_pow (hμ : 0 < μ) (hγ : 0 < γ) (hγA : γ * ‖A‖ ^ 2 < 2)
    {x : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ k, x (k + 1) = WithLp.toLp 2 fun i ↦
      softThreshold (γ * μ) ((x k - γ • A.adjoint (A (x k) - b)) i)) :
    ∃ w, IsMinOn (fun y ↦ ‖A y - b‖ ^ 2 / 2 + μ * ∑ i, |y i|) univ w ∧
      ∃ C, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ k, ‖x k - w‖ ≤ C * q ^ k ∧
        ‖A (x k) - b‖ ^ 2 / 2 + μ * ∑ i, |x k i| - (‖A w - b‖ ^ 2 / 2 + μ * ∑ i, |w i|) ≤
          C * q ^ k := by
  have hx' : ∀ k, x (k + 1) = proxGradStep (fun y ↦ A.adjoint (A y - b))
      (fun z ↦ ((μ * ∑ i, |z i| : ℝ) : EReal)) γ (x k) := fun k ↦ by
    rw [proxGradStep_mul_sum_abs hγ.le hμ.le]
    exact hx k
  obtain ⟨xs, hxs⟩ := exists_isMinOn_lasso A b hμ
  obtain ⟨w, hw, C, q, hq, h⟩ :=
    (isPolyhedralFun_mul_sum_abs hμ.le).leastSquares_exists_forall_le_pow A b hγ hγA hx'
      (EReal.coe_lt_top _) (xs := xs) (isMinOn_iff.2 fun y _ ↦ by
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact isMinOn_iff.1 hxs y (mem_univ y))
  simp only [isMinOn_iff, ← EReal.coe_add, EReal.coe_le_coe_iff] at hw h
  refine ⟨w, isMinOn_iff.2 hw, max (max C (C / q)) (‖A (x 0) - b‖ ^ 2 / 2 + μ * ∑ i, |x 0 i| -
    (‖A w - b‖ ^ 2 / 2 + μ * ∑ i, |w i|)), q, hq, fun k ↦ ⟨(h k).1.trans ?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (pow_nonneg hq.1.le k)
  · rcases k with _ | k
    · rw [pow_zero, mul_one]
      exact le_max_right _ _
    · have h1 : C / q * q ^ (k + 1) = C * q ^ k := by
        rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hq.1.ne']
      have h2 := mul_le_mul_of_nonneg_right ((le_max_right C (C / q)).trans (le_max_left _
        (‖A (x 0) - b‖ ^ 2 / 2 + μ * ∑ i, |x 0 i| - (‖A w - b‖ ^ 2 / 2 + μ * ∑ i, |w i|))))
        (pow_nonneg hq.1.le (k + 1))
      linarith [(h k).2]

end Lasso
end ForwardBackward

end ConvexAnalysis
