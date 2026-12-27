/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Semialgebraic.Examples
public import ConvexAnalysis.MoreauEnvelope
public import ConvexAnalysis.LimitingSubdifferential

/-!
# Semialgebraic functions with values in `[-∞, ∞]`

A function `f : V → EReal` is *semialgebraic* if its epigraph is a semialgebraic subset of `V × ℝ`.
This class contains the real valued semialgebraic functions and the indicators of semialgebraic
sets, and it is closed under the operations of optimization: sums, products with real constants,
finite and constrained infima and suprema, compositions, conjugates, Moreau envelopes. The graphs of
the Fréchet and of the limiting subdifferential of a semialgebraic function are semialgebraic sets.
Both the tactics `fun_prop` and `semialg` know the rules.

## Main definitions

* `ConvexAnalysis.IsSemialgebraicEReal f`: the epigraph of `f : V → EReal` is semialgebraic.

## Main statements

* `ConvexAnalysis.isSemialgebraicEReal_iff_graph`: **epigraph or graph**: `f` is semialgebraic iff
  its graph over the real numbers and the set `{x | f x = ⊥}` are;
  `ConvexAnalysis.isSemialgebraicEReal_iff_graph_of_ne_bot` for functions that are never `⊥`.
* `ConvexAnalysis.isSemialgebraicEReal_coe_iff`,
  `ConvexAnalysis.isSemialgebraicEReal_convexIndicator_iff`: a real valued function is semialgebraic
  in the sense of this file iff its graph is semialgebraic, and an indicator iff its set is.
* `ConvexAnalysis.IsSemialgebraic.ofPred_le_ereal` and the like: inequalities and equations between
  such functions describe semialgebraic sets.
* Rules: `ConvexAnalysis.IsSemialgebraicEReal.comp`,
  `ConvexAnalysis.IsSemialgebraicEReal.comp_linearMap`, `ConvexAnalysis.IsSemialgebraicEReal.add`,
  `ConvexAnalysis.IsSemialgebraicEReal.const_mul`, `ConvexAnalysis.IsSemialgebraicEReal.finset_sum`,
  `ConvexAnalysis.IsSemialgebraicEReal.sum_piLp` (separable sums),
  `ConvexAnalysis.IsSemialgebraicEReal.max`, `ConvexAnalysis.IsSemialgebraicEReal.biInf` (infimal
  projections with constraints), and others.
* `ConvexAnalysis.IsSemialgebraicEReal.moreauEnvelope`,
  `ConvexAnalysis.IsSemialgebraicEReal.fenchelConjugate`,
  `ConvexAnalysis.IsSemialgebraicEReal.infimalConvolution`,
  `ConvexAnalysis.IsSemialgebraicEReal.isSemialgebraic_isProxAt`: constructions of convex analysis,
  for functions that need not be convex.
* `ConvexAnalysis.IsSemialgebraicEReal.isSemialgebraic_hasFrechetSubgradientAt`,
  `ConvexAnalysis.IsSemialgebraicEReal.isSemialgebraic_mem_limitingSubdifferential`: **the graphs of
  the Fréchet and the limiting subdifferential are semialgebraic**.

## Implementation notes

**Why the epigraph.** [ABS, Definition 2.1][AttouchBolteSvaiter2013] calls `f : ℝⁿ → ℝ ∪ {+∞}`
semialgebraic if its graph over the real numbers is. For functions that are never `⊥` this is the
same. With the value `⊥` the graph alone is not enough: every function with values in `{⊥, ⊤}` has
an empty graph. The epigraph decides where `f` is `⊥`, it needs no second condition, and the order
relations `f x ≤ s` with real `s` are what the operations in `EReal` reduce to. A function that is
known by its graph enters through `ConvexAnalysis.isSemialgebraicEReal_iff_graph`.

**How to prove that a function is semialgebraic.** `fun_prop` composes the rules; use
`fun_prop (disch := semialg)` if indicators, constraints or definitions by cases occur, with the
facts about the sets in the local context. `semialg` proves that `{x | φ x}` is semialgebraic if `φ`
contains `f x ≤ g x`, `f x < g x` or `f x = g x` in `EReal`.

**Dimension.** The rules hold for a domain `V` of any dimension. Only the composition with a
semialgebraic map `a : V → W` is limited by `a`, whose values lie in a space of finite dimension;
for linear maps between spaces of any dimension there is
`ConvexAnalysis.IsSemialgebraicEReal.comp_linearMap`. The tactics need finite dimension, since the
identity and the projection `V × ℝ → V` are semialgebraic maps only then. Norms and inner products,
hence the constructions of convex analysis from the Moreau envelope on, need it as well.

**Conventions.** Sums and differences are those of `EReal`, with `⊤ + ⊥ = ⊥`; the rules hold without
conditions on infinite values. Products of two extended-valued functions are not covered, only
those with a real constant.

PaperLib (commit a83cc06, `SemialgebraicKL.lean`) has a predicate of the same name for functions on
`Fin n → ℝ`: never `⊥`, and the graph is semialgebraic. Its rules are constants, polynomials,
real semialgebraic maps, indicators, sums and linear changes of variables, and it proves that the
graph of the Fréchet subdifferential is semialgebraic. Mathlib has no semialgebraic functions.
Nothing is adapted.

## References

* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 2.2.
* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex and
  nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494, Section 5.

## Tags

semialgebraic function, extended real valued function, epigraph, Moreau envelope, limiting
subdifferential
-/

@[expose] public section

open Module Set Filter
open scoped InnerProductSpace Topology

namespace ConvexAnalysis

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A function `f : V → EReal` is *semialgebraic* if its epigraph `{(x, s) | f x ≤ s}` is a
semialgebraic subset of `V × ℝ`. For functions that are never `⊥` this is the notion of
[ABS, Definition 2.1][AttouchBolteSvaiter2013], which uses the graph
(`ConvexAnalysis.isSemialgebraicEReal_iff_graph_of_ne_bot`). -/
@[fun_prop]
def IsSemialgebraicEReal (f : V → EReal) : Prop := IsSemialgebraic (epigraph f)

/-- A real number is at most `a : EReal` iff it is at most every real upper bound of `a`. -/
theorem coe_le_iff_forall_real {a : EReal} {r : ℝ} : (r : EReal) ≤ a ↔ ∀ s : ℝ, a ≤ s → r ≤ s := by
  refine ⟨fun h s hs ↦ EReal.coe_le_coe_iff.1 (h.trans hs), fun h ↦ ?_⟩
  induction a with
  | bot => exact absurd (h (r - 1) bot_le) (by linarith)
  | coe a => exact EReal.coe_le_coe_iff.2 (h a le_rfl)
  | top => exact le_top

private theorem add_le_coe_iff {a b : EReal} {t : ℝ} : a + b ≤ t ↔
    a = ⊥ ∨ b = ⊥ ∨ ∃ s r : ℝ, a ≤ s ∧ b ≤ r ∧ s + r ≤ t := by
  constructor
  · intro h
    induction a with
    | bot => exact .inl rfl
    | top =>
      induction b with
      | bot => exact .inr (.inl rfl)
      | coe b => simp at h
      | top => simp at h
    | coe a =>
      induction b with
      | bot => exact .inr (.inl rfl)
      | coe b => exact .inr (.inr ⟨a, b, le_rfl, le_rfl, by exact_mod_cast h⟩)
      | top => simp at h
  · rintro (rfl | rfl | ⟨s, r, h1, h2, h3⟩)
    · simp
    · simp
    · exact (add_le_add h1 h2).trans (by exact_mod_cast h3)

/-! ### Descriptions -/

section Basic

variable {f g : V → EReal}

/-- The definition of semialgebraic functions, with the epigraph written out. -/
theorem isSemialgebraicEReal_iff :
    IsSemialgebraicEReal f ↔ IsSemialgebraic {p : V × ℝ | f p.1 ≤ p.2} := Iff.rfl

namespace IsSemialgebraicEReal

/-- The composition of a semialgebraic function with a semialgebraic map is semialgebraic. -/
@[fun_prop]
theorem comp {f : W → EReal} (hf : IsSemialgebraicEReal f) {a : V → W}
    (ha : IsSemialgebraicFun a) : IsSemialgebraicEReal fun v ↦ f (a v) :=
  IsSemialgebraic.preimage hf (f := fun p : V × ℝ ↦ (a p.1, p.2))
    ((ha.comp_linearMap (LinearMap.fst ℝ V ℝ)).prodMk isSemialgebraicFun_snd)

/-- A semialgebraic function after a linear map, between spaces of any dimension. A linear map
into a space of infinite dimension is not a semialgebraic map, so this is no case of
`ConvexAnalysis.IsSemialgebraicEReal.comp`. -/
theorem comp_linearMap {f : W → EReal} (hf : IsSemialgebraicEReal f) (A : V →ₗ[ℝ] W) :
    IsSemialgebraicEReal fun v ↦ f (A v) :=
  IsSemialgebraic.preimage_linearMap hf (A.prodMap (LinearMap.id (R := ℝ) (M := ℝ)))

end IsSemialgebraicEReal

namespace IsSemialgebraic

/-- The set where one semialgebraic function is at most another is semialgebraic. -/
theorem ofPred_le_ereal (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) :
    IsSemialgebraic {x | f x ≤ g x} := by
  have h (x : V) : f x ≤ g x ↔ ∀ s : ℝ, g x ≤ s → f x ≤ s :=
    ⟨fun h s hs ↦ h.trans hs, fun h ↦ EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ h s hs.le⟩
  simp only [h]
  exact ofPred_forall (.ofPred_imp hg hf)

/-- The set where one semialgebraic function is less than another is semialgebraic. -/
theorem ofPred_lt_ereal (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) :
    IsSemialgebraic {x | f x < g x} := by
  simpa only [not_le] using (ofPred_le_ereal hg hf).ofPred_not

/-- The set where two semialgebraic functions agree is semialgebraic. -/
theorem ofPred_eq_ereal (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) :
    IsSemialgebraic {x | f x = g x} := by
  simpa only [le_antisymm_iff] using (ofPred_le_ereal hf hg).ofPred_and (ofPred_le_ereal hg hf)

end IsSemialgebraic

-- `semialg` also treats inequalities and equations in `EReal`.
macro_rules
  | `(tactic| semialg_step) => `(tactic| first
    | ((with_reducible refine IsSemialgebraic.ofPred_le_ereal ?_ ?_)
        <;> fun_prop (disch := semialg))
    | ((with_reducible refine IsSemialgebraic.ofPred_lt_ereal ?_ ?_)
        <;> fun_prop (disch := semialg))
    | ((with_reducible refine IsSemialgebraic.ofPred_eq_ereal ?_ ?_)
        <;> fun_prop (disch := semialg)))

/-- A real valued function is semialgebraic as a function with values in `EReal` iff its graph is a
semialgebraic set. -/
theorem isSemialgebraicEReal_coe_iff {f : V → ℝ} :
    IsSemialgebraicEReal (fun x ↦ (f x : EReal)) ↔ IsSemialgebraicFun f := by
  constructor
  · intro h
    have h1 : IsSemialgebraic {p : V × ℝ | f p.1 ≤ p.2} := by
      simpa only [isSemialgebraicEReal_iff, EReal.coe_le_coe_iff] using h
    have h2 : IsSemialgebraic {q : (V × ℝ) × ℝ | f q.1.1 ≤ q.2} :=
      h1.preimage_linearMap ((LinearMap.fst ℝ V ℝ ∘ₗ LinearMap.fst ℝ (V × ℝ) ℝ).prod
        (LinearMap.snd ℝ (V × ℝ) ℝ))
    have h3 : IsSemialgebraic {q : (V × ℝ) × ℝ | q.1.2 ≤ q.2} :=
      (IsSemialgebraic.ofPred_le (V := ℝ × ℝ) (f := fun p ↦ p.1) (g := fun p ↦ p.2) (by fun_prop)
        (by fun_prop)).preimage_linearMap ((LinearMap.snd ℝ V ℝ).prodMap (LinearMap.id (R := ℝ)))
    refine (congrArg _ (ext fun p ↦ ?_)).mp (h1.ofPred_and
      (.ofPred_forall (P := fun p s ↦ f p.1 ≤ s → p.2 ≤ s) (h2.ofPred_imp h3)))
    simp only [mem_ofPred_eq, le_antisymm_iff, and_congr_right_iff]
    exact fun _ ↦ ⟨fun h ↦ h _ le_rfl, fun h s hs ↦ h.trans hs⟩
  · intro h
    have h2 : IsSemialgebraic {q : (V × ℝ) × ℝ | f q.1.1 = q.2} :=
      h.preimage_linearMap ((LinearMap.fst ℝ V ℝ ∘ₗ LinearMap.fst ℝ (V × ℝ) ℝ).prod
        (LinearMap.snd ℝ (V × ℝ) ℝ))
    have h3 : IsSemialgebraic {q : (V × ℝ) × ℝ | q.2 ≤ q.1.2} :=
      (IsSemialgebraic.ofPred_le (V := ℝ × ℝ) (f := fun p ↦ p.2) (g := fun p ↦ p.1) (by fun_prop)
        (by fun_prop)).preimage_linearMap ((LinearMap.snd ℝ V ℝ).prodMap (LinearMap.id (R := ℝ)))
    simp only [isSemialgebraicEReal_iff, EReal.coe_le_coe_iff]
    refine (congrArg _ (ext fun p ↦ ?_)).mp (IsSemialgebraic.ofPred_exists
      (P := fun p s ↦ f p.1 = s ∧ s ≤ p.2) (h2.ofPred_and h3))
    simp

/-- Real valued semialgebraic functions are semialgebraic as functions with values in `EReal`. -/
@[fun_prop]
theorem isSemialgebraicEReal_coe {f : V → ℝ} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicEReal fun x ↦ (f x : EReal) :=
  isSemialgebraicEReal_coe_iff.2 hf

/-- Constant functions are semialgebraic, also with the values `⊤` and `⊥`. -/
@[fun_prop]
theorem isSemialgebraicEReal_const (c : EReal) : IsSemialgebraicEReal fun _ : V ↦ c := by
  induction c with
  | bot => simpa [isSemialgebraicEReal_iff] using IsSemialgebraic.univ (V := V × ℝ)
  | top => simpa [isSemialgebraicEReal_iff] using IsSemialgebraic.empty (V := V × ℝ)
  | coe c => fun_prop

/-- **Epigraph or graph.** A function is semialgebraic iff its graph over the real numbers and the
set where it is `⊥` are semialgebraic. The second condition cannot be dropped: a function with the
values `⊥` and `⊤` only has an empty graph. -/
theorem isSemialgebraicEReal_iff_graph : IsSemialgebraicEReal f ↔
    IsSemialgebraic {p : V × ℝ | f p.1 = p.2} ∧ IsSemialgebraic {x | f x = ⊥} := by
  refine ⟨fun hf ↦ ⟨.ofPred_eq_ereal (hf.comp_linearMap (LinearMap.fst ℝ V ℝ)) (by fun_prop),
    .ofPred_eq_ereal hf (by fun_prop)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have h (x : V) (t : ℝ) : f x ≤ t ↔ f x = ⊥ ∨ ∃ s : ℝ, f x = s ∧ s ≤ t := by
    induction f x <;> simp
  simp only [isSemialgebraicEReal_iff, h]
  refine (h2.preimage_linearMap (LinearMap.fst ℝ V ℝ)).ofPred_or
    (.ofPred_exists (P := fun (p : V × ℝ) (s : ℝ) ↦ f p.1 = s ∧ s ≤ p.2) (.ofPred_and ?_ ?_))
  · exact h1.preimage_linearMap ((LinearMap.fst ℝ V ℝ).prodMap (LinearMap.id (R := ℝ) (M := ℝ)))
  · exact .ofPred_le isSemialgebraicFun_snd
      (isSemialgebraicFun_snd.comp_linearMap (LinearMap.fst ℝ (V × ℝ) ℝ))

/-- For a function that is never `⊥`, semialgebraic means that the graph over the real numbers is
semialgebraic, as in [ABS, Definition 2.1][AttouchBolteSvaiter2013]. -/
theorem isSemialgebraicEReal_iff_graph_of_ne_bot (hf : ∀ x, f x ≠ ⊥) :
    IsSemialgebraicEReal f ↔ IsSemialgebraic {p : V × ℝ | f p.1 = p.2} := by
  simp [isSemialgebraicEReal_iff_graph, hf, IsSemialgebraic.empty]

end Basic

/-! ### Closure rules -/

/-- An infimum in `EReal` as a supremum. -/
private theorem neg_iSup_neg {ι : Sort*} (a : ι → EReal) : -⨆ i, -a i = ⨅ i, a i := by
  refine le_antisymm (le_iInf fun i ↦ EReal.neg_le.1 (le_iSup (fun i ↦ -a i) i)) ?_
  exact EReal.le_neg.1 (iSup_le fun i ↦ EReal.neg_le_neg_iff.2 (iInf_le a i))

namespace IsSemialgebraicEReal

variable {f g : V → EReal}

/-- The effective domain of a semialgebraic function is semialgebraic. -/
protected theorem effectiveDomain (hf : IsSemialgebraicEReal f) :
    IsSemialgebraic (effectiveDomain f) :=
  .ofPred_lt_ereal hf (isSemialgebraicEReal_const ⊤)

/-- The real part of a semialgebraic function (`0` where the value is infinite) is semialgebraic. -/
@[fun_prop]
protected theorem toReal (hf : IsSemialgebraicEReal f) :
    IsSemialgebraicFun fun x ↦ (f x).toReal := by
  have hf' := hf.comp_linearMap (LinearMap.fst ℝ V ℝ)
  have h : IsSemialgebraic {p : V × ℝ | f p.1 = p.2 ∨ (f p.1 = ⊤ ∨ f p.1 = ⊥) ∧ p.2 = 0} :=
    (IsSemialgebraic.ofPred_eq_ereal hf' (by fun_prop)).ofPred_or
      (((IsSemialgebraic.ofPred_eq_ereal hf' (by fun_prop)).ofPred_or
        (.ofPred_eq_ereal hf' (by fun_prop))).ofPred_and (.ofPred_eq (by fun_prop) (by fun_prop)))
  refine (congrArg _ (ext fun p ↦ ?_)).mp h
  simp only [mem_ofPred_eq]
  induction f p.1 <;> simp [eq_comm]

/-- Sums of semialgebraic functions are semialgebraic, with `⊤ + ⊥ = ⊥` as in `EReal`. -/
@[fun_prop]
protected theorem add (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) :
    IsSemialgebraicEReal fun x ↦ f x + g x := by
  have hf' := hf.comp_linearMap (LinearMap.fst ℝ V ℝ)
  have hg' := hg.comp_linearMap (LinearMap.fst ℝ V ℝ)
  simp only [isSemialgebraicEReal_iff, add_le_coe_iff]
  refine (IsSemialgebraic.ofPred_eq_ereal hf' (by fun_prop)).ofPred_or
    ((IsSemialgebraic.ofPred_eq_ereal hg' (by fun_prop)).ofPred_or ?_)
  -- the variables `(p, s, r)` with `p = (x, t)`
  have h : IsSemialgebraic {q : (V × ℝ) × ℝ × ℝ |
      f q.1.1 ≤ (q.2.1 : ℝ) ∧ g q.1.1 ≤ (q.2.2 : ℝ) ∧ q.2.1 + q.2.2 ≤ q.1.2} :=
    (IsSemialgebraic.ofPred_le_ereal (hf'.comp_linearMap (LinearMap.fst ℝ (V × ℝ) (ℝ × ℝ)))
      (by fun_prop)).ofPred_and ((IsSemialgebraic.ofPred_le_ereal
        (hg'.comp_linearMap (LinearMap.fst ℝ (V × ℝ) (ℝ × ℝ))) (by fun_prop)).ofPred_and
      (.ofPred_le (by fun_prop)
        (isSemialgebraicFun_snd.comp_linearMap (LinearMap.fst ℝ (V × ℝ) (ℝ × ℝ)))))
  simpa only [Prod.exists] using IsSemialgebraic.ofPred_exists (P := fun (p : V × ℝ) (w : ℝ × ℝ) ↦
    f p.1 ≤ (w.1 : ℝ) ∧ g p.1 ≤ (w.2 : ℝ) ∧ w.1 + w.2 ≤ p.2) h

/-- The negative of a semialgebraic function is semialgebraic. -/
@[fun_prop]
protected theorem neg (hf : IsSemialgebraicEReal f) : IsSemialgebraicEReal fun x ↦ -f x := by
  simp only [isSemialgebraicEReal_iff, EReal.neg_le (b := ((_ : ℝ) : EReal)), ← EReal.coe_neg]
  exact .ofPred_le_ereal (by fun_prop) (hf.comp_linearMap (LinearMap.fst ℝ V ℝ))

/-- Differences of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem sub (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) :
    IsSemialgebraicEReal fun x ↦ f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sums of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → V → EReal}
    (hf : ∀ i ∈ s, IsSemialgebraicEReal (f i)) :
    IsSemialgebraicEReal fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemialgebraicEReal_const (V := V) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Products of a semialgebraic function with a real constant of any sign are semialgebraic. -/
@[fun_prop]
protected theorem const_mul (hf : IsSemialgebraicEReal f) (c : ℝ) :
    IsSemialgebraicEReal fun x ↦ (c : EReal) * f x := by
  have key (c : ℝ) (hc : 0 < c) : IsSemialgebraicEReal fun x ↦ (c : EReal) * f x := by
    have h (x : V) (t : ℝ) : (c : EReal) * f x ≤ t ↔ f x ≤ (t / c : ℝ) := by
      rw [← coe_mul_le_coe_mul_iff hc (b := ((t / c : ℝ) : EReal)), ← EReal.coe_mul,
        mul_div_cancel₀ _ hc.ne']
    simp only [isSemialgebraicEReal_iff, h]
    exact .ofPred_le_ereal (hf.comp_linearMap (LinearMap.fst ℝ V ℝ)) (by fun_prop)
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simpa only [EReal.coe_neg, EReal.neg_mul, neg_neg] using (key (-c) (neg_pos.2 hc)).neg
  · simpa using isSemialgebraicEReal_const (V := V) 0
  · exact key c hc

/-- The maximum of two semialgebraic functions is semialgebraic. -/
@[fun_prop]
protected theorem max (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) :
    IsSemialgebraicEReal fun x ↦ max (f x) (g x) := by
  simpa only [isSemialgebraicEReal_iff, max_le_iff] using IsSemialgebraic.ofPred_and hf hg

/-- The minimum of two semialgebraic functions is semialgebraic. -/
@[fun_prop]
protected theorem min (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) :
    IsSemialgebraicEReal fun x ↦ min (f x) (g x) := by
  simpa only [isSemialgebraicEReal_iff, min_le_iff] using IsSemialgebraic.ofPred_or hf hg

/-- A function defined by cases is semialgebraic if both functions and the condition are. -/
@[fun_prop]
protected theorem ite {P : V → Prop} [DecidablePred P] (hP : IsSemialgebraic {x | P x})
    (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) :
    IsSemialgebraicEReal fun x ↦ if P x then f x else g x := by
  have h (x : V) (t : ℝ) : (if P x then f x else g x) ≤ t ↔ P x ∧ f x ≤ t ∨ ¬ P x ∧ g x ≤ t := by
    by_cases hx : P x <;> simp [hx]
  have hP' : IsSemialgebraic {p : V × ℝ | P p.1} := hP.preimage_linearMap (LinearMap.fst ℝ V ℝ)
  simp only [isSemialgebraicEReal_iff, h]
  exact (hP'.ofPred_and hf).ofPred_or (hP'.ofPred_not.ofPred_and hg)

/-- The supremum of finitely many semialgebraic functions is semialgebraic. -/
@[fun_prop]
protected theorem iSup_finite {ι : Sort*} [Finite ι] {f : ι → V → EReal}
    (hf : ∀ i, IsSemialgebraicEReal (f i)) : IsSemialgebraicEReal fun x ↦ ⨆ i, f i x := by
  simp only [isSemialgebraicEReal_iff, iSup_le_iff]
  exact .ofPred_forall_finite hf

/-- The infimum of finitely many semialgebraic functions is semialgebraic. -/
@[fun_prop]
protected theorem iInf_finite {ι : Sort*} [Finite ι] {f : ι → V → EReal}
    (hf : ∀ i, IsSemialgebraicEReal (f i)) : IsSemialgebraicEReal fun x ↦ ⨅ i, f i x := by
  simpa only [neg_iSup_neg] using
    (IsSemialgebraicEReal.iSup_finite fun i ↦ (hf i).neg).neg

variable {F : V → W → EReal}

/-- The supremum of a semialgebraic function over a parameter in a semialgebraic family of sets is
semialgebraic. -/
@[fun_prop]
protected theorem biSup {C : V → Set W} (hF : IsSemialgebraicEReal fun p : V × W ↦ F p.1 p.2)
    (hC : IsSemialgebraic {p : V × W | p.2 ∈ C p.1}) :
    IsSemialgebraicEReal fun x ↦ ⨆ w ∈ C x, F x w := by
  simp only [isSemialgebraicEReal_iff, iSup_le_iff]
  let A : (V × ℝ) × W →ₗ[ℝ] V × W :=
    (LinearMap.fst ℝ V ℝ).prodMap (LinearMap.id (R := ℝ) (M := W))
  exact .ofPred_forall (P := fun (p : V × ℝ) w ↦ w ∈ C p.1 → F p.1 w ≤ p.2)
    ((hC.preimage_linearMap A).ofPred_imp (.ofPred_le_ereal (hF.comp_linearMap A)
      (isSemialgebraicEReal_coe
        (isSemialgebraicFun_snd.comp_linearMap (LinearMap.fst ℝ (V × ℝ) W)))))

/-- **Infimal projections.** The infimum of a semialgebraic function over a parameter in a
semialgebraic family of sets is semialgebraic. -/
@[fun_prop]
protected theorem biInf {C : V → Set W} (hF : IsSemialgebraicEReal fun p : V × W ↦ F p.1 p.2)
    (hC : IsSemialgebraic {p : V × W | p.2 ∈ C p.1}) :
    IsSemialgebraicEReal fun x ↦ ⨅ w ∈ C x, F x w := by
  have h (x : V) : ⨅ w ∈ C x, F x w = -⨆ w ∈ C x, -F x w := by
    simp only [← neg_iSup_neg, neg_neg]
  simpa only [h] using (IsSemialgebraicEReal.biSup (F := fun x w ↦ -F x w) hF.neg hC).neg

/-- The supremum of a semialgebraic function over a parameter is semialgebraic. -/
@[fun_prop]
protected theorem iSup (hF : IsSemialgebraicEReal fun p : V × W ↦ F p.1 p.2) :
    IsSemialgebraicEReal fun x ↦ ⨆ w, F x w := by
  simpa using hF.biSup (C := fun _ ↦ univ) (by simpa using IsSemialgebraic.univ)

/-- The infimum of a semialgebraic function over a parameter is semialgebraic. -/
@[fun_prop]
protected theorem iInf (hF : IsSemialgebraicEReal fun p : V × W ↦ F p.1 p.2) :
    IsSemialgebraicEReal fun x ↦ ⨅ w, F x w := by
  simpa using hF.biInf (C := fun _ ↦ univ) (by simpa using IsSemialgebraic.univ)

/-- Separable sums `∑ i, f i (x i)` of semialgebraic functions over finitely many blocks are
semialgebraic. -/
theorem sum_piLp {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] {p : ENNReal} {f : ∀ i, E i → EReal}
    (hf : ∀ i, IsSemialgebraicEReal (f i)) :
    IsSemialgebraicEReal fun x : PiLp p E ↦ ∑ i, f i (x i) :=
  .finset_sum _ fun i _ ↦ (hf i).comp_linearMap
    (LinearMap.proj i ∘ₗ (WithLp.linearEquiv p ℝ (∀ i, E i)).toLinearMap)

/-- The infimal convolution of two semialgebraic functions is semialgebraic. -/
protected theorem infimalConvolution (hf : IsSemialgebraicEReal f) (hg : IsSemialgebraicEReal g) :
    IsSemialgebraicEReal (infimalConvolution f g) :=
  .iInf (F := fun x y ↦ f y + g (x - y)) ((hf.comp_linearMap (LinearMap.snd ℝ V V)).add
    (hg.comp_linearMap (LinearMap.fst ℝ V V - LinearMap.snd ℝ V V)))

end IsSemialgebraicEReal

/-- The indicator of a set is semialgebraic iff the set is. -/
theorem isSemialgebraicEReal_convexIndicator_iff {S : Set V} :
    IsSemialgebraicEReal (convexIndicator S) ↔ IsSemialgebraic S := by
  classical
  refine ⟨fun h ↦ by simpa using h.effectiveDomain, fun h ↦ ?_⟩
  rw [show convexIndicator S = fun x ↦ if x ∈ S then 0 else ⊤ from
    funext fun x ↦ convexIndicator_apply S x]
  exact .ite h (isSemialgebraicEReal_const _) (isSemialgebraicEReal_const _)

/-- The indicator of a semialgebraic set at a semialgebraic argument is semialgebraic. -/
@[fun_prop]
theorem IsSemialgebraic.isSemialgebraicEReal_convexIndicator {S : Set W} (hS : IsSemialgebraic S)
    {a : V → W} (ha : IsSemialgebraicFun a) :
    IsSemialgebraicEReal fun x ↦ convexIndicator S (a x) :=
  (isSemialgebraicEReal_convexIndicator_iff.2 hS).comp ha

/-! ### Variational constructions -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → EReal}

namespace IsSemialgebraicEReal

/-- The Moreau envelope of a semialgebraic function is semialgebraic, without convexity. -/
protected theorem moreauEnvelope (hf : IsSemialgebraicEReal f) (γ : ℝ) :
    IsSemialgebraicEReal (moreauEnvelope γ f) := by
  unfold moreauEnvelope
  fun_prop

/-- The graph of the proximal map, which may have several values, of a semialgebraic function is
semialgebraic: the set of the pairs `(p, x)` where `p` is a proximal point of `f` at `x`. -/
theorem isSemialgebraic_isProxAt (hf : IsSemialgebraicEReal f) :
    IsSemialgebraic {p : H × H | IsProxAt f p.1 p.2} := by
  simp only [IsProxAt]
  semialg

/-- The conjugate of a semialgebraic function is semialgebraic. -/
protected theorem fenchelConjugate (hf : IsSemialgebraicEReal f) :
    IsSemialgebraicEReal (fenchelConjugate f) := by
  unfold fenchelConjugate
  fun_prop

/-- **The graph of the Fréchet subdifferential** of a semialgebraic function, the set of the pairs
`(x, u)` with `u ∈ ∂̂f x`, is semialgebraic. -/
theorem isSemialgebraic_hasFrechetSubgradientAt (hf : IsSemialgebraicEReal f) :
    IsSemialgebraic {p : H × H | HasFrechetSubgradientAt f p.2 p.1} := by
  simp only [hasFrechetSubgradientAt_iff, Metric.eventually_nhds_iff, mem_effectiveDomain]
  semialg

/-- **The graph of the limiting subdifferential** of a semialgebraic function, the set of the pairs
`(x, u)` with `u ∈ ∂_L f x`, is semialgebraic. -/
theorem isSemialgebraic_mem_limitingSubdifferential (hf : IsSemialgebraicEReal f) :
    IsSemialgebraic {p : H × H | p.2 ∈ limitingSubdifferential f p.1} := by
  obtain ⟨G, hG⟩ : ∃ G : Set (H × ℝ), ∀ x (t : ℝ), f x = t ↔ (x, t) ∈ G :=
    ⟨{p | f p.1 = p.2}, fun _ _ ↦ Iff.rfl⟩
  have hG' : IsSemialgebraic {p : H × ℝ | f p.1 = p.2} := by semialg
  obtain ⟨F, hF⟩ : ∃ F : Set (H × H), ∀ x u, HasFrechetSubgradientAt f u x ↔ (x, u) ∈ F :=
    ⟨{p | HasFrechetSubgradientAt f p.2 p.1}, fun _ _ ↦ Iff.rfl⟩
  have hF' := hf.isSemialgebraic_hasFrechetSubgradientAt
  simp only [hG] at hG'
  simp only [hF] at hF'
  have hG1 : IsSemialgebraic G := hG'
  have hF1 : IsSemialgebraic F := hF'
  have h (x u : H) : u ∈ limitingSubdifferential f x ↔ ∃ t : ℝ, (x, t) ∈ G ∧ ∀ ε > (0 : ℝ),
      ∃ y v : H, ∃ s : ℝ, (y, s) ∈ G ∧ (y, v) ∈ F ∧ dist y x < ε ∧ |s - t| < ε ∧ dist v u < ε := by
    simp only [← hG, ← hF]
    constructor
    · intro hu
      obtain ⟨t, ht⟩ := exists_coe_of_mem_limitingSubdifferential hu
      obtain ⟨-, -, xs, us, h1, h2, h3, h4⟩ := hu
      choose s hs using fun k ↦ (h3 k).exists_coe
      refine ⟨t, ht, fun ε hε ↦ ?_⟩
      simp only [hs, ht, EReal.tendsto_coe] at h2
      obtain ⟨k, h5, h6, h7⟩ := ((Metric.tendsto_nhds.1 h1 ε hε).and
        ((Metric.tendsto_nhds.1 h2 ε hε).and (Metric.tendsto_nhds.1 h4 ε hε))).exists
      exact ⟨xs k, us k, s k, hs k, h3 k, h5, h6, h7⟩
    · rintro ⟨t, ht, h⟩
      choose y v s h1 h2 h3 h4 h5 using fun k : ℕ ↦ h (1 / (k + 1)) Nat.one_div_pos_of_nat
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine ⟨by simp [ht], by simp [ht], y, v,
        tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (h3 k).le) h0),
        ?_, h2,
        tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (h5 k).le) h0)⟩
      simp only [h1, ht, EReal.tendsto_coe]
      exact tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (h4 k).le) h0)
  simp only [h]
  semialg

/-- The critical points of a semialgebraic function form a semialgebraic set. -/
theorem isSemialgebraic_setOf_isCriticalPoint (hf : IsSemialgebraicEReal f) :
    IsSemialgebraic {x | IsCriticalPoint f x} :=
  hf.isSemialgebraic_mem_limitingSubdifferential.preimage (f := fun x : H ↦ (x, (0 : H)))
    (by fun_prop)

end IsSemialgebraicEReal

end Hilbert

end ConvexAnalysis
