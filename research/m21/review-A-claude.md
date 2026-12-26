# Review of M21-A

Reviewed: commit 56506ae. A later commit (4b31a5a, a review by Gemini) appeared while I worked; I did not read it.

**Verdict:** I found no wrong theorem and no vacuous statement. The definitions match Rockafellar's in finite dimension. The findings concern the account of the infinite-dimensional literature, one superfluous hypothesis, one missing API lemma and several inexact sentences. "Checked in Lean" means that it compiled in a scratch file against the built library.

## Findings

### 1. The relation to Bauschke–Borwein–Combettes (BBC) 2001 is incomplete, and FINDINGS lacks the credit (medium)

**Place:** `EssentiallySmooth.lean`, "Infinite dimension" and "Proofs"; the FINDINGS entry; DESIGN section 5; the ROADMAP item.

I read the published version on Bauschke's publication page (`https://cmps-people.ok.ubc.ca/bauschke/Research/18.pdf`). The existing sentence is true: BBC define the notions through `∂f` and its inverse with local boundedness (Definition 5.2), and Theorem 5.11 gives agreement in Euclidean spaces. BBC assume `f` proper, convex and lower semicontinuous throughout. Three points are missing.

- **Theorem 5.6** covers every real Banach space. It shows that BBC's essential smoothness is equivalent to three other conditions:
  - `int dom f ≠ ∅` and `∂f` single-valued;
  - differentiability in the interior with gradient blow-up at the boundary;
  - the directional condition.
- **Consequences of Theorem 5.6:**
  - The infinite-dimensional parts of 26.1 and 26.2 are largely known. New here are the absence of lower semicontinuity, general normed spaces and the pointwise form of 26.2.
  - BBC's (v)⇒(ii) also bounds the gradients on a segment (their Lemma 4.4), so the proof idea is not new either.
  - The DESIGN sentence that single-valuedness of `∂f` "is a theorem of finite dimension" is too coarse. With `int dom f ≠ ∅` added, it characterizes BBC's notion in every Banach space.
- **Example 5.14** is an everywhere differentiable, strictly convex function on `ℓ²` whose conjugate has a domain with empty interior.
  - The notion that really changes in infinite dimension is therefore essential strict convexity.
  - By my hand argument this function is Fréchet differentiable, so `isLegendre_coe` makes it `IsLegendre` while its conjugate is not. I did not check this in Lean.
  - No docstring warns that `IsLegendre` is not self-dual in infinite dimension.

**Proposal:**
- Rewrite the "Infinite dimension" paragraph with these facts. Say that this file uses Fréchet derivatives, while BBC's "differentiable" appears to be the weaker Gâteaux notion.
- Add the warning to `IsLegendre` and to DESIGN.
- Cite BBC, Theorem 5.6 in the FINDINGS entry.

### 2. The FINDINGS entry overstates what is weaker (medium)

- **Lemma 26.2:** Rockafellar's proof already works at one boundary point `x` with one `a ∈ C`; it shows that (c) fails for `x` iff (c') fails for `x`. The pointwise form is stronger than the printed statement but not than the printed proof. The real gain is the normed space.
- **Theorem 26.1 without closedness:** weaker than printed, but in `ℝⁿ` it follows from Corollary 23.5.2, which passes to the closure of `f`.
- **Theorem 26.4:** weaker than printed (one point, no closedness). In `ℝⁿ` it follows from Theorems 23.5 and 25.1.

**Proposal:** keep the entry. Add "as the printed proof shows" for 26.2, credit BBC, and split the long first sentence, where "and so does the formula" is hard to parse.

### 3. `gradient_sum_apply_euclideanSpace` has a superfluous hypothesis (medium)

**Place:** `LegendreExamples.lean`.

It assumes `hF`, that the sum is essentially smooth, and the docstring does not mention this. Checked in Lean: `hF` can be dropped, with no lower semicontinuity. `∂F x` is a singleton by `hasSubgradientAt_sum_apply_euclideanSpace_iff`, and `ConvexFun.hasGradientAt_of_subdifferential_eq_singleton` then gives both claims.

There is also no `IsEssentiallySmooth.sum_apply_euclideanSpace`. With lower semicontinuous summands it takes a few lines through Theorem 26.1 (checked).

**Proposal:** remove `hF` and add the sum lemma.

### 4. The explicit mirror step is missing (medium, for package B)

The existence theorems do not give the formula `x' = ∇f* (∇f x - t a)`, the main practical use of Theorem 26.5. This compiled with a short proof:

```lean
theorem step (hf : IsLegendre f)
    (hu : ∇ (fun y ↦ (f y).toReal) x - t • a ∈
      interior (effectiveDomain (fenchelConjugate f))) :
    IsMirrorStep (effectiveDomain f) (fun _ ↦ 0) (fderiv ℝ fun y ↦ (f y).toReal) t
      (innerSL ℝ a) x
      (∇ (fun u ↦ (fenchelConjugate f u).toReal) (∇ (fun y ↦ (f y).toReal) x - t • a))
```

For `entropyReal` it yields the step `x * exp (-(t * a))` on `[0, ∞)`.

**Proposal:**
- Add it to `LegendreFunction.lean`.
- Note for package B that `existsUnique_isMirrorStep` still needs strong convexity on `dom g`. Relative smoothness without strong convexity needs another existence theorem.

### 5. The gloss on `IsCofinite` is false for general functions (low)

The docstring says that the function "grows faster than linearly in every direction". The definition takes a supremum of `f (x + d) - f x`, so `x ↦ -x²` satisfies `IsCofinite` (checked in Lean). For closed proper convex functions the gloss is right, and every theorem that uses the predicate has these hypotheses.

**Proposal:** "for a closed proper convex function this means growth faster than linear in every direction".

### 6. The remark on properness is too narrow (low)

**Place:** `EssentiallySmooth.lean`, "The definitions".

It says that the constant `⊥` on a space of dimension 0 would satisfy the other conditions. The constant `⊥` satisfies all other fields of both definitions in every dimension (checked in Lean). **Proposal:** delete "on a space of dimension `0`".

### 7. The description of ReasBook is partly inexact (low)

**Place:** ROADMAP; "Related work" in both files. I read the statements on branch `v4.26.0` of `optpku/ReasBook`.

- **Correct:** its `IsEssentiallySmooth` uses the unique subgradient, and its Theorem 26.5 assumes a proper function.
- **Not correct as a general statement:** its Theorem 26.4 assumes a differentiability predicate (`ERealDifferentiableAt`). Its Theorem 26.6 and Lemma 26.7 use Mathlib's `gradient` on `EuclideanSpace ℝ (Fin n)`.

**Proposal:** restrict "unique subgradient" to the definition of essential smoothness, and "on `Fin n → ℝ`" to 26.1–26.5.

### 8. Small points (nits)

- **`Convex.exists_ne_zero_forall_inner_sub_nonpos`:** the closest source is [R, Corollary 11.6.1] (a nonzero normal at each boundary point), not Theorem 11.6. The lemma also belongs in the DESIGN row on Mathlib PR #47157.
- **Field docstring of `tendsto_norm_fderiv`:** it says the derivatives "are unbounded near each boundary point"; the field says that their norms tend to `∞`.
- **CONTENTS, row of `LegendreFunction.lean`:** the claim on Theorem 26.6 omits that `f` is a real-valued differentiable convex function on the whole space.
- **`hasSubgradientAt_of_tendsto`:** it overlaps with `ConvexFun.mem_subdifferential_of_tendsto_toWeakSpace` ([BC, Proposition 16.36]). Neither implies the other, so add a cross-reference.
- **ROADMAP coverage table:** Section 26 left the list of gaps for [R], but the percentage did not change.

## Checked and found correct

- **Statements against the source:** Theorems 26.1, 26.3–26.6, Lemmas 26.2 and 26.7, Corollaries 26.3.1–26.3.3, 26.4.1 and 13.3.1. I checked Corollary 26.3.2 on the rendered page, since the text extraction garbles its condition, and the others in the extraction.
- **Auxiliary citations:** [R] 23.5.1, 24.4, 24.5.1, 24.7, 25.1, 25.5; [BC] 13.2 (iii) and (v), 13.30, 16.9, 16.30.
- **Junk values:** `fderiv` and the gradient are used only at interior points where the function is differentiable, or inside filters restricted to the interior. In the mirror step, `x` may be any point, which is harmless because `a` is arbitrary.
- **Degenerate cases:** for a closed improper `f`, both sides of Theorem 26.5 are false, so the equivalence holds without properness. I saw no problem in dimension 0 or with an empty interior.
- **Three small uses**, all compiled:
  - the gradient bijection of the entropy from the positive orthant onto `ℝ^ι`;
  - `exp* u = u log u - u` for `u > 0`;
  - the entropy mirror step.
- **Awkward spot in these uses:** the interior of the domain of a separable sum has to be computed by hand. A lemma for it would help.
- **Citation index:** I ran `book_index.py` on the docstrings of the three files. Every citation is parsed and its tag fits.
- **Wording:** `tools/text_overlap.py` reports only titles and one common technical phrase for the three Lean files. I saw no close paraphrase.
- **Mathlib:** four searches of open pull requests (Legendre transform, essentially smooth, convex conjugate, Fenchel conjugate) and a text search of the pinned Mathlib found nothing relevant.
- **Duplicates and proof length:** beyond finding 8, I found no duplicate in the library and no obviously shorter route for the long proofs.
- **Builds:** `lake build ConvexAnalysis.LegendreExamples` and `verify/NonVacuity.lean` with warnings as errors both pass. Four main declarations depend only on the three standard axioms.

## Not checked

- The full build with `--wfail`, `verify/Axioms.lean`, `verify/Vacuity.lean`, `check_sources.sh`, `check_site.sh`, con-leche and the docBlame lint.
- The proofs line by line; I relied on the kernel.
- The bibliographic data of BBC at Crossref.
- BBC's proofs, and ReasBook's proofs (including whether they contain `sorry`).
