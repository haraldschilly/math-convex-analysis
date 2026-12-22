# Review of M18-G (commits c623d13, 4ee1dba), independent Claude agent

**Verdict on the Lean code.** I found no false Lean statement and no vacuous one. The hypotheses of every theorem named in the task can hold together. The problems are:
- two wrong claims about the book (findings 1 and 2);
- one cited theorem of which only half is proved (3);
- a modelling convention that must be spelled out (4);
- documentation that claims too much (5, 6 and smaller points).

**Book pages.** I read page images for all requested results: V.2, V.3, V.4, Cor. V.1, Props. V.2, V.4, V.5, V.9, Thms. VI.1–VI.5 and Lemma VI.2. I also read pp. 181, 184, 198, 218 and 236. Props. V.6, V.7 and VI.4, Cors. VI.1 and VI.2, and Props. VI.1, VI.7 and VI.10 were compared with the OCR text only.

## Findings, most severe first

**1. Wrong claim about the literature: Proposition V.9**
- Location: `FINDINGS.md` (entry "Proposition V.9"); `ConcaveCuttingPlanes.lean`, implementation note on V.9; the commit title of 4ee1dba ("slip in Proposition V.9").
- HT, p. 181 (page image), fixes a standing assumption: "in this chapter we shall assume that the feasible domain D … is bounded … with int D ≠ ∅, **and that for any real number α the level set {x ∈ ℝⁿ : f(x) ≥ α} is bounded**". Page 184 uses it to get `θ < +∞`.
- If `c_ii = 0`, then `f(λ eⁱ) = 2 p_i λ ≥ 0` for all `λ ≥ 0`. So `{f ≥ 0}` contains a ray, which contradicts the assumption. For `f = 2px − xCx` the assumption in fact forces `C` to be positive definite. Hence `c_ii > 0` is justified and Proposition V.9 is correct in its context.
- The entry for V.5 cites the same sentence of p. 181 for `int D ≠ ∅`, so the omission would look careless.
- What remains true: p. 218 says only "positive semidefinite" and restates only the boundedness of `D` and `int D ≠ ∅`. The remark "if C is positive definite, then (50)" suggests that semidefinite `C` was meant to be covered.
- Fix: delete the FINDINGS entry, or at most reword it as "`c_ii > 0` follows from the standing assumption on p. 181, not from semidefiniteness". Correct the module docstring. Do not carry this item into the corrections note.
- `isGreatest_quadratic_root` itself is correct.

**2. Wrong claim about the literature: proof of Theorem VI.5**
- Location: `ConcaveSuccessiveApproximation.lean`, implementation note "In the proof of [HT, Theorem VI.5] (p. 280), 'X k ≠ X h for all h < k' does not bound the number of steps …".
- HT's argument does give the bound. By construction `X_{k+1} = X_k ∪ {x^k}`, so `X_{k+1} ≠ X_k` means `x^k ∉ X_k`. The sets are nested, grow strictly, and gain only vertices of `D`; HT's next sentence is "Since each x^k is a vertex of D". Hence there are at most `|vert D|` non-final steps.
- At most the proof is terse. (HT count iterations where non-final ones are meant, an off-by-one.)
- Fix: delete the note, or say "HT's proof leaves implicit that …". It is not in `FINDINGS.md` and should not be added.

**3. Missing generality / citation: Theorem V.1 is only half proved**
- Location: `ConcaveCuttingPlanes.le_of_forall_cutSet_apply_le_one`; also README ("its stopping test is correct (Theorem V.1)") and ROADMAP.
- HT's Theorem V.1 (p. 184) says: any `π` solving (6), `θ_i π(yⁱ − x⁰) ≥ 1`, gives the **strict** inequality (7), and hence (8) implies optimality. The Lean theorem takes (7) as the hypothesis `hk` and proves only the trivial "hence".
- The library has the strict form only for a basis (`one_lt_sum_repr_div_of_lt`). For a general family, `isValidCut_of_le_apply` gives only `≥ 1`, which is not enough for `hk`. The brief (item 2) asked for exactly this missing piece.
- Fix: add to `ConcavityCuts.lean` a strict version for a finite family `u` with all `θ_i` finite, i.e. `1 / θ i ≤ π (u i)` for all `i` implies `f x < γ → 1 < π (x - x₀)` on `D`. The proof is short: if `π (x − x₀) ≤ 1` then `∑ tᵢ/θᵢ ≤ 1`, and `ConcaveOn.le_apply_add_sum_smul` applies. Then derive V.1. Otherwise reword the citations to "the second half of".

**4. Documentation / generality: `not_forall_mem_facialCut` fits Algorithm V.2 only under unstated conventions**

The theorem is correct and does cover Theorem V.3, but a direct reading of HT's run violates its hypotheses in two ways.
- **(a) Index shift of δ.** HT (p. 198) sets `δ_k = δ_{k-1}/N` *in* step 1b of iteration `k`. If `k ∉ S` and `k+1 ∈ S`, then `δ^HT_{k+1} ≠ δ^HT_k`, so `hδS` fails for HT's own sequence. It holds for `δ k := δ^HT_{k-1}`, the threshold in force when iteration `k` starts.
  - Fix: weaken `hδS` to `∀ k ∉ S, k + 1 ∉ S → δ (k + 1) = δ k`. The proof uses it only beyond the last element of `S`, so it goes through with an extra `hnot (k+1)`, and both conventions are then covered.
- **(b) Change of cycle.** After Step 4 the algorithm returns to iteration 0, and step 0 goes to 1a because `k = 0`, even if the last concavity cut was too shallow. In the concatenated run this violates `hdeep` if the new step is put outside `S`.
  - It is repaired by putting the first step of every cycle into `S`. Its point `x⁰` is a vertex of `D` (via `Convex.mem_extremePoints_of_mem_nhds`), its face is `{x⁰}`, and its cut removes it. The docstring must say this; otherwise it describes one cycle only.
- **(c) `δ₀ = 0`.** HT allow `δ₀ ≥ 0`, while Lean requires `δ k > 0`. For `δ₀ = 0` no facial cut is ever used, HT's proof (`‖π^k‖ ≤ 1/δ_{k₀}`) breaks down, and the method is Algorithm V.1 (Remark V.3 says it "degenerates" near 0). Record this deviation. It is a more genuine slip in the book than findings 1 and 2.

**5. Citation / overclaim: Theorem VI.3**
- Location: README ("polyhedral annexation is finite (Theorem VI.3)") and the main-statements bullet in `ConcaveSuccessiveApproximation.lean`.
- `annexation_length_le` is the finiteness of one Phase II (the argument on p. 246). Theorem VI.3 (p. 252) is the finiteness of the whole PA algorithm with restarts and its global ε-optimality.
- The theorem's docstring, the implementation notes and ROADMAP correctly say "Phase II".
- Fix: say "Phase II of Theorem VI.3" everywhere.

**6. Citation: Corollary VI.2**
- Location: `forall_convexHull_insert_le_one_iff`, and ROADMAP, which lists Corollary VI.2 as done.
- HT's Corollary VI.2 says that transversal facets of `conv(P ∪ {z})` correspond to vertices of `S'`, and the others to extreme directions. Lean proves only the one-line fact in its proof, "the polar of P' is precisely S'".
- Fix: cite it as "the step in the proof of [HT, Corollary VI.2]", and move the corollary to "left out" in ROADMAP together with VI.5.

**7. FINDINGS, Proposition V.5: the gap is real, but the entry is incomplete**
- I confirm the gap on p. 210. Containing a polytope with vertex `0` does not bound `1/‖eQ_j⁻¹‖` from below.
- HT's polytope is spanned by `0, z⁰¹, …, z⁰ⁿ` **and `ω̂⁰`**. The entry and the module docstring omit `ω̂⁰`, so a reader could think the counterexample misses a hypothesis.
- The counterexample survives: `ω̂⁰` lies in the nonnegative orthant. If its second coordinate `b` is positive, then `a − M b ≤ 1` for all large `M`.
- Fix: mention `ω̂⁰` and say "for all large `M`". Optionally add the harmless slip `‖x* − y^j‖ ≤ ‖y^j‖ δ d(x*, L_j)`, which should have `/ δ`.
- The repair is correct: a better point in `int D` with positive coordinates, and `p_j·xs ≥ 1` bounding the negative parts.
- The Lean model is faithful. A cone containing `xs` always has value `> 1`, so it is always split, and an infinite Phase II gives an infinite chain of such cones. HT's hypothesis gives `p_j·(s_i w_i) ≤ 1` along it, because `s_i w_i` is a generator of every child of cone `i`.

**8. FINDINGS, Theorem VI.2: confirmed**
- Recomputed with `x⁰ = (2,2)`: the first vertex is `(0,0)`, with `y = (1,1)` and cut `x + y ≥ 2`. Then:

| Vertex | Point `y` | Cut | Next rightmost vertex |
|---|---|---|---|
| `(2,0)` | `(2, 1/2)` | `x/4 + y ≥ 1` | `(4,0)` |
| `(4,0)` | `(2+√3, 2−√3)` | tangent at `y` | `(4+2√3, 0)` |

- After that the abscissa is `2a` with `a ≈ X − 1/2`, so the sequence is unbounded.
- The example needs a finite convex `g` with `g(x⁰) < 0`. Add one, for instance `g(x,y) = √((x−y)² + 4) − (x+y)`.
- "For nonconstant `f` the statement is fine" is right. For `n ≥ 2`, `{f ≥ α}` is closed and convex with nonempty interior and boundary `{f = α}`, so it is bounded unless it is all of ℝⁿ. For `n = 1` the method stops after at most two cuts. State the case `n = 1` separately, because there `{f ≥ α}` may be unbounded and the Lean theorem does not apply.

**9. Documentation: Slater point in the Theorem VI.2 lemmas**
- Location: `forall_mem_and_exists_lt_of_mapClusterPt`, `isBounded_range_and_isMinOn_supportingHyperplane`.
- HT ask only that `x⁰` be an interior point of `D` (p. 236); Lean assumes `g x₀ < 0`. These differ, e.g. for `g = max(0, ‖x‖ − 1)`, where `0 ∈ ∂g(y^k)` gives an empty cut. HT's proof needs `g(x⁰) < 0` in (14).
- Fix: add this to the implementation notes.
- The missing "mixed" case (some `x k`, some `u k`) is not a gap. Once `f` is bounded below on some `D_k`, no later direction step can occur, so a shift of indices suffices. One sentence saying so would help.

**10. API: hypotheses required for all `k`**
- Location: `annexSeq_subset`, `le_of_subset_annexSeq`. They require `α ≤ f (z k)` (or `z k ∈ G`) for **all** `k`, although `annexSeq P₁ z k` depends only on `z j`, `j < k`. The finite runs of `annexation_length_le` use `k < N`, so the two do not combine directly.
- Fix: assume it for `j < k` only.

**11. API / documentation: Theorem V.4**
- Location: `one_lt_sum_repr_div_of_generating` and its concavity-cut form. Both are correct, and stronger than HT because any `t'` is allowed and `F` need be neither affine in `v` nor continuous.
- Record the weaker hypotheses in FINDINGS ("Weaker hypotheses"), as the brief asked.
- Mention that `t*_i = +∞` is not covered.
- In the corollary the docstring says `y i ∈ D`, but membership is not assumed. HT's conclusion `t_i ≥ θ_i` is not stated.
- `isGreatest_quadratic_root` is purely scalar. A corollary for `konnoForm p C (τ • e) (τ • e)` with `c = ⟪e, C e⟫` would connect it to the cut.

**12. Documentation: junk values**
- `generatingInf`: the docstring should say that the value is `0` for empty `M` or when unbounded below, where HT use `−∞`. The theorems guard this correctly: `hM` and `hb` where needed, and `isGLB_image_generatingInf_iff` is also right for `M = ∅`.
- `concaveInterpolant`: "Outside `conv X` its value is the junk value 0" is incomplete. It is also `0` when the set is unbounded above, which is possible for infinite `X` and nonconcave `f`. "The largest `t`" and "its hypograph is HT's trunk" hold for finite `X` and are not proved; say so. HT's claim that the function is polyhedral is not formalized either.

**13. Documentation: small mismatches**
- `isMinOn_of_isMinOn_relaxedSet`: the docstring requires that `x` satisfies all constraints; the statement does not assume it, and `IsMinOn` does not include it.
- `IsExtremeFaceRel`: HT's Definition V.2 is for a *face* `F` of `D`; the Lean predicate accepts any set. Say so.
- `isExtremeFaceRel_zeroFace_iff`: this is the pointwise form of HT's `0 < min{…}`. They are equivalent by compactness of `F₀ ∩ M`; add a remark.
- `isMinOn_convexEnvelope_of_isMinOn_weightSet`: "is a linear program" is proved in one direction only (LP solution ⇒ minimizer of the envelope). That direction is enough for the algorithm.
- `exists_mem_relaxedSet_lt`: the conclusion is not an `∃ x ∈` statement. A name such as `forall_mem_relaxedSet_and_exists_lt` fits better.

**14. Proof simplification**
- In `isBounded_range_and_isMinOn_supportingHyperplane` the boundedness proof repeats `IsOuterApproxSeq.isBounded_range`, proved just before. `isOuterApproxSeq_linearizationCut` provides the run.
- The cluster point is available as `nonempty_setOf_mapClusterPt` (`ClusterPoints.lean`).
- I saw no other duplication with the library. In Mathlib I only searched declaration names for the extreme-point lemma and found no equivalent of `Convex.mem_extremePoints_of_mem_nhds`.

**15. NonVacuity (optional)**
- The examples are valid instances. The "cut and split" and "facial cut" examples use constant data, so they show consistency of the hypotheses but not a realistic run.
- There is no example for `annexation_length_le` or for `outerApprox_length_le`, in particular its direction case. A one- or two-step run for each would be cheap.

## Checked and found correct
- **Chapter V:** `not_forall_mem_cutSet` (the cuts are kept in Step 4, p. 189, so no division into cycles is needed), `mem_cutSet_of_lt`, `exists_facialCut`, `tightSet_subset_of_lt`, `notMem_extremePoints_of_tightSet_subset` (two distinct points in the face replaces `|Z| < n − m` correctly), `mem_intrinsicInterior_zeroFace_iff`, `quasiconcaveOn_diag`, the `konnoForm` lemmas, `not_forall_dotProduct_smul_le_one`.
- **Chapter VI:** `ConcaveOn.exists_isMinOn_genPolyhedron_or`, `outerApprox_length_le` (Theorems VI.1 and VI.4), `ConcaveOn.exists_lt_of_tendsto` (Lemma VI.1), the Lemma VI.3 pair, `isMinOn_of_isMinOn_weightSet`, the interpolant lemmas, `polyhedralUnderestimation_length_le`.
- The remark that HT's proof of Lemma VI.2 uses `f(x^k) < f(x⁰)` without justification is right (p. 238).

**Before release:** fix findings 1 and 2 first, since they accuse the book wrongly, then 3 to 6.

## Outcome
Findings 1, 2 (wrong claims about the book: removed), 3 (Theorem V.1 added to `ConcavityCuts.lean`), 4–10, 13 (docstrings
of the first two items, name), 14 and 15 acted on; 11, 12 acted on, except HT's `t ≥ θ`. Not done: the remarks on
compactness in Proposition V.2 and on the converse of Proposition VI.7.
