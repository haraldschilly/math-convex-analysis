# Review of M18-H2 (commit b2c0cdc), independent Claude agent

No Lean statement is false or vacuous. The Proposition VII.11 finding is correct and fairly worded. Definitions
checked on the page images of pp. 353–356.

## Proposition VII.11
- (28) is `g_i(uᵖ)·g_i(u^q) ≥ 0 ∀p,q` for i = 1..m only (x ≥ 0 separate); `IsTrivialRow`/`IsTrivial` agree.
- Test index: HT define it as the first row violating "(21)" (meaning (28)), then (30); `IsTestIndex` matches.
- `ρ(M) = s + #{j : g_s(uʲ) = 0}` is `htPotential` with the 0-based index shifted by 1.
- D-bisection: the unique zero `v = λuᵖ + (1−λ)u^q` with (31), M₁/M₂ replacing uᵖ/u^q, is `IsDBisection`.
- Counterexample recomputed by hand: u¹…u⁴ affinely independent (det 2), in ℝ³₊; D a nonempty bounded polytope
  containing (1,1,1); row 1 signs (+,−,0,0), ρ(M) = 3; v = (1,1,1) the prescribed zero on [u¹,u²]; both children
  have row 1 trivial, row 2 = (½,½,−½,½), s = 2, no zeros, ρ = 2; both children nontrivial. Refutes the
  proposition as printed under either reading of "each M_ν".
- `IsDBisection.lt_or_eq_and_lt` is the correct repair; `length_le_of_isDBisection`/`not_forall_isDBisection` give
  Corollary VII.6, `exists_finset_isTrivial` Corollary VII.7 (see finding 4).

## Book claims confirmed on the page images
p. 354 "(21)" → (28); p. 332 Lemma VII.4 proof inequality; p. 335 Example VII.2 step unjustified (fix via the
vanishing j = i term) and the number used again on p. 377; p. 320 "≤" → "≥"; pp. 322, 325 Step 2 "≥" → "<";
p. 314 rule (*) vs the next paragraph; Remark VII.2 (p. 311) names Thoai–Tuy; Definition VII.1 (p. 298),
Corollary VII.1 (p. 302). Propositions VII.4, VII.6, (4), (11), (12), Lemmas VII.3–VII.6 faithfully formalized
(HT's n vertices are n + 1 here). The count in `diam_le_of_card_le` is sharper than HT's.

## Findings
1. `IsNestedSeq.exists_tendsto_of_tendsto_diam`: `[CompleteSpace E]` unnecessary (all `V s 0` lie in the compact
   `convexHull (range (V 0))`; checked in Lean with `cauchySeq_tendsto_of_isComplete`).
2. No bridge from nested sequences to trees: the conical theorems need `IsExhaustive` of a tree; only bisection
   trees exist. Add a radial tree with `IsSubdivision`, and a lemma that nested paths of an `update` tree are
   `IsNestedSeq`; beware that `IsExhaustive` quantifies over all paths, including zero-weight children.
3. Cone API tied to trees: add vertex-family versions (`cone V`, coordinates, ℓ-coordinates, invariance under
   positive rescaling), the non-uniform `∑ tᵢ/θᵢ ≤ 1` form of `smul_mem_convexHull_insert_zero` (check
   `ConcavityCuts.lean` first); optionally relate to `conicalHull`.
4. Corollary VII.7 and Proposition VII.11's first assertion say "partition"; Lean proves a cover. Say "cover" or
   prove interior-disjointness.
5. The bound "(n + 2) m" uses Lean's n; state it with HT's r. Optional: `zeros ≤ r − 2` gives `(r−1)m`; say whether
   HT's implicit chain bound m + r fails.
6. ROADMAP "proof of Proposition VII.5 read, no error found": p. 308 "by Lemma VII.1, u = w" is garbled and
   "w* must be a vertex" needs a strictly convex norm (harmless in ℝⁿ). Record as minor slips or explain.
7. `diam_le_of_card_le` note "with bisection steps ρ ≥ √3/2" holds for equilateral simplices, not every sequence;
   `h4` could be restricted to `s ∈ [t, t')`.
8. FINDINGS conical "weaker hypotheses" entry: HT's Theorem VII.3 assumes normal subdivisions, Lean exhaustive
   ones; say so.
9. Duplication: the colouring argument exists twice (`diam_le_or_exists` and `diam_le_of_card_le`); derive
   `diam_bisectionTree_le_of_length` from the new one. `convexHull_update_subset`/`convexHull_eq_union_update`
   generalize the bisection lemmas; `hd` in `dist_midpoint_longestEdge_le` is `dist_le_diam_of_mem_convexHull`;
   `affineMap_sum_smul` may be in Mathlib.
10. Minor docs: Lemma VII.5 is the private `exists_card_lt`; `IsTrivial.convexHull_inter_eq` "a face" needs affine
    independence.

## Checked and fine
Conical definitions vs the book; `IsConeNormal` as a documented adaptation of (3); the concavity region of
`isLowerBound_conicalBound`; `hw`/`hpt` of `exists_isMinOn_and_tendsto_conical` satisfiable (used in
`exists_isMinOn_and_tendsto_thoaiTuy`, NonVacuity for −‖x‖²); module docstrings and references.
