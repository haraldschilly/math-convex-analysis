# Review of M20-A

I reviewed commit 73a8dfa. All statements I read are correct as Lean theorems, and I found no false or vacuous one. No hypothesis was strengthened and no result was lost in the moved theorems. The main problem is one false claim about the source, made in two places (finding 1). It should be corrected before `FINDINGS.md` is used further.

## Findings

**1. [BC] does prove Fact 15.25, and its proof already gives part of the "weaker hypotheses". (Must fix)**
- **Place:** `FINDINGS.md`, entry on Fact 15.25 ("The book states the Fact without proof, with references to Rockafellar"); `PolyhedralQualification.lean:86` ("[BC] states Fact 15.25 without proof").
- **Evidence:** a full proof follows the statement (pp. 256–257).
  - It rewrites the primal value as `inf_y g y + (L ▷ f) y`, where `L ▷ f` is the infimal postcomposition.
  - It uses [BC, Propositions 12.36, 13.24 (iv), 15.21 (i)], then [R, Theorem 7.2] or [R, Corollary 19.3.1], and finally [R, Theorem 31.1].
- **What this changes in the entry:**
  - The [BC] propositions it uses need neither lower semicontinuity of `f` nor, in case (i), finite dimension of `H`. [R, Theorem 31.1 (a)] has no closedness assumption either. So for finite-dimensional `K`, dropping lower semicontinuity of `f` can be read off the book's own proof.
  - What the package adds is infinite-dimensional `K`, infinite-dimensional `H` in case (ii), and values `⊥`.
  - Crediting only Theorem 20.1 for the finite-dimensional case is too little. Theorem 31.1 (a) with its polyhedral addition is the direct source, and Theorem 23.8 is the source for the sum rule.
- **Proposal for `FINDINGS.md`:** "The book derives the Fact from Rockafellar's Theorem 31.1, for a finite-dimensional `K`, in the second case also a finite-dimensional `H`, and for `f` proper and lower semicontinuous. Its argument does not use lower semicontinuity of `f`, and Rockafellar's Theorems 20.1, 23.8 and 31.1 (a) do not assume it. The dimension of `K`, and of `H` in the second case, does not matter either: …". Correct the module docstring in the same way.

**2. [R, Theorem 20.2]: "The book assumes that the polyhedron is nonempty, which is not needed" is misleading.**
- **Place:** docstring of `Convex.disjoint_setOf_forall_le_intrinsicInterior_iff`.
- **Evidence:** for an empty polyhedron the Lean statement holds with `w = 0`, `β = -1`, which is not a hyperplane. For `D = E` and an empty polyhedron there is no separating hyperplane at all: I checked in Lean, for `E = ℝ`, that `β ≤ w x` for all `x` forces `w = 0`. The book's geometric statement therefore needs the assumption. If the polyhedron is nonempty, `w ≠ 0` follows.
- **Proposal:** "The book assumes that the polyhedron is nonempty; then `w ≠ 0`. For an empty polyhedron the statement also holds, but `w` may be `0`." The multiplier version has no such problem.

**3. Wrong item of [BC, Proposition 15.24].**
- **Place:** docstring of `exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior`, which cites condition (x).
- **Evidence:** (x) requires `H` and `K` finite-dimensional and `ri (dom g) ∩ L (ri (dom f)) ≠ ∅`. The hypothesis used here is exactly (viii): `K` finite-dimensional and `ri (dom g) ∩ ri (L (dom f)) ≠ ∅`.
- **Proposal:** cite (viii). The remark that `H` may have infinite dimension is then no gain over [BC]; the gain is over [R] only. What is gained over [BC] is the missing lower semicontinuity and properness.

**4. Citations that claim a whole theorem where a part is proved.** The index of cited results would list these as complete.
- `exists_nonneg_sum_smul_eq_zero_of_forall_exists_lt` cites [R, Theorem 22.1]. It is one direction of a theorem of alternatives. Write "part of", or add the easy converse.
- `ConvexFun.nonempty_subdifferential_of_mem_intrinsicInterior` cites [R, Theorem 23.4]. That theorem also has the formula for the directional derivative and the characterization of bounded `∂f x`. Write "part of".

**5. Corollary forms missing for the new qualifications.** The continuity form and the `sri` form both have them; (a), (b) and (c) do not.
- `(f + g ∘ A)* u = ⨅ w, f* (u - A† w) + g* w`. The shared step `fenchelConjugate_add_comp_eq_iInf_of_exists_add` was added in this commit but is not applied to (a)–(c).
- The zero-gap form `⨆ w, … = ⨅ x, …` (compare `iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp`).
- **Proposal:** add them, each in a few lines, or record in `ROADMAP.md` that they are left out.

**6. Friction when using the theorems.** Tasks (i)–(iii) all succeeded in scratch.
- **Sums:** `IsPolyhedralFun.add` concludes for `fun x ↦ P x + Q x`, while the sum rules speak of `f + g`. In task (iii), `rw [subdifferential_add_of_isPolyhedralFun hf (hg.add hh) …]` fails until `(g := g + h)` is given. The library itself works around this with `simpa only [Finset.sum_fn]`. Proposal: a `Pi` form of `add` and of `sum`.
- **Three terms in a Hilbert space:** the mixed finite-sum theorem needs finite dimension. With one term that is not polyhedral, two applications of the two-term rules give the result in every Hilbert space. A sentence in its docstring would help.
- **Explicit KKT conditions:** the multiplier theorem ends at `∈ subdifferential f x`. For the negative entropy I then needed `ConvexFun.subdifferential_eq_singleton_gradient` from `EssentiallySmooth.lean`, plus an `IsProper` proof and a gradient of `toReal`. A lemma for `φ + ι_C` with `x ∈ interior C` and `HasGradientAt φ g x`, giving `∂ = {g}`, would shorten this most.
- **Relative interior:** real-valued `f` and `x₀ ∈ interior (dom f)` are the usual cases. Both need `core_subset_algebraicRelativeInterior (interior_subset_core …)`. Name this route in the docstring, or add the one-line lemma.

**7. Witnesses do not cover everything their docstrings name.**
- **Place:** `verify/NonVacuity.lean`, new section.
- The separation example names `Convex.disjoint_intrinsicInterior_iff_exists_separation` but applies only the multiplier theorem.
- "Condition (a)" names the duality theorem and the conjugate theorem but applies only the sum rule.
- "Finite sums" names `exists_fenchelConjugate_sum_eq_sum` but applies only the subdifferential form.
- Nothing applies a rule with a map `A ≠ id`, the form with equations, or strong Lagrangian duality.
- **Proposal:** apply the named theorems, or remove the names. One example with `A ≠ id` and one with an equation would be enough.

**8. Small points of prose.**
- `exists_isPolyhedralFun_subdifferential_add_ne` could name the related example: "compare [BC, Example 16.51][BC]", two discs that touch in one point.
- The list of cases resting on Fact 15.25 omits [BC, Corollary 27.3 (b), (c), Proposition 27.5 (iii), Corollary 27.6 (i), Proposition 27.8 (b), (c)]. "Among them" would make it correct.
- `paper/paper.tex` still presents `subdifferential_add_of_intrinsicInterior` in the passage on lower semicontinuous functions. This belongs to the next paper update.

## What packages B to E need
- **B, strong separation of disjoint polyhedra:** derivable now. I proved it in any dimension from `exists_nonneg_sum_smul_eq_zero_of_forall_exists_lt`, in about 15 lines.
- **B, predicate:** versions of the separation, optimality and normal cone theorems for `IsPolyhedralSet` are missing, as the roadmap says. They need the bridge to the indicator function.
- **C, dual qualification:** the conjugate theorems can be applied to `f*` and `g*` once B and C show that conjugates are polyhedral. `IsPolyhedralFun` excludes `⊥`, so images of polyhedral functions need a finite value at one point.
- **D:** nothing missing that I could see.
- **E, Minkowski's theorem:** needs, for `x ∉ ri D`, a functional with `w x ≤ w y` on `D` and strict inequality somewhere. I derived it from proper separation with `{x}` in about 8 lines. It is worth adding here as a corollary.

## Checked and found correct
- **Statements:** all public theorems of the three new files, read against [R, Theorems 7.2, 11.3, 16.3, 16.4, 20.1, 20.2, 23.8, 23.9, 27.4, 31.1, Corollaries 23.8.1, 28.2.2, 28.3.1, 31.2.1] and [BC, Fact 15.25, Theorems 15.27, 16.47, 27.2, Corollaries 15.28, 16.48, 16.50, 16.53]. Apart from findings 1–4 the comparisons in the docstrings are right.
- **The mathematical claim on Fact 15.25:** finite dimension, lower semicontinuity and properness of `f` are indeed not needed.
- **Moved theorems:**
  - The four theorems from `SriQualification.lean` and `exists_dual_of_intrinsicInterior` only lose semicontinuity hypotheses.
  - The changed theorems in `FenchelRockafellar.lean` and `ConjugateCalculus.lean` keep their statements; only private lemmas disappeared.
  - The only effect is that the four names now need the import `PolyhedralQualification`.
- **Values `⊥` and `⊤`:** I found no counterexample.
  - For `f = ⊥` the dual value is `⊥` at `w = 0`, as claimed.
  - With `F = ⊥` for `x > 0`, `F 0 = 0`, `⊤` for `x < 0` and the constraint `x ≤ 0`, no multiplier exists. The point `0` lies in `dom F` but not in its relative interior, so the hypothesis is needed.
  - The hypotheses `⊥ < f x` in the optimality conditions are needed, since `∂f x` is empty at the value `⊥`.
- **Usability tasks, compiled:**
  - (i) KKT conditions of a linear program with inequalities.
  - (ii) Negative entropy on `x ≥ 0` under inequalities and equations, down to `log x_j + 1 + ∑ λ_k a_kj + ∑ μ_i e_ij = 0` at positive `x`.
  - (iii) The sum rule for three terms, in finite dimension and in Hilbert spaces.
- **Sharpness counterexample:** correct; the normal cone of the disc at `0` is vertical, and so is that of the axis. The witness for (a) does lie outside (c) and `sri`.
- **Remark on [R, Theorem 31.1 (b)]:** the counterexample in the module docstring is right (primal value `1`, dual value `0`).
- **Example file:** statements and text correct.
- **Other projects:** ReasBook (`v4.26.0`) has Theorems 20.1, 20.2 and 31.1 with the polyhedral cases on `Fin n → ℝ`. TauCeti's `FenchelRockafellar/Intrinsic` has (c) without a hypothesis on `⊥`. Mathlib pull requests #47157 and #47864 are open and described correctly.
- **Checks run:** `verify/check_sources.sh` passes. The four main theorems for which I printed axioms use only the three standard ones.

## Not checked
- I did not run the full build, the vacuity scan, `NonVacuity.lean`, the site check or con-leche. I used the existing build.
- I tested only the negative entropy, not `-√x`. I did not prove that a minimizer of the entropy problem is positive.
- PaperLib: only that the named file exists. The proof of [R, Theorem 11.3] in ReasBook was not located in the parts I opened.
- I did not measure the overlap of the prose with the books; no passage looked like a close paraphrase.
- A review of this package by Gemini was committed while I worked. I did not open it, but a text search showed me the beginnings of two of its lines, one of them on [R, Theorem 23.4]. The second item of finding 4 is therefore not fully independent.
