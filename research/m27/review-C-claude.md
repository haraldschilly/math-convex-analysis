# Review of M27-C

The mathematics is sound and the definition is the right one. I found no wrong theorem. The findings concern missing rules that package E needs at once, false or incomplete sentences in the prose, unhelpful tactic errors, and one tool that skips the new directory. "Tested" means run in Lean against the built library.

## Findings

**1. `fun_prop` and `semialg` cannot handle a linear map applied to a point (important for E).**
- **Evidence:** these fail with "No theorems found for `A`" or for `Matrix.mulVec`:
  - `fun x ↦ A x` for `A : H →ₗ[ℝ] K` and for `A : H →L[ℝ] K`
  - `‖A x‖ ^ 2`
  - `A.mulVec x`
- So least squares, the first example of package E, is not covered. `IsSemialgebraicFun.linearMap_comp` (`Definable.lean:253`) has the content but no attribute, and it does not match a continuous linear map.
- **Proposal:** tag `linearMap_comp` with `fun_prop`. Add two more tagged rules, `hf.linearMap_comp A.toLinearMap` for `→L` and `hf.linearMap_comp A.mulVecLin` for `mulVec`.
- With these three rules, `‖A x - b‖ ^ 2 / 2 + ∑ i, |x i|` and `{x | ∀ i, A.mulVec x i ≤ b i}` are each one call (tested).

**2. ROADMAP overstates what is ready for package E (`ROADMAP.md:5237`).**
- It says that the set of `(t, x, v)` with `v` a Fréchet subgradient, "which package E needs, is one call of `semialg`". The example in `NonVacuity.lean` is one concrete real-valued function, with the ε-δ formula written out by hand. It mentions neither `frechetSubdifferential` nor `EReal`.
- For `f : H → EReal` with semialgebraic epigraph, I proved three statements:
  - `{(x, t) | f x = t}` is semialgebraic.
  - `{(x, u) | u ∈ frechetSubdifferential f x}` is semialgebraic.
  - The set of `(t, x, v)` with `‖x - x₀‖ ≤ 1`, `f x = c + t` and `v ∈ frechetSubdifferential f x` is semialgebraic.
- The interface is therefore sufficient, but this took about 50 lines, mostly translation from `EReal` to `ℝ`.
- **Proposal:** reword ROADMAP, and list the first two statements as the first items of package E.

**3. The infinite-dimensional case is described wrongly and too briefly (`Basic.lean:66-67`, `194`).**
- "`MvPolynomial` with an infinite index type gives the same kind of sets" is false if read as the same sets. For infinite `ι` the dual of `ι → ℝ` contains functionals that are not combinations of coordinates. Take `l ≠ 0` that vanishes on all finitely supported vectors. Then `{l = 0}` is semialgebraic here, but finitely many `MvPolynomial`s do not describe it (hand argument).
- The docstrings do not say what the notion means there. A semialgebraic set is invariant under a subspace of finite codimension, since finitely many functionals decide membership. I proved in Lean that `{0}` is semialgebraic only if `V` is finite-dimensional. Balls fail for the same reason. The functionals need not be continuous.
- **Proposal:** say this in the implementation notes and in one sentence of the definition's docstring. Delete the `MvPolynomial` claim. The invariance lemma is about 20 lines and would be a good public statement.

**4. `semialg` gives misleading errors when no rule applies (`Definable.lean:475`).**
- The user sees the error of the last alternative:
  - `Tactic 'assumption' failed ⊢ IsSemialgebraic ?m.22`, with the actual formula hidden, or
  - `typeclass instance problem is stuck: Module ℝ ?m.15`, for `closure S`, for `{x | Metric.infDist x S < 1}` and for a slice `{y | (x, y) ∈ S}` with non-constant pairing.
- Inside a conjunction the behaviour is good: `{x | Real.exp x ≤ 1}` is left as a goal, as documented.
- **Proposal:** end `semialg` with a fallback that prints the goal and a hint, for example "semialg: no rule for this formula; a set must have the form `{x | φ x}`, and facts about sets and functions must be in the context". Add the `infDist` case to the docstring: it works after `have := hS.isSemialgebraicFun_infDist`.

**5. Natural formulas that fail (tested).**

| Input | Result | Proposal |
|---|---|---|
| `if 0 ≤ x then x else -x ^ 2`, as a function or inside a formula | fails; `.ite (by semialg) (by fun_prop) (by fun_prop)` works | document it, or add a `semialg` rule for functions |
| `x ∈ Icc 0 1`, `Icc 0 1`, `{1, 2}`, `S ∩ T`, `univ` | fails | rules or `simp only` preprocessing for intervals and set operations |
| `x ∈ Metric.closedBall 0 1` | fails unless the lemma is in the context | same |
| `∃! y, …` | fails | unfold it |
| `‖x‖` on `ι → ℝ` (sup norm) | fails | a rule by finite maximum, or a remark |
| `x⁺`, `x ^ (-2 : ℤ)`, `2 • x` with `2 : ℕ`, matrix products `A * B`, `trace`, `det` | fails | cheap rules; at least `x⁺` and matrix products |

These work: nested quantifiers over vectors, bounded quantifiers, implications, `|·|`, `max`, division, `√`, norms, inner products, `∉`, `≠`, `∀ i j` over finite types, and hypotheses on `f` and `S`.

**6. Hypotheses are matched only in some shapes (matters for D).**
- A relation `hS : IsSemialgebraic {p | P p.1 p.2}` is not used for `P y x`, nor at a deeper quantifier. With `hS : IsSemialgebraic {p | p.2 ∈ C p.1}`, the formula `∃ y ∈ C x, ∀ z ∈ C x, …` leaves a goal. The proof of `IsSemialgebraicFun.sInf` works around this by hand (`Definable.lean:572`).
- With `h : IsSemialgebraicFun fun v ↦ sInf {t | (v, t) ∈ S}` in the context, `sInf {t | (x.1, t) ∈ S} < x.2` is not proved. It works when the function is a variable `m`. The choice proof of package D meets exactly this case.
- **Proposal:** state in the docstring that relations should be written `(x, y) ∈ S` with `S : Set (V × W)`, and that derived functions should be named by an abstract variable first. Both forms work (tested).

**7. A docstring claims a restriction that does not exist (`Definable.lean:58`).**
- "Sets like `{(x, y) | ‖x - y‖ < 1}` have to be written as `{p | ‖p.1 - p.2‖ < 1}`." `semialg` proves exactly this set in the first form (tested), also with `let (x, y) := p`. Delete the sentence.

**8. `tools/mathlib_changes.sh:22` skips the new directory.**
- It collects Mathlib imports with `ConvexAnalysis/*.lean`, so the imports of the five new files are not followed at the next Mathlib update. The line count in `.claude/skills/mathlib-sync/SKILL.md:106` has the same pattern.
- **Proposal:** use `grep -r --include='*.lean'` and `find`. The file searches in `verify/check_sources.sh` and `verify/check_site.sh` are recursive.

**9. Missing basic closure lemmas.**
- There is no `IsSemialgebraic.prod`, although Attouch, Bolte and Svaiter name Cartesian products right after Definition 2.1. It is two lines from `preimage_linearMap` (tested).
- There is no `closure` or `interior`. ROADMAP says so, but the closure is four lines with `semialg` and `Metric.mem_closure_iff` (tested), so leaving it out saves nothing.
- `sSup` and `sSup_image` are missing next to `sInf` and `sInf_image`.

**10. Citations.**
- `SignDiagram.lean:55` cites Hörmander's book, Appendix A.2, without an entry in `docs/references.bib`; AGENTS.md requires one. The other source there can be sharpened from Chapter 1 to Section 1.4, the section oka names.
- `Examples.lean:17` cites Section 2.2 of Attouch, Bolte and Svaiter for sparsity and rank as usual constraints and penalties. Section 2.2 has only definitions and the distance function. The counting norm is treated later, in the example on sparse least squares (Example 5.4 according to the brief).
- `IsSemialgebraicFun` (`Definable.lean:92`) should cite Definition 2.1 (b), and say that extended values and set-valued maps, which the source includes, are not covered.

**11. Attribution: one possible addition.**
- The headers are correct (see below). The `formalization.yaml` of oka also lists "Claude (Anthropic)" among its authors, while its file headers name three people. This library discloses AI use elsewhere, so a clause in the README entry on oka would be consistent.

**12. A shorter proof (`Examples.lean:122`).**
- The injective linear map from the range into `Fin r → K` is built by hand. Mathlib's `finrank_le_iff_exists_linearMap` states its existence and should replace most of that block. I did not run the replacement.

## Checked and found correct

- **Definition.** It is equivalent to the usual one in `ι → ℝ`, by `isSemialgebraic_pi_iff_exists_biUnion`. The source has several equations and `Q < 0`, here one equation and `0 < q`; the docstring explains the first difference, and the sign is immaterial. Linear coordinates carry it to every finite-dimensional space. I prefer it to a definition by finite unions: complements and polynomial preimages are immediate, there is one notion for all spaces, and the usual form is a theorem.
- **Tarski–Seidenberg.** `image_fst` needs only the space that is projected out to be finite-dimensional, and "more general than Theorem 2.2" is right.
- **Infima.** `sInf`, `iInf`, `iSup` and `sInf_image` are right with the value 0 for empty or unbounded sets, and the docstrings say so. The remark that Lemma 2.3 is about the squared distance is right, as is the convention for the empty set.
- **Axioms.** `image_fst`, `isSemialgebraicFun_infDist` and `isSemialgebraic_setOf_rank_le` use only the three standard ones.
- **Speed.** Formulas with five and seven alternating quantifiers, and one with vectors, sums, `√` and `max`, took well under a second each.
- **Attributes.** `fun_prop` is attached only to rules for `IsSemialgebraicFun`, so other `fun_prop` goals are not affected. The words `semialg` and `semialg_step` become tactic keywords on import. oka uses the same names, which matters only if both are imported.
- **Interface for D.** Finiteness on the line (membership is constant between finitely many points) follows in about 15 lines from `mem_polyFun_real_iff`. The sets of oka's monotonicity proof and the case conditions for choice in `V × ℝ` are single calls, with the workaround of finding 6. I did not prove choice itself.
- **Licence and origin.** I compared the files with oka at the named commit. Each adapted header names project, commit, files, authors, licence and changes, and keeps the copyright line; oka has no NOTICE file. `SignDiagram` and `ParametricSignDiagram` are the original proofs up to names and notation, as stated. The projection to general spaces, the comparison with the usual definition, the integers, and the theory of semialgebraic maps are new relative to oka, which has only functions `ℝ → ℝ`.
- **Mathlib and other projects.** Mathlib has no semialgebraic sets. `sign_eval_eq_of_forall_ne_zero` and `optionEquivLeft_elim_eval` are there. Pull requests 41112–41116 are open, and my searches found no other relevant open one. PaperLib and TauCeti contain `IsSemialgebraic`.
- **Bibliography.** Bochnak, Coste and Roy (1998) and Attouch, Bolte and Svaiter (137, 91–129, 2013) agree with Crossref. Crossref does not give the series and volume of the first.

## Not checked

- **The ROADMAP claim that oka's files compile unchanged with deprecation warnings only.** The permission system blocked my attempt to compile the downloaded files, and I did not try another way. The source comparison fits the claim: the one renamed lemma I looked up, `degree_sub_lt`, is a deprecated alias in Mathlib.
- **The full build and the scripts in `verify/`**, including the vacuity scan and con-leche. The commit is not pushed, so there is no CI run for it either.
- **The books of Bochnak, Coste and Roy and of Hörmander**, which I did not have. The section numbers come from oka.
- **Wording overlap with sources.** I did not run `tools/text_overlap.py`; nothing I read looked like a paraphrase.
