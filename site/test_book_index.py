#!/usr/bin/env python3
"""Tests of `site/book_index.py`: the reading of citations, and known pairs that the index must contain.

    lake env lean tools/Docstrings.lean > docstrings.json
    python3 site/test_book_index.py docstrings.json

The pairs were chosen by hand from the source files, a few per work and per form of citation.
"""

import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import book_index as bi  # noqa: E402

# locator, the results read from it as (kind, number, parts)
LOCATORS = [
    ("Theorem 5.5", [("Theorem", "5.5", [])]),
    ("Theorem 26.11 (i)–(iv)", [("Theorem", "26.11", ["(i)–(iv)"])]),
    ("Proposition 6.19 (ii) (b), (c)", [("Proposition", "6.19", ["(ii)", "(b)", "(c)"])]),
    ("Definitions 10.7 and 22.1", [("Definition", "10.7", []), ("Definition", "22.1", [])]),
    ("Exercises 22.9–22.14", [("Exercise", "22.9–22.14", [])]),
    ("Proposition VII.17 (i)", [("Proposition", "VII.17", ["(i)"])]),
    ("Corollary VII.5 (1)", [("Corollary", "VII.5", ["(1)"])]),
    ("Theorem (5.8.2)", [("Theorem", "(5.8.2)", [])]),
    ("Theorems (5.8.1) and (5.8.5)", [("Theorem", "(5.8.1)", []), ("Theorem", "(5.8.5)", [])]),
    ("(26.71)", [("Formula", "(26.71)", [])]),
    ("Theorem 5.5, (5.3)", [("Theorem", "5.5", []), ("Formula", "(5.3)", [])]),
    ("Section 5.9, (C.3)", [("Formula", "(C.3)", ["in Section 5.9"])]),
    ("Section VII.1", []),
    ("Chapter 5", []),
    ("p. 370", []),
    ("E 9.1-4", [("Exercise", "9.1-4", [])]),
    ("9.3.1", [("Number", "9.3.1", [])]),
    ("Hypothesis 6.5.1", [("Hypothesis", "6.5.1", [])]),
    ("Hypotheses 6.5.1 and 6.5.2", [("Hypothesis", "6.5.1", []), ("Hypothesis", "6.5.2", [])]),
]

# docstring, the citations read from it as (kind, number, in the first sentence, tags)
DOCSTRINGS = [
    ("**Name** [BC, Theorem 5.5][BC]: `a. b` holds. Compare [R, Theorem 1.1][R].",
     [("Theorem", "5.5", True, []), ("Theorem", "1.1", False, ["for comparison"])]),
    ("**A heading.** The limit exists [BC, Theorem 5.5][BC].", [("Theorem", "5.5", True, [])]),
    ("**[NW, Theorem 6.1][NW] is false as stated**: for `x` it fails.", [("Theorem", "6.1", True, ["counterexample"])]),
    ("The bound (from the proof of [NW, Theorem 6.1][NW]).", [("Theorem", "6.1", True, ["used in its proof"])]),
    ("The bound [NW, proof of Theorem 6.1][NW].", [("Theorem", "6.1", True, ["used in its proof"])]),
    ("A special case of [BC, Theorem 1.1][BC] and [R, Theorem 1.2][R].",
     [("Theorem", "1.1", True, ["special case"]), ("Theorem", "1.2", True, ["special case"])]),
    ("A run in the sense of [NW, Algorithm 9.2][NW] can fail.", [("Algorithm", "9.2", True, ["hypotheses or notation"])]),
    # that something fails says nothing about the result, and a counterexample elsewhere is not this declaration
    ("If the box is empty, some equation fails [NW, Theorem 6.1][NW].", [("Theorem", "6.1", True, [])]),
    ("The limit exists. See `foo` for a counterexample to [NW, Theorem 6.1][NW].", [("Theorem", "6.1", False, [])]),
    ("**A counterexample to [NW, Theorem 6.1][NW]**: it fails.", [("Theorem", "6.1", True, ["counterexample"])]),
    ("**[NW, Theorem 6.1][NW], corrected**: it holds.", [("Theorem", "6.1", True, ["corrected"])]),
    ("The **corrected [NW, Theorem 6.1][NW]**.", [("Theorem", "6.1", True, ["corrected"])]),
    ("The display after [NW, Theorem 6.1][NW] is false as stated.",
     [("Theorem", "6.1", True, ["nearby remark", "counterexample"])]),
    ("The tangent half of the corollary to [Clarke, Theorem 2.4.5][Clarke].", [("Theorem", "2.4.5", True, ["corollary"])]),
    ("A special case of Corollary 1 to [Clarke, Theorem 2.4.7][Clarke].", [("Theorem", "2.4.7", True, ["corollary"])]),
    ("Corollaries 1 and 2 to [Clarke, Theorem 6.5.2][Clarke].", [("Theorem", "6.5.2", True, ["corollary"])]),
    ("A corollary of [NW, Theorem 19.1][NW].", [("Theorem", "19.1", True, [])]),
    ("The case `L = c • id` of [BC, Theorem 1.1][BC].", [("Theorem", "1.1", True, ["special case"])]),
    ("**The converse of [BC, Theorem 1.1][BC]**.", [("Theorem", "1.1", True, ["converse"])]),
    ("**The identity behind [BC, Theorem 1.1][BC]**.", [("Theorem", "1.1", True, ["step"])]),
]

# work, kind, number, declaration, in the first sentence, tag that must be there ("" if there must be none)
PAIRS = [
    ("BC", "Theorem", "5.5", "FejerMonotone.exists_tendsto_toWeakSpace", True, ""),
    ("BC", "Theorem", "16.3", "IsProper.zero_mem_subdifferential_iff", True, ""),
    ("BC", "Theorem", "13.37", "ConvexFun.fenchelConjugate_fenchelConjugate_eq", True, ""),
    ("BC", "Theorem", "30.1", "halpern_tendsto_of_mapsTo", True, ""),
    ("BC", "Proposition", "8.35", "ConvexFun.iInf_prodMk", False, "more general"),
    ("BC", "Theorem", "26.11", "IsMaximalMonotone.douglasRachford_exists_tendsto", True, ""),
    ("BC", "Formula", "(26.71)", "IsMaximalMonotone.norm_tsengStep_sub_sq_le", True, ""),
    ("NW", "Theorem", "12.1", "IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt", True, ""),
    ("NW", "Theorem", "12.6", "IsKKTPoint.eventually_lt", True, ""),
    ("NW", "Theorem", "14.3", "IsQPLongStep.dualityMeasure_le", True, "variant"),
    ("NW", "Theorem", "6.1", "sr1_quadratic_termination", True, "corrected"),
    ("NW", "Theorem", "18.4", "sqp_quadratic", True, ""),
    ("HT", "Theorem", "I.1", "exists_concaveOn_closedBall_forall_not_isMinOn", True, "counterexample"),
    ("HT", "Proposition", "IV.3", "BranchAndBound.isConsistent_lipschitzBound", False, "for comparison"),
    ("Nesterov", "Theorem", "2.1.7", "LowerBound.exists_le_sub_of_forall_mem_span", True, ""),
    ("Nesterov", "Theorem", "1.3.4", "not_tendsto_iInf_nesterovBarrier", True, "counterexample"),
    ("Beck", "Theorem", "10.34", "fista_rate", True, "used in its proof"),
    ("Beck", "Theorem", "8.31", "projectedSubgradient_best_le_of_strongConvexOn", True, ""),
    ("Neumaier1990", "Theorem", "4.5.12", "IntervalArith.not_forall_rad_gaussInv_le", True, "counterexample"),
    ("Neumaier1990", "Theorem", "4.4.1", "IntervalArith.IsHMatrix.fixedPointInv_le", True, ""),
    ("R", "Theorem", "28.3", "isMinOn_of_kkt", True, "part"),
    ("R", "Theorem", "23.4", "ConvexFun.nonempty_subdifferential_of_mem_interior", True, "special case"),
    ("RW", "Theorem", "8.49", "limitingSubdifferential_coe_subset_clarkeSubdifferential", True, ""),
    ("GranasDugundji2003", "Theorem", "(5.8.2)", "IsKKMMap.iInter_nonempty_of_isCompact", True, ""),
    ("OrtegaRheinboldt1970", "Number", "9.3.1", "ConvergesQLinearly.convergesRLinearly", True, ""),
    ("BoltePauwels2021", "Theorem", "9", "not_theorem9", True, "counterexample"),
    # until the review of the index these had a line break between the brackets of the citation
    ("BoltePauwels2021", "Definition", "1", "IsCirculationConservative", True, ""),
    ("Neumaier1990", "Theorem", "4.5.1", "IntervalArith.HasTriangularDecomp.isRegular", True, ""),
    # tags that were wrong or missing before the review
    ("Neumaier1990", "Corollary", "5.4.3", "RatArithExpr.exists_ne_zero_of_hansenSenguptaBox_eq_none", True, ""),
    ("Neumaier1990", "Theorem", "4.5.12", "IntervalArith.rad_gaussInv_le_of_mid_eq_zero", True, "corrected"),
    ("HT", "Proposition", "VII.11", "Simplicial.IsTestIndex.le_and_zeroCount_lt", True, "corrected"),
    ("HT", "Corollary", "VII.1", "BranchAndBound.IsConsistentOnPaths.isNormal", False, ""),
    ("HT", "Proposition", "XI.2", "IsPiyavskiiRun.mapClusterPt_of_isMinOn", True, "converse"),
    ("Nesterov", "Lemma", "5.3.1", "IsSelfConcordantBarrier.of_concaveOn_exp_neg_div", True, "converse"),
    ("Nesterov", "Theorem", "3.2.11", "EllipsoidMethodCounterexample.exists_lt_sub", True, "counterexample"),
    ("NW", "Theorem", "17.3", "isKKTPoint_neg_sq_and_not_isLocalMin_l1Penalty", True, "counterexample"),
    ("NW", "Theorem", "17.1", "isMinOn_quadraticPenalty_zero_and_feasibleSet_eq_empty", True, "counterexample"),
    ("BC", "Proposition", "13.23", "fenchelConjugate_comp_smul", True, "special case"),
    # smaller works
    ("BolteSabachTeboulle2014", "Theorem", "3.1", "palm_exists_tendsto_of_isKLFunction", True, ""),
    ("AttouchBolteSvaiter2013", "Theorem", "2.9", "HasKLPropertyAt.tendsto_of_descent", True, ""),
    ("GonzagaKarasVanti2004", "Theorem", "2.7", "IsFilterRun.exists_mapClusterPt_mem", True, ""),
    ("NP03", "Theorem", "1", "cubicNewton_rate", True, ""),
    ("WinstonKolter2020", "Theorem", "2", "IsFirmlyNonexpansive.isUnit_id_sub_comp", True, ""),
    ("WinstonKolter2020", "Algorithm", "2", "exists_isFixedPt_layer_peacemanRachford_prox_tendsto", True, ""),
    ("CombettesPesquet2020a", "Theorem", "4.7", "layer_iterate_exists_tendsto_toWeakSpace", True, ""),
    ("CombettesPesquet2020b", "Theorem", "4.2", "norm_apply_layeredNetwork_sub_le", True, ""),
    ("BottouCurtisNocedal2018", "Theorem", "4.7", "IsSGDSeq.integral_sub_le_div_of_strongConvexOn", True, ""),
    ("BernerElbrachterGrohsJentzen2019", "Theorem", "III.1", "ae_forall_hasFDerivAt_layeredNetwork_relu", True, ""),
    ("LiuNocedal1989", "Theorem", "6.1", "IsLBFGSRun.convergesRLinearly", True, ""),
    ("MooreKearfottCloud2009", "Theorem", "8.2", "exists_eq_zero_of_krawczyk_subset", True, ""),
    ("ChambollePock2011", "Theorem", "1", "chambollePock_exists_tendsto", True, ""),
    ("DLM2007", "Theorem", "2.1", "existsUnique_eq_zero_of_radii_polynomial", True, ""),
    ("TW", "Theorem", "2.1", "newtonSeq_convergesQQuadratically_of_mem_closedBall", True, ""),
    ("BM", "Theorem", "6.1", "fista_exists_tendsto_toWeakSpace", True, ""),
    ("Clarke", "Proposition", "2.4.3", "IsLocalMinOn.zero_mem_clarkeSubdifferentialDual_add_clarkeNormalConeDual", True,
     "corollary"),
    ("Clarke", "Theorem", "2.5.1", "clarkeSubdifferential_eq_convexHull_limits_of_hasGradientAt", True, ""),
]


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    bad = []
    for text, expected in LOCATORS:
        found, unread = bi.parse_locator(text)
        got = [(x.kind, x.number, x.parts) for x in found]
        if got != expected or unread:
            bad.append(f"locator {text!r}: got {got}, not understood {unread!r}")
    for doc, expected in DOCSTRINGS:
        found, unread = bi.citations({"name": "test", "doc": doc})
        got = [(x.kind, x.number, first, tags) for _, x, first, tags in found]
        if got != expected or unread:
            bad.append(f"docstring {doc!r}: got {got}, not understood {unread}")
    index, marks, bib, unread = bi.load(Path(sys.argv[1]))
    for key, kind, number, name, first, tag in PAIRS:
        uses = {u.name: u for u in index.get(key, {}).get((kind, number, ""), [])}
        use = uses.get("ConvexAnalysis." + name)
        if use is None:
            bad.append(f"[{key}, {kind} {number}] does not list {name}")
        elif use.first != first or (tag not in use.tags if tag else use.tags):
            bad.append(f"[{key}, {kind} {number}], {name}: first sentence {use.first}, tags {use.tags}")
    for mark in MARKS:
        if not any(mark[3] in label for label, _ in marks.get(mark[:3], [])):
            bad.append(f"no mark {mark[3]!r} from FINDINGS.md on {mark[:3]}")
    # citations with a title or names in place of a number: a longer list means that the form of citations changed
    rows = sum(map(len, index.values()))
    if rows < ROWS or len(index) < WORKS:
        bad.append(f"the index has {rows} rows from {len(index)} works, expected at least {ROWS} and {WORKS}")
    kinds = [index["NW"][("Algorithm", "14.2", "")], index["BC"][("Theorem", "5.5", "")]]
    if not any(u.definition for u in kinds[0]) or any(u.definition for u in kinds[1]):
        bad.append("definitions are not told from theorems")
    unplaced = bi.unplaced_findings((bi.ROOT / "FINDINGS.md").read_text(encoding="utf-8"), index)
    bad += [f"FINDINGS.md: no row of the index shows {u}" for u in unplaced if u not in UNPLACED]
    bad += [f"FINDINGS.md: {u} is on the list UNPLACED, but not missing" for u in UNPLACED if u not in unplaced]
    if len(unread) > 10:
        bad.append(f"{len(unread)} citations not understood: {unread}")
    if bad:
        sys.exit("\n".join(bad))
    print(f"OK: index of cited results ({len(PAIRS)} known pairs, {len(index)} works, {rows} rows)")


# results that must carry a mark from FINDINGS.md
MARKS = [
    ("BC", "Theorem", "5.33", "(iii): false as stated"),
    ("BC", "Proposition", "6.19", "(iv): false as stated"),
    ("NW", "Theorem", "18.2", "the remark after it"),
    ("NW", "Theorem", "4.9", "gap or slip"),
    ("Nesterov", "Theorem", "5.3.8", "weaker hypotheses here"),
    ("Beck", "Theorem", "9.24", "false as stated"),
    ("GonzagaKarasVanti2004", "Lemma", "4.6", "false as stated"),
    ("GonzagaKarasVanti2004", "Theorem", "4.5", "weaker hypotheses here"),
    ("LiuNocedal1989", "Theorem", "6.1", "weaker hypotheses here"),
    ("LiPong2018", "Theorem", "3.1", "weaker hypotheses here"),
    ("Clarke", "Proposition", "2.6.4", "weaker hypotheses here"),
    ("WinstonKolter2020", "Theorem", "2", "needs its context"),
]

# a much smaller index means that docstrings or citations are not read any more; raise these with the library
ROWS, WORKS = 1300, 36

# entries of FINDINGS.md, or results named in them, that no row shows, with the reason
UNPLACED = {
    "Nocedal–Wright, Theorem 18.6: Theorem 18.6": "a misprint, the theorem is not formalized",
    "Nocedal–Wright, Theorems 11.6 and 11.7: Theorem 11.7": "follows from Theorems 4.5 and 4.6, no declaration of its own",
    "Nocedal–Wright, Example 13.1: Example 13.1": "checked in verify/NonVacuity.lean, not in the library",
    "Exhaustive simplicial subdivisions: Lemma VII.5": "a private lemma",
    "Criticality of DCA cluster points": "names no result of a work",
    "KKM and Ky Fan's minimax inequality": "names no result of a work",
    "Coercive variational inequalities": "names no result of a work",
    "Cyclic monotonicity of linear maps": "names no result of a work",
}

if __name__ == "__main__":
    main()
