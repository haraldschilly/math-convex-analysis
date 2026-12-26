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
]

# docstring, the citations read from it as (kind, number, in the first sentence, tags)
DOCSTRINGS = [
    ("**Name** [BC, Theorem 5.5][BC]: `a. b` holds. Compare [R, Theorem 1.1][R].",
     [("Theorem", "5.5", True, []), ("Theorem", "1.1", False, ["compare"])]),
    ("**A heading.** The limit exists [BC, Theorem 5.5][BC].", [("Theorem", "5.5", True, [])]),
    ("**[NW, Theorem 6.1][NW] is false as stated**: for `x` it fails.", [("Theorem", "6.1", True, ["caveat"])]),
    ("The bound (from the proof of [NW, Theorem 6.1][NW]).", [("Theorem", "6.1", True, ["proof"])]),
    ("The bound [NW, proof of Theorem 6.1][NW].", [("Theorem", "6.1", True, ["proof"])]),
    ("A special case of [BC, Theorem 1.1][BC] and [R, Theorem 1.2][R].",
     [("Theorem", "1.1", True, ["special case"]), ("Theorem", "1.2", True, ["special case"])]),
    ("A run in the sense of [NW, Algorithm 9.2][NW] can fail.", [("Algorithm", "9.2", True, ["setting"])]),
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
    ("HT", "Theorem", "I.1", "exists_concaveOn_closedBall_forall_not_isMinOn", True, "caveat"),
    ("HT", "Proposition", "IV.3", "BranchAndBound.isConsistent_lipschitzBound", False, "compare"),
    ("Nesterov", "Theorem", "2.1.7", "LowerBound.exists_le_sub_of_forall_mem_span", True, ""),
    ("Nesterov", "Theorem", "1.3.4", "not_tendsto_iInf_nesterovBarrier", True, "caveat"),
    ("Beck", "Theorem", "10.34", "fista_rate", True, "proof"),
    ("Beck", "Theorem", "8.31", "projectedSubgradient_best_le_of_strongConvexOn", True, ""),
    ("Neumaier1990", "Theorem", "4.5.12", "IntervalArith.not_forall_rad_gaussInv_le", True, "caveat"),
    ("Neumaier1990", "Theorem", "4.4.1", "IntervalArith.IsHMatrix.fixedPointInv_le", True, ""),
    ("R", "Theorem", "28.3", "isMinOn_of_kkt", True, ""),
    ("R", "Theorem", "23.4", "ConvexFun.nonempty_subdifferential_of_mem_interior", True, "special case"),
    ("RW", "Theorem", "8.49", "limitingSubdifferential_coe_subset_clarkeSubdifferential", True, ""),
    ("GranasDugundji2003", "Theorem", "(5.8.2)", "IsKKMMap.iInter_nonempty_of_isCompact", True, ""),
    ("OrtegaRheinboldt1970", "Number", "9.3.1", "ConvergesQLinearly.convergesRLinearly", True, ""),
    ("BoltePauwels2021", "Theorem", "9", "not_theorem9", True, "caveat"),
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
    if len(unread) > 10:
        bad.append(f"{len(unread)} citations not understood: {unread}")
    if bad:
        sys.exit("\n".join(bad))
    print(f"OK: index of cited results ({len(PAIRS)} known pairs, {sum(map(len, index.values()))} rows)")


# results that must carry a mark from FINDINGS.md
MARKS = [
    ("BC", "Theorem", "5.33", "(iii): false as stated"),
    ("BC", "Proposition", "6.19", "(iv): false as stated"),
    ("NW", "Theorem", "18.2", "the remark after it"),
    ("NW", "Theorem", "4.9", "gap or slip"),
    ("Nesterov", "Theorem", "5.3.8", "weaker hypotheses here"),
    ("Beck", "Theorem", "9.24", "false as stated"),
    ("GonzagaKarasVanti2004", "Lemma", "4.6", "false as stated"),
]

if __name__ == "__main__":
    main()
