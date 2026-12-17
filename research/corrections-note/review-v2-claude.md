# Review of the corrections note, version 2 (commit ca14abe), by an independent Claude subagent, 2026-12-17

Intermediate notes. No mathematical error and no misquotation found (quotations checked against page images of
Neumaier pp. 147, 148, 150, 151, 160–163, 168, 204; all computations redone; counts consistent).

1. p. 161 top: "When A is diagonally dominant ... Theorem 4.5.11 below (applied with C = I) provides an
   overestimation bound" — this uses the general (false) form exactly in the counterexample's setting. Quote it in
   Readings; in "Effect on the book" say this remark fails as stated; soften "no other citation" and the calibration
   sentence; p. 168 Kopp remark points the same way.
2. The corrected statement needs C = Ǎ⁻¹ exactly; the book's algorithm uses C ≈ Ǎ⁻¹ (p. 150), and the "quadratic
   approximation property when ‖CA − I‖ < 1/2" (p. 162) is asserted for general C: say the correction does not
   establish (23) for approximate inverses.
3. Corollary 4.4.7 is false as printed with a Lean counterexample and repaired by changing the statement: by the
   note's own criterion (Section 5 intro) it would count as an item. State the extra criterion for slips (misprinted
   symbol forced by the one-line proof) or count it; add that the intended form follows from Thms 4.3.5, 4.4.5.
4. Use in Theorem 5.5.1 (p. 204) is with C = I, where both readings agree: reword "in line with the intended
   reading".
5. Where the proof fails: also B^F b = ([−1/3, 4/3], [1/3, 5/3]) ≠ A^F b = (0, 1), so neither reading of 4.4.9 closes
   the chain.
6. Section-number clash: "Section 4.4" (book) vs the note's Section 4.4; write "the book's Section 4.4".
7. "Both facts" → "The last two facts".
8. 4.5.13 remark: 4.4.11 also needs strong regularity of B (diagonal midpoint, ⟨B⟩ = ⟨CA⟩ an M-matrix).
9. Version-2 remark appears three times; drop the date from the paragraph, maybe the abstract sentence.
