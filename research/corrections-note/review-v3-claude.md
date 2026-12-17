# Review of the corrections note, version 3 (commit 06fd8f5), by an independent Claude subagent, 2026-12-17

Intermediate notes. No mathematical error found; one misquotation of location only. Quotations checked against the
page images of Horst–Tuy pp. 353–355, 357 and 361–363; the counterexample, the gap diagnosis (a decrease needs
r >= 4), the corollary N <= (r-1)m, every step of the 8-step chain (rho = 1,2,2,3,3,4,4,5) and the transfer to the
conical Proposition VII.15 (h_i(u,1) = g_i(u)) redone by hand; Lean names and counts consistent.

1. "(21) holds for all i = 1, ..., s-1" is in the definition of the test index (p. 354), not in the proof of
   Proposition VII.11 (p. 355, which writes "for each i < s"); same in the Lean docstring and FINDINGS.md. Fixed in
   all three places.
2. Section 5 still says "the ten items". Fixed.
3. "The bound (r-1)m is attained" overclaims: Lean checks r = 3, m = 4. Now: for triangles and every m, Lean checks
   m = 4.
4. `exists_htPotential_lt` states the inequalities rho(M_nu) < rho(M), not the values 3 and 2. Fixed.
5. Theorem 4.2 should say that M' is nontrivial (the Lean hypothesis `hs'`). Fixed.
6. Appendix A said the sign constraints are not among the functions; the Lean docstring says they are. Now: they
   may be; the counterexample omits them and states u^j >= 0.
7. "Chapter VII" vs. "Sections VII.1–VII.3": unified to Chapter VII.
8. Page reference: proposition on p. 355, definitions on pp. 353–354. Fixed.
9. "Section VII.3.4 for an unbounded D" could suggest the bounded counterexample is out of scope. Now: the conical
   form covers bounded D as well; dropping g3, g4 makes D unbounded without changing signs.
Optional: the natural reading (each nontrivial child) is defensible; both readings are covered. No change.
