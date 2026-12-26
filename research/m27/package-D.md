# M27-D. Semialgebraic functions of one variable

Needs package C; from the same project except for the choice theorem. Rules as for package A.
Files: `Semialgebraic/OneVariable.lean`, `Semialgebraic/Choice.lean`.

1. Semialgebraic subsets of the line are finite unions of points and intervals; a semialgebraic property holds either for all small
   `t > 0` or for none.
2. Monotonicity and continuity near `0+` of a semialgebraic function of one variable; limits; the growth bound
   `|h t| ^ N ≤ t` for `h t → 0`.
3. **Semialgebraic choice** without compactness of the fibres (new here; coordinate by coordinate, taking in each fibre an end point, a
   midpoint, or a point at distance 1 of an interval).
4. Witnesses.
