# Lead to-dos (2026-12-15)
- Library side of note review finding 15/8: LipschitzOptimization.lean module docstring + FINDINGS.md HT XI.1 entry:
  Sukharev's one-step optimal rule coincides from the third step on with the polygonal method started at x_1 = 0
  (not "Piyavskii's rule" as such); cite "Chapter 4, Subsection 4.2, pp. 172–173"; alpha_{i+1} definition p. 170.
  Also mention HT p. 613 "obviously" holds only up to ties. Do it on main after M18-D commits (avoid mixed git adds).
- Paper v1.3 is final at 4e87ff3 (local PDF built with fonts: 50 pages, clean, read §1, §4.8, §6.6). Tag paper-v1.3
  on the commit after pushing main (after M18-D review fixes), then paper/aixiv-new-version.sh from a checkout of the tag.
- From Gemini note review (finding 3): add "δ > 0" to FINDINGS.md NW 18.2 entry (sentence at x = (δ, 0)) and to the
  docstring of not_forall_l1Penalty_lt_of_reducedHessian in ConvexAnalysis/SQP.lean (~l. 1045, "At `x = δ e`").
- Note published aiXiv:2612.05112 (origin/main 042c8cb = note source). After M18-D fixes: rebase local main onto
  origin/main; README (notes list with aiXiv ID, like 80aeca5) + FINDINGS.md link the note; delete branch
  corrections-note + worktree .claude/worktrees/agent-a1ecc2bf7db3253ef (+ branch worktree-agent-a1ecc2bf7db3253ef);
  check `aixiv show 2612.05112` check status.
- DONE 2026-12-15: paper-v1.3 tagged (0fe716f), aiXiv:2611.03751 v6 (with --pdf local build: server compile failed,
  "No .tex file with \documentclass found" — documentclass is on line 82 after the long comment header; fix for
  v1.4: move the statistics comment block below \documentclass or always pass --pdf). Record fields updated via
  `aixiv edit` (comments/verification/ai-statement/ai-models; --new-version only updated comments).
- From the note's aiXiv check (listed, no changes required): FINDINGS.md classifies NW 17.3 under "false as stated"
  but the note calls it ambiguous -> make FINDINGS agree (e.g. say "ambiguous; false under one reading" and move or
  mark it); optional: sentence on bfgs_isLittleO_sub's summability hypothesis vs (6.52); formalize the HT I.1
  counterexample (concave on closed disk, 0 on open disk) -> small package or docking item.
- aiXiv check of the note v2 (2026-12-17, listed, no changes required). Notes: (1) "no Tenet in CI": wrong, Tenet
  runs in .github/workflows/docs.yml (the checker read only lean.yml); (2) website title: already "Ten" after
  800e53f; (3) optional for a v3: one sentence in Section 3.3 that the summability hypothesis of
  bfgs_isLittleO_sub is deliberately weaker than (6.52) and how the proof recovers summability.
- Note v3 published 2026-12-22 (aiXiv:2612.05112v3, library commit 2f88030). The optional sentence in Section 3.3 on
  the summability hypothesis of bfgs_isLittleO_sub is not in v3; keep it for a possible v4.
