@AGENTS.md

On the machine mini01-werk, run `source ~/scratch/lean/env.sh` first; without it there is no `lean` or `lake`.

When a milestone is done, or a substantial part of one (several roadmap items, typically one or two new files), run an
independent review subagent on it before reporting it as done; not after every small step. Brief it with the files,
`DESIGN.md` and `ROADMAP.md`, not with your own conclusions, and ask first for statements, hypotheses, definitions and
API shape for later milestones; proof simplifications are secondary. Then deal with its findings: fix them, or record in
`ROADMAP.md` why not. Rebuild, rerun the axiom check, commit.

All files, comments and commit messages are in English.
