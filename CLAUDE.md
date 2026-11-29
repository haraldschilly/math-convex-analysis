@AGENTS.md

On the machine mini01-werk, run `source ~/scratch/lean/env.sh` first; without it there is no `lean` or `lake`.

After you complete a step (a roadmap item or a coherent part of one), run an independent review subagent on it
before you start the next step. Brief it with the files, `DESIGN.md` and `ROADMAP.md`, not with your own conclusions.
Then deal with its findings: fix them, or record in `ROADMAP.md` why not. Rebuild, rerun the axiom check, commit.
