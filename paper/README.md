# paper/ — the write-up, with versions

- `current/` — the working draft (`main.tex` or `main.md`, `figures/`). Edited freely on `paper/` branches.
- `versions/<YYYY-MM-DD>_v<N>/` — frozen copies of `current/` at a milestone, never edited after; each has a
  `CHANGELOG.md` line saying what changed since the previous version. A git tag `paper/v<N>` marks the commit.
- The paper cites Lean by theorem name and the blueprint by label; every number cites a receipt in `compute/receipts/`.
