# intake/ — material copied in to be read and rebuilt

The inbox. Everything the live proof points at is copied here **as it is** (text only), to be read in full, and then
rebuilt into the workspace through the pipeline and the DAG. Nothing here is part of the build: `intake/` is not a Lean
library, nothing imports from it, the forbidden scan skips it, and no file here is edited.

## Layout
- `raw/<source>/` — byte-for-byte copies by source, mirroring the source's own folder layout. Read-only.
- `processed/<source>/` — a file moves here (same relative path) once every declaration it contributes has a
  `dag/transfer.yaml` row at `verified` or `dropped`. The move and the rows land in the same commit.
- `MANIFEST.md` — the log of every copy in: date, source path @ commit, destination, file count, what was excluded.
- `LOG.md` — the log of every processing step: date, files moved raw → processed, what they became (node ids, Def
  bundles, ledger rows, branch and commit), drift repairs, and anything dropped with the reason.

## Sources (see MANIFEST.md for commits and counts)
| folder | from | what |
|---|---|---|
| `raw/brandt_bridge` | new-physics `brandt_bridge/` | the Mathlib-only clean tree (Lean v4.34.1): 32 modules, `LIVE_PROOF.md` (the map), pin files |
| `raw/openai_bridge` | openai-math `lean/OAI/Bridge`, `lean/OAI/Thesis`, `lean/scripts`, top-level docs | the OpenAI-socketed Bridge (971 Lean files incl. generated chains), the ported thesis RHProof, the wiring report, the frozen `LIVE_PROOF.md` copy, `WHERE.md` |
| `raw/thesis_rh` | thesis_final `16_riemann_hypothesis/` | every Lean tree (`lean_rh_final` incl. RHClose, RiemannHypothesis, ClassicalRH, PNT+, SpherePacking; `lean_rh_v428`, `lean_clean`, `lean_flt_base`, `lean_2`), `proof.md`, the 2026-10-19 gap note, `notes/`, `review_checks_2026-10-19/`, `sage/` with text outputs |
| `raw/thesis_lean_framework` | thesis_final `lean/Framework`, `14_number_theory/rh_proof` | the Brandt framework Lean (MobiusFermion, CrossLevelAtkinLehner), the thesis RH proof project |
| `raw/thesis_other` | thesis_final chapters and notes the live proof cites or lists as never read (§7.7) | `04_substrate`, the Sage of chapters 05, 07, 11, 14, `13_engagements_open_conclusions`, `experiments/sage`, `notes/` (Turok correspondence, turok_send), `Refs/notes`, `review_checks_2026-10-18`, `scripts`, the top-level dated notes |
| `raw/research` | new-physics `research/bridge_2026-10/` | the eight 2026-10-24 cluster notes, the transcript register, the nine 2026-10-24 Sage runs, side sessions (HARD_LOOK, prolate_gate127, euler_half), scratchpads, `unasked_port` |

## Excluded from every copy
`.lake/` trees and `.olean`/`.ilean`; binary data (`.npz`, `.sobj`, `.pkl`, `.pyc`); images and PDFs; generated graphs
(`.svg`, `.dot`); any single file over 2 MB; `thesis_final/Refs/papers` and `16_riemann_hypothesis/external` (third-party
papers); the `research/bridge_2026-10/rh-lean_v0_2026-10-25` snapshot of this repository; OpenAI's trunk (`lean/OAI`
outside `Bridge/` and `Thesis/`), which is read in place as a dependency. Receipts' data files are cited by path and
commit (ARCHITECTURE, "Moving material in"), not copied.

## Rules
- A copy is recorded in `MANIFEST.md` in the same commit. A processing step is recorded in `LOG.md` in the same commit.
- Read in full before anything is rebuilt from it; the live proof's own §6 and §8 rules apply (negatives recorded the day
  they happen; read §8 before proposing a route).
- The inbox shrinks as `processed/` fills, visibly in git history.
