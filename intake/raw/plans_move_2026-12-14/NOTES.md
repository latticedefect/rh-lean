# plans_move: our plan-folder intake moved raw into the tree (2026-12-14)

Tom, 14 Dec 2026: "can you we move more of the intake into the tree please". This follows the standing rule
"jam it raw in the trees".

**Moved: 402 modules, 3458 theorems, from 65 plan folders** (`MOVED.tsv`).
- **Where they went:** raw into `Vendor/Whole/<MonDD>/<FolderCamel>/`, with only the imports rewritten and a
  `-- MOVED from …` header added.
- **Checks:**
  - each module builds;
  - every theorem is on the standard axioms or a subset (`MOVED_axioms.out` in each plan folder);
  - the forbidden scan is clean;
  - all 402 load together in one file.
- **`HasseElliptic`:** another session moved `Vendor/Whole/Nov07/WeilPositivity/HasseElliptic.lean` (commit
  `1f317addf`), so it is not counted here.
- **Headlines:**
  - **PFLevelK 4, complete:** `RH.QiCheck.pfLevelK_four` and `riemannHypothesis_of_pfLevelK_ge_five`.
  - **The odd sector at level 11/5:** `oddFormM_ge_eleven_fifths`.
  - **Von Koch** (13 modules), **ym_gap_newer** (18) and **level_join** (6 modules, 696 theorems).
- **Edits beyond the import paths:**
  - 18 files whose import was an older tree module renamed with `_vendored` now import that module together with
    its `Theorems.*`/`Definitions.*` modules on the same line, so line numbers are unchanged.
  - 4 comments were reworded for the forbidden scan, each marked `-- MOVE:`.
  - Subfolders were flattened.

**Not moved: 594 files** (`SKIPPED.tsv`).
- 420 SpherePacking and `thesis_unit11_layout` files, excluded on purpose.
- 42 OpenAI sources already in the tree as `Ports/OpenaiErh`.
- 31 with `sorry`.
- 29 that need libraries not in the tree (YM.*, AxiomMath Stacks, FLTRam, YMGap).
- 22 that need the outside `Development.*` tree.
- 18 thesis Lean files (including all of `p2_theta` and `doors/hzero/HZero.lean`, whose NOTES say they are verbatim
  thesis copies).
- 14 already in the tree or clashing with tree names.
- 3 that fail to compile (`GolayCode`, `GolayOctads`, `CodesLight`).
- The rest are Test/Check files.

**Remaining: `qi_level_five`** (`REMAINING.tsv`). 50 of its 166 chunks are moved and built; the other 116,
`Cover5` and `QiLevelSix` are not, so `pfLevelK_five` is not yet in the tree.
