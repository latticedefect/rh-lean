# qi_six_budget — run

- QUESTION: with the binding far-cosine cap of `qi_six_magicW` raised (`Σ|e_j| ≤ E`, `E = 0.5 … 4`) and the tail start moved out (`T = 60 … 400`), is there a level-6 dual certificate for the `ℚ(i)` form with a positive normalised margin? (Tom: "Go to Z2 first", "Here")
- NODES: none edited. Context: the sealed `RH.QiCriterion.riemannHypothesis_of_pfLevelK_ge_four` (open input `PFLevelK n`, `n ≥ 6` once levels 4, 5 are in); intake `RH.QiLevelFive.MagicKW5`, `pfLevelK_five_of_magicW` (`plans_2026-11-12/qi_level_five/`)

## Proposal
`proposal.md`, committed in 8f050377 before any computation; script a6859ebd; LP-grid and worker change b042c434 (before the run);
import fix 7c6168a4 (run 1 failed pickling the imported module at the first table; nothing computed).

## Command (repository root)
    sage -python compute/sage/qi_six_budget/qi_six_budget.py
Run 2: 2026-11-16 12:42:26–13:04:26 EST (1319 s; tables on 8 workers, LPs on 4). Output: `log.txt`, `log_stdout.txt`, `data/rows.json`.

## Differences from the proposal
None in the objects or rules.
