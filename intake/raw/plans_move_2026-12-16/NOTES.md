# plans_move 2026-12-16: the rest of our plan-folder intake

Tom, 16 Dec 2026: "why is the intake work not in the tree I asked you to move all that stuff in", then "yeah move
evreything into the tree all the good stuff is sitting in intake". This pass follows `../plans_move_2026-12-14/` under the
standing rule "jam it raw in the trees" (CLAUDE.md, "The loop").

## What had no tree copy

- **The list:** the rows of `scripts/intake_modules.tsv` whose source is under `intake/`, less those with a tree copy (a
  `Vendor/**/*.lean` whose first lines read `-- VENDORED from <source>@…` or `-- MOVED from <source>@…`). That leaves 83:
  - 40 under `thesis_final_2026-11-17`: thesis Lean, left out;
  - 15 under `plans_2026-11-02/sphere_packing_mathinc`: left out on purpose (the Leech port is separate);
  - 28 files, the job of this pass.
- **Also needed:** `Cover5` imports the 166 level-5 certificate chunks. 50 were copied into the tree on 2026-12-14; the
  other 116 were only in `plans_2026-11-12/qi_level_five/chunks/`. Chunks are not rows of `intake_modules.tsv`, so they are
  not among the 83.
- **Third-party Lean:** two files the 28 import, OpenAI's `YM/Analysis/Nonnegative.lean` and `YM/Hilbert/Kolmogorov.lean`,
  were read end to end and moved under Tom's second instruction.

## Moved: 132 modules, 228 theorems (`MOVED.tsv`)

| where | what |
|---|---|
| `Vendor/Whole/Nov12/QiLevelFive/` | the 116 remaining level-5 chunks and `Cover5` |
| `Vendor/Whole/Nov16/QiCriterion/QiLevelSix.lean` | the `ℚ(i)` door from level 6 |
| `Vendor/Whole/Nov07/AxiommathStacks/PositiveExponentialSums.lean` | AxiomMath's Stacks lemma (Deligne, Weil II, Lemme 1.5.2) |
| `Vendor/Whole/Nov11/YangmillsYm/` | OpenAI's `Nonnegative` and `Kolmogorov` (Apache-2.0; `LICENSE` and `NOTICE` stay in the intake copy) |
| `Vendor/Whole/Nov07/WeilDeligne/` | `RamanujanFromDeligne`, `RankinFromDeligne`, `RamanujanFromPointCount`, `ESWeilFromWeilKummer` |
| `Vendor/Whole/Nov10/WireWeil/`, `Vendor/Whole/Nov12/WeilEichlerStacks/` | `WireWeil`, `WireStacks` |
| `Vendor/Whole/Nov11/YmPositivity/`, `Vendor/Whole/Nov11/HurwitzWilson/` | `WeilKernel`, `HurwitzWilson` |
| `Vendor/Whole/Nov07/WeilPositivity/`, `Vendor/Whole/Nov01/ConnectLeeyang/`, `Vendor/Whole/Nov16/BlowupReader/` | `WeilStepEnd`, `XiHub`, `WardBase` |

- **How:**
  - `git mv`, so the intake copies are gone; a `-- MOVED from <source>@b7e95cc6c (whole file, raw).` line on top;
  - 303 import lines rewritten to tree names; a script checked the qi files line by line against their sources;
  - three name clashes fixed by nesting the namespace one level, and only that: `WeilStepEnd` → `WeilPos.StepEnd` (four
    names are `HasseElliptic`'s), `XiHub` → `RH.ConnectLeeYang.XiHub` (nine names are in `RealZeroDoor`, `NoGoXi` and the
    statement `Theorems/Thm_RH_ConnectLeeYang_affine_inverse.lean`), `WardBase` → `RH.BlowupReader.WardBase` (its
    `partialDet` is `PrimeFixedPoint`'s). Their `namespace`, `end` and `#print axioms` lines carry `-- MOVE:`; no line was
    deleted.
- **Checks:**
  - every module built as its own `lake build <module>` target, one at a time, with no other unbuilt module in its closure.
    111 tree modules that were not yet built (the `Vendor.P2M` algebraic-geometry chain under `WireWeil` and `WireStacks`,
    some `Solutions`) were built first the same way;
  - axioms: an `Axioms.lean` → `axioms.out` in each of the 12 source folders; all 228 theorems are on
    `[propext, Classical.choice, Quot.sound]` or a subset;
  - all 132 load together in one file with `HasseElliptic`, `RealZeroDoor`, `NoGoXi`, the `affine_inverse` statement,
    `PrimeFixedPoint`, `WardLine` and `GaussianLadder`;
  - the forbidden scan on the moved files is clean.
- **Filed:**
  - `scripts/intake_modules.tsv` rows take the tree names;
  - `dag/intake_graph.jsonl` reread for the 16 modules that carry theorems (the chunks stay off the map, as on 2026-12-14);
  - `dag/backlog.tsv` corrected in place;
  - `dag/STATE.md` corrected in place, with a 2026-12-16 row;
  - `scripts/viewer.py` maps `YM` to Hodge, Gram and Krein-Langer;
  - each source folder's `NOTES.md` says where its Lean went.

## Routes, from the map's door flags

| file | door that applies its results |
|---|---|
| `Cover5`, `QiLevelSix` | their own: `RH.QiCheck5.riemannHypothesis_of_pfLevelK_ge_six`, `RH.QiCriterion.riemannHypothesis_of_pfLevelK_ge_six` (open input `PFLevelK n`, `n ≥ 6`) |
| `WeilKernel` | its own six (`rh_iff_weilKernel`, `rh_of_brandt_realisations`, …); OpenAI's two modules feed it |
| `XiHub` | its own six (`riemannHypothesis_of_zeroFree_xi_limit`, `zeroFree_xi_limit_iff`, …) |
| `WardBase` | its own `riemannHypothesis_of_ward_convergence` |
| the Stacks lemma, the four `weil_deligne` files, `WireWeil`, `WireStacks` | no route: the chain ends at `RH.WeilCS.HodgeHyp` through `RH.EsTower.pencil_hodge_of_eichler`, and no door takes that |
| `HurwitzWilson`, `WeilStepEnd` | no route |

## Not moved: 69 files (`BLOCKED.tsv`, one row each)

- **Blocked:**
  - 8 have `sorry`: `connes_consani/Open`, `doors/door1..4`, `doors/ghost/Ghost`, `hammer/WidenCoreHammer`,
    `closed_polynomial/ClosedPolynomial`. Each statement needed is named with its line.
  - 4 import one of those: `hodge_count/GhostHalf`, `FarGhost`, `CountLimit` (on `Door1`) and
    `closed_polynomial/ClosedCerts` (on `ClosedPolynomial`). Their own printed theorems use no `sorry`.
  - 2 sit on thesis modules: `weil_criterion_k/WeilCriterionK`, `levinson_step/LevinsonEquiv`.
- **Left out on purpose:** the 40 `thesis_final_2026-11-17` files and the 15 SpherePacking files.

## Differences from 2026-12-14

- The 2026-12-14 pass left the intake copy of each of its 403 files in place, including 50 of the 166 chunks still in
  `qi_level_five/chunks/`. This pass used `git mv`.
- `doors/door2/Door2.lean` has 2 `sorry`s; the 2026-12-14 `SKIPPED.tsv` gave no reason for it.
