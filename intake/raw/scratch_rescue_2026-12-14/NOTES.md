# scratch_rescue: scratch-only results moved into the tree (2026-12-14)

Tom, 14 Dec 2026: "we do a ton of sstuff in scratch but I worried that its been left out".

All 910 scratch `.lean` files were triaged:
- the 840 under `intake/raw/scratch_2026-11-0{5,7,8}`;
- the 70 under the plans' own `scratch/` folders.

| verdict | files |
|---|---|
| covered (every theorem already in the tree or a plans file, or the same text) | 386 |
| thesis-derived (left out: Tom, "we don't trust the lean its older") | 4 |
| check files (no theorem not already covered) | 485 |
| UNIQUE | 35 |

**Moved: 11 modules, 57 theorems and 1 definition**, raw into `Vendor/Whole/<date>/Scratch<Folder>/` (`MOVED_scratch.tsv`).
- **Changes on the way in:** the imports were rewritten and a `-- MOVED from …` header was added.
- **Checks:** every module builds, every theorem is on the standard axioms (the `MOVED_axioms.out` beside each source), and the forbidden scan is clean.
- **Skipped:** 16 UNIQUE files were older versions, probes, throwaway attempts or check files (`SKIPPED_scratch.tsv`).

**Still stuck in scratch: 8 files with real results** (`UNMOVED_scratch_results.tsv`):
- **`work_kappa/KappaCandidates.lean`:** three `sorry` and a scratch import. The sorry-free `riemannHypothesis_of_kappaOne` and `riemannHypothesis_of_kappaXi` are stuck with it.
- **`levinson_reflection/scratch/PartD1.lean`:** a Part D draft that fails at `weilS_tendsto`.
- **`t2.lean`, `n4_one.lean`, `PlattFromGRH.lean`:** these need modules that exist only in intake (`RH.Plans.Hammer.WidenTwo*`, `Skeleton`, `RH.GRHWire`).
- **`ym_gap_newer/scratch/Tables.lean`:** needs `YmGapNewer.Level23`, which the plans move had not built.
- **`ef1.lean`:** clashes with EFBridge's private names.
- **`work_hodge/p1.lean`:** three helper lemmas the later tree version dropped.
