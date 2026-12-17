# yangmills_ym (rh-lean notes)

The copied repository's own README is `README.md`.

## In the tree (2026-12-16)

The two submission modules our files import moved raw: `submissions/openai-20261028/submission/YM/Analysis/Nonnegative.lean` → `Vendor/Whole/Nov11/YangmillsYm/Nonnegative.lean` and `YM/Hilbert/Kolmogorov.lean` → `Vendor/Whole/Nov11/YangmillsYm/Kolmogorov.lean` (its one import rewritten to the first). The submission is Apache-2.0; its `LICENSE` and `NOTICE` stay in `submissions/openai-20261028/submission/`. Users, moved with them: `plans_2026-11-11/ym_positivity/WeilKernel.lean`, `plans_2026-11-11/hurwitz_wilson/HurwitzWilson.lean`. `plans_2026-11-11/ym_positivity/build_ym_cluster.sh` reads both from their old paths. Axioms: `Axioms.lean` → `axioms.out`. Record: `intake/raw/plans_move_2026-12-16/` (Tom: "yeah move evreything into the tree all the good stuff is sitting in intake").
