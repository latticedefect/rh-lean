# intake/LOG.md — every processing step, in order

Each entry: date · files moved `raw/` → `processed/` (same relative path) · what they became (nodes, Def bundles,
ledger rows, branch@commit) · drift repairs · drops with reason.

- 2026-10-25 · nothing processed yet from these copies. The Möbius door (`thesis_rh/lean_rh_final/RHClose/MoebiusDoor.lean`,
  `RiemannHypothesis/{Zeros,Xi,XiConj}.lean`) was run through the pipeline on branch `infra/p2m-moebius-door` @ 0df3012
  **before** this intake existed, as the structure test; its 28 ledger rows are in `dag/transfer.yaml` on that branch. Those
  four files move to `processed/` when that branch merges.
