# widen_budget — 2026-11-01

## Proposal
- QUESTION: Tom ("go", the stitched RH's last hole `widen_core`): map the energy budget of one integer widening step n → n+1 of the photon-free Weil form on even windows (λ_min at both levels; the level-(n+1) ground state's split into archimedean, old primes and the activated m = n prime term; the archimedean gain against the L²-best level-n approximant and ρ_n; the photon resolvent R and 1 + 2R), n = 2 … 40, and test registered candidate inequalities that would imply `widen_core` (K2 projection monotonicity, K3 gap absorption) or describe it (K1 ρ_n ≤ c < 1, K4 resolvent half), with a comb × 1.01 control.
- HYPOTHESIS: registered in `proposal.md` (commit f5d4d196, 10:35 EST) before any computation: candidates K1–K4 with refuting outcomes, predictions E1–E4, control C, the convergence criterion and the verdict rule.
- NODES: RH_Stitch_riemannHypothesis_of_widen_core, RH_Stitch_TransferStep_widen_core_iff (context only; no statement edited)

## Environment
`sage -python` (SageMath 10.9, mpmath, gmpy backend), Darwin 25.5.0, 15 cores, 14 worker processes.
Script `compute/sage/widen_budget/widen_budget.py`: sha256 `734b7985…5099f1` for every run below (commit a5fd555a);
`0ba01622…6786d` at this commit (one change after the runs, in the report stage only: rows where n + 1 is not a prime power
have `E_lit = nan`, because the script takes log Λ(n+1) = log 0 for a term that is 0 by Λ = 0; the report now reads those
as 0. The nan matrix is removed before A₀ is formed, so no other quantity is affected, and `F(2) = 0` is asserted exactly
over ℚ for every pair in the polys stage).

## Method (as registered)
`parity_gap`'s exact w-space archimedean term on exact autocorrelation polynomials, plain Legendre basis, even sector only.
One change in representation, stated in the proposal: q_ij is stored as an exact Legendre series in s = v − 1 instead of
centred monomials (no cancellation at J = 80). Constrained minima by a Householder reduction of c⊥ in G-orthonormal
coordinates; Π_n from the exact cross Gram on [−a_n, a_n] (Gauss–Legendre, exact for these degrees).

## Disclosures (before the main run)
- Code check, J = 6, dps 30, N = 60, n = 2 only (scratch): it printed Δ_arch = −0.251 and ρ₂ = −0.59, i.e. K1's refutation
  at n = 2, before the main run. K1 was registered before this check; nothing in the proposal was changed after it.
- Validation, J = 40, dps 100, N = 200, n = 2, 3 (scratch): λ, μ₀, μ₁, R at x = 2, 3, 4 equal `parity_gap`'s
  `p4_legendre.jsonl` (J = 40, dps 100) in every printed digit (≥ 26).
- Smoke test of the report stage, J = 6/8, dps 30/40 (scratch).

## Commands (from the repository root; S = the session scratchpad)
    sage -python compute/sage/widen_budget/widen_budget.py polys 80 $S/wb_cache80.json            # 1100 s, data/polys80.log
    sage -python compute/sage/widen_budget/widen_budget.py run $S/wb_cache80.json compute/receipts/2026-11-01_widen_budget/data/widen_budget.jsonl 80,60 150 300 1
    sage -python compute/sage/widen_budget/widen_budget.py run $S/wb_cache80.json compute/receipts/2026-11-01_widen_budget/data/widen_budget.jsonl 80 100 300 1
    sage -python compute/sage/widen_budget/widen_budget.py run $S/wb_cache80.json compute/receipts/2026-11-01_widen_budget/data/control_comb101.jsonl 80,60 150 300 101/100
    sage -python compute/sage/widen_budget/widen_budget.py run $S/wb_cache80.json compute/receipts/2026-11-01_widen_budget/data/widen_budget.jsonl 40 150 300 1
    sage -python compute/sage/widen_budget/widen_budget.py run $S/wb_cache80.json compute/receipts/2026-11-01_widen_budget/data/quadcheck_N400.jsonl 80 150 400 1 2,3,5,10
    sage -python compute/sage/widen_budget/widen_budget.py report .../data/widen_budget.jsonl .../data/control_comb101.jsonl .../data/tables.md

## Files
- `proposal.md` (registered first), `RESULTS.md`, `log.txt` (every row as computed).
- `data/widen_budget.jsonl`: 156 rows, n = 2 … 40 × {J80 dps150, J60 dps150, J80 dps100, J40 dps150}, 30 digits per quantity.
- `data/control_comb101.jsonl`: 78 rows (comb × 1.01, J = 80/60, dps 150). `data/quadcheck_N400.jsonl`: 4 rows.
- `data/tables.md`: the report stage's output (verdict rule, every step, candidate tests, J trend, control).
- `data/polys80.log`. Not in git (47 MB, regenerable by the polys stage in 18 min): `wb_cache80.json` sha256
  `1606f386d6aae650dfa5d4cb03744f426ad0c870c63ce192a9fb7607d546bf4b`.

Wall clock: proposal 10:35; polys 10:39:24 – 10:57:44; runs 10:58:07 – 11:09:23 EST. Cap 2 h. J_hi = 80 as registered
(the polys stage finished inside the 40 min allowance).
