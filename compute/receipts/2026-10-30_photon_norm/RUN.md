# photon_norm -- 2026-10-30

## Proposal
- QUESTION: Tom ("take shots at the photon norm in lean with jitterbug"): split window positivity as photon-free positivity
  (`F = W − 2M₀M₀ᵀ ≥ 0` on `M₀(g) = 0`) plus the payment `c_req` (least `c` with `F + c·mmᵀ ⪰ 0`), photon norm `ν = c_req/2`.
- HYPOTHESIS: registered in proposal.md (commit 03bed53) before any computation.
- NODES: none (the Lean side is `work_swing/PhotonFree.lean`, saved to intake, see RESULTS).

## Environment
`sage -python` (Sage 10.9: numpy 2.4.4, scipy 1.17.1, float64). Script `compute/sage/photon_norm/photon_norm.py` (commit after 03bed53),
reusing `compute/sage/jitterbug/jb_core.py` (`window_basis`, `tau_grid`, `form_matrix(pole=False)`, `lam_general`, `kernel_epstein`, `prime_sum`).

## Commands (from the repository root)
    R=compute/receipts/2026-10-30_photon_norm
    sage -python compute/sage/photon_norm/photon_norm.py $R/data/photon_norm.json | tee $R/data/run.log

Wall clock 23:26:59 - 23:27:21 EDT (cap 30 min). No probe ran before the registered run.
Deviation from the proposal's wording: ζ is built with the jb_core harness (the ζ kernel `Re ψ(1/4 + iτ/2) − log π`, von Mangoldt
sum over `n < x`, J = 40 + 30a basis), not with photon_index.py's builder; the levels are `x = e^{2a}`, a ∈ {0.5476, 0.75, …, 2.0},
which are the registered x = 2.99 … 54.6. `lmin_W` (least eigenvalue of the full W) is printed as a cross-check, not scored.
Files: `data/photon_norm.json`, `data/run.log` (both committed).
