# kernel_block_entries — run

## Proposal
- QUESTION: does the level-3 block, rebuilt from exact moments of a piecewise-polynomial minorant `ℓ ≤ m − μ` (sealed series only) in
  the scaled Legendre basis, (1) have a minorant defect in `[0, 10⁻¹¹]` on the grid, (2) reproduce the receipt's `λ_min` within the
  window, (3) admit a rounded `LDLᵀ` + Gershgorin certificate?
- HYPOTHESIS: registered in `proposal.md` (commit a1cae47c) before any computation: all three yes, `λ_min(B̂) ≈ 8.6·10⁻¹¹`.
- NODES: RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff (context only; no statement edited)

## Environment
SageMath 10.9 `sage -python` (Python 3.14.3), mpmath 1.4.1 at 160 digits (eigenvalues at 60). Repository commit at the run: a1cae47c.
Script `compute/sage/kernel_block/entries.py`.

## Command (repository root)
    sage -python compute/sage/kernel_block/entries.py compute/receipts/2026-11-08_kernel_block_entries/data     # 16 s

## Files
`data/entries.json` (every reported number), `data/stdout.txt`, `data/run.log`. Wall clock (EST): 18:00:33 – 18:00:49.
