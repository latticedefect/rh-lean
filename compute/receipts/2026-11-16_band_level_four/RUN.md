# band_level_four — run

## Proposal
- QUESTION: for `x₁ ∈ {15/4, 4, 9/2}` at `T = J = 70, prec 200, N = 160` (mp eigenvectors), and `x₁ = 4` at `T = J = 90, N = 200`:
  does 265 report all five hypotheses true, and what is `λ_cert`?
- HYPOTHESIS: registered in `proposal.md` (commit 52011dac5, 2026-11-16) before any computation: `x₁ = 4` certified at one of the
  two settings, with `0 < λ_cert` below 7/2's.
- NODES: RH_Stitch_TransferStep_widen_core_ge_three (context only; no statement edited)

## Environment
SageMath version 10.9, Release Date: 2026-05-04; `sage -python`. Repository commit at the run: dbedef23e. Script:
`compute/sage/thesis_band/265_lean_hypotheses_certificate.sage` (259 nested), as used for `2026-11-08_thesis_band_rerun`.

## Commands (working directory `compute/receipts/2026-11-16_band_level_four/data`)
    sage -python compute/sage/thesis_band/265_lean_hypotheses_certificate.sage 15 4 70 70 200 160 1   # 23.2 s
    sage -python compute/sage/thesis_band/265_lean_hypotheses_certificate.sage 4 1 70 70 200 160 1    #  6.3 s
    sage -python compute/sage/thesis_band/265_lean_hypotheses_certificate.sage 9 2 70 70 200 160 1    #  5.9 s
    sage -python compute/sage/thesis_band/265_lean_hypotheses_certificate.sage 4 1 90 90 200 200 1    #  5.9 s

## Files
`data/_out/265_lean_hypotheses_certificate.json` (all four runs, every constant as an arb ball), the four `x_*.stdout.txt`,
`data/run.log`. Wall clock (EST): 2026-11-18 18:35:10 – 18:35:51.
