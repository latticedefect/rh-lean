# band_level_four_t130 — run

## Proposal
- QUESTION: at `x₁ = 4, T = 130, J = 150, prec 200, N = 320` (mp eigenvectors), and at `x₁ = 15/4, T = 70, J = 76, prec 200,
  N = 160`: does 265 report all five hypotheses true, and what is `λ_cert`?
- HYPOTHESIS: registered in `proposal.md` (written at commit 1e939a59d, before this run; the quick test it repeats disclosed there):
  both runs all true, `λ_cert` at `x₁ = 4` equal to the quick test's `3.293805989311407e−13`.
- NODES: RH_Stitch_TransferStep_widen_core_ge_three (context only; no statement edited)

## Environment
SageMath version 10.9, Release Date: 2026-05-04; `sage -python`. Repository commit at the run: 1e939a59d. Script:
`compute/sage/thesis_band/265_lean_hypotheses_certificate.sage` (259 nested), unchanged.

## Commands (working directory `compute/receipts/2026-11-18_band_level_four_t130/data`)
    sage -python compute/sage/thesis_band/265_lean_hypotheses_certificate.sage 4 1 130 150 200 320 1   # 138.7 s
    sage -python compute/sage/thesis_band/265_lean_hypotheses_certificate.sage 15 4 70 76 200 160 1    #  20.4 s

## Files
`data/_out/265_lean_hypotheses_certificate.json` (both runs, every constant as an arb ball), the two `x_*.stdout.txt`,
`data/run.log`. Wall clock (EST): 2026-11-18 19:18:41 – 19:21:20.
