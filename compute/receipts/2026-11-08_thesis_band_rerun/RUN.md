# thesis_band_rerun — run

## Proposal
- QUESTION: does the thesis's arb band certificate (scripts 259 + 265, read end to end) reproduce at x₁ = 7/2, T = 70, J = 70, prec 200, N = 160, discharging all five hypotheses of the thesis Lean's headCertificate_of_finite on (1, 7/2] (level 3 included), with the thesis's N = 64 falsifier failing at x₁ = 2.99?
- HYPOTHESIS: registered in `proposal.md` (commit 26892280) before any computation: all five true at 7/2 with λ_cert equal to the thesis's to 6 significant digits; the control not certified.
- NODES: RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff (context only; no statement edited)

## Environment
SageMath version 10.9, Release Date: 2026-05-04; `sage -python` (Python 3.14.3). Repository commit at the run: 26892280. Scripts: `compute/sage/thesis_band/` (259 byte-identical to
`intake/raw/thesis_rh/sage/259_ball_certificate_multi.sage`; 265 identical to the intake copy except its receipt path, line marked PORT).

## Commands (working directory `compute/receipts/2026-11-08_thesis_band_rerun/data`)
    sage -python compute/sage/thesis_band/265_lean_hypotheses_certificate.sage 35 10 70 70 200 160 1    # 14.8 s
    sage -python compute/sage/thesis_band/265_lean_hypotheses_certificate.sage 299 100 45 45 200 64     # control, 3.1 s

## Files
`data/_out/265_lean_hypotheses_certificate.json` (both runs, every constant as an arb ball, and 259's report nested),
`data/_out/259_ball_certificate_multi.json`, the two stdout files, `data/run.log`.
Wall clock (EST): 12:32:33 – 12:33:04.
