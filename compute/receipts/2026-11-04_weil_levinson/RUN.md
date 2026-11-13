# weil_levinson — run

- QUESTION: on the span of lag-δ translates of a cubic B-spline, where Weil's form (pole included) is a Toeplitz matrix and positivity is exactly "every Levinson reflection coefficient γ_k lies strictly between −1 and 1" (every prediction error E_k > 0): how far is ζ's form positive, and does the entropy rate log E_k fall before positivity is lost when the primes are changed (the comb × 1.01; primes {2, 3} only)? (Tom's entropy canary, hint H97)
- NODES: RH_Stitch_TransferStep_weilForm_succ_eq, RH_Stitch_B2_photonFree_le_two (context only; no statement edited)

## Proposal
Registered in `proposal.md` (commit c7b3d008, 2026-11-04 21:40 EST) before any computation. The script
`compute/sage/weil_levinson/weil_levinson.py` and its outputs (`levinson.json`, `run.log`) were first committed together in 08df6aaa
(2026-11-05, "as they stand (verdict not yet written)"), so the script's commit does not precede its run. The run was made between
those two commits; its date and wall clock were not recorded. Written up 2026-11-13 from the stored files; nothing was rerun.

## Environment
Not recorded at the run. At the write-up `sage -python` is Python 3.14.3, numpy 2.4.4, scipy 1.17.1 (macOS-26.5.1-arm64).

## Command (repository root; from the script's usage line)
    sage -python compute/sage/weil_levinson/weil_levinson.py compute/receipts/2026-11-04_weil_levinson

## Files
`levinson.json`: for δ = 0.05 (77 translates) and δ = 0.1 (37 translates), the levels `x_k = exp((k + 4)δ)` and, for each family
(Z, C1, C2, C3), the Toeplitz column `t`, the prediction errors `E` (stopped at the first `E_k ≤ 0`), the reflection coefficients `g`,
the entropy rate `e = log(E_k/T(0))`, `lmin` (numpy `eigvalsh`'s smallest eigenvalue of every leading block), the crossing `kstar`,
`xstar`, and `kcanary`; `V1`; `xP`. `run.log`: the script's printed lines.

## Differences from the proposal
* V2 (Levinson against `eigvalsh` and against log det) was not evaluated by the script; it stored `lmin` only. Both parts were
  evaluated at the write-up from the stored `t`, `E`, `lmin` (the sign part by comparing `E_0 … E_k > 0` with `lmin_k > 0` wherever
  `|lmin_k| > 10⁻¹² T(0)`; the log det part with numpy `slogdet` of the leading blocks built from `t`). Results in `RESULTS.md`.
* The fitted slopes of ζ's entropy rate in `RESULTS.md` were computed at the write-up from the stored `e` (least squares in
  `L = log x` on `2 ≤ x ≤ 7.39` and on `7.39 ≤ x ≤ 55`; the split point was chosen after seeing the data).
