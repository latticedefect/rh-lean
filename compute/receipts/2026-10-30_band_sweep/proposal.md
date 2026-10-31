# band_sweep — proposal (registered 2026-10-30, before any computation)

Tom: "okay do it and get back" (the T-sweep for the band base's `hM`, after `hδ`, `hS` were proved on replan/band-base,
plan `dag/plans/2026-10-30_band_base.md`).

## Object
The thesis's band base (`BandKernel.stability_band_299`, `FiniteCertificate`, `MatrixBlock`, `RHClose.LegendreBlock`):
Weil positivity at every level `1 < y ≤ x₀ = 2.99` from `hM`, `hδ`, `hS` at a cutoff `T` and block size `J`.
`hM`: `lam·cᵀGc ≤ cᵀMc` for all `c ∈ ℝ^J`, with, in the even-Legendre basis `p_i(w) = P_{2i}(w/a)` on `[−a, a]`,
`a = log(x₀)/2`:
  `G_ik = δ_ik·2a/(4i+1)`, `M0_i = ∫ p_i cosh(w/2) = 2a·i_{2i}(a/2)`, `ĉ_i(τ) = ∫ p_i cos(τw) = 2a(−1)^i j_{2i}(aτ)`,
  `M_ik = 2·M0_i·M0_k + μ·G_ik + (1/π)∫₀^T ĉ_i ĉ_k (m(τ) − μ) dτ`,
  `m(τ) = archKernel τ − 2·Λ(2)·2^{−1/2}·cos(τ log 2)` (`⌊2.99⌋ = 2`), `μ = farFloor = archKernel T − √2·log 2`.
`hδ`/`hS` need `tailLoss ≤ μ` and `crossConst² ≤ lam·(μ − tailLoss)` (definitions as in the plan's §2).

## Registered method
mpmath at 60 digits (Sage's Python): `archKernel τ = Re ψ(1/4 + iτ/2) − log π`; spherical Bessel functions via
`mpmath.besselj(n + 1/2, ·)·√(π/2·)`; the τ-integral by Gauss–Legendre on `[0, T]` split into unit subintervals
(degree ≥ 40 each; doubled once to check stability, reported). `λ_min` = smallest eigenvalue of `G^{−1/2} M G^{−1/2}`.
Sweep `T ∈ {18, 20, 22, 25, 30, 35, 45}`; for each `T` and `J` from 4 to 45: `λ_min(T, J)` and
`lam_need(T, J) = crossConst²/(μ − tailLoss)` (with `mbar` from the computed `archKernel`); a setting is feasible iff
`μ > 0`, `tailLoss < μ`, and `λ_min > lam_need`. Report for each feasible `(T, J)`: `λ_min`, `lam_need`, the margin
`λ_min − lam_need`, and the entry tolerance `tol = margin/J` (a Gershgorin-type perturbation budget per normalized entry).
Calibration: `(45, 45)` must reproduce the thesis receipt's order (`lam_cert_block ≈ 2.437e−8`, `λ_min(M − lam·G) ≈
1.89e−10`).

## Registered predictions
P1 (calibration): `(45,45)` reproduces the receipt's order of `λ_min`. If not, the method is wrong; stop, report.
P2 (POS/NEG): POS = some feasible `(T, J)` with `J ≤ 25` and `tol ≥ 1e−6` (a certificate needing ≤ 6–7 digits per
entry); MIXED = feasible only with `J > 25` or `tol < 1e−6`; NEG = no feasible setting with `T < 45`.

## Time and rules
Cap 1 hour wall clock; no Lean edits; commit after every step on this branch; verdict line in RESULTS.md; §8 entry if NEG;
`scripts/receipts-index.py` regenerates `compute/INDEX.md`.
