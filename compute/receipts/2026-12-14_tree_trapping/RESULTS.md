# tree_trapping — results (2026-12-14)

VERDICT: mixed (by the registered rule). Every bound-state, lower-band and Green-function clause holds, and no Lean
statement is contradicted (no stop). The below-threshold clause as written fails: it expected `top − 2√q` positive and
decreasing in n, but the truncated top eigenvalue sits just below the band edge and rises towards it. That is the sign
of my expectation, not a bound state: `|top − 2√q|` falls by a factor 4 per doubling of n (like 1/n²) in every
below-threshold row.

| quantity | value |
|---|---|
| closed forms at 50 digits, q = 1, 2, 3, 5, 7, 2.5, ξ = 0.01, 0.3, 1.7 (`threshold_eq`, `two_sinh_two_rapidity`, `rootGreen_zero`, `root_identity`, `root_value`, `energy_eq_exp`, `bound_state_energy`) | all within 4.3e−50 |
| residuals of `RootEq`, `BulkEq` (r < 60) and `jacobi_eqs` on the Lean bound state `(e^{−ξ}/√q)^r` | all within 4.3e−50 (143 closed-form and residual checks in all) |
| above threshold, top eigenvalue at n = 4000 against `E(V) = 2√q cosh(arsinh(V/2) − η)`, 30 rows (q = 1: V = 0.05..2; q = 2, 3, 5, 7: V/Vc = 1.05..3, the vacuum, the old note's 1.5/√q at q = 2) | max \|top − E\| 8.9e−16 |
| the vacuum `V = (q² − 1)/q` (`vacuum_energy`) | top = q + 1 to 9e−16 at q = 2, 3, 5, 7 (E = 3, 4, 6, 8) |
| below the band, bottom eigenvalue at −V against `bound_state_energy_below` (q = 2, 3, 5; V/Vc = 1.2, 2) | max 8.9e−16 |
| root value of the free resolvent `(E − J₀)⁻¹₀₀` at n = 4000 against `rootGreen = 1/(2 sinh(η + ξ))`, q = 2, 3, 5, 7, ξ = 1, 0.2, 0.05, 0.01 | max 2.2e−14 |
| Koster–Slater: top eigenvalue at `V = 1/G(E)` against E (`bound_state_iff_green`) | max 1.8e−15 |
| at or below threshold (V/Vc = 0.5, 0.9, 1.0; the old note's 1.5/√q at q = 3, 5, 7): `top − 2√q` at n = 1000, 2000, 4000 | negative, e.g. q = 2, V = Vc: −3.49e−6, −8.72e−7, −2.18e−7; largest \|·\| at n = 4000 is 1.6e−6 (q = 7) |

The thresholds `(q − 1)/√q`: 0 (q = 1), 0.707107 (q = 2), 1.154701 (q = 3), 1.788854 (q = 5), 2.267787 (q = 7). The old
note's `1/√q` is the threshold only at q = 2: at q = 3, 5, 7 the defect `V = 1.5/√q` (above `1/√q`, below the true
threshold) binds nothing (rows "old note 1.5/sqrt q" in log.txt). On the line (q = 1) every V > 0 binds, at
`E = √(V² + 4)` (`binds_at_one`). The Green function's root value tends to `√q/(q − 1)` at the band edge: 1.37296 at
ξ = 0.01 against 1.41421 at q = 2, 0.84900 against 0.86603 at q = 3.

Read: the radial theorem of `RH.TreeTrapping` is what the truncated tree does, to double precision, on both sides of the
band and at every q tested. Near threshold (V = 1.05 Vc, ξ ≈ 0.017 at q = 2) the bound state is already captured
exactly at n = 1000, because its tail falls like `e^{−ξr}` in the Jacobi form.
