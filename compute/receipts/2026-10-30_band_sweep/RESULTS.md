# band_sweep — RESULTS

VERDICT: MIXED — the cheap certificate does not exist. P1 (calibration) POS: `(T, J) = (45, 45)` gives `λ_min = 2.487e−8`,
the thesis receipt's order (`lam_cert_block = 2.437e−8`). P2: not POS (no feasible setting with `J ≤ 25`, no tolerance
near `1e−6`), not NEG (`T = 35` is feasible): MIXED. Lowering the cutoff makes the `hM` pencil **indefinite**: `λ_min < 0`
for every `T ≤ 30` (`−9.9e−3` at 18, `−4.6e−4` at 25, `−1.2e−8` at 30); feasible only at `T = 35` (`J ≥ 32`, tolerance
`1.9e−10` per entry) and `T = 45` (`J ≥ 39`, tolerance `5.0e−10`). The obstruction is `λ_min` itself, not the tails:
`λ_min` is fixed by `J ≈ 10` (identical at `J = 10` and `45` to 4 digits for `T ≤ 35`) and is `≈ 10⁻⁸` at best, so any
certificate of the base at `x₀ = 2.99` needs ≈ 10 certified digits per entry, whatever `T` and `J`.

## Numbers
See tables.md. Closed forms (`M0_i = 2a·i_{2i}(a/2)`, `ĉ_i = 2a(−1)^i j_{2i}(aτ)`, `G_ii = 2a/(4i+1)`) agree with direct
quadrature to `< 3e−41`. Quadrature degree 80 against 40: `|Δλ_min| < 1e−16` (identical at float precision) for every `T`.

## Reading
* The band base at `x₀ = 2.99` is positive but barely: the smallest eigenvalue of the normalized pencil is `6e−9` (T = 35)
  to `2.5e−8` (T = 45). This is the size of the Weil form's margin on the head block near the top of the band, not an
  artefact of the basis (λ_min is basis-free and stable in J and in the quadrature).
* `hδ`, `hS` (proved, plan `dag/plans/2026-10-30_band_base.md`) hold with room at both feasible settings; the binding
  condition is `hM`.
* Not tested (post hoc question, not run): the margin as a function of the base `x₀` (a base below 2.99, e.g. just past
  the first prime, may have a larger `λ_min`; the width-induction ladder could start there).
