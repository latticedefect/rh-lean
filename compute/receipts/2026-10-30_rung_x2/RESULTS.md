# rung_x2 — RESULTS

VERDICT: POS (by the registered rule, narrowly at 1.99) — the prime-free rung has a Lean-sized `hM`. At `x₀ = 1.99`:
feasible at `(T, J) = (20, 12)` with `λ_min = 1.005e−3` (≥ 1e−3), `lam_need = 1.19e−4`, entry tolerance `7.4e−5`
(≈ 4–5 digits per entry); `T ≤ 12` is indefinite there (`λ_min = −1.9e−4` at 12). At `x₀ = 1.8`: feasible from `T = 12`,
`J = 7` (`λ_min = 3.0e−3`, tolerance `3.8e−4`). At `x₀ = 1.5`: feasible at every `T ≥ 8` with `J = 4 … 7`, `λ_min =
0.04 – 0.08`, tolerance `≈ 1e−2` (≈ 2 digits per entry; 10 – 28 entries).

## Reading
* The margin shrinks fast toward the first prime: `λ_min ≈ 7e−2` (1.5), `7e−3` (1.8), `1e−3` (1.99) at `T = 20`, and
  `2.5e−8` at 2.99 (receipt 2026-10-30_band_sweep). A Lean `hM` is realistic at `x₀ ≈ 1.5` (two digits per entry),
  plausible at 1.99 (five digits), unrealistic at 2.99 (ten digits).
* λ_min is fixed by `J ≈ 6` and identical under quadrature doubling (degree 80 vs 40: `< 1e−16`).
* This is the unconditional low rung (no primes); it is not on a path to the leaf: past `x = 2` the comb enters and the
  width step is RH-strength (plan 2026-10-30_band_base, LIVE_PROOF §8 2026-10-30).
