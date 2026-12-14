# code_descent — results (2026-12-14)

VERDICT: positive

Every check inside the Lean range agrees with Sage (no stop), and every extension beyond it continues the pattern (no
refutation). 125 checks, all `ok`.

| check | range | result |
|---|---|---|
| `RM(r, m)`: dimension `∑_{i≤r} C(m, i)` (also Sage's `ReedMullerCode`), dual `= RM(m − r − 1, m)`, self-dual iff `m = 2r + 1`, `index² = 2ⁿ` iff `m = 2r + 1` | `m ≤ 7`, all `r` | all agree |
| minimum distance `2^{m−r}` | dimension `≤ 22` (computed); larger codes not computed | all computed ones agree |
| middle code doubly even | `RM(1,3)`, `RM(2,5)` all words; `RM(3,7)` 200000 random words | yes |
| `Λ_m` minimal `y · y` and count | `m = 0..4` | `(1, 2), (1, 4), (2, 24), (4, 240), (4, 32)` |
| determinant `[ℤⁿ : Λ]²/2ⁿ` | `m = 0..4` | `1/2, 1/4, 1/4, 1, 64` |
| odd dot product in `Λ_m` (spot check on 200 short vectors) | `m = 0..4` | present for `m ≤ 2`, absent for `m = 3, 4` |
| the 24 vectors of `ℤ⁴` with `y · y = 2` | — | all of shape `(±1, ±1, 0, 0)`, even sum |
| `W(RM(1, m)) = x^{2^m} + (2^{m+1} − 2)(xy)^{2^{m−1}} + y^{2^m}` | `m = 1..7` (`m = 0`: `x + y`) | all agree |
| Hamming weight-4 words: 3-(8,4,1), not a 4-design | — | yes |
| Lean's Golay code: weight distribution `1, 759, 2576, 759, 1` = Sage's extended Golay; octads 5-(24,8,1), not a 6-design | — | yes |
| pair harmonic: harmonic, `f̃ = f`, sum | Hamming degree 4; Golay degree 6 (all 42504 5-sets) | yes; `8`; `6` |
| random harmonics vanish on the design | Hamming degree 1–3 (20 each), Golay degree 1–5 (5 each) | all `0` |
| `W₈ → E₄`, `φ₂₄ → 16Δ`, `W_Golay → E₄³ − 672Δ` | `q⁰..q¹¹` (Lean range); `q¹²..q⁴⁰` | all agree |
| only powers of `q = s⁴` | to `s^{160}` | yes |
| Golay image `1 + 48q + 195408q² + 16785216q³ + …`, `48 = 720 − 672` | — | yes |
| `τ(p)² ≤ 4p¹¹` | `p = 2, 3, 5, 7, 11`; all primes `< 200` | yes |

Angles `θ_p = arccos(τ(p)/(2p^{11/2}))`: `θ₂ = 1.839171`, `θ₃ = 1.266767`, `θ₅ = 1.217911`, `θ₇ = 1.760201`,
`θ₁₁ = 1.046694`.

Read: the finite checks are independent of the Lean's arithmetic (Sage's linear algebra, design test and modular forms),
but the RM codes are built here the same way as in the Lean (monomials on the bits), and Sage's `ReedMullerCode` is
compared on dimension only. The minimum distances of the larger codes (dimension above 22) were not computed; the Lean
proves `2^{m−r}` for all `r, m` (`RMc_minWeight`). Note from the run: `RM(0, 1)` is self-dual, the `r = 0` case of
`m = 2r + 1`; its Construction A is the odd `ℤ²`, so unimodularity switches on at `m = 1, 3, 5, 7` and evenness from
`m = 3` (as the Lean states).
