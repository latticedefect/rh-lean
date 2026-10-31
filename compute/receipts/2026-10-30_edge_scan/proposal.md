# edge_scan — proposal (registered 2026-10-30, before any computation)

Tom: "why are we not solving RH". After ground_state, prime_weight, dh_window: does ζ's prime data sit at the edge of
positivity of the window form at every level, or only at 2.99?

## Method
The smooth-window form of `dh_window.py` for ζ (basis `(1 − u²)⁴P^{(8,8)}_{2j}(u)` on `[−a, a]`, pole term, `T = 300`,
float64, which stayed at the float floor for `a ≤ 2`), with all prime-power weights scaled by `λ`:
`W_λ = A + λ·B`, `A` = archimedean + pole, `B` = `−2 Σ_{n < e^{2a}} Λ(n) n^{−1/2} cos(τ log n)` part. Levels
`a ∈ {0.5476 (x = 2.99), 0.75, 1.0, 1.25, 1.5, 1.75, 2.0}` (`x = 2.99 … 55`, 1 to 16 prime powers), `J = 40 + 30a`.
For each: `λ_min(λ)` on `λ ∈ [0, 2]` (grid 0.001), the positivity set around `λ = 1`, its edges `λ₋ < 1 < λ₊` by
bisection (to 1e−9) where `λ_min` changes sign above the floor `−1e−10`, the distance `λ₊ − 1`, and `dλ_min/dλ` at 1.

## Registered predictions
P1 (POS): at every level `λ = 1` lies within `1e−3` of an edge of its positivity interval (ζ sits at the edge
everywhere). NEG: at some level `λ = 1` is more than `0.05` from both edges (interior: the edge at 2.99 was special).
MIXED otherwise. Reported, not scored: how the interval width and `λ_min(1)` move with the level.
Cap 30 min; verdict in RESULTS.md; §8 entry if NEG.
