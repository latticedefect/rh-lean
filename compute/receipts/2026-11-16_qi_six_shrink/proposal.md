# qi_six_shrink — proposal (registered 2026-11-16, before any computation)

Tom: "Shrink certificate". `2026-11-16_qi_six_budget` (POSITIVE) found level-6 certificates for the `ℚ(i)` form, normalised margin up
to `0.078`, sparsest `Σ|d| = 14,219`; level 5's Lean-checked certificate had `Σ|d| = 677` and 664 pieces. Goal: a certificate small
enough for the exact rational checker and `decide +kernel` on pieces.

## Earlier runs (read 2026-11-16)
`2026-11-12_qi_six_magicW` (inconclusive; cap `Σ|e| ≤ 0.25` binding), `2026-11-16_qi_six_budget` (positive; sparse pass minimised
`Σ|d| + Σ|e|`), `2026-11-12_qi_five_magicW` (level 5, 664 pieces on `[0, 25]`).

## Objects
* Kernel, photon, tables, controls, LP grid (`0.005` on `[0, 60]`, `0.02` beyond), fine grid `0.0005`, tail bound: as
  `compute/sage/qi_six_budget/qi_six_budget.py` (imported).
* Certificate `F = w(K₆ + cΠ + Σ e_j cos(τ s_j)) + Σ d_j cos(τ s_j)`, `w = (τ² + ¼)²`, `s_j = log 6 + δ j`, `|d_j| ≤ 1000`,
  `|c| ≤ 20`, `Σ|e_j| ≤ E`.
* Shrink LP: minimise `Σ_j s_j² (|d_j| + κ|e_j|)` subject to `F/w ≥ m_t` on the LP grid of `[0, T]`.
  Grid: `(E, T) ∈ {(1.5, 120), (2.5, 200), (4, 400)}`; `J ∈ {80, 160, 320}`; `δ ∈ {0.025, 0.05}`; `m_t ∈ {0.005, 0.01, 0.02}`;
  `κ ∈ {(T/π)², 0.1 (T/π)²}`: 108 LPs.
* Cost estimate (reported, written before the run): second-order piece count
  `N₂ = ∫₀^T √(B(τ)/(2 G(τ))) dτ / 2` on the fine grid, `G = F/w` (the fine-grid normalised function), `B = Σ|d_j| s_j²/w + Σ|e_j| s_j²
  + |∂²(K₆ + cΠ)|` (finite differences of the fine table); a piece of half-width `h` passes when `½ B h² ≤ G`. Third-order `N₃` the
  same with `B₃ = Σ|d_j| s_j³/w + Σ|e_j| s_j³ + |∂³(K₆ + cΠ)|` and `B₃ h³/6 ≤ G`. Level 5's certificate, through the same formula,
  is the scale (computed in the run as control C_scale).

## Hypotheses and decision rules
* **H (Lean-sized):** some certificate with fine-grid minimum `> 0` on `[0, T]`, tail `> 0`, and `N₂ ≤ 5000`. POS if H and controls
  pass; NEG if no certificate has `N₂ ≤ 20000`; else INCONCLUSIVE. Also reported: the smallest `N₂`, `N₃`, `Σ|d|`.

## Controls
The budget run's controls on this run's tables; **C_scale**: `N₂` of level 5's certificate (`intake/raw/plans_2026-11-12/qi_level_five/
certificate.json`, its kernel `K₅`, photon `Π_{log 5}`, range `[0, 25]`) within a factor 3 of its 664 pieces, else the estimate is
not trusted and the verdict is INCONCLUSIVE.
