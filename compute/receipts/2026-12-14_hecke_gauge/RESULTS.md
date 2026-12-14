# hecke_gauge — results (2026-12-14)

VERDICT: positive

The hypothesis holds: on every cycle `C_n`, `n = 1..8`, with random non-diagonal `SU(2)` links, the Kazakov–Migdal
determinant and the extended Ihara determinant both equal `((1 − uⁿ)² letter(uⁿ, θ_H))²`, `θ_H` the class angle of the
holonomy. Every check of the Lean statements holds (no stop).

| quantity | value |
|---|---|
| `det(M − uA_U)` on `C_n`, `n = 1..8`, 192 cases (24 per `n`, `u = q^{−1/n}` for `q = 2, 3, 5, 7` and 20 random `u`), against `((1 − uⁿ)² letter(uⁿ, θ_H))²` | max relative error 8.5e−14 |
| `det(1 − uW_U)` on the same cases | max relative error 3.1e−15 |
| `C₁` and `C₂` torus determinants against the closed forms of `km_loop_det`, `km_two_det` (r = u, r = u²) | max 1.1e−15 |
| partial-sum identity `letter_mul_partialSum`, `N = 0..11`, 4 values of `r` (one negative) × 6 angles (`0`, `π/2`, `π` among them) | max 1.2e−40 |
| 600-term character sum against `(1 + r)/letter` (`hasSum_weight`) | max 4.6e−41 |
| normalised coefficients by quadrature against `q^{−k/2}/(k + 1)` (even), `0` (odd), `k = 0..12`, `q = 2, 3, 5, 7` (`normCoeff_eq`) | max 3.6e−43; the largest with `k ≥ 1` is `k = 2` at every `q` (`normCoeff_le_two`) |
| rates `max(κ, a²) = sech² η` and the decay rate (`rate_eq`, `decayRate_eq_log_cosh`, `decayRate_floor`), `q = 2, 3, 5, 7, 11, 13` | max 1.2e−41 |
| swing endpoints `q/(q + 1)`, `q(q + 1)/(q − 1)²`, ratio `coth² η = e^{4K}`, `tanh K = 1/q` (`hecke_weight_mem`, `hecke_swing`, `hecke_swing_exp`, `tanh_dualCoupling`) | max 9.2e−41 |
| Ihara–Bass factorisation, pole hopping `1/(q + 1)`, vacuum factor at the pole, cusp bound, rank-2 vacuum (200 random points) | max 1.2e−38, no cusp violation |

The 2D strip gap per plaquette (context, not the claim; the Wilson side by Bessel ratios at `β*(q)`, the class–gauge
coupling of `RH.ClassGaugeBridge`):

| q | β*(q) | Wilson c₂ | Wilson gap / L | Hecke c₂ = 1/(3q) | Hecke gap / L = log 3q |
|---|---|---|---|---|---|
| 2 | 12.9826 | 0.85476 | 0.15694 | 0.16667 | 1.79176 |
| 3 | 5.45638 | 0.68256 | 0.38190 | 0.11111 | 2.19722 |
| 5 | 2.78014 | 0.46380 | 0.76830 | 0.06667 | 2.70805 |
| 7 | 2.02329 | 0.34618 | 1.06081 | 0.04762 | 3.04452 |
| 11 | 1.43271 | 0.22836 | 1.47684 | 0.03030 | 3.49651 |
| 13 | 1.27974 | 0.19503 | 1.63462 | 0.02564 | 3.66356 |

The class-route decay rate `−½ log max(max(κ, a²), ½)`: `log cosh η` at `q = 2, 3, 5` (0.058892, 0.143841, 0.293893),
where `κ = 8/9, 3/4, 5/9 ≥ ½`; at `q = 7, 11, 13` (`κ < ½`) the floor binds and the rate is `½ log 2 = 0.346574`, below
`log cosh η` (0.413339, 0.592812, 0.663435).

Read: the general-cycle statement that the Lean proves only at `n = 1, 2` holds numerically at `n ≤ 8` with arbitrary
links: the determinant depends on the links only through the holonomy's class angle, and on `u` only through `r = uⁿ`, so
the one-letter law of fugacity `r` (the Hecke angle law at `r = 1/q`) is the Kazakov–Migdal integrand on every cycle at
`u = q^{−1/n}`. The Hecke weight's 2D gap per plaquette, `log 3q`, is 11.4 times Wilson's at `β*(2)` and 2.2 times at
`β*(13)`: at the coupling where the two agree at spin ½ on the class side, the Hecke plaquette is far more strongly
coupled in two dimensions.
