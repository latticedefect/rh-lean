# horizon_free_energy — results (2026-12-14)

VERDICT: positive

Every check holds (146 of 146, no stop). The hypothesis stands: the statements of `RH.HorizonFreeEnergy` hold on every
grid point and matrix tried, the thesis's table follows from the horizon equation to the printed digits, and the
size-15 determinant identity is exact on `B_2(167)`.

| check | Lean | result |
|---|---|---|
| `F' = ρ^(d−3)(1 − λρ + qρ²)`, on shell `F = freeEnergy/((d − 1)(d − 2))`, photon square, edge slope, `M − TS` (Sage symbolic) | `hasDerivAt_offShell`, `offShell_hecke`, `offShell_photon`, `hasDerivAt_offShell_edge`, `offShell_mass_sub_heat_entropy` | all simplify to 0 |
| the same on the grid (6 `d` incl. 2.5 and 7.3, 5 `ρ`, 4 `λ`) | same | max error 3.0e−36 |
| `F(1) = F'(1) = 0` at the photon | `offShell_photon_eq_zero_iff`, `hasDerivAt_offShell_photon_one` | ≤ 1.2e−41 |
| `F` monotone on the grid for `λ = 0.3` and `λ = 2√q`, not for `λ = 1.05·2√q` | `offShell_monotoneOn` | as expected at all 6 `d` |
| `AdS₅` Landau function and its square at `λ = 3` | `offShell_ads5`, `offShell_ads5_photon` | exact to 1e−30 |
| `u = ρ/(1 + qρ²)`, mode factor, `det(1 − uB) = (1 + qρ²)^(−n) det(1 − ρB + qρ²) = (1 + qρ²)^(−n) ρⁿ χ_B(λ)` | `inv_hecke`, `mode_factor`, `det_horizon_variable`, `det_pencil_eq_charpoly` | exact over QQ, `q = 2, 3, 3/2, 5`, `n = 3, 5` |
| product over eigenvalues, symmetric 4×4 | `det_pencil_eq_prod` | exact over AA |
| `B_2(167)`: size 15, row sums 3, `χ = (x − 3)(x² + x − 1)·(degree 12)`, `det(I − B/3) = 0` | `critical_hopping` | yes |
| thesis l.296 `det(I − uB) = det(I − tB + 2t²)/(1 + 2t²)^15` on `B_2(167)`, `t = 1/3, 2/7, 1/10` | `det_horizon_variable` at `q = 2` | exact |
| `(1 − t)(1 − 2t)` divides `det(I − tB + 2t²)` | `transfer_massless` | yes |
| Wilson mass zero exactly at `ρ = 1, 1/q`, positive exactly for `ρ < 1/q` or `ρ > 1`, equal to `(heat − heat_HP)/(2(d − 2))` | `wilsonMass_eq_zero_iff`, `wilsonMass_pos_iff`, `wilsonMass_heat` | exact, `q = 2, 3, 3/2`, 6 `ρ` each |
| `TᵀMT = qM`, `det M = q − λ²/4`; on the horizon `det M = −((qρ − 1/ρ)/2)²`, eigenvectors `(qρ, 1)`, `(1/ρ, 1)` | `transfer_form_invariant`, `det_transferForm`, `det_transferForm_hecke`, `transfer_eigen_horizon` | exact |
| `det M = 0` at `ρ = 1/√q` | `det_transferForm_hecke_eq_zero_iff` | ≤ 1e−30 at all 6 `d` |
| Kerr hole `(λ/4, √q/2)`: `hecke(1/β) = hecke(1/α) = λ`, `0 < β ≤ √q ≤ α`, `2π(T_L, T_R) = (cosh χ, sinh χ)` with `χ = η + log(1/β)`, small hole `−χ` | `large_small_holes`, `frob_order`, `twoPi_temps_horizon`, `large_hole_temps`, `exchange_rapidity` | max error 5.5e−39, 24 `(d, λ)` incl. the edge at every `d` |
| `coth η = d − 1`, photon `T_R/T_L = 1/(d − 1)` | `coth_rapidity_degree`, `photon_temp_ratio_dim` | at all 6 `d` |
| Myers–Perry: `(x + a²)(x + b²) − μx = x² − (μ − a² − b²)x + (ab)²`, discriminant `(μ − (a + b)²)(μ − (a − b)²)` | `mp5_eq_hecke`, `mp5_disc` | symbolic |
| real nonnegative roots ⟺ `μ ≥ (|a| + |b|)²`; positive root ⟺ same when `ab ≠ 0` | `mp5_real_horizons_iff`, `mp5_pos_root_iff` | 0 mismatches in 4000 |
| at extremality `Δ = (x − |a||b|)²` | `mp5_extremal` | exact |

The thesis's horizon-variable table (Ch 6 l.283–289), from `1 − xt + 2t² = 0`:

| mode | `x = 2πRT` | large `1/(2t)` | thesis | small `t` | thesis | `t/u − 1`, `u = 1/x` |
|---|---|---|---|---|---|---|
| photon | 3 | 1 | 1 | 0.5 | ½ | 0.5 |
| `α⁻¹` | 137.035999084 | 68.5107014 | 68.5107 | 0.00729812992 | 0.00729813 | 1.07e−4 |
| muon | 206.7682827085 | 103.3793048 | 103.3793 | 0.00483655796 | 0.00483656 | 4.68e−5 |
| tau | 3477.2282753237 | 1738.6138501 | 1738.6139 | 0.000287585423 | 0.00028759 | 1.65e−7 |
| electron anchor | 1 | none real | none real | `(1 ± i√7)/4`, modulus `1/√2`, `cos²θ = 1/8` | same | |

So the thesis's "the small black hole's radius in units of R is α to one part in 10⁴" is `t/u − 1 = 1.07e−4` at `α⁻¹`.

Not checked here: the thesis's statement that the 28 cuspidal horizons of `B_2(167)` lie on the circle `|t| = 1/√2`
(it is the Ramanujan bound for `B_2(167)`, not a statement of this module); the action `−Γ₀` of l.300–305.
