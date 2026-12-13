# class_gauge_bridge — results (2026-12-13)

VERDICT: PARTIAL

Part (a), the checks of the Lean statements, holds: no refutation. Part (b), the reading of β*(2) as the deconfinement
crossover, is refuted.

| quantity | value |
|---|---|
| `Z(0)` against `π/2` (`classZ_zero`) | 1.570796326794897, equal to 15 digits |
| `decayRatio k 0`, `k = 1..5` (`decayRatio_zero`) | all `≤ 4e−18` |
| `max |r1 − I₂(2β)/I₁(2β)|`, 18 couplings in `[0, 30]` | 6.7e−16; quadrature `N → 2N` change ≤ 2.2e−16 |
| `r1` increasing on the grid (`r1_strictMono`) | yes |
| Lean bounds `max(0, 1 − 1/β) ≤ r1 ≤ min(1, 2β/3)` (`one_sub_inv_lt_r1`, `r1_le`) | every grid point inside; `β(1 − r1)` rises from 0 to 0.7468 at `β = 30` (classically → 3/4) |

`β*(q)`, the coupling with `r1(β*) = sech(½ log q) = 2√q/(q + 1)`, by bisection to 1e−12, every value inside the Lean
bounds `3 sech η/2 ≤ β* < 1/(1 − sech η)` (`couplingStar_bounds`) and decreasing in `q`:

| q | sech η | β*(q) | plaquette β_W = 2β* | 4D link, aligned staples β_W = β*/3 |
|---|---|---|---|---|
| 2 | 0.9428090416 | 12.98256951 | 25.965139 | 4.327523 |
| 3 | 0.8660254038 | 5.45638135 | 10.912763 | 1.818794 |
| 5 | 0.7453559925 | 2.78013892 | 5.560278 | 0.926713 |
| 7 | 0.6614378278 | 2.02329226 | 4.046585 | 0.674431 |
| 11 | 0.5527707984 | 1.43271289 | 2.865426 | 0.477571 |
| 2¹¹ (Δ) | 0.0441726052 | 0.08846036 | 0.176921 | 0.029487 |
| 2¹⁴ | 0.0156240464 | 0.03125318 | 0.062506 | 0.010418 |

Against the SU(2) crossover `β_W ≈ 2.30` at time extent 4 (the value given in the brief; it was not found in rh-lean's own
record): `β*(2)` is `+1029 %` off in the plaquette normalisation and `+88 %` off for a 4D link with all six staples aligned,
the largest effective coupling a link can see at a given `β_W`. Refuted (b). At `β_W = 2.30` the one-link coupling is at
most `β' = 6.90`, where `r1 = 0.893432 < sech(½ log 2) = 0.942809`: at the crossover every link is below `β*(2)`, so the
extremal Ramanujan step at `q = 2` (`λ = 2√2`) decays more slowly than the one-link gauge step (`gauge_faster_below`), and
the gauge step has not yet become slower than every Ramanujan step at `q = 2`.

Post hoc (not in the proposal): the `q` whose `β*(q)` sits at `β_W = 2.30` is `q = 15.35` in the plaquette normalisation and
`q = 2.63` for aligned 4D staples; neither is a prime power, and the 4D figure is an upper end (real staples are not aligned).

Read: the bridge is a one-parameter family of matchings, `q ↦ β*(q)`, monotone and computable, and the Lean pins its
existence, uniqueness and bounds. It does not put deconfinement at a Ramanujan prime. The physical one-link coupling in 4D
depends on the staple norm `κ ∈ [0, 6]`, a dynamical quantity this run does not compute.
