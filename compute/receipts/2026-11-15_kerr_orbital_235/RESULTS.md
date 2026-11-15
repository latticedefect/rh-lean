# kerr_orbital_235 — results (run and written up 2026-11-15)

VERDICT: NEG (no rung of the ladder has orbital frequencies proportional to `log 2, log 3, log 5` within `10⁻³`; the least mismatch is 4.5%, for the natural assignment on the extremal rung `D = 2`; the exact solution of the two ratio equations is at spin `a = 1.040 M`, radius `2.496 M`, four per cent beyond the extremal bound). Controls pass.

Every number is in `data/results.json`.

## Controls
* **C1 PASS:** at `a = 0` the vertical frequency equals the azimuthal one and the radial one vanishes at `r = 6M` (exact).
* **C2 PASS:** the radius where the radial frequency vanishes against the closed form of the innermost stable orbit at
  `a = 0.5, 0.9, 0.999` and `−0.5`: `2·10⁻¹⁴`.
* **C3 PASS:** `√(1 − a(D)²) = (D−2)/D` and `r₊/M = 2(D−1)/D` at the named rungs: `2·10⁻¹⁶`.

## The ladder
Least mismatch `δ` over the radius and the rungs `2 ≤ D ≤ 40`, per assignment and spin sign:

| `Ω_r, Ω_θ, Ω_φ` proportional to | prograde | retrograde |
|---|---|---|
| `log 2, log 3, log 5` | **0.0454** at `D = 2` (`a = M`), `r = 2.697 M` | 0.490 |
| `log 2, log 5, log 3` | 0.323 | 0.273 |
| `log 3, log 2, log 5` | 0.500 | 1.33 |
| `log 3, log 5, log 2` | 0.570 | 0.554 |
| `log 5, log 2, log 3` | 0.485 | 0.587 |
| `log 5, log 3, log 2` | 0.588 | 0.593 |

Only the natural order (radial slowest, azimuthal fastest, as in Kerr) comes near, and it is best at the end of the ladder:
the extremal rung `D = 2`, which is the rung the record ties to RH. There the best orbit is at `r = 2.697 M`, outside the
photon orbit and the innermost stable orbit (both at `r = M` for `a = M`), so it is a stable circular orbit. Along the ladder
the mismatch for that assignment grows away from `D = 2`: `0.045` at `D = 2`, and at the named rungs `D = (5+√5)/2, 4, 5, 8,
16, 24, 32` it is `0.140, 0.161, 0.205, 0.277, 0.346, 0.372, 0.387`.

## The exact solutions
The two ratio equations for the natural assignment have the solutions `a = 1.04025 M, r = 2.49627 M` and
`a = 1.12917 M, r = 0.88110 M`; for `log 2, log 5, log 3`, `a = 2.64655 M, r = 2.17247 M`; none for the other four. Every
solution has `a > M`: no Kerr black hole, on the ladder or off it, has these three frequencies in these ratios.

## Reading (mine)
* As asked, the answer is no, with a near-miss at a definite place: the three frequencies of the cell `{2, 3, 5}` are 4.5%
  from the orbital frequencies of the extremal black hole, and exactly those of a spin 4% above extremal.
* A spin above `M` is not a black hole in four dimensions. It is not excluded in six or more spacetime dimensions
  (Myers–Perry with one spin has no upper bound there), and the record has `myersPerry_at_most_one_horizon`. The orbital
  frequencies in those dimensions are different functions and are not in this run; I have no source for them in the record.
* Two free parameters (rung and radius) against two ratios: a match somewhere would have meant little (the proposal's MIXED
  rule). That the only solutions fall just outside the allowed range is the informative part, and it is one number: `1.04`.

## What the run does not say
Equatorial circular orbits only; no charge; four spacetime dimensions; the cell `{2, 3, 5}` only. The epicyclic formulas
are from memory, checked by C1 and C2 but not against an opened source. Nothing about RH.
