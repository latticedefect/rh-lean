# kerr_orbital_235 — proposal (registered 2026-11-15, before any computation)

Tom: "what if the RH and the 3 frequenscies is just M, Q , J into graviational waves", "try the oritbtial frequenesies from
the kerr but it will change based on dimension and their interaction". My reading, stated so it can be corrected: the three
frequencies are `log 2, log 3, log 5` (the comb's frequencies of the cell `{2, 3, 5}`; Tom 2026-10-31: "2,3,5 is one kerr"),
the Kerr frequencies are the three orbital ones (radial and vertical epicyclic, azimuthal) of an equatorial circular orbit,
and the dimension is the rung `D` of the record's ladder.

## What the record has (read 2026-11-15)
* Intake `RH.KerrComplexTime` (`plans_2026-11-07/kerr_complex_time/`): every fold rung `D` is the Kerr black hole `M = D/4`,
  `a = √(D−1)/2`, `r₋ = ½`, `r₊ = (D−1)/2`, so `a/M = 2√(D−1)/D` (extremal at `D = 2`); the photon rung is `D = 4`
  (`κ₋ = ½`); named rungs `8, 16, 24, 32` and the golden rung `D = (5+√5)/2`; Kerr–Newman breaks the `κ` law (the charge).
* Intake `RH.KerrModeMap`, `RH.KerrSuperradiance` (`plans_2026-11-08/kerr_superradiance/`): `ω(ρ) = −i(ρ − ½)`, the photon
  `ω = −i/2`, `Ω_H = 2/(D√(D−1))`.
* `2026-10-31_kerr_235` (NEG): the cell `{2, 3, 5}` is photon-free positive only where it is all of `ζ`'s primes.
* Hints register H100 (Kerr–Newman, extremal cells). Nothing on orbital frequencies, quasinormal modes or gravitational
  waves anywhere in the record.

## The question
Is `(log 2, log 3, log 5)` proportional to the three orbital frequencies `(Ω_r, Ω_θ, Ω_φ)` of an equatorial circular geodesic
of a ladder black hole, for some rung `D ≥ 2` and some radius outside the horizon; and if not, where is the mismatch least?

## Objects (fixed before the run)
* Kerr, `M = 1`, spin `a`, radius `x = r/M`, prograde (`a > 0`) and retrograde (`a < 0`):
  `(Ω_θ/Ω_φ)² = 1 − 4a x^{−3/2} + 3a² x^{−2}`, `(Ω_r/Ω_φ)² = 1 − 6/x + 8a x^{−3/2} − 3a² x^{−2}`, `Ω_φ = 1/(x^{3/2} + a)`.
  These are the standard epicyclic formulas, written from memory (no source opened): VERIFY; the controls test them.
* Ladder: `a(D) = 2√(D−1)/D`, `D` on a grid from 2 to 40 (step 0.01) and the named rungs `2, 4, 5, 8, 16, 24, 32, (5+√5)/2`.
* The six assignments of `(log 2, log 3, log 5)` to `(Ω_r, Ω_θ, Ω_φ)`; mismatch `δ` = the larger of the two relative errors
  of the frequency ratios to `Ω_φ`'s partner; for each `D`, sign of spin and assignment, `δ` minimised over
  `x > r₊/M = 2(D−1)/D` where both squared ratios are positive.
* The unconstrained solution: for each assignment, all real `(a, x)` solving the two ratio equations (`|a| ≤ 3`, `x ≤ 60`).

## Hypotheses and decision rules
* **H1 (a rung matches):** some `D ≥ 2` on the grid, radius outside the horizon and assignment has `δ ≤ 10⁻³`.
  Registered expectation: no. By hand, for `(Ω_r, Ω_θ, Ω_φ) ∝ (log 2, log 3, log 5)` the exact solution is near
  `a ≈ 1.04 M`, `r ≈ 2.5 M`, beyond the extremal bound, and at `a = M` the radial ratio is off by about 12%.
* **H2 (a quantised rung):** if H1 holds, the matching `D` is within 1% of an integer or of a named rung.
* VERDICT: POS if H1 and H2; MIXED if H1 without H2 (two free parameters against two numbers: a match at an unremarkable
  rung is expected and says nothing); NEG if no rung reaches `δ ≤ 10⁻³`.

## Controls
* **C1:** `a = 0`: `Ω_θ = Ω_φ` and `Ω_r` vanishes at `x = 6`.
* **C2:** the radius where `Ω_r = 0` (the innermost stable orbit) against the Bardeen–Press–Teukolsky closed form at
  `a = 0.5, 0.9, 0.999` prograde and `a = −0.5` retrograde: `10⁻⁹`.
* **C3:** the rung relations: `√(1 − a(D)²) = (D−2)/D` and `r₊/M = 2(D−1)/D` at the named rungs: `10⁻¹²`.

## Disclosure
The hand estimate above was made before this registration. Spacetime dimension (Myers–Perry) and non-equatorial or
eccentric orbits are not in this run; with three orbit parameters and the spin a match of two ratios is always possible,
so they would need a different question. Charge is not in the run.
