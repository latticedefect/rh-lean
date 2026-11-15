# kerr_ecc_111 — proposal (registered 2026-11-15, before any computation of its quantities)

Tom: "why cicruclasr vs ellitical? 111 direction.. also check out golden residue in reiann I think we defined phi
geometrically"; then, to my question what the 111 direction should fix for elliptical orbits: "The orbit's tilt".

## What this is
A map. The runs so far used circular orbits, which was my choice. An elliptical, tilted orbit of a four-dimensional
spinning black hole has the same three frequencies (radial, polar, azimuthal), and they depend on its eccentricity and its
tilt as well. On circular orbits in the equatorial plane the exact match of `log 2, log 3, log 5` needs spin `1.04025 M`,
4% above what a black hole allows. This run asks where the match lies once the orbit may be elliptical and tilted, with
the tilt at the [111] angle `arccos(1/√3) = 54.7356°` in particular: which spins, and do they include black holes (`a ≤ M`)?

## What the record has (read 2026-11-15)
* `2026-11-15_kerr_orbital_235`, `2026-11-15_mp_orbital_235`, `2026-11-15_mp_orbital_235_v2` (circular orbits; the last
  finished and written up before this registration). No run on elliptical or tilted orbits (`compute/INDEX.md` and the
  record searched for eccentric, elliptical, inclined, Carter, precession).
* [111] in the record: Tom, "the [111] is the line but the others sit on other spin axes in higher dimensions"
  (`LIVE_PROOF.md`, the three axes per rung); the (111) crystal of `ricci_flip`; here, by Tom's answer, the orbit's tilt.
* Golden: intake `RH.KerrComplexTime.golden_kerr` (spin `2M/√5`, horizons `M(1 ± 1/√5)`, `κ₋/κ₊ = φ²`); intake
  `RH.GoldenResidue.residue` (`2 log φ/√5 = 0.430409`), which is 0.062% from `log 2/log 5 = 0.430677`, one of the two
  ratios the match needs. The golden spin is among the named spins below.

## Objects (fixed before the run)
* Kerr, `M = 1`, spin `a > 0`. A bound geodesic with pericentre `p/(1+e)`, apocentre `p/(1−e)` and tilt `θ_inc`, the largest
  latitude it reaches (`z_m = sin θ_inc`); the other usual measure, `arccos(L/√(L² + Q))`, is reported beside it.
* Constants: with `R(r) = [E(r²+a²) − aL]² − Δ[r² + (L − aE)² + Q]`, `Θ = Q − cos²θ[a²(1−E²) + L²/sin²θ]` and
  `Q = z_m²[a²(1−E²) + L²/(1−z_m²)]`, `R = fE² − 2gEL − hL² − d` with `f = r⁴ + a²(r(r+2) + z_m²Δ)`, `g = 2ar`,
  `h = r(r−2) + z_m²Δ/(1−z_m²)`, `d = (r² + a²z_m²)Δ`; `R = 0` at both turning points is a quadratic in `E²`.
* Frequencies: Mino-time quadratures. `Λ_r = ∮ dr/√R`, `Λ_θ = ∮ dθ/√Θ`, `Γ = ⟨(r²+a²)P/Δ + aL⟩_r + ⟨−a²E sin²θ⟩_θ`
  (`P = E(r²+a²) − aL`), `Υ_φ = ⟨aP/Δ − aE⟩_r + ⟨L/sin²θ⟩_θ`; `Ω_r = 2π/(Λ_r Γ)`, `Ω_θ = 2π/(Λ_θ Γ)`, `Ω_φ = Υ_φ/Γ`.
  `R`, `Θ` and these formulas are the standard ones, written from memory; control K2 tests them against geodesics of the
  metric integrated directly, and K1 against the metric-derived frequencies of the earlier runs.
* Direction: read from the sign of `Ω_φ`; both signs of `L` are searched (close to a hole without a horizon an orbit can
  turn with the hole while `L < 0`).
* Match: `(Ω_r, Ω_θ, Ω_φ)` proportional to `log 2, log 3, log 5` in any of the six orders.
* Grids: tilts `0°, 5°, …, 85°` and the 111 angle; eccentricities `10⁻⁴, 0.05, …, 0.95` (at the 111 tilt `10⁻⁴, 0.01, …,
  0.95`); at each, every solution in spin `0.02 ≤ a ≤ 3` and size `0.3 ≤ p ≤ 40` (two equations, two unknowns). Named
  spins: the ladder's `a/M = 2√(D−1)/D` at `D = 2, 3, 4, 5, 8, 16, 24, 32` and the golden `2/√5`; at each, for every coarse
  eccentricity, every solution in size and tilt (`0° … 89°`).

## What is reported
* **The spin an orbit needs,** as a function of eccentricity and tilt, per order and direction: its range at the 111
  tilt, and its least value over all tilts and eccentricities.
* **Every match on a hole with a horizon** (`a ≤ M`), if any: spin, size, eccentricity, tilt, turning radii, `E, L, Q`.
* **At the named spins:** the tilt and size of every matching orbit, per eccentricity.

## What counts as a find (fixed now)
* **F1:** an exact match at the 111 tilt on a hole with a horizon.
* **F2:** an exact match at any tilt on a hole with a horizon.
* Reported beside them, with tolerance `10⁻³` and without weight in the verdict: at the 111 tilt, whether the spin needed
  by the circular orbit is a named spin; at each named spin, whether the tilt needed is the 111 angle.
* VERDICT: POS if F1; MIXED if F2 without F1, or if the 111 tilt has matches only without a horizon; NEG if there is no
  match at the 111 tilt and none on a hole with a horizon at any tilt; INCONCLUSIVE if a control fails. At a fixed
  eccentricity and tilt the two ratios fix spin and size, so the matches form surfaces; the information is which spins
  they reach.

## Controls (tolerances chosen after the smoke run below)
* **K1:** `e = 10⁻⁴`, tilt 0 against the metric-derived small-oscillation frequencies of `mp_orbital_235` at
  `(a/M, r/M) = (0.5, 8), (0.9, 4), (0.998, 2.5), (−0.5, 10)`: `10⁻⁶`; the Kerr metric of K2 equals that run's metric at
  `d = 4`: `10⁻¹²`.
* **K2:** geodesics of the metric integrated directly in Mino time (120 periods) for `(a, p, e, tilt, direction) =
  (0.9, 6, 0.4, 111, +)`, `(0.5, 10, 0.2, 30°, +)`, `(0.99, 9, 0.3, 111, −)`, `(1.05, 5, 0.25, 111, +)`: the three
  frequencies to `10⁻⁶`, the turning radii and latitude to `10⁻⁸`.
* **K3:** 256 against 1,024 quadrature nodes on every solution at the 111 tilt: `10⁻⁹`.
* **K4:** at tilt 0, `e = 10⁻⁴` the three circular solutions of the earlier runs are listed (`1.04025, 2.49627`;
  `1.12917, 0.88110`; `2.64655, 2.17247`).

## Choices that are mine
The tilt is the largest latitude reached; a test particle on a bound geodesic; four dimensions; the ranges above.

## Disclosure
The script was written and smoke-tested before this registration, on unregistered values only: the circular limit at
`(0.3, 7)`; direct integration of two orbits (`a = 0.7, p = 8, e = 0.3`, tilt 40°; `a = 0.6, p = 12, e = 0.5`, tilt 70°,
retrograde), agreeing to `10⁻¹⁰`; and the solver with the target `log 2, log 3, log 7`, where it lists the two circular
solutions the metric-derived run found. In that smoke run, for that other target, I saw that eccentricity moves the needed
spin by about one per cent near the circular solution. So my expectation, not computed for the registered target, is that
eccentricity alone will not bring the 4% down, and that the tilt decides.
