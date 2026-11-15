# kerr_ecc_111 — results (run and written up 2026-11-15)

VERDICT: MIXED by the registered rule: at the [111] tilt the three frequencies are matched exactly on elliptical orbits, but only at spins above `M`, where there is no horizon; no bound orbit examined, at any tilt or eccentricity, matches on a four-dimensional black hole. All four controls pass.

Every number is in `data/results.json`. `M = 1`. "Natural order" is radial, polar, azimuthal proportional to
`log 2, log 3, log 5`, turning with the hole.

## Finds
1. **An ellipse lowers the spin the match needs; a tilt raises it.** Natural order:

   | orbit | circle | `e = 0.5` | `e = 0.95` |
   |---|---|---|---|
   | in the equatorial plane | 1.04025 | 1.03260 | **1.01763** |
   | at the [111] tilt, 54.74° | 1.22562 | 1.21087 | 1.18111 |

   For the circle, by tilt `0°, 15°, 30°, 45°, 54.74°, 60°, 75°, 85°`: `1.04025, 1.05132, 1.08712, 1.15593, 1.22562, 1.27449,
   1.47710, 1.69468`.
2. **The least spin found is `1.01763 M`:** the equatorial ellipse of eccentricity 0.95 (pericentre `1.662 M`, apocentre
   `64.8 M`). That is 1.8% above the limit of a black hole, against 4.0% for the circle. The needed spin is still falling
   at 0.95, by about `0.0018` per `0.05` of eccentricity; the run stops there.
3. **No match on a four-dimensional black hole:** none with `a ≤ M` at any tilt (`0° … 85°` and 54.74°), eccentricity
   (up to 0.95), order or direction; none at the named spins (the ladder's `D = 2, 3, 4, 5, 8, 16, 24, 32` and the golden
   `2/√5`) at any tilt up to 89°.
4. **At the [111] tilt:** the natural order runs from `1.2256` (circle, `r = 2.829 M`) down to `1.1811` (`e = 0.95`). A
   second family, very eccentric and very close (`e ≥ 0.90`, pericentre `0.26 … 0.28 M`, angular momentum negative while
   the orbit turns with the hole), sits at `1.0330 … 1.0346`. The other orders lie between `1.035` and `2.97`.
5. The second circular solution of four dimensions (`1.12917 M`, `r = 0.88110 M`) continues as ellipses down to `1.1178`.
6. After the run, not registered: the circular spin at the [111] tilt, `1.225621`, is 0.07% from `√(3/2) = 1.224745`, the
   reciprocal of the sine of that tilt. It is not exact, and I picked the comparison after seeing the number.

## Controls
* **K1 PASS:** the circle in the plane against the metric-derived frequencies of the earlier runs: `2·10⁻⁹`; the two
  metrics agree to `2·10⁻¹⁶`.
* **K2 PASS:** four elliptical, tilted geodesics integrated directly: the three frequencies to `5·10⁻¹⁰`, the turning
  radii and latitude to `6·10⁻¹⁰`. So the formulas written from memory describe the metric's geodesics.
* **K3 PASS:** 256 against 1,024 nodes on all 388 solutions at the [111] tilt: `2·10⁻¹⁵`.
* **K4 PASS:** the three circular solutions of the earlier runs are listed.

## Not established
* Eccentricities above 0.95 and tilts above 85° (89° at the named spins): the equatorial trend at 0.95 points to about
  `1.016` at eccentricity 1, which is my extrapolation, not a computed value.
* Orbits that are not bound (flybys, plunges), and charge.
* One listed gap: the circle at tilt 55° (`RUN.md`).

## Reading (mine)
In four dimensions the needed spin stays above the limit on every bound orbit tried. Ellipticity takes it about half of
the way down; the tilt, the [111] one included, takes it up. The places where the three frequencies sit on a hole with a
horizon are still the six-dimensional ones of `mp_orbital_235_v2`.

## What the run does not say
A test particle on a bound geodesic; four dimensions; the tilt taken as the largest latitude reached. Nothing about RH.
