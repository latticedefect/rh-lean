# mp_orbital_235 — results (run and written up 2026-11-15)

VERDICT: INCONCLUSIVE by the registered rule: two of four controls failed. C1 failed on one of three earlier solutions, because of a guard in my script that wrongly excludes part of the grid; C4 failed on a reference radius that two computations here contradict, while its spin agrees with the published value to 40 digits. The finds below are those that do not depend on the failed parts; what does is marked.

Every number is in `data/results.json` and `data/posthoc.json`. Units `μ = 1`. Frequencies: `Ω` orbital, `ω_r` radial,
`ω_+`, `ω_−` the two oscillations toward a second rotation plane, `ω_α` the one toward the extra direction of even `d`.

## Finds
1. **Six dimensions is where the three frequencies sit on a real black hole.** One spin, orbit in the plane that does not
   spin (case B; the guard never acts here). Stable circular orbits exist on holes with a horizon from spin
   `1.628128853…` (Igata's critical spin, reproduced to 40 digits); the grid has them from its first spin above that,
   `1.637`, to its last, `30`. On them
   `log 2, log 3, log 5` are matched exactly eight times, each a stable orbit (every frequency real) outside a horizon:

   | `log 2, log 3, log 5` are | spin `a` | radius `r` | horizon `r₊` | `a/r₊` | `ω_r/Ω`, `ω_+/Ω`, `ω_−/Ω` |
   |---|---|---|---|---|---|
   | `ω_−, ω_+, Ω` | 1.874353 | 2.008453 | 0.27849 | 6.73 | 0.33446, 0.68261, 0.43068 |
   | `ω_+, ω_r, Ω` | 2.126303 | 1.396437 | 0.21886 | 9.72 | 0.68261, 0.43068, 0.08966 |
   | `ω_−, ω_r, Ω` | 3.363110 | 3.289324 | 0.08835 | 38.06 | 0.68261, 0.54851, 0.43068 |
   | `ω_−, ω_r, ω_+` | 1.798117 | 1.547152 | 0.30087 | 5.98 | 0.41769, 0.61191, 0.26353 |
   | `ω_−, ω_r, ω_+` | 1.931320 | 0.807224 | 0.26321 | 7.34 | 0.22415, 0.32837, 0.14142 |
   | `ω_r, ω_−, ω_+` | 1.932424 | 2.197689 | 0.26292 | 7.35 | 0.30073, 0.69828, 0.47665 |
   | `ω_−, ω_+, ω_r` | 2.006867 | 0.834323 | 0.24466 | 8.20 | 0.39868, 0.27214, 0.17170 |
   | `ω_−, ω_+, ω_r` | 2.748361 | 2.354458 | 0.13208 | 20.81 | 0.73511, 0.50179, 0.31659 |

   These are fast-spinning holes (spin 6 to 38 horizon radii), a kind that exists only from six dimensions up. Two of the
   eight are within 0.06% of one spin (`1.93132`, `1.93242`): nearly one hole carrying the three frequencies on two orbits
   (`r = 0.807` and `2.198`). Noted after the run; it may be chance.
2. **Only six.** In the same case there is no stable circular orbit at `d = 7 … 11` at any spin to 30; at `d = 5` there are
   stable orbits only for `a > 1`, where there is no horizon (12 exact matches there, spins `1.03 … 2.80`). At
   `d = 7, 8, 9, 10` the three frequencies `ω_−, ω_+, Ω` are matched exactly on holes with a horizon (spins `1.6049, 1.4953,
   1.4432, 1.4165`), on orbits that are unstable radially.
3. **Four dimensions, now from the metric.** The Kerr formulas the earlier run took from memory agree with the frequencies
   derived from the metric to `6·10⁻¹⁶`; the 4.5% at the extremal hole (`0.04542` at `r = 2.6965 M`) and the exact match at
   `a = 1.0402513 M`, `r = 2.4962673 M` are reproduced.
4. **Equal spins on every axis (the record's cells): a horizon and stable orbits exclude each other from five dimensions
   up**, in the part of the grid examined. Stable prograde orbits begin at the extremal spin, to the grid's resolution, at `d = 5, 6, 7`
   (first grid spin `0.5003, 0.700, 0.632` against `a_ext = 0.5000, 0.687, 0.620`; the grid step is 1.7%), above it at `d = 9, 11`
   (`0.763` against `0.687`; `0.982` against `0.731`), and nowhere up to `2 a_ext` at `d = 8, 10, 16, 24`. No retrograde
   orbit is stable in any `d ≥ 5`.
5. **At `d = 5` the extremal cell is exactly the edge.** At `a = a_ext` the radial frequency of every prograde circular
   orbit is zero (`|ω_r²/Ω²| ≤ 9·10⁻¹⁵` over the radii examined, `1.001 r_ext` to `100`); 1% below it is negative at every radius, 1% above positive at
   every radius (after the run; the guard removes nothing with a horizon at `d = 5`).
6. **The exact matches of the equal-spin family lie just above extremal**, as at `d = 4`. With `ω_p` the member of the
   pair that is not `Ω` (for equal spins the other member equals `Ω` exactly, to `10⁻¹³`):

   | `d` | `log 2, log 3, log 5` are | `a/a_ext` | radius |
   |---|---|---|---|
   | 4 | `ω_r, ω_⊥, Ω` | 1.04025 | 1.248134 (`2.49627 M`) |
   | 5 | `ω_r, ω_p, Ω` | 1.02834, 1.17109 | 0.588887, 1.829441 |
   | 5 | `ω_p, ω_r, Ω` | 1.08864, 1.25724 | 0.681647, 1.346530 |
   | 5 | `ω_p, Ω, ω_r` | 1.49026 | 0.598774 |
   | 6 | `ω_r, Ω, ω_α` | 1.57137 | 0.896965 |
   | 7 | `ω_p, ω_r, Ω` | 1.28498 | 0.970264 |
   | 9 | `ω_p, ω_r, Ω` | 1.28453 | 0.747406 |
   | 8, 10 | `ω_p, Ω, ω_α` (radially unstable) | 1.42968, 1.20125 | 1.021466, 0.855461 |

   None has a horizon. None found at `d = 11, 16, 24`. The order that nearly fits Kerr (radial slowest, orbital fastest)
   continues to `d = 5` only, at 2.8% above extremal against 4.0% at `d = 4`.
7. **The extremal cells themselves.** At `d = 4` the extremal hole has stable orbits and three real frequencies, 4.5% from
   the target. At every `d ≥ 5` examined the radial direction of the extremal cell is unstable (marginal at `d = 5`), so
   three real frequencies exist only without the radial one: none in odd `d` (two distinct frequencies, `Ω` and `ω_p`); in
   even `d` (`ω_p, Ω, ω_α`) the least mismatch is `0.314, 0.252, 0.179, 0.143, 0.145` at `d = 6, 8, 10, 16, 24`.
8. One spin with the orbit in the spinning plane (case A): no stable orbit at `d = 5 … 11` in the part examined; the radial
   direction is unstable at every point examined.

## Controls
* **C1 FAIL, a mistake in my script.** The closed forms agree (`6·10⁻¹⁶`), the extremal value and two of the three earlier
  solutions are reproduced; the third (`a = 1.12917 M`, `r = 0.88110 M`) is a solution (the metric's ratios equal the closed
  forms there to `10⁻¹⁵`, the orbit is timelike) and the script did not list it, because of the guard `∂g_φφ/∂r > 0`
  (`RUN.md`), which is `−0.76` there.
* **C2 PASS.** Ricci tensor over the squared connection at `d = 5, 6, 7`, unequal spins: `1·10⁻³⁰, 2·10⁻³⁰, 1·10⁻³⁰`; with
  the wrong power `7·10⁻², 1·10⁻², 4·10⁻³`.
* **C3 PASS.** Block formulas against the whole linearised flow: `9·10⁻¹⁶, 1·10⁻¹⁵, 1·10⁻¹⁵`. Geodesics integrated directly:
  `7·10⁻¹¹, 2·10⁻¹²` (`d = 4`); `3·10⁻¹¹, 1·10⁻¹², 2·10⁻¹²` (`d = 6`, radial and the pair).
* **C4 FAIL on the radius; the spin agrees to 40 digits.** Found `a* = 1.62812885324011`, Igata's (64) to `3·10⁻⁴²`. Found
  `r* = 1.41466536890629`, registered reference `1.26838`. An independent route after the run (`dL²/dr = d²L²/dr² = 0` for
  the axis orbits) gives the same `a*` and `r*`, with `r*³ = (5 + 2√10)/4` to `10⁻⁴¹`; the registered reference was
  `(5 + √10)/4`, as returned twice by a page reader for eq. (65). Either the reader or the equation as printed drops a 2;
  not settled, since I have not seen the PDF.

## Not established
* The guard leaves a hole: orbits at small radius and large spin in case A (`d ≥ 5`), and at small radius at the larger
  spins below extremal in case E (`d ≥ 6`), were not examined. Finds 4, 6 (as to completeness), 7 and 8 are subject to it; finds 1, 2, 3 and 5 are not.
* Two free numbers (spin, radius) against two ratios, over up to 24 orders: where stable orbits exist, matches somewhere
  are expected. What the map gives is where: one dimension and one kind of hole with a horizon.
* The label `D*` (the four-dimensional rung with the same `a/r₊`) is `1.00 … 1.03` for the eight six-dimensional matches:
  the fast-spin end of the ladder's formula, below its first rung. No spin among the eight was identified with a number
  of the record.

## What the run does not say
One spin or all equal only; circular orbits of a test particle in a rotation plane only; `d ≤ 11` (equal spins also 16,
24); spin to 30. Sources read through a page reader, not end to end. Nothing about RH.
