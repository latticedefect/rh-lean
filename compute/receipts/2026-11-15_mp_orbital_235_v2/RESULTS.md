# mp_orbital_235_v2 — results (run and written up 2026-11-15)

VERDICT: MIXED by the registered rule: exact matches of `log 2, log 3, log 5` exist on black holes with a horizon in more than four dimensions (eight of them on stable orbits, all in six dimensions), and no extremal equal-spin cell comes within `10⁻³`. All five controls pass.

Every number is in `data/results.json` and `data/posthoc.json`. Units `μ = 1`. Frequencies: `Ω` orbital, `ω_r` radial,
`ω_+`, `ω_−` the pair toward a second rotation plane, `ω_α` toward the extra direction of even `d`; for equal spins one
member of the pair equals `Ω` (to `3·10⁻¹⁰` here) and `ω_p` is the other.

## Finds
1. **Six dimensions, one spin, orbit in the plane that does not spin: the eight exact matches stand.** The same eight as in
   the first run (table in `../2026-11-15_mp_orbital_235/RESULTS.md`), each a stable orbit outside a horizon, spins
   `1.798 … 3.363`; stable orbits from the critical spin `1.6281…` to the last spin tried, `30`. No such stable orbit at
   `d = 5` (only without a horizon) or `d = 7 … 11`.
2. **The extremal equal-spin cells of even dimension have stable orbits, in a band that starts at the horizon** (the first
   run could not see them: its guard cut exactly this region). The band reaches `1.71, 1.36, 1.27, 1.19, 1.16` horizon radii
   at `d = 6, 8, 10, 16, 24`. Odd dimensions have none: at `d = 5` the radial frequency is zero at every radius, at
   `d = 7, 9, 11` its square is negative at every radius and tends to zero at the horizon. On the spin grid no spin below extremal has a stable orbit (the
   nearest grid spin is `0.983 a_ext`), so the band opens at the extremal spin or within 1.7% below it; not resolved.
3. **The six-dimensional extremal cell comes within 0.59% of the three frequencies, on a stable orbit:** `ω_α, ω_p, Ω`
   proportional to `log 2, log 3, log 5` with mismatch `0.00587` at `r = 0.51532` (`1.2985` horizon radii). The match is
   exact, on a stable orbit, at `1.00105 a_ext` (`r = 0.5134`), where there is no horizon. Four dimensions gave 4.5% and
   `1.04025`. Chance (after the run): 3.5% of random targets come as close on a stable orbit of that cell (5.2% over all
   its orbits); for the 4.5% of four dimensions the rate is 30%.
4. **Each extremal cell, and the nearest exact match on a stable orbit above it:**

   | `d` | least mismatch at the extremal cell, stable orbit | nearest exact match, `a/a_ext` | its three frequencies |
   |---|---|---|---|
   | 4 | 0.0454 | 1.04025 | `ω_r, ω_⊥, Ω` |
   | 5 | none (radial frequency zero) | 1.02834 | `ω_r, ω_p, Ω` |
   | 6 | **0.00587** | **1.00105** | `ω_α, ω_p, Ω` |
   | 7 | none (no stable orbit) | 1.01005 | `ω_r, ω_p, Ω` |
   | 8 | 0.0771 | 1.00424 | `ω_r, ω_α, ω_p` |
   | 9 | none | 1.00527 | `ω_r, ω_p, Ω` |
   | 10 | 0.1295 | 1.00248 | `ω_r, ω_α, ω_p` |
   | 11 | none | 1.00324 | `ω_r, Ω, ω_p` |
   | 16 | 0.2147 (0.0098 on an unstable orbit) | 1.00358 | `ω_r, ω_p, ω_α` |
   | 24 | 0.2685 (0.1386 on an unstable orbit) | 1.00069 | `ω_r, ω_p, ω_α` |

   In every dimension from five up, stable orbits of equal-spin holes exist only at the extremal spin and in a narrow range
   above it, so an exact match on a stable orbit can only lie close to extremal. The closeness of the third column to 1 is
   forced by that; the order of the frequencies and the second column are what vary.
5. **Below extremal, with a horizon:** exact matches exist at `d = 8, 10, 16, 24` (`0.98672, 0.97659, 0.99389, 0.92049 a_ext`),
   and for one spin at `d = 7, 8, 9, 10` (`ω_−, ω_+, Ω`; spins `1.6049, 1.4953, 1.4432, 1.4165`); every one is on an orbit
   that is unstable radially.
6. **Four dimensions:** the three exact solutions are listed (the first run missed `a = 1.129166 M`, `r = 0.881098 M`); the
   4.5% (`0.04542` at `r = 2.6965 M`) stands.
7. One spin with the orbit in the spinning plane: no exact match at `d ≥ 5`. At `d = 6` the map counts 157 of 480,000 grid
   points as stable (spins above 6.65, at the horizon, not in one window) and 4 at `d = 7`: unresolved, possibly rounding.

## What the first run said that this one corrects
"A horizon and stable orbits exclude each other for equal spins" is false at the extremal cells of even dimension (find 2).
The equal-spin exact matches listed there (`1.028 a_ext` at `d = 5`, `1.285` at `d = 7, 9`) are still solutions; nearer ones
lay in the region it did not examine (find 4).

## Controls
* **C1 PASS:** Kerr closed forms `6·10⁻¹⁶`; `0.04542` at the extremal hole; all three earlier solutions listed.
* **C2 PASS:** Ricci tensor over the squared connection `1·10⁻³⁰, 2·10⁻³⁰, 1·10⁻³⁰` (`d = 5, 6, 7`); wrong power `7·10⁻², 1·10⁻², 4·10⁻³`.
* **C3 PASS:** block formulas `9·10⁻¹⁶, 1·10⁻¹⁵, 1·10⁻¹⁵`; integrated geodesics `7·10⁻¹¹, 2·10⁻¹², 3·10⁻¹¹, 1·10⁻¹², 2·10⁻¹²`.
* **C4 PASS:** critical spin against Igata's (64): `3·10⁻⁴²`; radius against `((5 + 2√10)/4)^{1/3}`: `1·10⁻⁴¹`.
* **C6 PASS:** at `a = 1.12917 M`, `r = 0.88110 M` (`∂g_φφ/∂r = −0.76`), integrated geodesic against the formulas: `4·10⁻¹¹, 4·10⁻¹²`.

## Not established
* Whether spins just below extremal have stable orbits (the grid's nearest is 1.7% below).
* Two free numbers against two ratios over up to 24 orders: matches somewhere are expected where stable orbits exist.
  The one overdetermined number here is find 3 (one free number, the radius): 0.59%, chance 3.5%.
* No spin among the matches has been identified with a number of the record.

## What the run does not say
One spin or all equal; circular orbits of a test particle in a rotation plane; `d ≤ 11` (equal spins also 16, 24).
Sources read through a page reader. Nothing about RH.
