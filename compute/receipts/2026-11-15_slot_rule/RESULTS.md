# slot_rule — results (run and written up 2026-11-15)

VERDICT: MIXED by the registered rule: the primes fit exactly on stable orbits of extremal cells, `2, 3, 5` in six dimensions and `2, 3, 5, 7` in eight, but random number sets fit about as often (at least 26% and 40%), so existence does not single the primes out. All three controls pass. The run's own solver missed the six-dimensional solution; it was found after the run (`RUN.md`).

Every number is in `data/results.json` and `data/posthoc.json`. Units `μ = 1`; `r_e` is the horizon radius of the extremal cell.

## Finds
1. **Six dimensions (two planes and a half): `log 2, log 3, log 5` exactly, on a stable orbit of an extremal black hole.**
   The half carries `log 2`, the second plane `log 3`, the orbit's own plane `log 5`. Spins `0.697035` (orbit's plane) and
   `0.677763` (the other), ratio `0.97235`; `r_e = 0.396792`; the orbit at `1.29798 r_e`, turning with the hole. With equal
   spins the same cell was 0.59% off; a 2.8% difference between the two spins closes it. This is a black hole with a
   horizon (extremal), which the four-dimensional match was not. (Found after the run; residual `10⁻¹⁴`.)
2. **Eight dimensions (three planes and a half, Tom's 111 and 8): `log 2, log 3, log 5, log 7` exactly, in two ways,** each
   on a stable orbit of an extremal cell, the half on `log 2`:

   | orbit's plane carries | spin of the plane on `log 3` | on `log 5` | on `log 7` | `r_e` | orbit at |
   |---|---|---|---|---|---|
   | `log 7` | 1.147683 | 0.573543 | 0.648234 (orbit) | 0.317841 | `1.19199 r_e` |
   | `log 5` | 0.990602 | 0.783048 (orbit) | 0.557108 | 0.325792 | `1.21106 r_e` |

   A third solution with the half on `log 2` (orbit on `log 3`) is on an unstable orbit.
3. **Random numbers fit about as often.** With the two or three ratios drawn within ±50% of the primes' own, 262 of 1,000
   sets at `N = 6` and 80 of 200 at `N = 8` have a stable extremal solution in the same assignment, by a search that
   misses some. So that the primes fit is expected and carries little.
4. **The two comparisons fixed in advance both fail.**
   * Nesting: in units of `r_e` the plane on `log 3` has spin `1.708` at `N = 6` and `3.611` or `3.041` at `N = 8`; the
     plane on `log 5` has `1.757` at `N = 6` and `1.805` or `2.404` at `N = 8`. The planes do not keep their spins when the
     plane for 7 is added.
   * Order: the spins are not ordered by their primes in a consistent way (`N = 6`: 3 below 5; `N = 8`: `3 > 7 > 5` in one
     solution, `3 > 5 > 7` in the other).
5. **Every stable solution has the half on `log 2`.** All the other solutions found are on unstable orbits: three at
   `N = 6` (half, plane, orbit on `2, 5, 3`; `3, 2, 5`; `3, 5, 2`) and four at `N = 8` (one with the half on `log 2`, one with
   it on `log 3`, two with it on `log 7`).

## Controls
* **S1 PASS:** at equal spins the model gives the stored rows: `N = 6`, `0.0059486562` (equal to `10⁻¹⁴`); `N = 8`,
  `0.07724` on the grid against the stored refined `0.07712`.
* **S2 PASS:** directly integrated geodesics at unequal spins, `(0.90, 1.02, 0.84)` and `(0.80, 0.95)`: radial, half and
  both members of each plane's pair to `6·10⁻⁸` and `8·10⁻⁹`.
* **S3 PASS:** the eight-dimensional metric with three unequal spins: Ricci tensor `2·10⁻³⁰` of the squared connection;
  with the wrong power `1·10⁻³`.

## What stands of "one slot per prime"
* The rows it came from stand (`../2026-11-15_mp_orbital_235_v2/RESULTS.md`): only cells with a half have stable orbits
  at the extremal spin, the same assignment is the best in each, and it is closest where the slots number three.
* With unequal spins the assignment becomes exact at `N = 6` and at `N = 8`, on stable orbits of extremal cells, with the
  half on `log 2` in every stable solution (find 5).
* It is not distinctive: other number sets do the same, and the planes neither nest nor order. The one overdetermined
  number remains the equal-spin six-dimensional cell, 0.59% with a chance of 3.5%.

## Not established
* Completeness: both searches miss solutions in thin regions; more may exist, and the chance rates are lower bounds.
* Whether anything fixes the spins (here they are solved for, not predicted). No spin was identified with a number of the
  record. After the run, not registered: in the second eight-dimensional solution the ratio of the spins on `log 7` and
  `log 3` is `0.5624` against `log 3/log 7 = 0.5646`; the other two ratios are 14% and 16% from the corresponding logs.

## What the run does not say
Extremal cells only; a circular orbit in one plane; `N = 6, 8`. Nothing about RH.
