# mp_orbital_235_v2 — proposal (registered 2026-11-15, before any computation of its quantities)

Tom: "Yes, rerun" (to: rerun the map with my guard mistake removed, so the equal-spin cells are fully covered).

The map of `mp_orbital_235` (proposal 313cd023: metric, cases A, B, E, dimensions, ranges, the match, what is reported M1–M3,
what counts as a find F1, F2, and the verdict rule) is run again unchanged except for the following.

## What changes
1. **The guard is removed.** The first run accepted an orbit only where `∂g_φφ/∂r > 0`; that was not in its proposal and
   excluded real orbits (its control C1 caught it). Here an orbit is each real root `Ω` of the circular-orbit equation that
   is timelike, at a radius outside the horizon where there is one. Its direction is read from `Ω`: co-rotating
   (prograde) when `Ω` has the sign of the spin, else counter-rotating.
2. **Equal spins: the redundant frequency is dropped.** For equal spins one member of the pair `ω_+, ω_−` equals `Ω`
   (found after the first run to `10⁻¹³` on the points it examined; expected from the symmetry of equal spins). The
   frequencies of case E are `Ω, ω_r, ω_p` and, in even `d`, `ω_α`, with `ω_p` the member of the pair farther from `Ω`. The
   largest deviation of the dropped member from `Ω` over all valid points is reported per dimension; where it exceeds
   `10⁻⁶` the equal-spin entries are marked.
3. **Seeds for the exact matches:** besides the cells where both equations change sign, the five grid points of least
   mismatch per choice (if below 0.05). Same equations, same refinement.

## Controls
* **C1** as before: the Kerr closed forms at the three points (`10⁻¹⁰`), `0.0454` at the extremal hole, and the earlier
  run's three exact solutions, all three listed.
* **C2, C3** as before (C2 and C3 (i) are recomputed; C3 (ii) is the same two integrations).
* **C4, restated:** in case B at `d = 6` the least spin with a marginally stable circular orbit equals Igata's (64),
  `(15√(2√10 − 5)/4)^{1/3}`, to `10⁻⁶` (the published number); its radius equals `((5 + 2√10)/4)^{1/3}` to `10⁻⁶` (the value
  both computations of the first run gave; a consistency check of mine, not a check against the paper, whose eq. (65) a
  page reader returned as `(5 + √10)/4`).
* **C6, new (the region the guard excluded):** at `d = 4`, `a = 1.12917 M`, `r = 0.88110 M` (where `∂g_φφ/∂r < 0`), the
  radial and vertical frequencies from a directly integrated geodesic equal the formulas' to `10⁻⁵`.

## Disclosure
Known before this registration: everything in the first run's receipt (`compute/receipts/2026-11-15_mp_orbital_235`),
including its counts of the excluded points. Nothing has been computed on those points except the one solution of C1/C6
(its two squared frequency ratios, in the first run's `posthoc.json`). Earlier runs of the idea: `2026-11-15_kerr_orbital_235`,
`2026-11-15_mp_orbital_235`, `2026-10-31_kerr_235`.
