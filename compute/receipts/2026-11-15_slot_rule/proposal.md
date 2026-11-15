# slot_rule — proposal (registered 2026-11-15, before any computation of its quantities)

Tom: "isn't ite N-1/2 is the spin planes", "well it tells you something", "its 6 dimensions but we get 8 as time is
emergents 111 8", "Yes, test it" (to: test one slot per prime: 2, 3, 5, 7 in eight dimensions with unequal spins).

## What this is
A test of a reading. In `mp_orbital_235_v2` only the extremal equal-spin cells with a half plane (even `N`, planes
`(N − 1)/2`) have stable orbits, and in each of them the same assignment is the best: the half carries `log 2`, the second
plane `log 3`, the orbit's own plane `log 5`; the mismatch is least, 0.59%, where the slots number three (`N = 6`). The
reading: **one slot per prime.** Then `2, 3, 5` belong to `N = 6` (two planes and a half) and `2, 3, 5, 7` to `N = 8`
(three planes and a half: Tom's 111 and 8), where the three planes must turn at different rates, since with equal spins two
slots coincide. So the planes are allowed unequal spins, and the cell stays extremal, as the record's cells are.

## What the record has (read 2026-11-15)
* `compute/receipts/2026-11-15_mp_orbital_235_v2` (the rows above; its `RESULTS.md`, "After the run: the half"),
  `…_mp_orbital_235`, `…_kerr_orbital_235`, `…_kerr_ecc_111`. No run with unequal spins.
* Thesis material in intake: `myers_perry_spin_rank` ("8D/16D/24D extremal equal-spin Kerr cells", 3, 7, 11 axes; "8D = 3
  medians (the 3 colors through [111])"); "the single emergent time direction is the residue 8 − 7 = 1"; Tom, in
  `LIVE_PROOF.md`: "spin planes is (D−1)/2 and you can have half".
* The lattice side: sealed `RH.WilsonPencil`; intake `plans_2026-11-11/ihara_km`, `hurwitz_wilson`, `ym_dictionary` (a Wilson
  loop is the trace of a rotation: `2 cos` per plane and `1` for a leftover axis; each prime's term in the Weil form is
  `2 cos(τ log p)`; the cycle expansion that would join them is listed there as not proved).
* Not read: the Lean files of those folders end to end; the thesis chapters behind the quoted lines.

## Objects (fixed before the run)
* Myers–Perry, `μ = 1`, even `N`, as in `mp_orbital_235` (Emparan–Reall (43)–(44)), with independent spins: `a₁` in the
  orbit's plane, `a₂` and (at `N = 8`) `a₃ ≤ a₂` in the other planes. A circular orbit in plane 1, both roots of its
  equation, direction read from `Ω`.
* Frequencies, by the same Hessian blocks: `Ω`; `ω_r`; `ω_α` (the half); for each other plane a pair, of which `ω_p^{(j)}`
  is the member farther from `Ω` (at equal spins the nearer member equals `Ω`).
* **Slots:** `ω_α`, `ω_p^{(2)}` (and `ω_p^{(3)}`), `Ω`.
* **Extremal cells in closed form:** with `u_i = r_e² + a_i²`, `∏u_i = r_e` and `Σ 1/u_i = 1/(2r_e²)` (a double root of
  `Π(r) = r` at `r_e`). At `N = 6` one parameter (`r_e ≤ 16^{−1/3}`, and which plane has the larger spin); at `N = 8` two
  (`r_e ≤ 216^{−1/5}`, `u₁`). Each solution is checked to have no larger root.
* **Equations:** the slot frequencies proportional to the logs: two ratios for the two unknowns `(r_e, r)` at `N = 6`;
  three ratios for `(r_e, u₁, r)` at `N = 8`. Every order is solved (6 at `N = 6`, 24 at `N = 8`); the **primary** ones
  continue the assignment found: the half on `log 2` (at `N = 6`: plane on `log 3`, orbit on `log 5`; at `N = 8`: the
  two planes and the orbit on `log 3, log 5, log 7` in any order).
* Grids: `N = 6`: 400 values of `r_e`, 500 of `r/r_e` (to 40), both branches; `N = 8`: 90 × 140 × 160; refinement to `10⁻¹⁰`.

## What counts as a find (fixed now)
* **F6:** at `N = 6`, an exact solution of the primary assignment on a stable orbit of an extremal cell.
* **F8:** at `N = 8`, an exact solution of a primary assignment on a stable orbit of an extremal cell.
* **Chance rates:** the same search on random targets (the ratios to the first number drawn uniformly within ±50% of the
  primes' own, seed 20261115): 1,000 targets at `N = 6`, 200 at `N = 8` (on coarser grids, 200 × 250 and 60 × 90 × 110, with
  the primes searched on the same grids): the share having a stable extremal solution in the primary assignment.
* VERDICT: POS if F8 and its chance rate is at most 5%; MIXED if F8 with a higher chance rate, or F6 without F8; NEG if
  neither; INCONCLUSIVE if a control fails.
* Reported beside it, without weight in the verdict: every solution in every order, with its spins; and two comparisons
  fixed now: (i) nesting: the spins, in units of `r_e`, of the planes carrying `log 3` and `log 5` at `N = 8` against
  `N = 6`; (ii) whether the spins of the planes are ordered as the primes they carry.

## Controls
* **S1:** at equal spins the model reproduces the stored rows of `mp_orbital_235_v2`: `N = 6`, the least mismatch on the
  grid, `0.0059486562…`, to `10⁻¹⁰`; `N = 8`, within `2·10⁻⁴` above the stored refined value.
* **S2:** geodesics integrated directly at unequal spins, at the first of `(0.90, 1.02, 0.84)`, `(0.95, 1.05, 0.90)`,
  `(1.00, 1.10, 0.90)` (`N = 8`) and of `(0.80, 0.95)`, `(0.85, 1.00)`, `(0.90, 1.10)` (`N = 6`) with a stable orbit, at
  the stable radius where the slowest frequency is fastest: radial, half and both members of every plane's pair to `10⁻⁶`
  (displacement `10⁻⁵`; the difference is quadratic in it).
* **S3:** the eight-dimensional metric with three unequal spins is a vacuum solution: Ricci tensor below `10⁻²⁵` of the
  squared connection at a random point (60 digits), above `10⁻⁸` with the wrong power.

## Choices that are mine
The slots (which member of each pair is the plane's); the cell kept extremal; a circular orbit in one plane; the
primary assignments; the comparisons (i), (ii).

## Disclosure
The script was written and smoke-tested before this registration, on unregistered targets and points: the equal-spin rows
(known from the earlier run); `N = 6` with `log 2, log 3, log 7`, which has one stable extremal solution (spins `0.417,
1.029`); `N = 8` with `log 2, log 3, log 5, log 11`, one stable solution on a coarse grid; direct integration at spins
`(0.93, 0.99, 0.87)` (agreement `10⁻⁷`, and `10⁻⁵` at ten times the displacement); the Ricci check at one point. So I
already know that other targets have stable extremal solutions: I expect the primes to have them too and the chance rates
to be high, in which case existence carries little and the spins are what the run gives. I have computed nothing for the
registered targets with unequal spins.
