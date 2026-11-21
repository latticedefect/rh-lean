# exponent_lower — the level witness in exponent form against ζ's deficit (quick test, 2026-11-21)

Tom: "would it be the lower bound if in proper exponent form", "its not phi^4 its the eponent version", "phi4 is x = 2".

Quick test, not a receipt; its numbers are not on the record. Script `scratch/exponent_lower.py` (no argument: T0–T3;
`mass`: the limit over the levels), outputs `scratch/exponent_lower.out`, `scratch/exponent_lower.mass.out`. Windows,
quadrature, a-vectors and generalized eigenvalues are imported unchanged from
`plans_2026-11-20/level_join/scratch/phi4_lower.py`; the rung-1 deficit reproduces its values (386.6, 216.88, 81.775,
27.223 at x = 5, 7, 11, 17).

## What was changed

An eigenvalue of `T_p` is `a + b`, `ab = p`. The rung `x` in exponents is `a^x + b^x` (`RH.ExponentLadder.pw`); the Hecke
operator `T_{p^x}` carries `Σ a^i b^(x−i)`. They agree at `x = 1`, and the fixed φ⁴ is the `x = 2` member. On the Brandt
module the exponent form is `E_{p^x} = T_{p^x} − p·T_{p^(x−2)}` (`x ≥ 2`), with the photon `p^x + 1` in place of `σ(p^x)`.
The witness `¾QE + 2G` of the 20 Nov test was rebuilt with `E` in place of `T` at every prime power `m ≤ 20`
(4, 8, 9, 16), levels 101, 167 (golden pair), 2003. The Hecke form was run beside it as the control.

Targets: the rung-1 deficit `D_ζ = 8W_y(v) − W_4y(T₂v)` (the 20 Nov target), and the rung-2 deficit in exponents,
`16W_y(v) − W_16y(S₄v)`, `S₄v = 2(v(· + log 4) + v(· − log 4))`.

## T0 the bound at every rung, on the levels

Largest `|eigenvalue|/√m` off the photon:

| level | Hecke m = 4, 8, 9, 16 | exponents m = 4, 8, 9, 16 |
|---|---|---|
| 101 | 2.816, 3.548, 2.023, 4.114 | 2.0000, 1.9999, 1.7136, 2.0000 |
| 167 | 2.483, 2.768, 2.774, 2.682 | 1.9977, 1.9887, 1.9928, 1.9907 |
| 2003 | 2.979, 3.947, 2.976, 4.895 | 1.9997, 2.0000, 1.9999, 2.0000 |

In exponents every rung sits under the same bound 2; the Hecke operators run up to `x + 1`.

## T1 one window (the battery's), x = 5, 7, 11, 17, 25, 40, 70, 100; ¾QE + 2G at 2003 over the deficit

| target | form | 5 | 7 | 11 | 17 | 25 | 40 | 70 | 100 |
|---|---|---|---|---|---|---|---|---|---|
| rung 1 | Hecke | 0.455 | 0.0112 | 0.799 | 0.0465 | 1.32 | 1.35 | 3.81 | 2.15 |
| rung 1 | exponents | 0.455 | 0.0112 | 0.799 | 0.0465 | 1.32 | 1.35 | 3.81 | 2.48 |
| rung 2 | Hecke | 0.203 | 0.0056 | 0.376 | 0.0498 | 0.379 | 0.747 | 3.16 | 0.570 |
| rung 2 | exponents | 0.203 | 0.0056 | 0.376 | 0.0498 | 0.380 | 0.747 | 3.16 | 0.657 |

Levels 101 and 167: the same shape, maxima 3.6 and 5.5 (rung 1), 3.0 and 4.6 (rung 2); the two forms differ by at most
30 % (167, x = 25: 1.19 Hecke, 1.54 exponents). The window meets a prime power only from x = 25 on (m = 4), m = 8, 9 at
x = 100. Difference version `8F(v) − F(T₂v)` over `D_ζ`: negative at x = 7 and 17 in both forms (−0.187, −3.51 at 2003).

## T2 generalized eigenvalues on N localized pole-free windows at level y; c_max of (¾QE + 2G at 2003, deficit)

| y | N | rung 1: Hecke / exponents | rung 2: Hecke / exponents | difference version, least: Hecke / exponents |
|---|---|---|---|---|
| 5 | 8, 16, 32 | 4.08, 3.73, 10.7 / the same | 3.05, 2.68, 3.95 / the same | −19.6, −14.7, −13.9 / the same |
| 17 | 8, 16, 32 | 17.2, 18.1, 9.83 / 17.2, 18.1, 9.82 | 12.2, 15.8, 8.98 / the same | −77.6, −68.3, −64.2 / −77.7, −65.8, −66.3 |
| 40 | 8, 16, 32 | 153, 71.5, 24.8 / 153, 71.7, 24.8 | 150, 30.9, 19.3 / 150, 31.0, 19.3 | −192, −279, −140 / −98.7, −190, −131 |
| 100 | 8, 16, 32 | 132, 62.5, 55.2 / 112, 64.2, 57.5 | 94.9, 86.9, 36.3 / 82.2, 99.9, 36.4 | −116, −93.4, −151 / −94, −96.9, −132 |

c_min = 0 to rounding (finite rank). Both deficit Grams are positive definite on every space (rung 1 least eigenvalue
0.0025 … 0.13, rung 2 0.0022 … 0.26). Level 167 (with G ≠ 0): the same picture, c_max 4.4 … 207 against rung 1.

## The limit over the levels (`mass`)

The level sum of QE tends to the `(p−1)/12` terms of the trace formula (20 Nov T3). Entries at m, n ∈ (2, 4, 8, 16),
times mn:

    Hecke        3 0 3 0 / 0 7 0 7 / 3 0 15 0 / 0 7 0 31
    exponents    3 0 −3 0 / 0 7 0 −5 / −3 0 15 0 / 0 −5 0 31

The diagonals agree (`2^(x+1) − 1`); the coupling of rungs `x` and `x + 2` is `+σ(2^x)` under Hecke and `−(2^x + 1)` in
exponents. Battery window, limit QE / `D_ζ`: 0.61, 0.015, 1.06, 0.0614, 1.76, 1.81, 5.02, then 2.79 (Hecke) and 3.26
(exponents) at x = 100. c_max of (limit QE, `D_ζ`): y = 17: 22.7, 24.2, 13.1; y = 40: 203, 96.6, 33.7 (both forms the
same); y = 100: 170, 82.3, 73.4 (Hecke), 145, 84.8, 76.8 (exponents).

## T3 windows concentrating at a point (y = 40, QE at 2003 over `D_ζ`), radius 0.2, 0.1, 0.05, 0.025, 0.0125

| centre | Hecke | exponents |
|---|---|---|
| log 2 | 1.802, 1.250, 1.481, 1.912, 2.787 | 1.801, 1.250, 1.481, 1.912, 2.787 |
| log 4 | 2.138, 0.3638, 0.3639, 0.5029, 0.7530 | 2.147, 0.3665, 0.3672, 0.5077, 0.7606 |
| log 5 | 4.907, 1.056, 1.066, 1.609, 2.480 | 4.908, 1.056, 1.066, 1.609, 2.480 |

At a prime the two forms are the same operator. At every centre the ratio grows as the radius shrinks below 0.05
(by about 1.5 per halving), as on 20 Nov at log 2: no bound is visible in either form. At log 4 the exponent form is
1 % above the Hecke form.

## Verdict (tested: battery windows x ≤ 100, loc_space y = 5, 17, 40, 100, N ≤ 32, levels 101, 167, 2003, and the limit form)

- **As a lower bound of ζ's deficit: no, in either form.** The witness is above the deficit on single windows from
  x = 25 (ratio 1.3 … 5.5), c_max is 2.7 … 153 and not stable in N, and the difference version is negative. The same
  against the rung-2 deficit.
- **The exponent form does not change this.** At rung 1 it is the same operator, so every window that meets only primes
  gives identical numbers; where prime powers enter, the two forms differ by at most 30 %, in both directions.
- **What the exponent form does change** is the size of each term: every rung is under 2 (T0).

## What the exponent form gives, in Lean

`closed_polynomial/ExponentDeficit.lean` (`RH.ExponentDeficit`, 6 theorems, no `sorry`, standard axioms, built by
`closed_polynomial/build_deficit.sh`):

- `deficit_eq`: for a pair, `4(ab)^x − (a^x + b^x)² = 2(ab)^x − (a^(2x) + b^(2x))`: the deficit at rung `x` is the rung `2x`.
- `sum_deficit_eq_points`: over the `g` pairs of a level, with `N = P^(2x) + 1 − Σ(a^(2x) + b^(2x))`, the deficits add to
  `N − (P^(2x) + 1 − 2gP^x)`: the points over the field with `P^(2x)` elements minus Weil's lower bound.
- `deficitTrace_eq_points`, `weil_lower_iff_deficit`: on a certificate with n curves, the trace of `8 − B₂²` off the
  photon is `#X₀(q)(𝔽₄) − (5 − 4(n−1))`; `deficit_167`: `71 = 20 − (−51)` by the kernel.

So on a level the deficit in exponents is a lower bound already in the record's hands, at every level: the record's
`RH.FLTRamanujan.Levels.ramanujan_every_level` (from the FLT tree) gives `λ² ≤ 4ℓ` at every prime level and every Hecke
prime, and `closed_polynomial/ExponentEveryLevel.lean` (`RH.ExponentEveryLevel`, 6 theorems, no `sorry`, standard axioms,
`build_every_level.sh`) carries it to every rung: `rung_every_level`, each eigenvalue off the constants is `2√ℓ cos θ`,
its rung `x` is `2ℓ^{x/2} cos(xθ)`, and the rung's deficit is `4ℓ^x sin²(xθ)`. (The certificates' `ramanujan_sq` and the
point-count route `RH.EsTower.WireStacks.ramanujan_of_pointCount_le` are the same bound at the certified levels.) For ζ the same deficit is `Σ_ρ 4·2^x sin²(x γ log 2)|v̂(γ)|²` on the
zeros, nonnegative exactly when the zeros are on the line: the same expression as a level's, with `θ = γ log 2`. What is
open is the convergence `hconv` of `RH.FLTRamanujan.Levels.rh_of_flt_deficit_limit` (the levels' pencils converging to
ζ's deficit), unchanged.
