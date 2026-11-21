# light_167 (2026-11-21): the CM light of discriminant −p on the Brandt classes, 163 against 167

Tom: "that's why 167 is so special its light moving through teh lattice the first jump between the quasi crystal", "and why we
can oberve the it its calcenced our the other cyclces", "it should already be done the untested".

## In the record before this

- Gross's ternary lattices at level 23 only (`Vendor/Whole/Nov07/Gross23.lean`: their theta series give the class-number
  series), and at the `j = 0`, `j = 1728` vertices (`GrossLattice.lean`, `MaximalLam0.lean`).
- The Gross vector at the record's levels in the `2026-10-26_gross_waldspurger` receipt; `icosian_167`, `hodge167`,
  `u167_wick` at level 167.
- Discriminant `−167` across levels: not in the record.

## Quick test `scratch/gross_points.sage` (output `scratch/gross_points.out`)

**Setup.**
- Levels: the primes `p ≡ 3 (4)` from 103 to 419, Brandt module of the maximal order of `B_{p,∞}` in Sage.
- For each class (left order `O_i`), `r_i` is the number of `b` in Gross's lattice `S_i = {2x − tr x : x ∈ O_i}` with
  `nrd(b) = p`. These are the optimal embeddings of `ℤ[(1+√−p)/2]`, the CM points of discriminant `−p`.
- `f(i) = r_i/|O_i^×|`.
- Reported: the classes the points light, and the share of `f` left after its Eisenstein (constant, photon) part is
  cancelled in the mass inner product, `‖f − f̄‖²/‖f‖²`.

| p | h(−p) | classes | lit | Σf | share left after the photon is cancelled |
|---|---|---|---|---|---|
| 151 | 7 | 13 | 4 | 7/2 | 0.730 |
| 163 | 1 | 14 | 1 | 1/2 | 0.963 |
| 167 | 11 | 15 | 6 | 11/2 | 0.611 |
| 179 | 5 | 16 | 3 | 5/2 | 0.839 |
| 191 | 13 | 17 | 7 | 13/2 | 0.597 |
| 239 | 15 | 21 | 8 | 15/2 | 0.628 |
| 311 | 19 | 27 | 10 | 19/2 | 0.637 |

All 28 levels are in the `.out` file.

**What it shows.**
- At every level the count checks out: `Σ f = h(−p)/2` (Eichler's count of optimal embeddings).
- The points light exactly `(h(−p) + 1)/2` classes at every level: conjugate CM points land on the same class, and one
  class is lit once.
- 163 → 167 is the largest jump between consecutive levels in the table (−0.352; the next largest is 311 → 331, +0.313). At 163 the one CM point lights one class of 14,
  and almost nothing cancels against the photon (0.963 left). At 167 the eleven points light 6 of 15 classes, and the
  photon cancels about 40% (0.611 left).
- 167 is not the lowest. 191 (h = 13) is lower at 0.597, and the share falls as `h(−p)` grows against the number of
  classes. That is equidistribution of CM points: the light spreads evenly over the lattice as the class number grows, as in
  Duke's theorem.

**Verdict (quick test).** 167 is where the CM light first spreads. It is the first level after the last Heegner number where
the photon cancels a large share and leaves the rest on the cusp forms. Everything measured follows from the class number
`h(−167) = 11` and equidistribution. It is a fact about one level and does not touch the chain (`widen_iff_moved`).

## The golden primes, higher up (quick test, Tom: "okay so if we take the golden primes tto it go to 0.5 the hgiher you go")

**Setup.** `scratch/golden_share.sage` (output `scratch/golden_share.out`; Gross's lattice and the share in
`scratch/gross_lib.sage`, the same computation as `gross_points.sage`).
- Strict golden primes, the record's `phi_spiral` definition: `T_2` on the Brandt module has the factor `x² + x − 1`.
- Below 1600 they are 23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 677, 1061, 1319, 1459. Three of them (461, 677, 1061)
  are `≡ 1 (4)`; for those, `−p` is not a fundamental discriminant, so they were not run.
- Each golden prime is run with the next non-golden prime `≡ 3 (4)` as a control.

| p | golden? | h(−p) | classes | lit | share left after the photon cancels | 1 − lit/classes |
|---|---|---|---|---|---|---|
| 23 | golden | 3 | 3 | 2 | 0.242 | 0.333 |
| 67 | golden | 1 | 6 | 1 | 0.909 | 0.833 |
| 107 | golden | 3 | 10 | 2 | 0.843 | 0.800 |
| 167 | golden | 11 | 15 | 6 | 0.611 | 0.600 |
| 191 | golden | 13 | 17 | 7 | 0.597 | 0.588 |
| 199 | golden | 9 | 17 | 5 | 0.735 | 0.706 |
| 251 | golden | 7 | 22 | 4 | 0.838 | 0.818 |
| 383 | golden | 17 | 33 | 9 | 0.737 | 0.727 |
| 499 | golden | 3 | 42 | 2 | 0.967 | 0.952 |
| 1319 | golden | 45 | 111 | 23 | 0.796 | 0.793 |
| 1459 | golden | 11 | 122 | 6 | 0.956 | 0.951 |

The 13 controls range from 0.421 (71) to 0.958 (683), the same spread (all in the `.out` file).

**What it shows.**
- At every level, golden or not, the share is `1 − lit/classes` to within 0.1 (within 0.01 from 167 on).
- `lit = (h(−p)+1)/2`, while the classes grow like `p/12` and `h(−p)` like `√p`. So the share tends to 1, not to ½. It
  dips where the class number is large for its level (167, 191, 1319) and stays near 1 where it is small (67, 499, 1459).
- The golden primes follow the same law as the controls; being golden does not move the share.
- The share would sit at ½ only if half the classes were lit, `h(−p) ≈ p/12`. That cannot hold as `p` grows, since
  `h(−p) ≪ √p log p`.

**Verdict (quick test, negative for ½).** Up the golden primes the CM light covers a vanishing fraction of the lattice, and
the share left after the photon cancels goes to 1. ½ is not approached; the lowest values (0.24 at 23, 0.60 at 191) sit at
levels where the class number is large against the number of classes.

## The √p is the residue (Tom: "sqtx which is what we need for the residue")

The class number formula for `p ≡ 3 (4)`, `p > 3`, is `h(−p) = (√p/π)·L(1, χ_{−p})`: the residue of `ζ_{ℚ(√−p)}` at `s = 1` is
`π·h(−p)/√p = L(1, χ_{−p})`. So the CM light's `√p` growth is the residue, and its size at each level is `L(1, χ_{−p})`.
The table below is computed from the class numbers above:

| p | h(−p) | h/√p | L(1, χ_{−p}) = πh/√p | share |
|---|---|---|---|---|
| 163 | 1 | 0.078 | 0.246 | 0.963 |
| 67 | 1 | 0.122 | 0.384 | 0.909 |
| 499 | 3 | 0.134 | 0.422 | 0.967 |
| 1459 | 11 | 0.288 | 0.905 | 0.956 |
| 107 | 3 | 0.290 | 0.911 | 0.843 |
| 167 | 11 | 0.851 | 2.674 | 0.611 |
| 383 | 17 | 0.869 | 2.729 | 0.737 |
| 191 | 13 | 0.941 | 2.955 | 0.597 |
| 1319 | 45 | 1.239 | 3.893 | 0.796 |

- The share falls as the residue `L(1, χ_{−p})` rises. The light covers more of the lattice where the residue is large
  (167, 191, 1319) and stays on few classes where it is small (163, the last Heegner number, smallest of all).
- The other side of the same identity is Gross's formula, a theorem (the `2026-10-26_gross_waldspurger` receipt): the cusp
  part of the CM vector is a sum of central values `L(f, ½)·L(f ⊗ χ_{−p}, ½)` over the level's forms. So the share left after
  the photon cancels weighs the central values at `½` against the residue at `1`, with `√p` on both sides.
- Where it meets our roots: how big the residue is, `L(1, χ_{−p}) ≫ 1/log p`, is the exceptional-zero question for `χ_{−p}`.
  It is part of GRH right of `½`, the second root `RH.generalized_riemann_hypothesis`. Unconditionally there is only Siegel's
  `L(1, χ_{−p}) ≫_ε p^{−ε}`, which is ineffective. The test reads the residue level by level; it bounds nothing.

## The −1/12: the share is 1 − 6h(−p)/p (Tom: "h(-p) is 11, rememebr remiain -1/12 there you go")

The photon side of the CM vector is normalised by Eichler's mass, `Σ 1/w_i = (p − 1)/12 = −(p − 1)·ζ(−1)`, with
`ζ(−1) = −1/12`. The photon takes `h(−p)²/((p−1)/12)` of a total of about `2h(−p)`. The share left after the photon cancels is
therefore about

  `1 − 6h(−p)/p = 1 − 6 L(1, χ_{−p})/(π √p)`.

The `6 = ½ · 12` is the mass `−1/12`. `h/p = L(1, χ_{−p})/(π√p)` is the residue over the square root.

Quick test `scratch/mass_law.py` (output `scratch/mass_law.out`), on all 41 levels of `gross_points.out` and
`golden_share.out`:
- From `p = 100` on, the measured share equals `1 − 6h(−p)/p` to within 0.011. The gap falls like `1/p`, to 0.0009 at
  1459 and 1471.
- At 167: `1 − 66/167 = 0.605` against 0.611 measured. At 163: `1 − 6/163 = 0.963` against 0.963. At 1319:
  `1 − 270/1319 = 0.795` against 0.796.
- So the photon's part of the light is `6h(−p)/p`, which decays like `1/√p` times the residue. That is the square-root
  cancellation, here as a theorem (class number formula and mass formula), level by level.

## Even and odd (Tom: "its all even odd")

Quick test `scratch/fricke_parity.sage` (output `scratch/fricke_parity.out`), at the ten levels 103 to 311:
- The CM vector of discriminant `−p` is fixed by the Fricke involution `B(p)` (the Brandt matrix at the ramified prime) at
  every level: `r·B(p) = r` and `B(p)·r = r`.
- The light lives entirely in the even sector. The photon (`B(p)·1 = 1`) is there too, and on newforms `B(p)` acts as `a_p`,
  equal to the root number. The odd sector, the forms with root number `−1` whose `L(f, ½)` vanishes by the sign, gets
  nothing. At 167 the sectors are 13 even and 2 odd.
- This is what Gross's formula requires: the CM vector pairs only with forms with `L(f, ½)·L(f ⊗ χ_{−p}, ½) ≠ 0`, so with
  root number `+1`.
- It matches the record's `2026-10-26_sector_split`, which split the CM row at the record's levels into the same two
  root-number sectors.

What it says: the CM light is even. It sees the photon and the forms with root number `+1`, and the `√p` it carries is the
residue `L(1, χ_{−p})` over the mass `−ζ(−1) = 1/12`. These are theorems at each level. None of them bounds ζ's zeros or
reaches the chain (`widen_iff_moved`).
