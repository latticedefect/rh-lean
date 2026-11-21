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
