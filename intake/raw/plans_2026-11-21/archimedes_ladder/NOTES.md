# archimedes_ladder (2026-11-21): π from the triangles round the circle, on the ladder's doubling

Tom: "and then pi comes from how many triangles you can stuff around that circle to give pi". `ArchimedesLadder.lean`
(namespace `RH.ArchimedesLadder`, Mathlib only), built by `build.sh` (10 s). `ArchimedesLadder.out`: no error, no `sorry`, 6 theorems
on `[propext, Classical.choice, Quot.sound]`.

- `two_cos_double`: `2 cos 2θ = (2 cos θ)² − 2`, the ladder's doubling `t ↦ t² − 2` with `t = 2 cos θ`.
- `ladder_of_halving`: Mathlib's `sqrtTwoAddSeries` (Archimedes' halving `t ↦ √(2 + t)`) squared back is that doubling.
- `two_cos_pi_div_two_pow`: `2 cos(π/2ⁿ⁺¹) = sqrtTwoAddSeries 0 n`.
- `triangles_tendsto_pi`: the inscribed `2ⁿ⁺¹`-gon's half perimeter tends to `π` (squeezed between Mathlib's
  `pi_gt_sqrtTwoAddSeries` and `pi_lt_sqrtTwoAddSeries`, Archimedes' bounds).
- `hexagon_start`, `hexagon_ladder`: from Archimedes' hexagon (`2 cos(π/3) = 1`), the polygons with `3·2ᵏ` sides, the record's rungs
  3, 6, 12, 24, 48 (`RH.ChessboardRungs.rungs`), sit on the ladder: `t_{k+1}² − 2 = t_k`.

Reading: the ladder's doubling is the angle doubling of `2 cos θ` on the circle (the cusp side, `|t| ≤ 2`), the photon side being
`2 cosh`; Archimedes ran it backwards, doubling the triangles and halving the angle, to reach `π`. On the Kerr side
(`kerr_factor/`), a prime's horizons are the two ends of a diameter of the circle of centre `M`.
