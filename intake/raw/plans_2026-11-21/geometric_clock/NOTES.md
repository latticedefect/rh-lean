# geometric_clock (2026-11-21): with geometry, deep RH holds at every level

Tom: "use geometry" (after "okay so provie it", on `RH.ClockSum`'s open input).

`GeometricClock.lean` (`RH.GeometricClock`, Mathlib only, `build.sh`): `GeometricClock.out`, 9 theorems. `DeepEveryLevel.lean`
(`RH.DeepEveryLevel`, `build_every_level.sh`, against `FLTRamanujanLevels` in `.lake/intake_build_fltram/` with its inputs):
`DeepEveryLevel.out`, 1 theorem. No `sorry`; every printed theorem on `[propext, Classical.choice, Quot.sound]`.

## What geometry gives, in Lean

Geometry is what proves RH where it is proved (Weil for curves over finite fields), and in the record it gives the levels
`λ² ≤ 4ℓ` at every prime level and every Hecke prime (`RH.FLTRamanujan.Levels.ramanujan_every_level`, twenty FLT statements as
hypotheses, and `lam_sq_le_of_ramanujan`). With it:

- `ramanujan_on_circle`: both Satake roots of `X² − λX + ℓ` have modulus `√ℓ` (`satA_add_satB`, `satA_mul_satB`). On the critical
  circle `|u| = ℓ^{−½}` the level's clocks `(au)^x, (bu)^x` are powers of one Frobenius on the unit circle: pure twists.
- `twist_sums_bounded`: a twist snakes back, `‖Σ_{i<n} w^{i+1}‖ ≤ 2/‖w − 1‖`. `twist_clockSum_converges`: so `Σ_{n≥1} wⁿ/n`
  converges (Dirichlet's test, Mathlib's `Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded`).
- `level_deepRH`: for every finite family of eigenvalues with `λ² ≤ 4ℓ`, the level's clock sum `Σ_x (Σ_j (a_j^x + b_j^x)) u^x/x`
  converges at every point of the critical circle that is not one of its zeros.
- `RH.DeepEveryLevel.deepRH_every_level`: the same at every prime level `p`, every Hecke prime `ℓ ≠ p`, every eigenvector of
  `B(ℓ)` off the constants, from the FLT tree's statements.
- `photon_clockSum_diverges`, `level_photon_diverges`: the photon's roots are `ℓ, 1`, `|ℓu| = √ℓ > 1`, a boost: its clock sum
  diverges and has to be taken out, as the pole is for `ζ`.
- `no_single_frobenius`: there is no length `c` with `log p = c · n_p` for every prime `p` (2 and 3 already rule it out).

## Reading: where the geometry stops

At a level every clock is a power of one Frobenius whose roots geometry puts on the circle, so its clock sum is a finite sum of
twists and converges: deep RH at every level, proved. `ζ`'s clock sum (`RH.ClockSum`) runs over the primes, `p^{−it}` at
rung 1, and those clocks are not the powers of one Frobenius (`no_single_frobenius`: over a finite field `|P| = q^{deg P}`; over
`ℚ` no `c` does this). So the level's proof does not carry to `ζ`: the missing step is the passage from the levels to `ζ`, the
record's `hconv` (`RH.HconvCore.hconv_iff_rh`) and the tower doors' input (`tower_input_iff_rh`), unchanged. The record
measured the same split: `compute/receipts/2026-10-30_deep_bridge/` (B1), the levels' cusp Euler products converge on their
critical circle at every level, but not uniformly in the level.

## In the tree (2026-12-13)

`GeometricClock.lean` moved raw to `Vendor/Whole/Nov21/GeometricClock/GeometricClock.lean` (module `Vendor.Whole.Nov21.GeometricClock.GeometricClock`, CLAUDE.md "The loop"); built with `lake build Vendor.Whole.Nov21.GeometricClock.GeometricClock`. `Axioms.lean` here prints its 9 theorems (`axioms.out`, standard axioms). This folder's `build.sh` predates the move.
