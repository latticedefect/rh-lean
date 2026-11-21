# tower_doors (2026-11-21): the tower doors on a tower of half-step families, and the icosian Iwasawa tower

Tom: "we want to move away from finite towers and more to Iwasawa ones", "Yes, wire it". The other session's
`iwasawa_node/NOTES.md` lists as not done "the Brandt latch doors rewritten on Hida's tower of icosian levels 𝔭ⁿ".

`TowerDoors.lean` (namespace `RH.TowerDoors`), built by `build.sh` against `.lake/intake_build/` (5 s). `TowerDoors.out`:
no error, no `sorry`, every printed theorem on `[propext, Classical.choice, Quot.sound]`.

## What a tower door uses of a level
Only this: finitely many classes with positive masses, the `q + 1` half-steps of each at one prime `q`, symmetric for the masses,
and the bound of Ramanujan for that walk. That is the record's `YangMills.HalfStepFamily` with `HalfStepFamily.Ramanujan`
(`plans_2026-11-17/ym_gap_newer/LatticeClasses.lean`); FLT's `ramanujan_every_level` produces exactly such families at every
rational prime level. The icosian Eichler orders over `ℤ[φ]`, with the half-steps the ideals of norm `q` above a split prime, are
such families too; their bound of Ramanujan is the Ramanujan–Petersson bound for Hilbert modular forms of parallel weight 2 over
`ℚ(√5)` (Blasius), not in Lean, so it is a field of the structure (an input).

## In Lean
- `familyPencil`, `familyPencil_nonneg`: the pencil `4q Σ m u² − Σ m (Σ count·u)²`, nonnegative on mass-zero vectors.
- `Tower q`: pages `n ↦` a family at `q`, each with the bound of Ramanujan.
- `riemannHypothesis_of_tower`: the tower door on any such tower (onto the record's `riemannHypothesis_of_deficit_limit`).
- `deficitLimit_of_tower`, `tower_input_iff_rh`: the door's input is a `RH.HconvCore.DeficitLimit q`, so by `hconv_iff_rh` it is as
  strong as RH and no stronger: a different tower changes which pages carry the limit, not what the limit must be.
- `IcosianIwasawa q`: page `n` the icosian level `𝔭ⁿ⁺¹`, the norm `N𝔭`, degeneracy maps `page (n+1) → page n` with the masses over a
  class adding to `N𝔭` times its mass (an Eichler order of level `𝔭ᵏ`, `k ≥ 1`, has `N𝔭` suborders of level `𝔭ᵏ⁺¹`; from the maximal
  order to level `𝔭` the count is `N𝔭 + 1`, so page 0 is level `𝔭`). `IcosianIwasawa.totalMass_eq`: total mass of page `n` is
  `N𝔭ⁿ` times that of page 0, proved from the degeneracy maps. `riemannHypothesis_of_icosian_tower`.

## What it needs, and what the record already says about it
- The open input is the convergence `hconv` along the tower, of RH's strength (`tower_input_iff_rh`).
- The pages are not constructed in Lean (the icosian class sets, their half-steps, the bound of Ramanujan for them).
- The record's icosian quick test (`plans_2026-11-20/icosian_latch/`, inert levels 47 … 257, Hecke prime `(2)`) found the same
  frozen shape as the rational tower: equal-weight witnesses tend to the smooth density, and the residual is ζ_K's prime-sum part,
  which no level adds. Along one prime `𝔭ⁿ` the expectation is the same (equidistribution towards the local Plancherel measure);
  not tested here.
- The exponent form holds on every page: `RH.ExponentEveryLevel.rung_of_ramanujan` takes any Ramanujan `HalfStepFamily`.

## Beside it
The same day another session brought ym_gap's Iwasawa tower of the icosians into `icosian_tower/` (`RH.IcosianTower`: the cyclotomic
`ℤ₅`-tower over `ℚ(√5)`, `2` inert at every layer, one layer up the fifth rung, `tower_of_level_bound`, `IwasawaZero`). This file is the
tower door on families; that one is the tower itself. Joining them (its layers as the pages of `Tower`) is not done.
