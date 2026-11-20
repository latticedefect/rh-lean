# kerr_of_rh: the Kerr picture from any proof of RH

`KerrOfRH.lean` (namespace `RH.KerrOfRH`) bundles the record's equivalences `RiemannHypothesis ↔ X` that read the
zeros of `ζ` as horizon, light-cone, heat and scattering data into one `structure KerrPicture : Prop`.

## How to use it

Given any `h : RiemannHypothesis` (from anyone's proof), `kerrPicture_of_rh h` is the whole picture, and
`(kerrPicture_of_rh h).zero_horizons_coincide` (etc.) is each field alone. `kerrPicture_iff_rh` is the picture as
one equivalence with the root. `kerrPicture_of_everyCharacter` gives it from GRH for Dirichlet characters.

Check: `LEAN_NUM_THREADS=4 lake env lean intake/raw/plans_2026-11-20/kerr_of_rh/KerrOfRH.lean` (repository root;
about 8 s; no output, exit 0). Every import is a built module (`Vendor.Whole.*`, `Theorems.*`), so no `test.sh` is
needed. The axiom lines come from `scratch/KerrOfRH_axioms.lean` (the file plus `#print axioms`), saved in
`axioms.out`.

## Fields and their Lean sources

| field | what it says | from |
|---|---|---|
| `pairs_within` | every `ξ` zero's Hecke pair within the Ramanujan circle at every prime | `RH.BoundGivesHeat.rh_iff_pairsWithin` (`Vendor/Whole/Nov19/BoundGivesHeat.lean`) |
| `heat_paid_by_turn` | `sinh²((Re ρ − ½) log q) ≤ sin²(Im ρ log q)` at every zero, every prime | `rh_iff_pairsWithin` + `RH.BoundGivesHeat.pairWithin_iff` |
| `ramanujan_at` | window Ramanujan bound `RamanujanAt q` at every prime `q` | `RH.BoundGivesHeat.rh_iff_ramanujanAt` |
| `ramanujan_bound` | `RH.Companion.RamanujanBound` | `RH.BoundGivesHeat.rh_iff_ramanujanBound` |
| `pays_heat` | `PaysHeatAt n` at every `n ≥ 4` | `RH.HeatStep.rh_iff_paysHeat` (`Vendor/Whole/Nov19/HeatStep.lean`); also `paysHeat_iff_ramanujanBound` joins this field and the previous |
| `coin_pays` | `(Owed T).encard ≤ (Paid T).encard` for `T ≥ 0` | `RH.CoinDoor.rh_iff_coin_pays` (`Vendor/Whole/Nov19/CoinDoor.lean`) |
| `confined_rungs` | rungs `D > 2` with `z(yRung D) ≤ 1` definite | `RH.HawkingPage.rh_iff_confined_rungs` (`Vendor/Whole/Nov16/HawkingPage.lean`) |
| `strictly_confined_rungs` | same with `< 1` | `RH.HawkingPage.rh_iff_strictly_confined_rungs` |
| `window_rungs` | rungs with `2√2 < rungTemp D < 3` definite | `RH.HorizonWindow.rh_iff_window_rungs` (`Vendor/Whole/Nov16/HorizonWindow.lean`) |
| `zero_horizons_coincide` | `‖2^{−s}‖ = ‖2^{s−1}‖` at every nontrivial zero | `RH.HorizonWindow.rh_iff_zero_horizons_coincide` |
| `zeros_confined` | `lam 2 s` real with square `≤ 8` at every nontrivial zero | `RH.LightCone.rh_iff_zeros_confined` (`Vendor/Whole/Nov16/LightCone.lean`) |
| `zeros_confined_every_base` | `lam p s` real with square `≤ 4p`, every `p > 1` | `RH.LightCone.re_half_iff_confined` |
| `rungs_definite` | every rung `2 < D ≤ 4` definite | `RH.Connections.rungDefinite_all_iff_rh` (`Theorems/`, sealed) |
| `nontrivial_zeros_on_line` | `IsNontrivialZero ρ → ρ.re = ½` | `RH.Counting.D.rh_iff_strip` (`Theorems/`) |
| `strip_zeros_on_line` | `StripZero ρ → ρ.re = ½` | `RH.FoldOrbits.rh_iff_strip` (`Theorems/`) |
| `resonances_quarter` | every pole of `φ` with `0 < Re s < ½` has `Re s = ¼` | `RH.Paths.Scattering.rh_iff_resonances_quarter` (`Theorems/`) |
| `zeros_in_gap` | `slitVar ρ` real and in `[e^{−2 arsinh 1}, e^{2 arsinh 1}]` | `RH.Bootstrap.Kerr.rh_iff_zeros_in_gap` (`Vendor/Whole/Nov16/Bootstrap.lean`) |
| `winding_bound` | some level `ℓ > 1` with all windings `≤ C (√ℓ)^k` | `RH.Bootstrap.Winding.rh_iff_winding_bound` (`Vendor/Whole/Nov16/Winding.lean`) |
| `real_hecke_two_three` | Hecke values at 2 and 3 real at every nontrivial zero | `RH.WalkAngle.TwoPrimes.riemannHypothesis_iff_real_hecke_two_three` (`Vendor/Whole/Nov17/HeckeReality.lean`) |
| `thesis_rh` | `RH.Thesis.RiemannHypothesis` | `RH.Connections.thesisRH_iff_rh` (`Theorems/`) |

`HorizonWindow` and `LightCone` were taken from their sealed copies under `Vendor/Whole/Nov16/`, not from
`intake/raw/plans_2026-11-16/thesis_holonomy/`.

## Theorems

- `kerrPicture_of_rh : RiemannHypothesis → KerrPicture` (each field by the forward direction).
- `rh_of_kerrPicture : KerrPicture → RiemannHypothesis` (from `zero_horizons_coincide` alone).
- `kerrPicture_iff_rh : KerrPicture ↔ RiemannHypothesis`.
- `kerrPicture_of_everyCharacter : RH.AlpoClose.EveryCharacter → KerrPicture` (through
  `RH.AlpoClose.riemannHypothesis_of_everyCharacter`, `Vendor/Whole/Nov20/AlpoClose.lean`).
- corollaries: `zero_horizons_coincide_of_rh`, `pairs_within_of_rh`, `heat_paid_by_turn_of_rh`, `zeros_confined_of_rh`.
- `kerrPicture : KerrPicture := kerrPicture_of_rh RH.riemann_hypothesis` (the repository's root).

## Axioms (as printed, `axioms.out`)

```
'RH.KerrOfRH.kerrPicture_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrOfRH.rh_of_kerrPicture' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrOfRH.kerrPicture_iff_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrOfRH.kerrPicture_of_everyCharacter' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrOfRH.zero_horizons_coincide_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrOfRH.pairs_within_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrOfRH.heat_paid_by_turn_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrOfRH.zeros_confined_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrOfRH.kerrPicture' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

`kerrPicture`'s `sorryAx` is the root's one open statement (`RH.riemann_hypothesis` through its solution's open
nodes); everything else is standard axioms only.

## Left out

- `WireKerr` (intake, named in STATE's Kerr row): no `rh_iff_…` equivalence named for it.
- `RH.Bootstrap.StepThree` (Kerr flip `kerr_flip_term`, `ergo_touch`, `flip_is_half_period`, …), `kerrRung_pow`,
  `winding_rung`, `prime_is_kappa_ratio`, `spectral_curve_kw`, `isPole_phi_iff`: identities that hold with or without
  RH, not equivalences with it, so not fields.
- `plans_2026-11-16/modular_bootstrap/Midpoint.lean` (intake, no door): its statements hold off the line too.
- One-directional doors (`riemannHypothesis_of_zeros_in_gap`, `riemannHypothesis_of_confined_rungs`,
  `riemannHypothesis_of_power_levels_hecke`, `riemannHypothesis_of_winding_levels`, `dilationRamanujan_iff_ramanujanBound`'s
  `DilationRamanujan`): their conclusions are RH; they add doors into the root, not fields of the picture (each
  equivalence above already gives both directions). `DilationRamanujan` could be added as a field through
  `dilationRamanujan_iff_ramanujanBound` if wanted.
