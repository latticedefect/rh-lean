# kerr_of_rh: the Kerr picture from any proof of RH

`KerrOfRH.lean` (namespace `RH.KerrOfRH`) bundles the record's equivalences `RiemannHypothesis ↔ X` that read the
zeros of `ζ` as horizon, light-cone, heat and scattering data into one `structure KerrPicture : Prop`.

## How to use it

Given any `h : RiemannHypothesis` (from anyone's proof), `kerrPicture_of_rh h` is the whole picture, and
`(kerrPicture_of_rh h).zero_horizons_coincide` (etc.) is each field alone. `kerrPicture_iff_rh` is the picture as
one equivalence with the root. `kerrPicture_of_everyCharacter` gives it from GRH for Dirichlet characters.

In the tree since 2026-12-13 (CLAUDE.md "The loop"; moved by the phase_independence session, whose ShtukaWire uses it through
alpoge_statements' CompareKerr): `Vendor/Whole/Nov20/KerrOfRH/KerrOfRH.lean`, module `Vendor.Whole.Nov20.KerrOfRH.KerrOfRH`
(`git mv`; no line changed, every import was already a built module). Its importers TopKerr (`plans_2026-11-21/alpo_topshape`)
and PhysicsOfRH (`plans_2026-11-22/physics_of_rh`) import it by that name; CompareKerr follows with its own move.

Check: `lake build Vendor.Whole.Nov20.KerrOfRH.KerrOfRH` (about 8 s). `Axioms.lean` (this folder) imports it and prints
`#print axioms` for its 9 theorems, `lake env lean intake/raw/plans_2026-11-20/kerr_of_rh/Axioms.lean`, saved in
`axioms.out`: all `[propext, Classical.choice, Quot.sound]`.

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

## KerrMechanism: the unconditional part

`KerrMechanism.lean` (namespace `RH.KerrMechanism`) bundles the identities of the same Kerr dictionary that hold with
or without RH: six sub-structures `: Prop`, each field exactly the statement of a named theorem (universally closed
over its variables and hypotheses), and `structure KerrMechanism : Prop` with the six as fields. Each
`<group>_holds` proves its sub-structure field by field as `@<source theorem>`, so Lean checks every copied statement
against its source; `theorem kerrMechanism : KerrMechanism` takes no hypothesis. `KerrPicture` (above) is the part
equivalent to RH.

The field statements are copied as text from the sources by `scratch/gen.py` (with `scratch/extract.py`,
`scratch/header.txt`, `scratch/footer.txt`): `/usr/bin/python3 intake/raw/plans_2026-11-20/kerr_of_rh/scratch/gen.py .
> intake/raw/plans_2026-11-20/kerr_of_rh/KerrMechanism.lean` from the repository root. Each group is in a section that
opens its sources' namespaces, so the copied text resolves as it does in the source. Section variables of the source
are written back in front (`{x y : ℝ}` for `KerrOrbits`' section `Two`, `{q : ℕ}` for `GoldenTree`).

### Fields by group (field = source theorem's own name)

- `KerrRung` (`kerrRung_holds`): from `RH.Bootstrap.StepThree` (`Vendor/Whole/Nov16/StepThree.lean`):
  `kerr_one_add_poisson`, `kerr_flip_term`, `kerr_flipped_term_pos`, `kerr_poisson_twist`, `rung_touch`,
  `euler_pole_at_touch`, `touch_is_photon`, `flip_is_half_period`, `kerr_range_flip_disjoint`; `ergo_touch` from
  `RH.KerrComplexTime` (`Vendor/Whole/Nov07/KerrComplexTime.lean`; it is not in `StepThree`); from
  `RH.Bootstrap.Winding` (`Vendor/Whole/Nov16/Winding.lean`): `prime_is_kappa_ratio`, `winding_rung`, `winding_touch`,
  `loop_boltzmann`, `kerrRung_two`, `kerrRung_pow`, `kerrRung_winding`; `RH.Bootstrap.Kerr.spectral_curve_kw`
  (`Vendor/Whole/Nov16/Bootstrap.lean`); `RH.Paths.Scattering.isPole_phi_iff` (`Theorems/`, frozen statement with its
  solution; standard axioms); from `RH.HawkingPage`: `yRung_eq_tanh_touch` (Boltzmann variable = `tanh` of half the
  touching angle), `sech_betaRung` (`sech(β/2) = κ₋`), `tanh_betaRung` (`tanh(β/2) = Ω₋`), `kw_duality`,
  `yRung_eq_dual`, `twist_dual_rung`; from `RH.HorizonWindow` (sealed copy `Vendor/Whole/Nov16/HorizonWindow.lean`):
  `hecke_factor_split`, `horizons_coincide_iff`, `rungTemp_eq`, `rungTemp_reflect`, `rungTemp_four`,
  `rungTemp_lt_three_iff`, `minTemp_lt_rungTemp_iff`, `window_iff`.
- `ZeroPairKinematics` (`zeroPairKinematics_holds`): from `RH.BoundGivesHeat` (`Vendor/Whole/Nov19/BoundGivesHeat.lean`):
  `normSq_heckePair`, `pairWithin_iff`, `pairWithin_onLine`, `not_pairWithin_of_band`, `band_of_pairWithin`,
  `exists_offLine_pairWithin`, `lap_heckeW`; from `RH.LightCone` (sealed copy `Vendor/Whole/Nov16/LightCone.lean`):
  `re_half_iff_confined`, `lam_real_eq_cosh`, `rest_frame`, `lightCone_cover`.
- `Ladder` (`ladder_holds`), intake `plans_2026-11-17/ym_gap_newer`: `YangMills.KerrOrbits.horizon_factor`,
  `ladder_ge_four`, `ladder_eq_four_iff`; `YangMills.LadderBridge.ladder_sub_four`, `four_lt_ladder`, `ladder_param`,
  `ladder_pow`, `ladderS_two`, `ladderS_three`, `ladderS_four`, `ladderS_six`, `two_lt_edge`;
  `YangMills.QuaternionLadder.ladderOf_le_four`, `rotEnergy_eq_normSq`, `one_le_normSq_sub_one`, `unit_corner`.
- `RungLattices` (`rungLattices_holds`), `RH.HawkingPage`: `rung_four_is_Z4`, `rung_eight_is_E8`, `e8_glue_all_shells`,
  `triality`, `e8_glue_three`, `rung_join`, `rung_count`, `hagedorn_iff_count`, `letters_hasSum`, `letters_dirichlet`,
  `letters_dirichlet_twisted`.
- `GoldenLadder` (`goldenLadder_holds`), intake `ym_gap_newer`: `YangMills.GoldenTree.goldenWeight_pos`,
  `goldenWeight_lt_one`, `golden_trace`, `golden_sub`, `golden_amplitude`, `golden_gap`, `kerr_weight`,
  `amplitude_fixed_point`, `golden_kernel`, `golden_greens_function`, `golden_fold`; `YangMills.E8Block.Ico.three_term`
  (`A(φx) + A(φ⁻¹x) = 3A(x)`), `A_up_mul_A_down` (`A(φx)A(φ⁻¹x) − A(x)² = N(x)`), `A_sq_le`, `N_up`, `N_down`,
  `par_up`, `perp_up`, `N_eq_par_mul_perp`; from `GoldenArithmetic.lean`: `golden_gap_eq_regulator`,
  `golden_amplitude_eq_discr`, `golden_residue_eq_dedekind`, `golden_residue_eq_LFunction`.
- `Coin` (`coin_holds`), `RH.CoinDoor` (`Vendor/Whole/Nov19/CoinDoor.lean`): `coin_eq`, `coin_eq_zero_iff`, `owed_finite`.

### How it was compiled

`sh intake/raw/plans_2026-11-20/kerr_of_rh/test.sh` (repository root; about 7 s; no output, exit 0):
`LEAN_NUM_THREADS=4 lake env lean` with the search path of `ym_gap_newer/test.sh` (`.lake/intake_build_ymnewer/`,
then the built modules, `.lake/intake_build_ympencil/`, `.lake/intake_build/`, `.lake/intake_ym/`). The six intake
modules were already compiled there (Nov 17); nothing was recompiled, built or sealed. They import together with the
`Vendor.Whole.*` and `Theorems.*` modules (`scratch/imports_smoke.lean`).

### Axioms (as printed, `axioms_mechanism.out`, from `scratch/KerrMechanism_axioms.lean` = the file plus `#print axioms`)

```
'RH.KerrMechanism.kerrRung_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrMechanism.zeroPairKinematics_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrMechanism.ladder_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrMechanism.rungLattices_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrMechanism.goldenLadder_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrMechanism.coin_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.KerrMechanism.kerrMechanism' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Left out

- No named source had `sorryAx`; nothing was left out for an import that could not be combined.
- Doors and equivalences with RH in the same sources (they belong to `KerrPicture` or are doors into the root, not
  identities): `rh_iff_ramanujanAt`, `rh_iff_ramanujanBound`, `rh_iff_pairsWithin`, `riemannHypothesis_of_ramanujanAt`,
  `riemannHypothesis_of_ramanujanBound` (BoundGivesHeat); `rh_iff_coin_pays`, `riemannHypothesis_of_flips_pay`
  (CoinDoor); `rh_iff_zeros_confined` (LightCone); `rh_iff_zero_horizons_coincide`, `rh_iff_window_rungs`
  (HorizonWindow); `rh_iff_winding_bound`, `riemannHypothesis_of_winding_bound`,
  `riemannHypothesis_of_power_levels_hecke`, `riemannHypothesis_of_winding_levels` (Winding);
  `rh_iff_confined_rungs`, `rh_iff_strictly_confined_rungs`, `riemannHypothesis_of_confined_rungs`,
  `rh_iff_flips_le_oneLoopFloor`, `rh_iff_primeTrace_le_oneLoop`, `rh_iff_pullback_and_exceptional`,
  `duality_preserving_refutes_rh` (HawkingPage).
- Not taken (unconditional, not named in the request, can be added the same way): the rest of the unconditional
  theorems of these files, for example `HawkingPage.confined_iff`, `hagedorn_iff_photon_rung`, `dualRung_*`;
  `GoldenTree.golden_residue`, `greens_function`, `tree_fold`, `sqrt_goldenWeight`; `E8Block.Ico.N_mul`, `mul_phi`;
  `KerrOrbits` orbit statements (`photonOrbit_of_angle`, `extremal_meet`); `LadderBridge.rot_doubled`, `hyG_*`.
