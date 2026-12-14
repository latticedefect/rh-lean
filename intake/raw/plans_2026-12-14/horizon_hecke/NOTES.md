# horizon_hecke: the black hole's horizon equation is a Hecke factor, in every dimension (2026-12-14)

Tom, 2026-12-14: "put the horizon Hecke factor in the tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean`, module
`Vendor.Whole.Dec14.HorizonHecke.HorizonHecke`, namespace `RH.HorizonHecke`, imported by `Vendor.lean`. It imports
`RH.BoostRotation` and `RH.ClassGaugeBridge` and Mathlib. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.HorizonHecke.HorizonHecke`; `Axioms.lean` here prints the axioms of its 34 theorems into
`axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Source

`new-physics/thesis_final`, Chapter 12 §12.4.1d (`12_cosmology_gravity/chapter.md`, lines 2675–2690), and its
`lean/Framework/Substrate/HagedornGibbsBias.lean` (`hp_general_dimension`, `hp_degree_dimension`,
`hp_gap_floor_is_window`; the same file is in intake at `raw/thesis_final_2026-11-17/lean/Framework/Substrate/`, byte for
byte). There the dictionary is three polynomial identities. Here the temperature is a function of the horizon radius and
the minimum, the Hawking–Page point and the two bridges are proved. The temperature `4πRT = dρ + (d − 2)/ρ` of the
AdS–Schwarzschild hole and the Hawking–Page radius `r₊ = R` are the standard ones (Hawking–Page 1983, Witten 1998).

The tree already had the `q = 2` case in the old RH framing (`RH.HorizonWindow`, `Vendor/Whole/Nov16/HorizonWindow.lean`:
the rung temperatures `2^(D/4) + 2^(1−D/4)`, its physics in the docstring only) and the photon at the touch
(`RH.HeckeTouch`). This module is the general dimension, with the physics stated as theorems.

## What it says

In `AdS_{d+1}`, `d > 2`, horizon radius `r₊ = ρR`: `heat d ρ = 4πRT`, `degree d = q = d/(d − 2)`,
`hecke d ρ = λ = 4πRT/(d − 2)`.

| Theorem | Statement |
|---|---|
| `hecke_eq` | `λ = qρ + 1/ρ` |
| `horizon_is_hecke_factor`, `horizon_iff_root` | the horizon equation is the Hecke factor `1 − λρ + qρ² = 0`; at a given temperature the horizon radii are exactly its roots |
| `hecke_spectral` | `ρ = q^(s−1)` gives `λ = q^s + q^(1−s)`, the Hecke eigenvalue of spectral parameter `s` |
| `hecke_exchange`, `exchange_spectral` | the small and large holes at one temperature are exchanged by `ρ ↦ 1/(qρ)`, which is `s ↦ 1 − s` |
| `hecke_cosh` | the horizon radius is a rapidity: `λ = 2√q cosh(η + log ρ)`, `η = ½ log q` |
| `hecke_sub_ramanujan`, `ramanujan_le_hecke`, `hecke_eq_ramanujan_iff`, `hecke_min` | the minimum temperature is the Ramanujan bound: `λ − 2√q = (√q ρ − 1)²/ρ ≥ 0`, equality only at `ρ = 1/√q`, where the two horizons coincide |
| `heat_min` | `4πR T_min = 2√(d(d − 2))` |
| `freeEnergy_neg_iff`, `freeEnergy_one` | the free energy against thermal AdS, `ρ^(d−2)(1 − ρ²)` up to a positive factor, is negative exactly when `ρ > 1`: the Hawking–Page point is `ρ = 1` |
| `hecke_one`, `heat_one`, `hawkingPage_is_vacuum_boost` | at Hawking–Page `λ = q + 1 = 2√q cosh η`, the photon, the vacuum boost of `RH.BoostRotation`; `4πR T_HP = 2(d − 1)` |
| `window_eq_gap_floor`, `heat_window` | the window between the two temperatures is the gap floor `(√q − 1)²` (`RH.BoostRotation.gap_ge`); `4πR(T_HP − T_min) = (d − 2)(√q − 1)²` |
| `temp_ratio` | `T_min/T_HP = 2√q/(q + 1) = sech η`, the time dilation |
| `r1_couplingStar_eq_temp_ratio` | at the class–gauge coupling `β*(q)` of `RH.ClassGaugeBridge` the one-link `SU(2)` spin-½ ratio is `T_min/T_HP` |
| `matter_le_hecke` | every Ramanujan matter value `|λ| ≤ 2√q` is at or below the coldest black hole |
| `photon_cost` | the photon's cost per flip `1/(q + 1) = (d − 2)/(2(d − 1))` |
| `degree_int` | the degree is a whole number only for `(d, q) = (4, 2)` and `(3, 3)` |
| `degree_four`, `degree_three`, `temp_ratio_ads5`, `temp_ratio_ads4`, `photon_cost_ads5`, `photon_cost_ads4` | `AdS₅`: `q = 2`, `T_min/T_HP = 2√2/3`, cost `1/3`; `AdS₄`: `q = 3`, `√3/2`, `1/4` |

## Readings, not proved

* The two whole-number cases give the class–gauge couplings a place: `β*(2)` (12.98, `plans_2026-12-13/class_gauge_bridge/NOTES.md`)
  is the `AdS₅` hole, `β*(3)` the `AdS₄` hole. The comparison for the `β*(2)` negative (not the lattice crossover near 2.3)
  should be the thermal transition of a gauge theory on `S³`, the boundary of `AdS₅`, not the `SU(2)` lattice crossover at
  time extent 4. Not tested.
* Small and large holes as `s` and `1 − s`: the functional equation is the exchange of the two horizons. The physical
  unstable branch (small hole) is `s < ½`, the stable branch `s > ½`.
