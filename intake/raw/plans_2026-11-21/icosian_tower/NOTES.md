# icosian_tower (2026-11-21): ym_gap's Iwasawa tower of the icosians, brought into rh-lean

Tom: "ymgap just did the iscoawaw towers", "we should have this here", "also we seem to have forgotten about the dilation and
the ricci flow".

`IcosianTower.lean` (namespace `RH.IcosianTower`): copied from new-physics `ym_gap/YMGap/IcosianTower.lean` at `266746aa1`
(read end to end), Mathlib only, compiled here with `lake env lean` (6 s; `IcosianTower.out`: `haveI` style lints only, every
printed theorem on `[propext, Classical.choice, Quot.sound]`). Changed (header comment): the namespace; ym_gap's import of
`YMGap.IcosianBaseChange` dropped; its last section (`tower_of_family`, `tower_of_weil`, on ym_gap's `HalfStepFamily`,
`TwoIsogenyLevel`, `WeilEveryLevel`) replaced by `tower_of_level_bound`, the levels' bound `λ² ≤ 8` as the hypothesis (rh-lean's
`RH.ExponentEveryLevel.rung_every_level` and `RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan` supply it from the FLT statements of
`ramanujan_every_level`; that chain is not compiled in this checkout).

What it states (ym_gap's account, checked against the Lean): the layers `layer n = maximalRealSubfield ℚ(ζ_{5^{n+1}})` (the
cyclotomic `ℤ₅`-tower over `ℚ(√5)`; their degree `2·5ⁿ` is classical, not proved); `icosian_definite` (the Hamilton algebra
`(−1,−1)` totally definite over any field with a real embedding); `v5_sixteen`, `v5_four`, `two_pow_full`, `two_pow_half`,
`two_order` (2 a primitive root mod every `5^{n+1}`), `two_inert`; the rungs `dk`, `pw_eq_dk`, `dk_map`, `dk_comp`
(`dk(dk(λ,q,m), q^m, k) = dk(λ,q,mk)`), `dk_cos`, `rung_angle`, `dk_sq_le`; `towerRung λ n = dk λ 2 (2·5ⁿ)` (the eigenvalue
at 2 base-changed to the inert prime of norm `2^{2·5ⁿ}`), `towerRung_zero` (`λ² − 4`), `towerRung_succ` (one layer up is the
fifth rung), `towerRung_sq_le` and `tower_of_level_bound` (Ramanujan at every layer from `λ² ≤ 8`); `IwasawaZero`
(`5 ∤ h(layer n)` for every `n`, classical, a named statement) and `iwasawa_invariants_zero` (then `μ = λ = ν = 0`).

Against the record:
- This is a tower of fields over the golden level (`ℚ(√5) ⊂ ℚ(ζ₅)`), the 5-power cyclotomic tower; `RH.IwasawaNode`'s `VWin`
  is the outside tree's 2-power cyclotomic tower with the Ш lengths of Tate twists. They are different towers and different
  modules (class groups here, `Ш¹(ℚ_l/ℤ_l(e))` there; the twist `e = 1` at `l = 5` is where they meet, by Kummer theory, not
  written).
- Each layer is a per-level statement carried up: the levels' eigenvalue at 2 inside its bound at every layer. As with the
  Brandt towers, it does not by itself say how the levels add in N4's sum (`what_we_have/SURVEY.md` §3).
- The dilation: a layer multiplies the angle at 2 by 5 (`dk_cos`), so layer `n` is the dilation `log N(𝔭₂) = 2·5ⁿ log 2`; for
  `ζ`'s zero `γ` the same angle is `γ · 2·5ⁿ log 2`. The record's dilation doors ask the same inequality of `ζ`'s Weil form on
  windows: `RH.OneSided.riemannHypothesis_iff_dilationRamanujan` (every dilation `t > 0`), `RH.BoundGivesHeat.
  riemannHypothesis_of_ramanujanAt` (one prime, the dilation `log q`), `RH.SecondDiffDoor.rh_iff_secondDiff` (one step `h`).
  The tower supplies the levels' side at the dilations `2·5ⁿ log 2`; `ζ`'s side at those dilations is the open input
  (joined in `TowerDilation.lean`, below).
- The Ricci flow: `RH.RicciHorth` (`Vendor/Whole/Nov16/RicciHorth.lean`: the flow on each Brandt level tends to the
  photon, `ramFlow_tendsto_eichler`; gap `3 − 2√2`), a per-level statement; the transfer to `ζ` was tested and negative
  (`2026-10-29_flow_entropy`, `2026-10-31_ricci_levels`, LIVE_PROOF §8). Not joined to the tower here.

## TowerDilation.lean: the tower joined to the dilation doors

Tom: "Join tower to dilation". `TowerDilation.lean` (namespace `RH.TowerDilation`) imports `IcosianTower` (compiled to
`.lake/icosian_tower_scratch/IcosianTower.olean` by `build.sh`) and the Vendor modules `Vendor.Whole.Nov19.BoundGivesHeat`,
`Vendor.Whole.Nov19.SecondDiffDoor`; `sh intake/raw/plans_2026-11-21/icosian_tower/build.sh` (10 s), output `TowerDilation.out`:
five theorems, no `sorry`, each on `[propext, Classical.choice, Quot.sound]`.

- `layerNorm n = 2^{2·5ⁿ}` (the norm of the inert prime above 2 in layer `n`), `layerDilation n = log layerNorm n`,
  `layerDilation_eq` (`= 2·5ⁿ · log 2`).
- `heckePair_layer`: for every `ρ : ℂ`, `heckePair (layerNorm n) ρ = dk (heckePair 2 ρ) 2 (2·5ⁿ)`. `ζ`'s pair `N^ρ + N^{1−ρ}`
  at the layer is the tower rung of its pair at 2, by the recursion `RH.IcosianTower.towerRung` runs on the levels' eigenvalue
  (`pw_eq_dk` with `a = 2^ρ`, `b = 2^{1−ρ}`, `ab = 2`). The zero and the level go up the tower by the same map.
- `riemannHypothesis_of_tower_pairsWithin`, `rh_iff_tower_pairsWithin`: `RiemannHypothesis ↔ ∀ ξ-zero ρ, ∀ n,
  PairWithin (layerNorm n) ρ` (`|N^ρ + N^{1−ρ}|² ≤ 4N`). Layer `n` clears the zeros with `|Re ρ − ½| ≥ 1/(2·5ⁿ log 2)`
  (`not_pairWithin_of_band`); no one layer decides (`exists_offLine_pairWithin`). The record's `rh_iff_pairsWithin` asks it at
  every prime; the tower's norms alone suffice, because the dilations `2·5ⁿ log 2` go to infinity.
- `rh_iff_secondDiff_layer n`: `RiemannHypothesis ↔ SecondDiffBounded (layerDilation n)`, the window door at each layer's step.
- `level_within_layer`: `λ² ≤ 8 ⇒ towerRung λ n ² ≤ 4·layerNorm n`, the levels' side in the same units.

What it says: at every layer the tower puts the levels' eigenvalue and `ζ`'s zero under the same recursion and the same bound
`4N`. The levels' side is proved from `λ² ≤ 8`; `ζ`'s side at every layer is RH (`rh_iff_tower_pairsWithin`). The join names
the open input as one statement on the tower, `∀ ρ ∀ n, PairWithin (2^{2·5ⁿ}) ρ`, and does not prove it. A level's bound does
not carry to `ζ`'s pair: for `Re ρ ≠ ½`, `heckePair 2 ρ` lies outside `[−2√2, 2√2]`, the interval the levels' `λ` lie in
(its imaginary part is `(2^β − 2^{1−β}) sin(γ log 2)`, and when that vanishes `|heckePair 2 ρ| = 2^β + 2^{1−β} > 2√2`). From the
layer with `|Re ρ − ½| · 2·5ⁿ log 2 ≥ 1` on, its rung is outside the disk `4N` (`not_pairWithin_of_band`). Nothing on the
levels' side constrains which `ρ` occur.
Beside it: `RH.TowerDoors` (`../tower_doors/`, another session) pages the icosian levels `𝔭ⁿ⁺¹` as half-step families at a
split prime; its input is a `DeficitLimit q`, also as strong as RH (`tower_input_iff_rh`).
