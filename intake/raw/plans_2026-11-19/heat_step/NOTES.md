# heat_step: each zero pair pays its heat with its own cold (2026-11-19)

Tom, 2026-11-19: "okay but this could tie in", "okay write that down and wire it in please", "connes also has a thermo route to
Rh now all lelves should be good also there shoul dbe other doors that need positivty = ramajaun bound at all levels".

## The reading

ym_gap `YMGap/ZeroPair.lean` (new-physics, read-only here): with time `t = log x` a zero `β + iγ` and its mirror grow like
`x^β`, `x^{1−β}`; their velocity is `tanh((β − ½) log x)`, zero exactly on the line, where the pair is the extremal hole of
temperature zero (`velocity_eq_hawking`: velocity `= 4π r₊ T`); for a family of half-steps the bound of Ramanujan is exactly
that one averaged half-step gives up at least the squared velocity of its pair times its square norm
(`HalfStepFamily.ramanujan_iff_heat`, `heat_per_flip`; at level 167, norm 2, with no hypothesis, `level167_two_heat`).

On the `ζ` side the same split is the record's: a zero `ρ` of `ξ` pays `coshPart g ρ² − sinhPart g ρ²` into the Weil form of a
window `g` (`RH.EFBridge.offLineSum_eq`, sealed), `sinhPart` carrying `sinh((Re ρ − ½) t)`. The cold of the pair is
`coshPart²`, its heat `sinhPart²`; on the line the heat is zero.

## In Lean: `HeatStep.lean` (`RH.HeatStep`)

Compiled with `lake env lean` (imports only built modules); no errors, no warnings; the three printed theorems on
`[propext, Classical.choice, Quot.sound]`.

* `heat g ρ = sinhPart g ρ²`, `cold g ρ = coshPart g ρ²`; `PaysHeatAt x`: on every window of level `x` with pole moment zero,
  every zero of `ξ` off the line has heat at most its cold.
* `weilForm_nonneg_of_paysHeat` (through the sealed `weilForm_eq_onLine_add_offLine`, `offLineSum_eq` and the frozen
  `RH.RungRoute.xiDivisor_nonneg`): then the Weil form is nonnegative there; `pfLevel_of_paysHeat`.
* **`riemannHypothesis_of_paysHeat`**: `PaysHeatAt n` at every integer `n ≥ 4` gives RH (through the frozen
  `riemannHypothesis_of_pfLevel_ge_four`); `paysHeat_of_rh`; **`rh_iff_paysHeat`**.

Open input: `PaysHeatAt n` for `n ≥ 4`, every off-line pair paying its heat with its own cold at every level.

## What it ties to in the record

* The detection tests (`plans_2026-11-19/detection_height/scratch/velocity.py`): a hot pair (`δ = β − ½ ≠ 0`) is seen at its
  height band, at a velocity at detection that falls with `δ` (0.62 at `δ = 0.4` to 0.010 at `δ = 0.005`, height 46.2): the
  ladder reads any pair hotter than a threshold that falls about tenfold every two levels.
* The Ramanujan bound at every level is already the input of sealed doors:
  - `RH.Companion.RamanujanBound` (`Definitions/Def_RH_Triangle_Companion.lean`): at every prime `p` and level `y`,
    `weilForm y (heckeW p v) ≤ 4p · weilForm y v` on photon-free windows `v` (with `heckeW p v` a window); doors
    `RH.WiringAuto.door_68`, `door_72`, `door_316` (with `PhotonFreePositivity` and `WeilTriangle`). In the walk's words,
    `4p·W(v) − W(T_p v) ≥ 0` is the heat a Hecke step at `p` gives up.
  - `RH.OneSided.DilationRamanujan` (`Vendor/Whole/Nov18/RamanujanDoor.lean`): `weilForm y (dilSym t v) ≤ 4 · weilForm y v`
    at every dilation; door `riemannHypothesis_of_dilationRamanujan`.
  - Brandt-tower doors (a `BrandtTower` with a Gram realisation of the Weil form): `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`
    and its `Wire` variant, `RH.WiringAuto.door_505`, `door_506`, `door_521`, `door_522`, `TestA.rh_of_eichlerGram_even`,
    `RH.WiringPass.riemannHypothesis_of_brandt_hilbertPolya`.
* Not in Lean: a statement joining `PaysHeatAt` to `DilationRamanujan`; `RamanujanBound` giving `PaysHeatAt` back; the Brandt
  doors' Gram realisation (the record's `2026-11-14_linear_gram`, NEG; this day's `twisted_gram/` tests, a Gram multiplies over
  primes where the form adds); Connes's thermodynamic route (named by Tom, not read here for a door).

## The join with the Ramanujan bound: `HeatRamanujan.lean` (`RH.HeatRamanujan`)

Tom, 2026-11-19: "okay join it prove it", "make it public". Compiled with `lake env lean`; no errors, no warnings; sealed whole
(`Vendor/Whole/Nov19/HeatRamanujan.lean`, 7 theorems, none outside `[propext, Classical.choice, Quot.sound]`); it loads with the
other 173 whole-file modules.

* `explicitFormula_windows`: EFBridge's explicit formula (`RH.Thesis.Assembly.explicit_formula_windows_weighted`, private in
  the sealed file) restated publicly here through `open private … from Vendor.Whole.Nov05.EFBridge`; the sealed file is unchanged.
  `summable_onLine`: the zeros on the line, `m_ρ ĝ(γ)²`, are summable on every window.
* **Window join.** `ramanujanBound_of_rh`: under RH every zero pays `ĝ(γ)²`, and the Hecke step multiplies it by
  `4p cos²(γ log p) ≤ 4p` (`cosTransform_heckeW`), so `W(T_p v) ≤ 4p · W(v)` at every prime `p` and level `y > 1`: this is
  `RH.Companion.RamanujanBound`. **`ramanujanBound_of_paysHeat`**: `PaysHeatAt n` at every `n ≥ 4` gives it (through
  `riemannHypothesis_of_paysHeat`). It is the input of `WiringAuto.door_68`, `72`, `316`, which also take `PhotonFreePositivity`
  and `WeilTriangle`.
* **Zero-level join.** `pairSum q β = q^β + q^{1−β}`; `pairSum_sq_le_iff`: for `q > 0`, `q ≠ 1`,
  `(q^β + q^{1−β})² ≤ 4q ↔ β = ½`, from `(q^β + q^{1−β})² = 4q + (q^β − q^{1−β})²`; `heat_eq_zero_of_onLine`; **`rh_iff_ramanujan_pairs`**:
  RH holds exactly when every zero's pair is within the bound at every prime.
* What it does not give: the window join runs one way (heat ⇒ RH ⇒ bound). The zero-level door is decided by one prime: the
  proof of `⇐` uses only `p = 2`, so it restates RH zero by zero and does not add an input.
