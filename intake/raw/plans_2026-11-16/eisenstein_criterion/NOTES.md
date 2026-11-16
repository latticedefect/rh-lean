# `WeilCriterionE` with no explicit formula (2026-11-16)

Tom: "and next". The `ℚ(√−3)` route's door (`RH.EisChain.riemannHypothesis_of_pfLevelE`, sealed in unit 63) had two inputs:
`WeilCriterionE` (an off-line zero of `ξ` gives an even window of zero pole moment on which `weilFormE` is negative; the
explicit formula of `L(·, χ₋₃)`, not in Lean) and `PFLevelE` at every level. This folder proves `WeilCriterionE` the way
`plans_2026-11-16/qi_criterion/` proved `WeilCriterionK`, with the `L`-function pieces written once for a general character.

## What is proved (`test.sh`, no errors, no warnings; every theorem on `[propext, Classical.choice, Quot.sound]`)

| file | statement |
|---|---|
| `ChiGen.lean` (Mathlib only) | for any nontrivial Dirichlet character `χ` with real values `c`: `LFunction_eq` (`L(s, χ) = s ∫₁^∞ S(x) x^(−s−1) dx` on `Re s > 0` when the partial sums `S` are nonnegative and bounded), **`LFunction_ne_zero_of_real`** (then, with `c(1) = 1`, `L(t, χ) ≠ 0` at every real `t > 0`); for `|c| ≤ 1`: `transform_psiGen` (`s ∫₁^∞ v^(−s−1) ψ(v, χ) dv = −L′/L`), `dilate_transform_gen`, `transform_dilAvgGen` |
| `ChiNeg3.lean` | `chi3_ofReal` (Mathlib's quadratic character of `ZMod 3`, the record's `RH.PhotonSector.chiNeg3`, has the real values `RH.EisChain.chi3`); `sum_chi3_eq` (the partial sums are `1` for `n ≡ 1 (mod 3)`, else `0`); **`LFunction_chiNeg3_ne_zero_of_real`** |
| `GenDoor.lean` | **`ne_zero_of_oneSided_dilAvgGenZ`**, **`ne_zero_of_oneSided_dilAvgPGenZ`**: for such a `χ` with no zero of `L(·, χ)` at real points right of `½`, a one-sided bound `σ · (dilAvg(P) k w x + dilAvgGen c k w x) ≤ C x^(½+e)` gives `ζ(s) · L(s, χ) ≠ 0` wherever `Re s > ½ + e` and `dilMult k w s ≠ 0` (the `ℚ(i)` door `QiDoor` with the character as a parameter) |
| `EFarPairing.lean` | `weilFormE_le_of_poleFree` (`weilFormE ≤ 2 weilForm + 2 (primeComb − primeCombChi3) + (π + log 3) ∫ g²` on even pole-free windows); **`pfE_far_bound`**: `PFLevelE` at every level bounds `−x^(−½)(dilAvgP + dilAvgGen chi3)` on the mirror window (the general lemmas of `KFarPairing` used as they are) |
| `ECriterion.lean` | **`leta0_ne_zero_of_pfLevelE`**: `PFLevelE x` for every `x > 1` gives `L(η₀, s) = ζ(s) · L(s, χ₋₃) ≠ 0` on `Re s > ½`; **`weilCriterionE : RH.EisChain.WeilCriterionE`**; `riemannHypothesis_of_pfLevelE`, `riemannHypothesis_of_pfLevelE_ge_three` |

## What is not proved

- The route's open input: `PFLevelE n` for every `n ≥ 3` (levels `≤ 2` are sealed; measured minima 1.26, 0.52, 0.14 at
  3, 4, 5, `2026-11-12_rung_minus3`). It asks for RH and GRH for `χ₋₃` together; it is RH-strength.
- Other fields: `ChiGen` and `GenDoor` take any character with nonnegative bounded partial sums; a field's form, its
  kernel difference and its far pairing are what each new field needs.

## Sealed (2026-11-16, Tom: "Yes, seal it")

One pass for the route, `scripts/seal_whole.py seal ChiGen ChiNeg3 GenDoor EFarPairing ECriterion` (`Vendor/Whole/Nov16/`);
everything else in their closure was already in the build (`KFarPairing` and the far-pairing files whole, Nov15; the
unit-62 one-sided files; `EisensteinChain`, unit 63). `lake build Vendor` passes; the axiom check reads 115 whole-file
modules, 2,246 theorems, none outside the standard axioms. The doors now in the build: `RH.EisCriterion.weilCriterionE`
(no input), `leta0_ne_zero_of_pfLevelE` (input: `PFLevelE` at every level), `riemannHypothesis_of_pfLevelE` and
`riemannHypothesis_of_pfLevelE_ge_three` (input: `PFLevelE n` for `n ≥ 3`); the general `RH.ChiGen.ne_zero_of_oneSided_dilAvgGenZ`,
`ne_zero_of_oneSided_dilAvgPGenZ` and `LFunction_ne_zero_of_real` for any nontrivial real character with nonnegative bounded
partial sums. Held: none.
