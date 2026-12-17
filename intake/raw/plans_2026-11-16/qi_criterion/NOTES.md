# `WeilCriterionK` with no explicit formula (2026-11-16)

The `ℚ(i)` route's door (`RH.QiChain.riemannHypothesis_of_pfLevelK`) had two inputs: `WeilCriterionK` (an off-line zero of
`ξ` gives an even window of zero pole moment on which the `ℚ(i)` form `weilFormK` is negative) and `PFLevelK` at every level.
`WeilCriterionK` had been reduced to `RH.WCK.ExplicitFormulaChi` (the explicit formula of `L(·, χ₋₄)`, not in Lean,
`plans_2026-11-12/weil_criterion_k/`). This folder proves `WeilCriterionK` outright by the one-sided route of
`plans_2026-11-15/one_sided_riesz/` (positivity bounds one side of the far pairing, Landau's theorem gives zero-freeness),
which for `ℚ(i)` lacked three pieces (`dag/STATE.md`, the `ExplicitFormulaChi` entry): the Landau door for the reader of
`ψ(x) − x + ψ(x, χ₋₄)`, no real zero of `L(·, χ₋₄)` in `(½, 1)`, and the assembly.

## What is proved (`test.sh`, no errors, no warnings; every theorem on `[propext, Classical.choice, Quot.sound]`)

| file | statement |
|---|---|
| `ChiL.lean` (Mathlib only) | `LFunction_chiL_eq`: `L(s, χ₋₄) = s ∫₁^∞ S(x) x^(−s−1) dx` on `Re s > 0`, `S(x) = Σ_{n ≤ x} χ₋₄(n) ∈ {0, 1}` (`sum_chiL_eq`; Abel summation, Mathlib's `LSeries_eq_mul_integral`, on `Re s > 1`; holomorphy of the right side by Mathlib's `mellin_differentiableAt_of_isBigO_rpow`; the identity theorem); **`LFunction_chiL_ne_zero_of_real`: `L(t, χ₋₄) ≠ 0` for every real `t > 0`**; `transform_psiL`: `s ∫₁^∞ v^(−s−1) ψ(v, χ₋₄) dv = −L′(s, χ₋₄)/L(s, χ₋₄)` for `Re s > 2`; `dilate_transform_L` (no boundary term: `ψ(·, χ₋₄) = 0` on `[1, 2)`); `transform_dilAvgL`: the transform of a dilation average is the multiplier `∫₁^w k(u) u^s du` times the transform of `ψ(·, χ₋₄)` (Fubini) |
| `QiDoor.lean` | `readerK`, `tailMellin_readerK` (the transform of the reader of `ψ(x) − ⌊x⌋ + ψ(x, χ₋₄)` is the sum of the two halves); **`ne_zero_of_oneSided_dilAvgK`**: for a continuous weight `k` on `[1, w]`, `1 < w < 2`, one sign `σ`, one exponent `e > 0`, `σ · (dilAvg k w x + dilAvgChi k w x) ≤ C x^(½+e)` for large `x` gives `ζ(s) · L(s, χ₋₄) ≠ 0` wherever `Re s > ½ + e` and `dilMult k w s ≠ 0`; **`ne_zero_of_oneSided_dilAvgPK`**, the same for `ψ(x) − x + ψ(x, χ₋₄)` |
| `QiCriterion.lean` | **`dedekindGaussian_ne_zero_of_pfLevelK`**: `PFLevelK x` for every `x > 1` gives `ζ(s) · L(s, χ₋₄) ≠ 0` for every `s` with `Re s > ½`; **`weilCriterionK : RH.QiChain.WeilCriterionK`**; `riemannHypothesis_of_pfLevelK` (`PFLevelK` at every level gives RH), `riemannHypothesis_of_pfLevelK_ge_four` |
| `QiLevelSix.lean` | `riemannHypothesis_of_pfLevelK_ge_six`: `PFLevelK n` for every integer `n ≥ 6` gives RH (levels 3–5 are the intake certificates) |

## How it goes

- The relation. With `Z = zetaReg · L(·, χ₋₄)`, the transform of the reader satisfies
  `s · Z · T = −K · Z′ + (−K · zetaSing + K − K(0)) · Z` on `Re s > 3`, `K = dilMult k w`: the `ζ` half is the sealed
  `dilReader_rel` and `reader_rel_zero`, the twisted half is `transform_dilAvgL` and `transform_psiL`
  (`L ≠ 0` on `Re s ≥ 1`, Mathlib). That is the relation of the sealed `ne_zero_of_oneSided_general_Z`.
- The real points. `zetaReg ≠ 0` at real `t > ½` (sealed `zetaReg_ne_zero_of_real`) and `L(t, χ₋₄) ≠ 0` at real `t > 0`
  (`ChiL`). Landau's theorem needs these: without them the abscissa of convergence could stop at a real zero.
- The assembly. `pfK_far_bound` (intake, `KFarPairing.lean`) bounds `−(dilAvgP + dilAvgChi)` by `C x^{1/2}` on the mirror
  window of a pole-free piece `p = φ″ − φ/4`, `φ ≥ 0` of length `a = min(1/8, 1/(|Im s| + 1))`, margin `1/8`; the pair's
  multiplier is not zero at `s ≠ 0, 1` (the computation of `PhotonFreeDoor.zeta_ne_zero_of_photonFreePos`, unchanged).
  `WeilCriterionK` follows by contraposition with the sealed `xi_zero_iff` and `leaf_iff_thesisRH`, as
  `exists_photonFree_window_neg_of_offLine` does for `ℚ`.

## What it uses

Mathlib (`DirichletCharacter.LFunction`, `LSeries_twist_vonMangoldt_eq`, `LSeries_eq_mul_integral`, `mellin`); the sealed
unit-62 statements as compiled in `.lake/intake_build` (`OneSidedZ`, `DilationDoor`, `PoleReader`, `RieszReader`,
`OneSidedDoor`, Seth Schultz's Landau lemma); the intake `KFarPairing`, `PhotonFreeDoor`, `MultiplierCover`,
`PieceTransform`, `QiChain`, `DedekindGaussian`; for `QiLevelSix`, `Cover5`. The two forms of `χ₋₄` and of the twisted
reader are the same terms (`chiC_eq`, `dilAvgChi_eq`, by `rfl`).

## What is not proved

- The route's open input: `PFLevelK n` for every `n ≥ 6` (levels 3, 4, 5 are intake certificates; level 6 has no
  certificate in the level-5 shapes, `2026-11-12_qi_six_magicW`). It asks for RH and GRH for `χ₋₄` together; it is
  RH-strength.
- `WeilCriterionE` for `ℚ(√−3)`: the same chain with `χ₋₃`; `ChiL` is written for `χ₋₄` (the partial sums of `χ₋₃` are
  also `0` or `1`, so the positivity argument is the same), and the far pairing of the `ℚ(√−3)` form is not built.
- `ExplicitFormulaChi` itself: no longer needed by the route; still not in Lean.

## Sealed (2026-11-16, Tom: "Yes, seal it")

One pass for the route, `scripts/seal_whole.py seal` with every unsealed file of its closure: `CrossSmooth`, `FarPairing`,
`FarPairingDoor`, `PositivityDoor`, `MultiplierCover`, `PieceTransform`, `PhotonFreeDoor`, `KFarPairing`
(`Vendor/Whole/Nov15/`) and `ChiL`, `QiDoor`, `QiCriterion` (`Vendor/Whole/Nov16/`). `lake build Vendor` passes; the axiom
check reads 110 whole-file modules, 2,207 theorems, none outside the standard axioms. The doors now in the build:
`RH.QiCriterion.weilCriterionK` (no input), `riemannHypothesis_of_pfLevelK` (input: `PFLevelK` at every level),
`riemannHypothesis_of_pfLevelK_ge_four` (input: `PFLevelK n` for `n ≥ 4`); with them the `ζ` doors of the same files
(`riemannHypothesis_of_statPos`, `riemannHypothesis_of_photonFreePos`, `exists_photonFree_window_neg_of_offLine`, the
far-pairing door). `QiLevelSix` (it imports `Cover5`) followed once the level-4 and level-5 certificate chunks that `Cover` and `Cover5`
import were in the tree: below.

## In the tree (2026-12-16)

`QiLevelSix.lean` is in the tree, raw: `Vendor/Whole/Nov16/QiCriterion/QiLevelSix.lean` (`Vendor.Whole.Nov16.QiCriterion.QiLevelSix`),
on `Vendor.Whole.Nov12.QiLevelFive.Cover5`. Axioms: `Axioms.lean` → `axioms.out`. Record: `../../plans_move_2026-12-16/`.
