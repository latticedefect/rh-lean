# band_level_four_t130 — proposal (registered 2026-11-18, before this run)

Tom: "prove SheetExcess at level 4". `SheetExcess 4` is `PFLevel 4` (`RH.Connect.SheetIdentity.pfLevel_iff_sheetExcess`, sealed), and
`PFLevel 4` follows from the thesis band reduction `stability_band_of_finite` at `x₁ = 4` (intake
`plans_2026-11-18/band_level_four/BandFour.lean`, `RH.LevelFour.Band`, its four scalar hypotheses proved there at `T = 130`, `J = 150`,
`λ = 10⁻⁴⁰`). The registered run `2026-11-16_band_level_four` did not reach the block at `x₁ = 4`: at `T = 70` and `T = 90` script 265
stops with `mu = k(T) − 2S < 0` (`−0.531`, `−0.280`), because `S` at `x₁ = 4` carries the tooth `n = 4` (`log 2 / 2`, `S = 1.4710`).
`mu > 0` needs `k(T) > 2.942`, so `T ≳ 120`; `hS` then needs `J ≳ 140`.

## Disclosure
Earlier runs of the idea: `2026-11-08_thesis_band_rerun` (7/2: certified, `λ_cert = 8.649e−11`), `2026-11-16_band_level_four` (this
session, verdict inconclusive: 15/4 at `J = 70` block certified `λ_cert = 2.885e−12` but `hS` false; `x₁ = 4` at `T = 70, 90` and
`x₁ = 9/2` at `T = 70` stop at `mu < 0`), `2026-10-30_band_sweep`, `2026-11-12_breathing_ladder`. A quick test of exactly this run was
made before registering it (`intake/raw/plans_2026-11-18/band_level_four/scratch/q_*.txt`): `x₁ = 4, T = 130, J = 150, prec 200,
N = 320`, mp eigenvectors: block CERTIFIED, `λ_cert = 3.2938e−13`, all five hypotheses true, 138 s; `x₁ = 15/4, T = 70, J = 76`: all
five true. This run repeats both under the receipt.

## QUESTION
At `x₁ = 4, T = 130, J = 150, prec 200, N = 320` (mp eigenvectors), and at `x₁ = 15/4, T = 70, J = 76, prec 200, N = 160`: does 265
report all five hypotheses true, and what is `λ_cert`?

## HYPOTHESIS
H: both runs report `all_hypotheses = true`, with `λ_cert` at `x₁ = 4` equal to the quick test's `3.293805989311407e−13`.

## WHAT WOULD REFUTE IT
The `x₁ = 4` run reports `hlam` false with the block's lowest eigenvalue interval entirely below 0.

## Verdict rule
positive: H. negative: the refutation. inconclusive: anything else.

## Scope
A positive is arb, not kernel: it says the block `RH.LevelFour.Band.Block4` (`10⁻⁴⁰ ‖p‖² ≤ Q(p)` on `polySpace (log 2) 150`,
`T = 130`) holds with room `λ_cert ≫ 10⁻⁴⁰`, so a kernel certificate for it (as `hK_kernel` at 7/2) is worth generating. It does
not prove `Block4`.

## NODES
RH_Stitch_TransferStep_widen_core_ge_three (context only; no statement edited).
