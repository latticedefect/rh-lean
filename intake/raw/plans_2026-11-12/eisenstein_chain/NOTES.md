# The `ℚ(√−3)` route's chain

Tom 2026-11-12: "wire all of them". `ζ_{ℚ(√−3)} = ζ · L(·, χ₋₃)` is the field of the modular group's order-3 cycle and the October
work's photon target `L(η₀)` (sealed `RH.PhotonSector.Leta0`); measured on the ladder in `compute/receipts/2026-11-12_rung_minus3`
(positive: locks in order, the slide, an even ground state; photon-free minimum 2.19 at level 2, 1.26 at 3, 0.52 at 4).

`EisensteinChain.lean`, compiled at the pin against the intake modules `DedekindGaussian`, `QiChain` (`test.sh`;
`EisensteinChain.out`: no errors, no warnings, nine axiom lines `[propext, Classical.choice, Quot.sound]`). Namespace `RH.EisChain`.

| statement | what it says |
|---|---|
| `chi3`, `archKernelChi3`, `primeCombChi3`, `weilFormChi3`, `weilFormE`, `PFLevelE`, `GapE` | the form of `ζ_{ℚ(√−3)}` built as `RH.Plans.DedekindGaussian.weilFormK` is (kernel `archOdd + log 3`, weights `Λ(n)(1 + χ₋₃(n))`) |
| `archKernelChi3_sub_archKernel` | `k_χ − k = π sech(πτ) + log 3` |
| `chi3_two`, `weightE_nonneg` | 2 is inert; the weights are `≥ 0` |
| `primeCombChi3_eq_of_le`, `weilFormE_eq_of_le`, `isWindow_mono`, `pfLevelE_mono` | monotonicity in the level |
| `combs_two`, **`weilFormE_two_ge`** | on a pole-free level-2 window, `2 weilForm 2 g + log 3 · ‖g‖² ≤ weilFormE 2 g` |
| **`gapE_le_two`**, **`pfLevelE_le_two`** | gap `log 3` and positivity at every level `1 < x ≤ 2`, unconditional (with the sealed `photonFree_le_two`) |
| `combs_three_cancel` | at level 3 the two combs cancel (2 inert, 3 at the edge): the level-3 form is archimedean |
| `WeilCriterionE` | the one stated hypothesis: an off-line zero of `ξ` gives a pole-free window with `weilFormE < 0` |
| `thesisRH_of_pfLevelE`, `riemannHypothesis_of_pfLevelE`, **`riemannHypothesis_of_pfLevelE_ge_three`** | `WeilCriterionE` and `PFLevelE n` for every integer `n ≥ 3` give Mathlib's RH |
| `riemannHypothesis_of_Leta0_ne_zero` | `L(η₀)` zero-free on `Re s > ½` gives RH |

Why level 3 is not discharged as `ℚ(i)`'s was: the analogous bound gives `weilFormE 3 ≥ 2 weilForm 3 + (log 3 − 2√2 log 2) ‖g‖²`,
and `log 3 − 2√2 log 2 ≈ −0.86 < 0`, while `ζ`'s own level-3 margin is only `9.5·10⁻⁴`. The measured `ℚ(√−3)` minimum at level 3 is
1.26, so a dual certificate as for `ℚ(i)` levels 4 and 5 should fit (the form has no prime term there, `combs_three_cancel`).

Open inputs: `WeilCriterionE` (the explicit formula of `L(·, χ₋₃)`, the same port as `ℚ(i)`'s `WeilCriterionK` with conductor 3),
and `PFLevelE n` for every `n ≥ 3` (margins 1.26, 0.52, 0.14 at levels 3, 4, 5).

Not frozen; filed in `dag/backlog.tsv`.
