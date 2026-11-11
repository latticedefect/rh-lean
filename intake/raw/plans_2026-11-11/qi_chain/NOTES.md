# The ℚ(i) route's chain

Tom 2026-11-11: "Item 1: ℚ(i)", item 1 of the build order in `dag/plans/2026-11-10_wire_routes.md` ("monotonicity of
`PFLevelK`; `PFLevel 3 ⇒ PFLevelK 3`; the K3 step as a transfer lemma; the door with the explicit formula of `L(·, χ₋₄)` as
its one stated hypothesis").

## What it builds on (read in Lean before writing)

- Intake `RH.Plans.DedekindGaussian` (`../../plans_2026-11-08/dedekind_gaussian/`, 10 results on the standard axioms):
  `weilFormChi`, `weilFormK = weilForm + weilFormChi`, `PFLevelK`, the kernel identity `archKernelChi_sub_archKernel`
  (`k_χ − k = π sech(πτ) + log 4`), `weilFormK_three`, `riemannHypothesis_of_dedekindGaussian_ne_zero`. Compiled as a module
  by `build.sh` into `.lake/intake_build/` (gitignored).
- Sealed: `RH.Thesis.Transfer.weilForm_eq_of_le`, `RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far`,
  `RH.LevelThree.KernelBlock.pfLevel_three_kernel` (`PFLevel 3`), `RH.Thesis.Base.plancherel_window`,
  `RH.Thesis.CC.integrable_cosTransform_sq`, `RH.Bet.integrableOn_sq_arch`, `RH.Hammer.StripCS.autocorr_le_edge`,
  `RH.Thesis.Base.integrable_mul_cont`, `RH.Companion.isWindow_continuous`, `RH.Thesis.Xi.xi_zero_iff`,
  `RH.Thesis.xiZero_im_ne_zero`, `RH.Connections.thesisRH_iff_rh`.
- The `ζ` door it mirrors: `RH.Thesis.PhotonFree.photonFree_iff_rh`, whose off-line step is the sealed
  `exists_photonFree_window_neg` (from the thesis's `CriterionClosed`, the explicit formula of `ζ` in Lean).

## What the file proves

`QiChain.lean`, compiled by `test.sh` after `build.sh` (`QiChain.out`: no errors, no warnings, 14 axiom lines
`[propext, Classical.choice, Quot.sound]`). Namespace `RH.QiChain`.

| statement | what it says |
|---|---|
| `primeCombChi_eq_of_le`, `weilFormK_eq_of_le` | for a window at level `y ≤ x`, the `ℚ(i)` form at `x` equals the one at `y` |
| `pfLevelK_mono` | `PFLevelK x ⇒ PFLevelK y` for `1 < y ≤ x` |
| `primeComb_three`, `abs_autocorr_le`, `integrable_sq_window` | `ζ`'s comb at level 3 is `(log 2/√2) A_g(log 2)`; `|A_g(t)| ≤ ‖g‖²` |
| **`weilFormK_three_ge`** | on a pole-free level-3 window, `2 weilForm 3 g + (2 − √2) log 2 ‖g‖² ≤ weilFormK 3 g` |
| **`pfLevelK_three`** | `PFLevelK 3`, unconditionally (with the sealed `PFLevel 3`) |
| **`gapK_three`** | the gap `(2 − √2) log 2 ≈ 0.406` at level 3 (the receipt's numerical minimum is `λK(3) = 1.51`) |
| `pfLevelK_of_gapK`, **`pfLevelK_succ_of_K3`** | a gap `λ` at level `n` and K3 at step `n` (`K3Step n λ`: each pole-free window at `n + 1` has a pole-free window `h` at `n` with `weilFormK n h − λ‖h‖² ≤ weilFormK (n + 1) g`) give `PFLevelK (n + 1)` |
| `WeilCriterionK` | the one stated hypothesis: an off-line zero of `ξ` gives a pole-free window at some level with `weilFormK < 0` |
| `thesisRH_of_pfLevelK`, **`riemannHypothesis_of_pfLevelK`** | `WeilCriterionK` and `PFLevelK` at every level give RH |
| **`riemannHypothesis_of_pfLevelK_ge_four`** | `WeilCriterionK` and `PFLevelK n` at every integer `n ≥ 4` give RH (level 3 discharged) |

The level-3 proof: `weilFormK 3 g = 2W₃ + √2 log 2 · A_g(log 2) + (1/π)∫₀^∞ ĝ² π sech(πτ) + log 4 ‖g‖²` (kernel identity,
`P_χ = ∅` at level 3, Plancherel `∫₀^∞ ĝ² = π‖g‖²`), and `|A_g(log 2)| ≤ ‖g‖²`.

## The route's open inputs (attack points)

1. **`WeilCriterionK`**: classical (Weil's criterion for `ζ_{ℚ(i)}`, from the explicit formula of `L(·, χ₋₄)`); not RH
   strength; not built. The `ζ` analogue is sealed (`exists_photonFree_window_neg`); the `L(·, χ₋₄)` explicit formula in
   Lean is the large piece.
2. **`PFLevelK n` for every `n ≥ 4`**: RH for `ζ_{ℚ(i)}` is stronger than RH. Numerically (`dedekind_transfer`) K3 holds
   at steps 2, 3, 4 (margins 1.13, 0.65, 0.35) and fails from step 5; with `pfLevelK_succ_of_K3`, a proof of K3 at
   steps 3 and 4 with a gap would give levels 4 and 5. `gapK_three` (0.406) is a proved gap at level 3; whether it is enough
   for K3 at step 3 (which the receipt measures with `λK(3) = 1.51`) is not tested.
3. **Level certificates** for `PFLevelK 4`, `PFLevelK 5` (`dedekind_gaussian_ladder`: minima 1.44, 1.18), as for
   `level_three_block`'s `PFLevel 3` but with orders of magnitude more room.

Not frozen; filed in `dag/backlog.tsv`.
