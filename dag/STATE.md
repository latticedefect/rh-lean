# STATE — where the proof stands (2026-11-10)

The one page to read first. Status is read off Lean: `lake build FinalCheck`, `#print axioms`, and the generated `dag/ROUTES.md`
(`lake env lean scripts/routes.lean && /usr/bin/python3 scripts/routes.py`). Every claim below names the Lean statement it rests
on; the numbers are `dag/ROUTES.md` at commit `df10a293`. The plans in `dag/plans/` are history; this page supersedes them as the
current state, and `LIVE_PROOF.md` keeps the full record (§8: negatives, by date).

## 1. The live path

```
RiemannHypothesis (Mathlib)
 └ RH.riemann_hypothesis
    └ RH.Stitch.riemannHypothesis_of_widen_core        the widening step at every n ≥ 2 gives RH
       ├ n = 2  RH.Stitch.TransferStep.widen_core_two   from level 3
       └ n ≥ 3  RH.Stitch.TransferStep.widen_core_ge_three   OPEN, the one statement the root reaches
```

`lake build FinalCheck`: `'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`; every
`sorryAx` comes from `widen_core_ge_three`.

## 2. What is proved below the hole (no hypotheses, standard axioms)

| levels | statement | how |
|---|---|---|
| `1 < x ≤ 2` | `RH.Stitch.B2.photonFree_le_two` | band method, rational `LDLᵀ` checked by `decide +kernel` |
| `1 < y ≤ 7/2`, the whole Weil form (pole term included) | `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`, `pfLevel_of_le_seven_halves` | the thesis band reduction at `x = 7/2` with the `70 × 70` block proved by a kernel certificate (`RH.LevelThree.KernelBlock.pfLevel_three_kernel`, `Vendor/Nov08/Lvl3*`) |

So photon-free positivity holds at the levels 2 and 3. What is open is `PFLevel n` for every `n ≥ 4`; the door
`RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four` states that directly.

## 3. What the open statement is

The step at `n` is `PFLevel (n + 1)` (`RH.Stitch.TransferStep.widen_core_iff`), and the step at every `n ≥ 2` is RH
(`RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`). `PFLevel x` for every `x` is Weil's positivity criterion with the windows cut
to `[−log x/2, log x/2]`, where the prime sum stops at `n ≤ x`. The same statement, proved equivalent in Lean
(`RH.Connections.Wire.widen_core_iff_*`): the rung map at every rung (`rungMap_all`), `Λ ≤ 0` (de Bruijn–Newman), Li's criterion, photon-free
positivity at every level, the thesis's RH, every fold rung definite, the curve-tower limit, the Hodge index condition.

**Why the levels cannot be pushed one by one** (receipts, not Lean): the photon-free minimum is `λ(2) = 0.547`, `λ(3) = 9.45·10⁻⁴`, and
`λ(4)` is not converged at `J = 80` (`compute/receipts/2026-11-01_widen_budget`, verdict negative: no inequality implying the step
survived). Each further level needs a sharper certificate of its own.

## 4. The routes that attack the hole, each with its one open input

| route | what is sealed | open input | notes |
|---|---|---|---|
| Null window (route 1) | if RH fails: a critical level, a null vector there, its Euler–Lagrange equation (`RH.Connections.NullWindow.null_vector_euler_lagrange`, `null_vector_of_failure`, …); doors `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_*` | that no such null vector exists | the next links go through Connes–van Suijlekom (`intake/raw/plans_2026-11-08/connes_quadratic/`, not in the DAG: the Weil form as a `SpecialQ` matrix, H1 proved; H2, H3 open). The last link, a failure forcing an off-line zero into the null vector's transform, has no source anywhere. |
| Shell | above `n = 10¹⁰` the step is one cross-term inequality (`RH.Connections.WidenShell.posAt_succ_iff_crossBound`); door `riemannHypothesis_of_crossBound` | `CrossBound n` for `n ≥ 10¹⁰`, and the step for `3 ≤ n < 10¹⁰` | `CrossBound n` is as strong as the step; shell positivity below `10¹⁰` is not proved (constant `5.39` too crude). |
| Level certificates | levels up to `7/2` (§2) | each next level | margins shrink (§3). |
| Lee–Yang / Ruelle | `RH.Ruelle.NSpinFull.ruelle_core` (multivariate Lee–Yang), real zeros of the ferromagnet approximants, closure under limits; doors `RH.ConnectRuelle.rh_of_xiIsLeeYangLimit`, `rh_of_leeYang_ising_approximants`, `_diagonal`, `rh_of_primon_stages` | `XiIsLeeYangLimit`: `Ξ` a locally uniform limit of normalised ferromagnet partition functions | prime-built stages, coupled or not, never converge to `ξ` (`intake/raw/plans_2026-11-10/coupled_nogo/CoupledNoGo.lean`, proved). The normalised form is being tested: `compute/receipts/2026-11-10_leeyang_tied_scale`. |
| Photon towers | `RH.PhotonSector.riemannHypothesis_of_photonTower` and the two photon doors (closed); `RH.Connections.Wire.riemannHypothesis_of_regularizedL_ne_zero` | `regularizedL` zero-free on `Re s > 1/2` | that is RH together with GRH for `χ₋₃` (`RH.Connections.photonTower_iff_zeroFree`): more than RH. |
| Rung route | `RH.Connections.Wire.riemannHypothesis_of_rungMap_two`, `_of_xiZeros_re_le` | the rung map at `D = 2`, i.e. every zero of `ξ` at `Re ≤ 1/2` | RH itself. |

Every one of the 110 doors is sealed and each carries a hypothesis of RH strength or more; none is a proof.

## 5. The other open statements (off the root's path)

`RH.Golden.goldenRH` (RH and GRH for `χ₅`), `RH.Thesis.CC.Skel.sonin_trace_identity` and `eps_form_bound` (Connes–Consani Theorems 7
and 11, published, not formalised), `RH.NaturalHodgeWiring.windowRealisation_tower` (false as frozen: two proofs in intake,
`plans_2026-11-07/natural_hodge/RealisationNoGo.lean`, `plans_2026-11-08/loogle_connections/WindowTowerRefuted.lean`, not filed).
`RH.Flips.widenCore_of_dilation_galerkin` is vacuous as frozen (its hypothesis fails at `N = 0`); used by no route.

## 6. Negatives that bound the attack (`LIVE_PROOF.md` §8)

- The step is not a pointwise kernel comparison: `RH.Hammer.WidenKernelNoGo.widen_step_kernel_fails`, `RH.Hammer.WidenEps.kernel_ineq_fails_at_zero`.
- No candidate inequality implying the step survived: `2026-11-01_widen_budget`.
- Uncoupled and coupled prime stages never converge to `ξ`: `RH.ConnectLeeYang.stages_not_tendsto_xi`, `CoupledNoGo.lean` (2026-11-10).
- The window tower's realisation field cannot hold as formalised (2026-11-08).

## 7. The DAG in numbers, and what is not in it

4,134 frozen statements; 110 doors; 62 equivalences with RH; 5 open; 70 statements on the root's path; 3,266 used by no route.
`dag/backlog.tsv`: 258 intake files sealed, 114 unfiled (among them `connes_quadratic/`, the two refutations, `golden_residue/`,
`fold_step/`, `thesis_gaps/`). Many sealed units still keep proved results as helpers inside their `Vendor/` modules; units 53, 55, 56
were re-run on 2026-11-10 to freeze theirs (commit `fea449ae`).

## 8. Attack points and the routes being built

The routes, their pieces in intake, the sealed statements they land on and their open inputs (the attack points) are in
`dag/plans/2026-11-10_wire_routes.md`. They are built and tested in intake first and frozen one route at a time on Tom's word
(`CLAUDE.md`, "Wiring first, freezing last").

Added in intake on 2026-11-11, from OpenAI's Yang–Mills submission (`intake/raw/yangmills_ym/`); none frozen:

| intake | what it proves (Lean, standard axioms) | attack point (open input) |
|---|---|---|
| `plans_2026-11-11/vitali_leeyang/` | the eleven Lee–Yang doors and `XiIsLeeYangLimit` with locally uniform convergence replaced by Vitali's two inputs | `hbd`: uniform local bounds of the approximants on the region; `hseg`: convergence on one real segment |
| `plans_2026-11-11/ym_positivity/` | `RH.YMPositivity.rh_iff_weilKernel`; `weilKernel_nnKernel_le_seven_halves` (the Weil kernel is a positive kernel at every level `≤ 7/2`, unconditionally, from the level-three theorem); `rh_iff_weilKernel_gt_seven_halves`; `riemannHypothesis_of_weilKernel_limit`; the bridge doors `rh_of_realisations`, `rh_of_brandt_realisations` (positivity automatic) and `rh_iff_gram_gt_seven_halves` | Hilbert-space (e.g. Brandt) realisations of the windows whose Gram kernels converge to the Weil kernel at every level above `7/2`; equivalent to RH |
| `plans_2026-11-11/ym_dictionary/` | `RH.YMDictionary.finite_massGap` (on every `RH.BrandtTower`: `H_ℓ ≥ 0`, unique photon vacuum, gap `(√ℓ − 1)²`) | the input is the structure field `ramanujan` (Deligne); no `BrandtTower` instance in the DAG |
| `plans_2026-11-11/qi_chain/` | `RH.QiChain.pfLevelK_three` (photon-free positivity of the `ℚ(i)` form at level 3, unconditional, gap `(2 − √2) log 2`), `pfLevelK_mono`, `pfLevelK_succ_of_K3`, the doors `riemannHypothesis_of_pfLevelK`, `_ge_four`; and `plans_2026-11-11/qi_level_four/`: **`RH.QiCheck.pfLevelK_four`** (level 4, unconditional: a dual certificate whose inequality the kernel checks on 496 pieces), `riemannHypothesis_of_pfLevelK_ge_five` | `WeilCriterionK` (classical, the explicit formula of `L(·, χ₋₄)`); `PFLevelK n` for `n ≥ 5` |
| `plans_2026-11-11/brandt_sites/` | `RH.BrandtSites.rh_of_brandtCert_sites`, `rh_of_brandtCert_ferromagnets` and their Vitali forms: the Lee–Yang site and diagonal Ising doors with Ramanujan and the couplings discharged by the sealed certified levels `RH.FillM8` (`11 ≤ q ≤ 293`) | convergence to `Ξ` of products over Brandt spectra, as `hbd` + `hseg` |
| `plans_2026-11-11/ihara_km/` | `RH.IharaKM.extended_ihara`, `gKM_det_eq_ihara`, `gKM_unitary` (Matsuura–Ohta (2.11), (3.8)–(3.12)) | not a door; the Gaussian and Haar integrals and the Brandt graph as a `Graph` are not built |

The Yang–Mills comparison as a whole (every file on both sides and in the thesis, ingredient by ingredient, what is joined
in Lean and what is not, the negatives) is `dag/YM_MAP.md`.

## 9. Where the proof could move

- **Level 4** by a kernel certificate as for level 3: moves the hole to `n ≥ 4`; one level, not RH.
- **Route 1's middle links:** seal `connes_quadratic/` (the Weil form as a `SpecialQ` matrix, H1), then H2 (a spectral gap). The last link
  has no known mechanism.
- **Lee–Yang:** decide whether `XiIsLeeYangLimit` is equivalent to RH (the tied-scale test) and whether any ferromagnet sequence can be
  built from the primes without the zeros (the coupled no-go rules out prime fugacities without normalisation).
