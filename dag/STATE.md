# STATE — where the proof stands (2026-11-13)

The one page to read first. It is kept by hand, so every claim names the Lean statement or the generated file it rests on;
where it and a generated file differ, the generated file wins. Checked on 2026-11-13 against `dag/ROUTES.md` (generated
2026-11-10 at `df10a293`; no file of `Theorems/`, `Definitions/`, `Solutions/`, `Vendor/` has changed since), `dag/INVENTORY.md`
(generated 2026-11-13) and `compute/INDEX.md`. §10 is the reassessment of 2026-11-13: every door read off Lean, with the live path read statement by statement on 2026-11-14.

## 0. The documents: what each one is, and which are current

| document | what it is | current? |
|---|---|---|
| `dag/STATE.md` | this page: the live path, what is proved, every route with its door and open input, where the work is | yes (2026-11-13) |
| `dag/ROUTES.md` | generated from Lean: the live path, every sealed door and its hypotheses, which routes use each statement | yes (DAG unchanged since it was generated) |
| `dag/INVENTORY.md`, `dag/inventory/*.tsv` | generated: every Lean declaration in `intake/`, sealed or not, folder by folder, with `sorry`, axioms, compile records | yes (`scripts/inventory.py`) |
| `dag/viewer/index.html`, `dag/graph.jsonl`, `dag/intake_graph.jsonl` | generated: the clickable map of the frozen statements and, marked intake, the theorems of the 129 intake files of 2026-11-07 … 11-15 that compile as modules; not in the map: `plans_2026-11-12/odd_prime_two/OddPrimeTwoLevel.lean` with its certificate and `plans_2026-11-12/p2_theta/` (each compiled in a build folder of its own, `.lake/intake_build_oddcheck`, `.lake/intake_build_p2`, which `scripts/intake_graph.py` does not search) (`scripts/intake_modules.tsv`; `scripts/intake_graph.py` builds them into `.lake/intake_build/` and reads their dependencies, doors and axioms off Lean) | yes |
| `compute/INDEX.md` | generated: every receipt and its verdict | yes (`scripts/receipts-index.py`) |
| `intake/raw/plans_<date>/<folder>/NOTES.md` | the working notes of each intake folder (listed with their folders in `dag/INVENTORY.md` §2) | each as of its last edit; read the Lean beside it |
| `dag/plans/2026-11-10_wire_routes.md` | the build plan for the routes in intake (order of building) | yes; its route table is merged into §4 here |
| `dag/plans/` (the other 45) | dated plans of the units, 2026-10-25 to 11-09 | history |
| `LIVE_PROOF.md` | §8: the register of negatives, by date (the rule: a negative verdict goes there the same day); §0–§7: snapshots of 2026-10-24 to 10-31 and the map inherited from `new-physics/brandt_bridge` (2026-10-22) | §8 yes; §0–§7 history, superseded by this page |
| `dag/YM_MAP.md` | the Yang–Mills comparison written 2026-11-11 | not re-checked against Lean (Tom: built on stale docstrings and notes); use §4 here for what is in Lean |
| `dag/backlog.tsv` | the filing list of intake files (generated 2026-11-06 for 2026-10-30 … 11-06, appended since) | partial; `dag/INVENTORY.md` is the complete list |
| `intake/MANIFEST.md` | every copy into `intake/`, from where and at which commit | yes |
| `dag/nodes.yaml`, `dag/transfer.yaml` | the node registry and the ledger | yes |
| `docs/ARCHITECTURE.md`, `TRUST.md`, `SWARM.md`, `docs/SESSION_NOTES.md` | the rules and how to work here | where they differ from `CLAUDE.md` (no branches since 2026-11-06; wiring first), `CLAUDE.md` wins |
| `paper/current/main.md` | the write-up of 2026-10-26 | not updated since |
| `README.md`, `SKILL.md`, `references/` | Prove2me's own platform docs | not about this proof |

## 1. The live path

```
RiemannHypothesis (Mathlib)
 └ RH.riemann_hypothesis
    └ RH.Stitch.riemannHypothesis_of_widen_core        the widening step at every n ≥ 2 gives RH
       ├ n = 2  RH.Stitch.TransferStep.widen_core_two   from level 3
       └ n ≥ 3  RH.Stitch.TransferStep.widen_core_ge_three   OPEN, the one statement the root reaches
```

`lake build FinalCheck` (run 2026-11-13; `lake build` passes, 16689 jobs):
`'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`; every `sorryAx` comes from
`widen_core_ge_three`.

## 2. What is proved (no hypotheses, standard axioms)

| statement | what | where |
|---|---|---|
| `RH.Stitch.B2.photonFree_le_two` | photon-free positivity of `ζ`'s Weil form at every level `1 < x ≤ 2` | sealed |
| `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`, `pfLevel_of_le_seven_halves` | the whole Weil form (pole term included) at every level `≤ 7/2`; the `70 × 70` block by a kernel certificate | sealed |
| `RH.QiChain.pfLevelK_three`, **`RH.QiCheck.pfLevelK_four`**, **`RH.QiCheck5.pfLevelK_five`** | photon-free positivity of the `ℚ(i)` form `weilFormK = weilForm + weilFormChi` at levels 3, 4 and 5, so at every level `1 < x ≤ 5` (`pfLevelK_mono`); levels 4 and 5 by dual certificates the kernel checks on 496 and 664 pieces | intake, not frozen: `plans_2026-11-11/qi_chain/`, `qi_level_four/`, `plans_2026-11-12/qi_level_five/` (compile records `ok`) |
| `RH.YMPositivity.weilKernel_nnKernel_le_seven_halves` | the Weil kernel is a positive kernel at every level `≤ 7/2` (from the sealed level-3 theorem) | intake: `plans_2026-11-11/ym_positivity/` |

## 3. What the open statement is

The step at `n` is `PFLevel (n + 1)` (`RH.Stitch.TransferStep.widen_core_iff`), and the step at every `n ≥ 2` is RH
(`RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`). `PFLevel x` for every `x` is Weil's positivity criterion with the windows
cut to `[−log x/2, log x/2]`. Proved equivalent in Lean (`RH.Connections.Wire.widen_core_iff_*`): the rung map at every rung, `Λ ≤ 0`
(de Bruijn–Newman), Li's criterion, photon-free positivity at every level, the thesis's RH, every fold rung definite, the curve-tower
limit, the Hodge index condition.

Why levels cannot be pushed one by one to the end (receipts, floating point): `ζ`'s photon-free minimum is `λ(3) = 9.45·10⁻⁴`,
`λ(4) ≈ 10⁻⁷`, `λ(5) ≈ 3·10⁻¹²`, … (`2026-11-01_widen_budget`, `2026-11-08_dedekind_gaussian_ladder`; only `λ(3)` converged). The
`ℚ(i)` minima are far larger but also fall to 0: `λK = 1.51, 1.44, 1.18, 0.37, 0.092, 0.022, 0.0055, 0.0018, 6.5·10⁻⁴, 1.7·10⁻⁴` at
`x = 3 … 12` (same receipt; stable to a relative `1.6·10⁻³` between `J = 60` and `80`; its verdict is inconclusive because `ζ`'s own
`λ(x)` converged only at `x = 3`). Each level needs a certificate of its own; every level together is RH.

## 4. The routes: door, what is proved on it, open input, where the work is

Doors checked in Lean on 2026-11-12: the sealed ones in `dag/ROUTES.md`, the intake ones in `dag/inventory/`. Every door is a
theorem "hypothesis ⇒ RH" (or `ζ ≠ 0`); its open input is its hypothesis, and each one is RH-strength or more. None is a proof.

| route | door (status) | proved on the route | open input (the attack point) | where |
|---|---|---|---|---|
| Widening step (live) | `RH.Stitch.riemannHypothesis_of_widen_core` (sealed, live) | `n = 2` (`widen_core_two`) | `widen_core_ge_three`: `PFLevel (n + 1)` for every `n ≥ 3` | sealed (units 50–60) |
| Level certificates (`ζ`) | `RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four` (sealed) | every level `≤ 7/2`; the certificate kernel `Ex` (sealed: each prime `≤ x` as its whole local factor) is `archKernel − 2 Re` of the logarithmic derivative, on the critical line, of the Grassmann determinant over the primes `≤ x` (`RH.Sections.Ex_eq_archKernel_sub_logDeriv`, intake), so a certificate at a level is a completion of the determinant's kernel by frequencies beyond `log x` (`riemannHypothesis_of_grass_completions`, the sealed `riemannHypothesis_of_magicP` restated) | `PFLevel n` for `n ≥ 4`; in certificate form: at every level, far frequencies that make the determinant's kernel nonnegative, the sealed stretching step `fullLevel_succ_of_domination` is not a way there: measured false as a form (`2026-11-14_step_domination_v2`, NEG: `W_{n+1}(g) − ½W_n(g stretched)` reaches `−0.37, −0.67, −0.83` times `‖g‖²` at `n = 2, 3, 4`; the level below can carry a weight of at most `1.2·10⁻⁶` at level 3, `1.6·10⁻³` on photon-free windows; intake `RH.Sections.not_domination_of_stepForm_neg` turns such a window into a refutation of the step) | sealed; receipt `2026-11-01_widen_budget` |
| `ℚ(i)`, the Dedekind `ζ` | `RH.QiChain.riemannHypothesis_of_pfLevelK`, `RH.QiCheck5.riemannHypothesis_of_pfLevelK_ge_six` (intake), onto the sealed `RH.riemann_hypothesis_of_zeta_ne_zero` | every level `≤ 5` | `WeilCriterionK`, now reduced to `RH.WCK.ExplicitFormulaChi` (the explicit formula of `L(·, χ₋₄)` with `Σ m/‖ρ‖² < ∞`; classical, not in Lean; the reduction is GRH-free, `plans_2026-11-12/weil_criterion_k/`, built against the thesis modules committed as `plans_2026-11-12/thesis_unit11_layout/`); `PFLevelK n` for every `n ≥ 6` | `plans_2026-11-08/dedekind_gaussian/`, `plans_2026-11-11/qi_chain/`, `qi_level_four/`, `plans_2026-11-12/qi_level_five/`; receipts `dedekind_gaussian_ladder`, `dedekind_transfer`, `qi_four_magic`, `qi_four_magicW`, `2026-11-12_qi_five_magicW` |
| `ℚ(√−3)`, the photon target `L(η₀)` | `RH.EisChain.riemannHypothesis_of_pfLevelE_ge_three`, `riemannHypothesis_of_Leta0_ne_zero` (intake), onto the sealed `RH.riemann_hypothesis_of_zeta_ne_zero` | every level `≤ 2` (gap `log 3`) | `WeilCriterionE` (classical: the explicit formula of `L(·, χ₋₃)`); `PFLevelE n` for every `n ≥ 3` (measured minima 1.26, 0.52, 0.14 at 3, 4, 5) | `plans_2026-11-12/eisenstein_chain/`; receipt `2026-11-12_rung_minus3` |
| Null window (route 1) | `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_*` (sealed) | if RH fails: a critical level, a null vector, its Euler–Lagrange equation | that no null vector exists; the last link (a failure forcing an off-line zero into the null vector's transform) has no source | `plans_2026-11-08/null_window/` |
| Connes–van Suijlekom (route 1's middle) | `RH.ConnesVS.theorem_6_1`, `rh_iff_realRooted_approximants`, `allLevels_iff_rh` (sealed); 8 doors in `wire_connes` incl. `qForm_eq_pairing` (intake); `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope` (intake, `plans_2026-11-12/ground_state_door/`): the same with convergence to `E · ξ`, `E` analytic (the measured shape); for `ℚ(i)`: `RH.ConnesVSQuad.QiGround.riemannHypothesis_of_weilK_ground_states_limit` (intake, `qi_ground_state_door/`; `qWeilK` proved `SpecialQ`, Theorem 6.1 for it) | the Weil form as a `SpecialQ` matrix, H1 (intake); at `ζ` level 2 the bottom of `qWeil 2` is even: the odd sector is at least `15267/312500` and `lamStar 2` below it (`RH.DoorH3.oddBound_two`, `lamStar_two_lt`; `even_trial_two`, the energy half of H3 at `x = 2`; intake `plans_2026-11-12/door_h3_level_two/`); on every odd window at level `11/5` the form without its pole term is at least `(7/1000)∫g²`, the prime 2 alone (`RH.OddPrimeTwo.oddFormM_ge_eleven_fifths`, intake `odd_prime_two/`) | H2 (a spectral gap above `lamStar x`), H3 (even trial vectors close to the ground state; at level 2 its energy half is proved, its closeness half needs H2 there): numerically true at every computed level, `ζ` on `[1.5, 4]` and `ℚ(i)` on `[2, 20]` (`2026-11-12_door_ground_states`, Part D positive; not proved); `hconv` (the ground states' transforms converge to `Ξ`) | `plans_2026-11-08/connes_quadratic/`, `plans_2026-11-10/wire_connes/` |
| Shell | `riemannHypothesis_of_crossBound` (sealed) | above `n = 10¹⁰` the step is one cross-term inequality | `CrossBound n` for `n ≥ 10¹⁰`, and the step for `3 ≤ n < 10¹⁰` | `plans_2026-11-08/widen_shell/` |
| Lee–Yang / Ruelle | `rh_of_xiIsLeeYangLimit`, `rh_of_leeYang_ising_diagonal`, `rh_of_siteProd_approximants`, `rh_of_primon_stages` (sealed); their Vitali forms (intake) | `ruelle_core` (multivariate Lee–Yang); prime-built stages never converge to `ξ` (`stages_not_tendsto_xi` sealed; coupled: `CoupledNoGo`, intake) | `XiIsLeeYangLimit`, or Vitali's `hbd` (local bounds) + `hseg` (convergence on a segment) | `plans_2026-11-11/vitali_leeyang/`, `plans_2026-11-10/coupled_nogo/`; receipt `leeyang_tied_scale` (inconclusive) |
| Brandt sites and couplings | `RH.BrandtSites.rh_of_brandtCert_sites`, `rh_of_brandtCert_ferromagnets` (intake) | Ramanujan and the couplings from the sealed certified levels `RH.FillM8` (`11 ≤ q ≤ 293`) | convergence of the Brandt products to `Ξ` (`hbd` + `hseg`). The product's zeros are the Satake angles `(±θ + 2πk)/σ`; over every form at one prime they spread evenly with density growing with the dimension (Sato–Tate, `2026-11-12_born_exact`), so the open input is a choice of forms and scales made without the zeros. The across-primes data (`Euler23`) is unused | `plans_2026-11-11/brandt_sites/` (§ the Satake-angle reading), `plans_2026-11-07/fold_rungs/` |
| Levinson step (the stationary form) | `RH.OddSectorTwo.riemannHypothesis_of_cross_two`, `RH.LevinsonStep.riemannHypothesis_of_cross` (intake), onto the sealed `stability_iff_rh` | the Weil form on functions that need not be even (`weilS`) is translation invariant, quadratic, equal to the sealed `weilForm` on even windows and the sum of its even and odd sectors; `statPos_iff_cross`: given positivity at length `L` (used on two translated copies), positivity at `L' < 2L` is the Cauchy–Schwarz inequality between the copies; the base: `statPos_log_two`, from the sealed even sector at level 2 and `oddSector_two_ge` (the odd sector at level 2 with its negative pole term, `≥ 0.0489 ∫g²`, `door_h3_level_two`'s proof restated for functions) | `Cross (log n) (log (n + 1))` for every `n ≥ 2` (the step in both sectors, RH-strength), the door's only open input; RH gives every one of them (`RH.LevinsonEquiv.cross_of_rh`, `rh_iff_statPos`: RH ⇔ the stationary form is nonnegative at every length), so the door is an equivalence. The same step is sealed in two other splittings, the shell (`CrossBound`) and the null window, and the kernel and its index were on record from 2026-10-24 (§10, "The live path read in Lean"). Between pieces that do not overlap the pairing is explicit (`RH.CrossPairing.weilSB_of_disjoint_kernel`): the cross-correlation `X` of the two pieces against `e^{y/2} − e^{−5y/2}/(1 − e^{−2y})` (pole, trivial zeros) minus `Σ Λ(n)n^{−1/2}X(log n)`. The runs show the two sectors bound the prime weights from the two sides: too much weight is lost in the even sector, too little or a missing prime in the odd sector (`weil_levinson`; in exact arithmetic at every integer `≤ 24`, `2026-11-13_prime_innovation`, the only one of its findings that is the same at both spacings) | `plans_2026-11-13/levinson_step/`; receipts `2026-11-04_weil_levinson`, `2026-11-13_prime_innovation` |
| Yang–Mills positivity | `RH.YMPositivity.rh_iff_weilKernel`, `rh_of_brandt_realisations` (intake) | the Weil kernel is positive at levels `≤ 7/2`; `RH.YMDictionary.finite_massGap` on any `BrandtTower` | realisations whose Gram kernels converge to the Weil kernel above `7/2` (equivalent to RH); `BrandtTower` instances now exist for the 58 certified levels (`RH.CertTower.tower`, intake `plans_2026-11-12/brandt_tower/`; `T 2` certified, odd `T ℓ` a stand-in) with the mass gap at 2 (`cert_massGap_two`); missing: Brandt matrices at odd primes, Ramanujan at every prime | `plans_2026-11-11/ym_positivity/`, `ym_dictionary/` |
| Born–height | `RH.Thesis.BornHeight.nonempty_construction_iff` (sealed) | — | a `Construction`: the Weil form as a Born square (Gross–Waldspurger) plus a positive height (Gross–Zagier) on every window | `plans_2026-10-31/ricci/` |
| Poincaré form of the step | `riemannHypothesis_of_widen_core`, `widen_core_two` (sealed); `MagicMap`, `WireGolden` (intake) | — | `−rungMass n ‖g‖² ≤ nearEnergy + combEnergy` at `n ≥ 3` | `plans_2026-11-07/zq_switch/`, `plans_2026-11-10/wire_golden/` |
| Fold step | `rh_of_foldStep` (sealed) | — | a zero-free half-plane `Re s > θ`, `θ < 1`, with `FoldStepAt D` for `2 < D < 4`; the half-plane now has a reader as feeder: a one-sided bound at one exponent `e < ½`, for one sign, gives `ZeroFreeAbove (½ + e)`, `FoldStepAt 4` and every rung in `(2 + 4e, 4]` (`RH.OneSided.zeroFreeAbove_of_oneSided`, `foldStepAt_four_of_oneSided`, `rungs_definite_of_oneSided`, intake `plans_2026-11-15/one_sided_riesz/OneSidedWire.lean`): the exponent of the bound is the rung, `D = 2 + 4e` | `plans_2026-11-08/fold_step/` |
| Kerr / scattering | `rungDefinite_all_iff_rh`, `rh_iff_strip`, `RH.Paths.Scattering.rh_iff_resonances_quarter` (sealed); `WireKerr` (intake) | `ModeMap.omega` is the Lee–Yang variable `toT`; `isPole_phi_iff` (sealed): `ζ`'s zeros are the scattering resonances `s = ρ/2` of the modular surface, Satake angle `(γ/2 + i/4) log p`, so RH says each resonance's imaginary Satake part is `¼ log p`, half the photon's | cool fold rungs definite; inner-horizon resonances; the Hecke bound at each zero | `plans_2026-11-07/kerr_complex_time/`, `plans_2026-11-08/kerr_superradiance/`, `plans_2026-11-10/wire_kerr/` |
| Tower limit | `rh_of_hodgeRealisation` (sealed); `WireRungs` (intake) | `windowRealisation_tower_false` (intake): the frozen `windowRealisation_tower` cannot hold as stated | a window map into the direct limit of Brandt levels: now stated, `RH.TowerLimitRealisation.limitWindowRealisation_statement` ⇒ RH (intake, `plans_2026-11-12/tower_limit/`); any realisation needs uncountably many levels (`not_countable_index`); RH ⇒ it is not known | `plans_2026-11-07/natural_hodge/`, `plans_2026-11-10/wire_rungs/` |
| Weil–Eichler | `pencil_hodge_of_eichler`, `RH.P2M.WeilConjectures.weil_conjectures_curves` (sealed); `WireWeil` (intake) | — | Eichler–Shimura per Hecke prime (now a point-count door, `RH.EsTower.WireStacks.eichlerCorrespondence_of_pointCountLe`, intake `plans_2026-11-12/weil_eichler_stacks/`; its input `EichlerShimuraPointCountLe` needs `X₀(q)` mod `ℓ` as a scheme, not formalised); the embedding `φ`; `HeckeMatch`'s two gaps | `plans_2026-11-07/weil_deligne/`, `plans_2026-11-10/wire_weil/` |
| P2, the theta chain (thesis) | `RH.P2Theta.riemannHypothesis_of_G2_G3` (via the sealed `rh_of_deBruijn_sequence`), `riemannHypothesis_of_G2Ferro_G3` (via `XiIsLeeYangLimit`, sealed `rh_of_xiIsLeeYangLimit`), `riemannHypothesis_of_G2_G5` (via the sealed `stability_iff_rh`) (intake) | G1 (`K > 0`, `2Φ = −½(−∂²+¼)K`, `ξ = ½ρ(ρ−1)·∫K e^{(ρ−½)w}` on `Re ρ > 1`, `g1_holds`) and G4 (`ThetaZerosLattice`, `g4_holds`) | G2 (every root of `Q_{N,σ}(w) = Σ_{k≤N} Φ(σ(k − N/2)) w^k` on the unit circle; its ferromagnet form `G2Ferro` implies it), G3 (`F_{N,σ} → ½Ξ` locally uniformly), G5 (the approximants' zero sums tend to the Weil form); G2 with this hard window fails at the windows where `F` approximates `Ξ` (`2026-11-12_sampled_polya`, R negative), so the first two doors need another window | `plans_2026-11-12/p2_theta/` (12 thesis modules at the pin + `P2Door.lean`; the thesis's `rh_of_leeYangRepresentation` is vacuous, its hypothesis refuted by `TypedDoorUnsatisfiable`) |
| Photon towers | `riemannHypothesis_of_photonTower`, `riemannHypothesis_of_regularizedL_ne_zero` (sealed) | — | `regularizedL` zero-free on `Re s > 1/2`: RH and GRH for `χ₋₃`, more than RH | sealed |
| Rung route | `riemannHypothesis_of_rungMap_two` (sealed) | — | the rung map at `D = 2`: every zero of `ξ` at `Re ≤ 1/2`, RH itself | sealed |
| Sections (Nyman–Beurling form) | `RH.Sections.riemannHypothesis_of_dist_xi`, pointwise `zeta_ne_zero_of_section_close_xi` (intake), onto the sealed `RH.riemann_hypothesis_of_zeta_ne_zero` | the sections (span of the dilates of the sealed `periodizedReg`, the image of the Poisson-sum map) have Mellin transform `0` at every zero in the strip; Mellin evaluation is bounded by the norm of a strip `a < Re s < b` with constant `1/(2(σ−a)) + 1/(2(b−σ))` (`mellin_bound`); sections and `ξ` lie in the space for `0 < a`, `b < 1`; the Grassmann determinant over a finite set of primes applied to the generator is a section equal to `ξ` plus the unsieved tail minus the pole's tail (`grass_periodizedReg`), its distance to `ξ` has Mellin transform `(2^{1/4}/2)Γℝ(s)(ζ(s)∏(1 − p^{−s}) − 1)` and bounds the Euler product's error at every point of the strip (`euler_error_le`): the fit of hint H27 | the distance from `ξ` to the sections is `0` in every strip `1/2 < a < b < 1`: the cokernel of the sections vanishes there (one dimension per zero in the strip, by Beurling's theorem, not in Lean). No method for it; a zero at height `γ` moves the distance by `e^{−πγ/2}` only, so no computation decides it. Measured with the Ward-corrected Grassmann product as the approximating sequence (`2026-11-14_ward_sections`, POS with the reach SHORT): the squared distance on `Re s = σ` falls like `P^{1−2σ}/log² P` (`σ` from 0.55 to 0.95, `P ≤ 10⁶`), the certificate reaches height 6.74 at `P = 10⁶` and gains about one unit per decade of `P` (the first zero's height would need `P` near `10¹¹`–`10¹³`); without the counterterm the distance blows up for `σ ≤ 0.85`. The sections are on the curve; on the square the Arakelov count is linear (`ℤ ⊗_ℤ ℤ = ℤ`) where Weil's argument needs `n²`, and Connes–Consani's generator count has no square either (read 2026-11-14: additive under the sum of divisors, the count of the difference under Hom, multiplicative only on the digit part of a smash product the papers do not compute) | `plans_2026-11-14/sections/`, `plans_2026-11-14/s_count/` |
| One-sided readers (Landau; the Riesz door) | `RH.OneSided.riemannHypothesis_of_oneSided_riesz`, `riemannHypothesis_of_oneSided_sharp` (intake), onto the sealed `RH.riemann_hypothesis_of_zeta_ne_zero` | the Mellin relation at every Riesz order (`reader_rel`: the multiplier `1/(s(s+1)⋯(s+k))` has no zeros, so one reader is enough), from the sealed `RH.Collab.Mellin` Abel summation and one Fubini step per order (`tail_primitive`); the abstract step `zetaReg_ne_zero_of_oneSided` (a one-sided bound with exponent `ε` gives no zero on `Re s > ½ + ε`), by Landau's theorem on nonnegative Mellin transforms (Seth Schultz's lemma, compiled unchanged at the pin); order 1 is the first Riesz mean (`errK_one_eq`); the same for the Möbius sum, `riemannHypothesis_of_oneSided_mertens` (one sign of `M(x)` suffices, where the sealed `rh_of_mertensSqrt` asks both); the Landau step for any relation (`landau_core`) and the door for a general multiplier (`zetaReg_ne_zero_of_oneSided_general`, ready for smooth kernels; `ne_zero_of_oneSided_general_Z` for any entire `Z` with no real zero right of `½`, the form `ζ · L(·, χ)` needs); the first step toward smooth kernels, the transform of one dilate of the sharp error (`dilate_transform`); **not yet built on this route**: the Fubini step from one dilate to a dilation average, the link from smooth readers and from the Weil form's far pairing to dilation averages, and the `χ` versions; **what it feeds** (`OneSidedWire.lean`, each a theorem): at one fixed exponent `e` the bound gives no zero on `Re s > ½ + e` (`zeta_ne_zero_of_oneSided_exponent`), hence the fold route's first step and rungs (row "Fold step") and, at `e = 3/8`, the hypothesis of the sealed de Bruijn statements `…_of_sevenEighths` (`realRooted_of_oneSided`: `H_t` real-rooted for `t ≥ 9/128`) | for **one** sign `σ` and one order `k`: `σ · errK k x ≤ C x^{k+½+ε}` for every `ε` and all large `x`, where `errK 0 x = Σ_{n ≤ x}(Λ(n) − 1) = ψ(x) − ⌊x⌋` and `errK k` is its `k`-fold integral; RH-strength (that RH gives it is classical, not in Lean); the classical and Riesz-smoothed form of Seth Schultz's V305 premise; the two-piece Weil-form reading of his reader is `lattice_collab/pin/SethCrossReader.lean` | `plans_2026-11-15/one_sided_riesz/`, `lattice_collab/` (NOTES: ideas for V305) |

## 5. Other intake work, not on a route (each folder has its `NOTES.md`; counts in `dag/INVENTORY.md` §2)

| folder | what it holds |
|---|---|
| `plans_2026-11-11/ihara_km/` | `RH.IharaKM.extended_ihara`, `gKM_det_eq_ihara`, `gKM_unitary`: the Ihara determinant as the Kazakov–Migdal integrand; the Gaussian and Haar integrals not built |
| `plans_2026-11-15/wilson_cycles/` | the cycle expansion of that zeta function: `RH.IharaKM.trace_W_pow` (the trace of a power of the edge matrix is the sum of the Wilson loops over the closed reduced paths of that length), `cycle_expansion`, `cycle_expansion_coeff` (Matsuura–Ohta (2.10) in logarithmic-derivative form, every characteristic); general `trace_prod_ofFn`, `derivative_det` (Jacobi's formula), `charpolyRev_newton`; the exponential form not stated. `NewtonBridge.lean` (`RH.WalkCounts`): the thesis's Faddeev–LeVerrier recursion on the walk counts `Tr M, …, Tr M^n` returns the coefficients of the characteristic polynomial and, last, `det M` (`elemList_traces`, `elemList_getLast`: the thesis's open `fl-equals-det-bridge`); `det_of_walkCounts167`: a matrix with the thesis's fifteen walk counts has determinant `−27`; that `B₂(167)` has those traces is not checked here |
| `plans_2026-11-11/born_floor/`, `plans_2026-11-12/born_photon/` | the thesis's Born witness has a floor `2ĝ(0)²` (10²–10⁶ above the Weil form in its runs 307b, 376, 377); the floor is the photon clamped by `arccos` to angle 0. At its exact angle the photon's term is `2M₀²`, the Weil form's pole term, `0` on pole-free windows (`RH.BornPhoton.bornWitnessExact_photon`); measured with the photon fixed (`2026-11-12_born_exact`, negative): the witness grows with the Brandt dimension (equidistribution, to Serre's `μ₂` at `p = 2`, not Sato–Tate) and does not converge to the Weil form |
| `plans_2026-11-12/breathing_ladder/` | the low spectrum of the photon-free Weil form moved continuously along the level ladder (rung 1 `ζ` to `x = 4`, rung 2 `ℚ(i)` to `x = 20`): the ground state takes the zeros of `ζ_{ℚ(i)}` one by one in increasing order and keeps them, each transform zero sliding down onto a zero from above, and the margin is about `C (z₁ − γ₁)` with `C` in 0.6–1.8 (`ℚ(i)`) and 0.04–0.15 (`ζ`), post hoc; no exchange at crossings, no jump at the split prime 13 (`2026-11-12_breathing_ladder_2`, Part A negative); the Brandt angles at `p ≤ 13` follow Serre's `p`-adic Plancherel measure (Part B positive, known) |
| `plans_2026-11-11/e8_4d/`, `hurwitz_wilson/` | E8 → 4D against the YM lattice; a Wilson action on the Hurwitz lattice |
| `plans_2026-11-08/golden_residue/` | the residue of `ζ_{ℚ(√5)}` at `s = 1` is `2 log φ/√5` |
| `plans_2026-11-08/jacobian_specZ/`, `knots_primes/` | Connes–Consani's two 2026 papers set against the live path; of the `h⁰` variants left untouched there, the theta sum at level 1 is now the sections route (§4), and the `𝕊`-algebra Riemann–Roch is read (`plans_2026-11-14/s_count/`) |
| `plans_2026-11-14/s_count/` | Connes–Consani's Riemann–Roch for `ℤ` (arXiv:2306.00456 over `𝕊`, 2205.01391 over `𝕊[±1]`), read in full: `dim H⁰ − dim H¹ = ⌈deg₂ D⌉′ + 1`, the dimension a least number of generators (digits of base `−2`, or balanced ternary); `RH.SCount` checks the counting lower bounds and the papers' tables in Lean. No square in the papers; on a product the count is additive (tensor over `ℤ`), a difference (Hom, Lemma 5.1: maps between the archimedean sections are the scalings), `N·M` on the digit part of the smash product and, by a hand estimate, exponential on the whole of it; none is a count for a divisor that is not a product |
| `grothendieck_riemann_roch/` | the Grothendieck–Riemann–Roch formalisation (grothendiecklabs @ 2287b558) read against the sealed `RH.RiemannRochAttack` layer: Hirzebruch–Riemann–Roch is the hypothesis of `eventually_h0_pos`; for `ζ` the argument stops at the space of sections (`NOTES_rh-lean.md`); not ported (15,245 Stacks modules) |
| `plans_2026-11-08/doubling/`, `flip_temperature/`, `joint_limit/`, `shape_of_the_hole/`, `thesis_gaps/`, `loogle_connections/` | readings and connection searches (see each `NOTES.md`) |
| `plans_2026-11-08/level_three/` | the level-3 proof's sources (compiled in the build through `Vendor/Nov08`) |
| `plans_2026-11-07/rung_two/` | an earlier attempt at `widen_core` at `n = 2`, intake only (the sealed `widen_core_two` came from `plans_2026-11-09/`) |
| `plans_2026-11-08/weil_hodge_wire/` | a plan to seal `paths/WeilHodge.lean`; not started |

## 6. The other open statements (off the root's path)

`RH.Golden.goldenRH` (RH and GRH for `χ₅`); `RH.Thesis.CC.Skel.sonin_trace_identity` and `eps_form_bound` (Connes–Consani
Theorems 7 and 11, published, not formalised); `RH.NaturalHodgeWiring.windowRealisation_tower` (false as frozen: two proofs in intake,
`plans_2026-11-07/natural_hodge/RealisationNoGo.lean`, `plans_2026-11-08/loogle_connections/WindowTowerRefuted.lean`, not filed);
`RH.Flips.widenCore_of_dilation_galerkin` (vacuous as frozen: its hypothesis fails at `N = 0`; used by no route).

## 7. Negatives that bound the attack (`LIVE_PROOF.md` §8; receipts by name)

- The step is not a pointwise kernel comparison: `RH.Hammer.WidenKernelNoGo.widen_step_kernel_fails`, `RH.Hammer.WidenEps.kernel_ineq_fails_at_zero`.
- No candidate inequality implying the step survived: `2026-11-01_widen_budget`.
- Uncoupled and coupled prime stages never converge to `ξ`: `stages_not_tendsto_xi` (sealed), `CoupledNoGo.lean` (intake, 2026-11-10).
- The window tower's realisation field cannot hold as formalised (2026-11-08).
- `ℚ(i)`: gap absorption (K3) holds at steps 2–4 and fails from step 5, where the split prime 5 enters (`2026-11-08_dedekind_transfer`).
- The Born witness of Brandt levels, with the photon at its exact angle, grows with the dimension and does not converge to the Weil
  form (`2026-11-12_born_exact`); its old floor was the photon clamped by `arccos` (`RH.BornPhoton`).
- The breathing ladder's exchange of zeros at avoided crossings and its jump at the split prime 13 are not seen; its ground state
  reads the zeros of `ζ_{ℚ(i)}` in order and does not constrain them (`2026-11-12_breathing_ladder_2`, Part A).
- The door's states are prolate harmonics inside the gap, but their band is not the gap below `γ₁`: it rises with the level
  toward `(γ₁ + γ₂)/2` (`2026-11-12_prolate_harmonics`).
- The door's form does not commute with a prolate operator (`2026-11-12_sturm_commutator`: no better than with scrambled primes);
  the hard-window sampled Pólya kernel has off-circle roots at the window edge (`2026-11-12_sampled_polya`).
- **A Gram of level vectors gives values of `L`, not its zeros.** The lattice or Brandt side is the smooth weight `Λ`; the Weil form
  is point masses at the zeros (`Λ′/Λ`). Found four times: `plans_2026-11-02/fold_test_v2/` (and v1), `2026-11-02_u167_wick` (the
  Hecke-translate Gram at 167), `2026-10-29_fricke_parity_v2` (fixed linear maps), `2026-11-14_linear_gram` (every integer of the
  window, three levels). Every Hecke or Brandt span carries the prime side and not the sign (sealed `RH.Span.free_scale_match_iff`).
  By Eichler `ζ` sits only on the photon of a level (sealed `RH.CascadeBridge.photon_carries_zeta`, `RH.EisensteinRung.poleMoment_heckeW_eisenstein`;
  the photon's Gram is the pole term, intake `RH.PhotonPole.tendsto_photonFunctional`); the cusp part carries the newforms' `L(f)`.
  Do not run another Gram of Hecke translates against the Weil form without a reason these four do not cover.
- **The modular surface's Maass and scattering side sees `ζ` on `Re s = 1`, not on the line.** The zeros are the resonances at `ρ/2`
  (sealed `RH.Paths.Scattering.isPole_phi_iff`, `rh_iff_resonances_quarter`; `RH.Hammer.ResonanceStrip.zeta_resonance_strip`: squeezing
  the spectrum toward `½` cannot see RH); the Maass–Selberg kernel's prime weight sits on `Re s = 1` (sealed
  `RH.EisensteinRung.ms_line_nonneg`, with `MaassSelbergRealisation` a named input); the cusp forms do not carry `ζ`
  (`2026-11-03_horn_dissolve`: the Maass spectrum by Hejhal, the zeros entering through the continuous spectrum's winding;
  `2026-11-04_horn_levinson`); the Lax–Phillips margin is indefinite whether RH holds or not (`plans_2026-11-02/lp_margin/`). None of
  it is built for the Bianchi groups (`PSL₂(ℤ[i])`, the paper `literature/papers/declerck2025wdwbianchi.md`); what exists there is
  the `ℚ(i)` route of §4.
- The golden split fails for 11 and 19 (`2026-11-07_golden_split`); no rung-two magic certificate (`2026-11-07_rung_two_magic`); the
  untapered magic transport has no selection rule (`2026-11-08_magic_transport_untapered`).

- **The stretching step is not an induction over the levels** (`2026-11-14_step_domination`, inconclusive on a control; `…_v2`, NEG, every control passing; intake `RH.Sections.stepForm_nonneg_of_domination`). The sealed `fullLevel_succ_of_domination` compares level `n+1` with level `n` through a one-to-one stretch of the window. Its inequality fails pointwise at every `n = 2 … 12`; as a form it fails at `ε = 1/2` already from level 2 to level 3, where both levels are theorems (least value `−0.366‖g‖²`; `−0.665`, `−0.833` at the next two steps), from the second or third window direction on, with or without the photon. The level below can enter with a weight of about `10⁻⁶` (`1.6·10⁻³` photon-free) at level 3 and far less above, because the wider level's near-zero direction is a new one that the stretch sends to an ordinary window. Use for the future: a level-to-level argument has to treat the new directions of the wider window, as the open statement `widen_core` does; no multiple of the stretched lower form helps.

- **A photon is worth about one level, and it is an exchange rate, not an inequality** (`2026-11-15_photon_inheritance`, NEG by its rule, every control passing; with `photon_index`, `photon_norm`, `widen_budget`). The pole-free form has one negative direction at every level; the pole term cancels it with a margin that is the full form's least value (`1.3·10⁻³` at level 2, `5.6·10⁻⁸` at 3, `8·10⁻¹³` at 4; its minimiser is mostly photon, `M₀²/‖g‖² ≈ 0.55–0.71`). Forbidding the photon costs the same as losing `0.96` to `1.14` units of level (`x = 2 … 3.9`). The bound `λ_PF(x+1) ≥ λ_full(x)` is false at `x ≤ 2.3` (ratio `0.71 … 0.91`) and holds above with the ratio rising to `4.5`; the two minimisers overlap only `0.62`, so the next level's weakest photon-free window is not the lower one made photon-free. Use for the future: do not look for an inherited vector; the two problems share a value, which points at a pairing between them.

- **The lock: the photon-free minimum is `16/25` of the full form's second eigenvalue, to `6·10⁻⁴`** (`2026-11-15_photon_lock`, 150 digits with `widen_budget`'s method; INCONCLUSIVE by its rule on a hash control of mine, the content control passing to 30 digits). At the integer levels 4 to 10 (resolved; to 12 unresolved) `λ_PF/λ₁ = 0.63937 … 0.63988` while the eigenvalues fall from `10⁻⁷` to `10⁻³⁶`; it is not exactly `16/25` at any level. It equals `c₀²/(c₀² + c₁²)` to `10⁻⁶` and better, `c₀, c₁` the pole moments of the full form's two lowest eigenvectors, and `|c₁/c₀| = 0.7503 … 0.7510`: the two weakest directions couple to the pole as `4 : 3`. Measured, not derived.
- **Where `log 2, log 3, log 5` are the orbital frequencies of a spinning black hole** (`2026-11-15_kerr_orbital_235`, NEG by its rule; `2026-11-15_mp_orbital_235`, INCONCLUSIVE, a guard of mine left part of the grid unexamined; `2026-11-15_mp_orbital_235_v2`, the same map without the guard, MIXED, all controls passing). **Four dimensions:** exactly at spin `1.04025 M`, radius `2.49627 M` (prograde; radial, vertical, azimuthal), 4% above extremal, and 4.5% away on the extremal hole (30% of random targets come as close); the Kerr formulas are checked against the metric (`6·10⁻¹⁶`). **Six dimensions, one spin, orbit in the plane that does not spin:** stable circular orbits on holes with a horizon from spin `1.6281 μ^{1/3}` (Igata's value, to 40 digits), and eight exact matches on them (spins `1.80 … 3.36`); no other dimension from 5 to 11 has stable orbits of this kind on a hole with a horizon. **Every axis spinning equally (the record's cells):** the extremal cells of even dimension have a band of stable orbits starting at the horizon (odd dimensions none; at `d = 5` the radial frequency is zero at every radius); **the six-dimensional extremal cell is 0.59% from the three frequencies on a stable orbit** (`ω_α, ω_p, Ω`; 3.5% of random targets come as close) and exact at `1.00105 a_ext`; only the cells with a half plane (even `N`; planes `(N − 1)/2`) have stable orbits at the extremal spin, and in each the best choice is the same (half ↔ `log 2`, second plane ↔ `log 3`, orbit's plane ↔ `log 5`), least at `N = 6` where the slots number three (`0.0059, 0.077, 0.13, 0.21, 0.27` at `N = 6, 8, 10, 16, 24`); in every dimension the nearest exact match on a stable orbit lies just above extremal (`1.04025, 1.028, 1.001, 1.010, 1.004, 1.005, 1.002, 1.003, 1.004, 1.001` at `d = 4 … 11, 16, 24`), where the stable orbits are. **Elliptical and tilted orbits in four dimensions** (`2026-11-15_kerr_ecc_111`, MIXED, controls passing): an ellipse lowers the needed spin (`1.04025` for the circle, `1.01763` at eccentricity 0.95 in the equatorial plane, still falling), a tilt raises it (`1.2256` for the circle at the [111] tilt 54.74°, `1.1811` at eccentricity 0.95); no bound orbit examined matches on a four-dimensional black hole, and none at the ladder's spins or the golden one. Open: eccentricity above 0.95; unbound orbits; charge.
- **One slot per prime, tested with unequal spins** (`2026-11-15_slot_rule`, MIXED, controls passing; its solver missed one solution, found after the run). The reading from the rows above: planes `(N − 1)/2`, one slot for the half and one per plane, one prime per slot. **Six dimensions:** an extremal cell with spins `0.6970` (orbit's plane) and `0.6778` (ratio `0.972`) carries `log 2, log 3, log 5` exactly on a stable orbit (half, plane, orbit): a black hole with a horizon. **Eight dimensions:** `log 2, log 3, log 5, log 7` fit exactly in two ways on stable orbits of extremal cells with three unequal spins (`1.148, 0.574, 0.648`; `0.991, 0.783, 0.557` on 3, 5, 7), the half on `log 2`. **Not distinctive:** at least 26% and 40% of random number sets fit likewise, the planes do not keep their spins from six to eight, and the spins are not ordered by their primes. The overdetermined number is still the equal-spin six-dimensional cell, 0.59% at a chance of 3.5%. The lattice side of the same shape is in the record (sealed `RH.WilsonPencil`; intake `ihara_km`, `hurwitz_wilson`, `ym_dictionary`); the cycle expansion that joins loops to that determinant is proved in its logarithmic-derivative form (intake `RH.IharaKM.trace_W_pow`, `cycle_expansion`).

## 8. The numbers

Sealed DAG: 4,134 frozen statements; 110 doors; 62 equivalences with RH; 5 open; 70 statements on the root's path; 3,266 used by no
route (`dag/ROUTES.md`). Intake: 24,252 Lean files, 258,682 declarations, of which 5,748 are sealed nodes, 3,633 vendored helpers
(compiled in `lake build`, not nodes) and the rest intake only (`dag/INVENTORY.md`).

## 9. Where the proof could move (each is one step, none is RH)

- **`ℚ(i)` level 6:** no certificate in the level-5 shapes (`2026-11-12_qi_six_magicW`, inconclusive: `K₆ < 0` near `τ = 27.3`, damped by the
  weight); next: a larger unweighted budget or several photons. Earlier plan: a certificate search as for levels 4 and 5 (`2026-11-11_qi_four_magicW`, `2026-11-12_qi_five_magicW`); the split
  prime 5 enters there with weight `2 log 5/√5` and the measured minimum drops to 0.37.
- **`ExplicitFormulaChi`:** `WeilCriterionK` now follows from it (`RH.WCK.weilCriterionK_of_explicitFormulaChi`); the explicit formula of `L(·, χ₋₄)` itself (Hadamard, Guinand–Weil, about 7.9k lines for `ζ` in the thesis) is not in Lean; after it the `ℚ(i)` route's one open input is the level ladder. The same method should give `WeilCriterionE` for `ℚ(√−3)` (not built). **A second way to `WeilCriterionK` and `WeilCriterionE` that avoids the explicit formula** (a reading of 2026-11-15, not built): positivity on even photon-free windows made of a piece and its mirror image far apart is a one-sided bound on the form's far cross pairing (for `ζ` the pairing is explicit, `RH.CrossPairing.weilSB_of_disjoint_kernel`, `RH.Connections.SethCross.weilS_two_piece`), and a one-sided bound gives zero-freeness by Landau's theorem (`RH.OneSided.zetaReg_ne_zero_of_oneSided`, built for the Riesz readers of `ζ`). Needed for `χ₋₄`: the far pairing of `weilFormChi` in kernel form, the door for bump kernels, and no zero of `L(·, χ₋₄)` at real points of `(½, 1)`.
- **Other class-number-one fields:** `ℚ(√−3)` measured on the ladder (`2026-11-12_rung_minus3`, positive: locks in order, the slide, an even
  ground state; but no plateau, margins far below `ℚ(i)`'s: 0.52 at level 4, 0.14 at 5). Not built in Lean: the route over `ℚ(√D)`, `D = −3, −7, −8, −11, −19, −43, −67, −163`; for
  `D = −163` every prime below 41 is inert (no receipt).
- **Route 1's middle:** H2 for `connes_quadratic/`; the last link has no known mechanism.
- **The door's H3 above level 2:** the level-2 proof is a diagonal bound in the Fourier basis of period `2 log x` with a Gram certificate on the six lowest modes (proved odd bound 0.0489 against the measured 0.0731; more modes approach it); above `x = 2` the prime comb no longer drops out. The odd sector's form without its pole term is proved positive at `11/5` (`odd_prime_two/`); the next levels add the primes 3 (at `x = 3`) and 5.
- **The odd sector with its pole term:** proved at level 2 (`RH.OddSectorTwo.oddSector_two_ge`, margin `0.0489`; the Levinson door's base, `plans_2026-11-13/levinson_step/`). Above level 2 it is inside the cross inequalities; in the run `weil_levinson` a lowered or missing prime weight is lost in the odd sector first. The odd sector without its pole term at `11/5` (`odd_prime_two/`, margin `7/1000`) does not cover the pole term's sharp bound (`0.0206` there).
- **Lee–Yang:** the tied-scale construction now solved to `M = 8` (`2026-11-12_leeyang_tied_scale_m7`, positive by the old rule; it uses
  the zeros, so it is no route); still open: a ferromagnet sequence built from the primes without the zeros (a tapered sampled kernel untested).

## 10. Reassessment (2026-11-13): every door, sealed and intake, read off Lean

Read: the 110 sealed doors and 62 equivalences of `dag/ROUTES.md` §2–§3, the 87 intake doors and equivalences of
`dag/intake_graph.jsonl`, each with its hypotheses. Run: `lake build` (passes), `lake build FinalCheck` (the line in §1),
`forbidden-scan`, `lock-check`, `mk_roots`, `receipts-index` (all clean).

**No door concluding RH has its hypotheses proved.** The one with no hypothesis, `RH.RungRoute.riemannHypothesis_of_rungMap_all`
(intake), carries `sorryAx`; every other one's hypothesis is RH-strength or more. The sealed statements `ζ s ≠ 0` without such a
hypothesis are about places with no nontrivial zero for elementary reasons: `Re s ≤ 0`, `Re s = 0`, real `s` in `(0, 1)`, the
negative odd integers.

**The open inputs are of five kinds** (a door is listed by what it still needs, not by its name):

| kind | the doors | proved inside it | what stops it |
|---|---|---|---|
| 1. Positivity of `ζ`'s Weil form at every level, in some coordinates | the live path (`widen_core_ge_three`); `PFLevel n`, `n ≥ 4`; the shell (`CrossBound` and the steps below `10¹⁰`); no null vector; the Poincaré form; magic certificates (`WeilMagic2/E/P`, `RungMagic`); `PFMat`; `BanachWiden`; a representing measure or density (`NaturalOfMeasure`); the `Window` doubles (square, Krein, photon), `Throat`; `WeilRR`; Hodge, natural and tower-limit realisations; the Born–height `Construction`; the sectors (`EvenSectorPositive` alone gives RH, sealed `riemannHypothesis_of_evenSector'`); the Yang–Mills kernel; the Levinson `Cross` | the whole form at levels `≤ 7/2` (sealed); the odd sector at level 2 (intake) | the margins: `λ(3) = 9.45·10⁻⁴`, `λ(4) ≈ 10⁻⁷`, `λ(5) ≈ 3·10⁻¹²` (§3, measured; the counting heuristic in `2026-11-13_door_births/proposal.md` gives one new near-null direction per sector per unit of `x`). A certificate per level does not become the step, and no inequality implying the step has survived (§7) |
| 2. The same for another `L`-function, plus its explicit formula | `ℚ(i)` (`PFLevelK n`, `n ≥ 6`, and `ExplicitFormulaChi`); `ℚ(√−3)` (`PFLevelE n`, `n ≥ 3`, and `WeilCriterionE`); `GoldenRH`; the photon towers (`regularizedL`) | `ℚ(i)` to level 5, `ℚ(√−3)` to level 2 (intake) | the same margins, later (`λK` falls from 1.51 to `1.7·10⁻⁴` over levels 3–12); each asks for RH and a GRH together |
| 3. Functions with zeros on a line or circle converging to `ξ` (Hurwitz) | Lee–Yang, Ising, primon, site products (`XiIsLeeYangLimit`, `hconv`); de Bruijn sequences; real-rooted polynomials; Brandt sites; Toeplitz and Connes–van Suijlekom ground states (H2, H3, `hconv`); the P2 theta chain (G2, G3, G5); the Vitali forms (`hbd`, `hseg`) | Ruelle's theorem; H1; G1, G4; the door's level 2 | no sequence built from the primes without the zeros is known to converge: prime-built stages do not (`stages_not_tendsto_xi`, `CoupledNoGo`), the hard-window G2 fails, the Brandt products spread by Sato–Tate |
| 4. The zeros' location restated | the strip, `RungMap`, `RungDefinite`, Li, Jensen, `Λ ≤ 0`, resonances at `¼`, Casimir, a self-adjoint operator with the zeros as spectrum, Mertens, `Re ξ′/ξ ≥ 0`, the twisted bound, the fold step and abscissa | — | nothing to compute with: each hypothesis is RH said again |
| 5. Arithmetic geometry not in Lean | Weil–Eichler (Eichler–Shimura mod `ℓ`), `HeckeMatch` (three theorems with `sorryAx`), the cascade and curve tower | Weil for curves (sealed) | the objects (`X₀(q)` mod `ℓ` as a scheme) are not formalised |

**What 2026-11-13 added.** The Levinson route is a new coordinate for kind 1: RH ⇔ the base and every `Cross (log n) (log (n + 1))`
(`rh_iff_base_and_cross`), the base proved. It is not closer to a proof than the live path: `Cross` at `n` is the step in both
sectors, where the live path needs the even sector only; and the explicit kernel (`weilSB_of_disjoint_kernel`) holds for pieces
that do not overlap, while the two copies in `Cross (log n) (log (n + 1))` overlap on `log (n²/(n + 1))` of their length `log n`, so
the open input is not in explicit form. Of `prime_innovation`'s findings only the sector signs are the same at both spacings
(its RESULTS, "After the run"); "in the middle" and "`|γ_k| ≤ 0.225`" are read off the grid.

**The live path read in Lean (2026-11-14: the 70 frozen statements under the root, from `dag/graph.jsonl`).**
- The open statement `widen_core_ge_three (hn : 3 ≤ n) (h : PFLevel n)` offers positivity at level `n` as a hypothesis.
  `widen_core_iff` shows its conclusion alone is `PFLevel (n + 1)`, and the proved statements on the live path only pass `h`
  along to the open one; none derives anything from it. As Lean stands the step has no inductive content.
- The level below is used in three places, each stating the step as a Cauchy–Schwarz inequality between two pieces of the
  wider window:

  | splitting | Lean | the two pieces |
  |---|---|---|
  | the shell (sealed) | `RH.Connections.WidenShell.shell_split`, `posAt_succ_iff_crossBound_of_shell` (for `n ≥ 2` with `PFLevel n` and the form nonnegative on shell windows: the step at `n` ⇔ `CrossBound n`), `weilForm_shell_margin` (the shell's own form, a margin growing like `½ log n`), `shell_nonneg` (`n ≥ 10¹⁰`) | a pole-free window of level `n` and a shell window (zero on `|w| < log(n − ½)/2`); even functions |
  | the null window (sealed) | `RH.Connections.NullWindow.riemannHypothesis_of_no_null_vector` | at the critical level between `n` and `n + 1`: a null vector and its Euler–Lagrange equation |
  | Levinson (intake) | `RH.LevinsonStep.statPos_iff_cross` | two translated copies of length `log n`; functions that need not be even, pole term included |

  No Lean theorem relates `Cross` to `CrossBound`: that these are one inequality in three splittings is a reading.
- The same structure in the earlier record (`LIVE_PROOF.md` §7, the map inherited from `new-physics/brandt_bridge`, read on
  2026-11-14 to line 3387, and the §8 entries of 2026-10-25/26):
  - the parity split: `RH.WeilParity.weil_parity_split`, `riemannHypothesis_of_sectors` (sealed);
  - the shift-invariant kernel and its Krein–Langer realisation (`LIVE_PROOF.md` §7.10 L7–L8); sealed
    `RH.KreinLanger.kernel_card_negEigen_le_one`, `RH.PencilGaps.pencilGram_card_negEigen_le_one` (a pencil Gram matrix of
    Brandt vectors has at most one negative eigenvalue). `statPos_iff_cross` is the step of that kernel's positivity from length `L` to `L′ < 2L`, and the runs are its recursion on a grid;
  - the index (`LIVE_PROOF.md` §7.12.6, §7.14 rows 17–23): RH ⇔ the form without its pole term has exactly one negative
    square on every window span. Measured (`pontryagin_index`, 60 digits): the square is the pole, along `cosh(w/2)`. The
    Brandt level's pencil has one negative direction, the photon: sealed `RH.WilsonPencil.photon_metric_indefinite`,
    `ramanujan_of_metric`, `RH.LocalWeil.pen_add_photon_nonneg`, `pen_frickeOdd_nonneg`, `pen_orbit_eq` (at one prime the
    pencil Gram of the Hecke orbit is the local Weil form), `RH.Bridge.VisibleZeros.offline_pair_negPlane`,
    `RH.Bridge.KappaRH.visible_on_line_of_κf` (per level);
  - the negatives, each for what it tested (receipts reread 2026-11-14). `pontryagin_index` F and `gram_dual`: the recipe
    `v_i = Σ A_ii(log n) n^{−1/2} B(n)P` with the autocorrelation of the window as weight, on the Hecke orbit and with the
    Fricke-dual orbit; it is quadratic in the window, so its Gram is quartic and the Weil form quadratic: no test of a Gram
    linear in the window. `2026-10-26_fricke_parity`: `RH.LocalWeil.FrickeParityGram` (linear, one prime's powers below the
    window) is false by rank. `2026-10-29_fricke_parity_v2`: free coefficients fit any positive form and a random spectrum
    fits identically; the fixed linear maps (functional calculus of `T₂`, and `Σ g(s log n) n^{−1/2} T(n)P` over 7-smooth
    `n`, odd span, no shift) stay at `d ≥ 0.39` with the random control equal or better. `weight_aspect`: the Gross-weighted
    family sum has conductor `p` and weight 2 and is not the level's own form. `2026-10-25_dual_remainder`: the level's own
    form is not positive at 5003 (far-left zeros). `2026-10-26_hecke_generator`: the window kernel's generator is not in the
    Hecke algebra (one level with a window, smoothing past it). `2026-11-14_linear_gram`: the fixed linear map on every integer
    of the window (`v_g = Σ g(log n − a − L/2) n^{−σ} B(n)P`, lag 0 at the window's edge or at the centre of the functional
    equation; Eichler, Fricke-sector and pencil forms; `η` row, trivial row, photon; even and odd spans; 5003, 20021, 50021) is
    NEG: every distance is `≥ 0.44`, it rises with the level for the `η` row, the form it gives resembles the archimedean term
    and is orthogonal to the comb, and a random spectrum does as well from 20021 on. Post hoc, same receipt: the photon's Gram
    at exponent `3/2` is the pole term in the limit (distance `0.39, 0.18, 0.083` at the three levels); proved in intake for a
    fixed window, `RH.PhotonPole.tendsto_photonFunctional` with `photon_heightGram_eq` (`plans_2026-11-14/photon_pole/`). The bare
    existence of such vectors is equivalent to the index being at most one (`LIVE_PROOF.md` §7.10 L5–L6). The eigenvalue
    features of the form without its pole term are not at `log p^k`, and the index is constant over 1301 window lengths
    (`2026-10-26_kappa_resonance`);
  - the margins: `LIVE_PROOF.md` §7.12.6 records that the fall of the smallest eigenvalue as the window widens is expected
    and is no evidence either way.

**Loose in the record.**
- 3,266 of the 3,962 frozen statements that are not doors are used by no route (`dag/ROUTES.md` §4), among them all 56 of
  `RH.ConnesVS`: the Connes–van Suijlekom doors that apply `theorem_6_1` are intake only (`wire_connes`, `ground_state_door`).
- Of the 5 open frozen statements one is false as frozen (`windowRealisation_tower`, §6) and one sealed statement is vacuous
  (`widenCore_of_dilation_galerkin`); neither is on a route.
- Registered and not run: `2026-11-07_zq_switch`, `2026-11-13_door_births`.
- Not in the intake map: the two folders named in §0.

