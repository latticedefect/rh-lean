> Current plan (2026-11-10). See also `dag/STATE.md`.

# The routes, wired in intake (2026-11-10)

Tom: "I need this all wired in", "the HOLE may not be the right ... WIRE IT IN SO WE [HAVE A] PLACE TO ATTACK FROM A DIFFERENT
ANGLE", "no more freezing", "why do we freeze things in the first place". The rule this plan follows is in `CLAUDE.md`
("Wiring first, freezing last"): each route's chain is built and tested in `intake/`, each route's open input is named as an
attack point, and a route is frozen in one pass only when it is assembled and Tom says so. Nothing below is frozen.

## 1. Routes and their pieces

| route | pieces (intake, compiled at the pin) | sealed statements it lands on | attack points (its open inputs) |
|---|---|---|---|
| Connes–van Suijlekom (route 1's middle) | `plans_2026-11-08/connes_quadratic/` (six files; `ArchLevy` cut to lines 1–39, 50–71, 107–599 with `Prop41` imported), `plans_2026-11-10/wire_connes/WireConnes.lean` (8 doors, incl. `qForm_eq_pairing`) | `RH.ConnesVS.theorem_6_1`; `rh_iff_realRooted_approximants`; `allLevels_iff_rh`; `riemannHypothesis_of_pfLevel_ge_four`; `rh_of_leeYang_approximants`; `rh_iff_no_badRung` | H2 (a spectral gap above `lamStar x`), H3 (even trial vectors), ground-state transforms converging to `Ξ`; the Weil pairing `≥ 0` at `n ≥ 4` |
| Null window (route 1) | units 53, 54, 60 (frozen) + the Connes pieces above | `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_*` | that the critical null vector is the unconstrained ground state; link 8 (no source) |
| Poincaré form of the step | `plans_2026-11-07/zq_switch/MagicMap.lean`, `plans_2026-11-10/wire_golden/WireGolden.lean` | `riemannHypothesis_of_widen_core`, `widen_core_two` | the Poincaré inequality `−rungMass n ‖g‖² ≤ nearEnergy + combEnergy` at `n ≥ 3` |
| Fold step | `plans_2026-11-08/fold_step/FoldStep.lean`, `WireGolden.lean` | `rh_of_foldStep` | a zero-free half-plane `Re s > θ`, `θ < 1`, with `FoldStepAt D` for `2 < D < 4` |
| ℚ(i), the Dedekind ζ | `plans_2026-11-11/qi_chain/QiChain.lean` (2026-11-11: `pfLevelK_mono`, **`pfLevelK_three`** unconditional, `gapK_three`, the K3 transfer lemma `pfLevelK_succ_of_K3`, the doors `riemannHypothesis_of_pfLevelK`, `_ge_four` with the one hypothesis `WeilCriterionK`); `plans_2026-11-11/qi_level_four/` (**`pfLevelK_four`** unconditional, by a dual certificate checked by the kernel on 496 pieces; the door `riemannHypothesis_of_pfLevelK_ge_five`); `plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean` (the door `riemannHypothesis_of_dedekindGaussian_ne_zero`, the kernel identity `archKernelChi_sub_archKernel`, `weilFormK`, `PFLevelK`); receipts `2026-11-08_dedekind_gaussian_ladder`, `2026-11-08_dedekind_transfer` | `RH.riemann_hypothesis_of_zeta_ne_zero` | (a) the explicit formula of `L(·, χ₋₄)` so that `PFLevelK` at every level gives `ζ_{ℚ(i)}` zero-free (classical, not RH-strength); (b) the step: gap absorption K3 holds at steps 2–4 (margins 1.13, 0.65, 0.35), fails from step 5 (the split prime 5); (c) level certificates for `PFLevelK` (minima 1.51 … 1.7e−4 at levels 3–12, against `ζ`'s 9.5e−4 … 1e−46) |
| Lee–Yang / Ruelle | sealed `ruelle_core`, the four Lee–Yang doors; `plans_2026-11-10/coupled_nogo/CoupledNoGo.lean` (prime-built stages never reach `ξ`); receipt `2026-11-10_leeyang_tied_scale` (`M ≤ 6`: every tied-scale zero polynomial is a ferromagnet) | `rh_of_leeYang_ising_diagonal`, `rh_of_xiIsLeeYangLimit`, `rh_of_siteProd_approximants` | `Ξ` as a limit of normalised ferromagnets built without the zeros: the sampled Pólya kernel `Φ(σ(k − N/2))` as the coefficients (untested) |
| P2, the theta chain (thesis) | `thesis_rh/lean_rh_final/`: `RiemannHypothesis/ThetaLeeYang.lean`, `RHClose/PolyaCasimir.lean` (1 gap), `RHClose/ThetaKernelTransform.lean` (1), `RHClose/ThetaZerosLattice.lean` (1), `RHClose/ThetaBridge.lean`, `RiemannHypothesis/ZetaThetaBridge.lean`, `RiemannHypothesis/PrimonGasLeeYang.lean`, `RiemannHypothesis/LeeYangBridge.lean` (3), `RHClose/LaguerrePolya.lean`, the `Polya*` files; `thesis_rh/RH_THEORY_2026-09-03.md` §§2–4 | the Lee–Yang doors; `PhiHat_eq_xiLine`; `realRooted_of_eighth` | the theta mixture over temperatures staying Lee–Yang (G2, G3); the five gaps (G1, G4) |
| Brandt sites and couplings | `plans_2026-11-11/brandt_sites/BrandtSites.lean` (the door file, 2026-11-11: sites `λ/√2` and ferromagnets `(B + Bᵀ)/6` of the sealed certified levels `RH.FillM8` at every prime `11 ≤ q ≤ 293`); `plans_2026-11-07/fold_rungs/` (five files: Ramanujan for `q ≤ 100` at 23, maximal orders, Gross lattices); `RH.Ruelle.Brandt167`; thesis Sage 283–290, 315–317 | `rh_of_siteProd_approximants` (`c² ≤ 4` from Ramanujan); `rh_of_leeYang_ising_diagonal`; their Vitali forms | the convergence of the Brandt site products (or ferromagnet approximants) to `Ξ`, as `hbd` + `hseg`: the Satake angles over `σ_k` must approach the zeros |
| Kerr | `plans_2026-11-07/kerr_complex_time/KerrComplexTime.lean`, `plans_2026-11-08/kerr_superradiance/{ModeMap, WardSpectral, Superradiance}.lean`, `plans_2026-11-10/wire_kerr/WireKerr.lean` | `rungDefinite_all_iff_rh`, `rh_iff_strip`, the thesis RH | cool fold rungs definite; inner-horizon resonances; the Hecke bound at each zero; `ModeMap.omega` is the Lee–Yang variable `toT`, so the Kerr route joins the Lee–Yang one |
| Tower limit | `plans_2026-11-07/natural_hodge/TowerLimit.lean`, `plans_2026-11-10/wire_rungs/WireRungs.lean` | `rh_of_hodgeRealisation` | a window map into the direct limit of Brandt levels |
| Weil–Eichler | `plans_2026-11-07/weil_deligne/` (`EichlerFromRamanujan`, `RamanujanFromPointCount`, `ESWeilFromWeilKummer`, `FrSurjectiveFromFLT`, `BrandtHalfFromEmbedding`, …), `plans_2026-11-10/wire_weil/WireWeil.lean`; the AxiomMath Stacks file `PositiveExponentialSums` (to vendor) | `pencil_hodge_of_eichler`; `RH.P2M.WeilConjectures.weil_conjectures_curves` | Eichler–Shimura per Hecke prime; the embedding `φ`; `HeckeMatch`'s two gaps |
| Refutation | `plans_2026-11-07/natural_hodge/RealisationNoGo.lean` (`windowRealisation_tower_false`) | beside `windowRealisation_tower` | a corrected realisation statement |
| Shell, level certificates, the live hole | frozen (units 50–60) | `riemannHypothesis_of_crossBound`, `riemannHypothesis_of_pfLevel_ge_four` | `CrossBound n` (`n ≥ 10¹⁰`), the step for `3 ≤ n < 10¹⁰`; each next level; `widen_core_ge_three` |

The agents' preparation (triage, docstring review, compile logs) for the Connes, golden, rungs, Kerr and Weil families is in
`work_prep_connes/`, `work_prep_golden/`, `work_prep_rungs/`, `work_prep_kerr/`, `work_prep_weil/` (gitignored); their doors are
committed in `d5336cf4`.

## 2. Order of building (in intake; no freezing)
1. The ℚ(i) route's chain: monotonicity of `PFLevelK`; `PFLevel 3 ⇒ PFLevelK 3` (the level-3 identity of the notes); the K3 step
   as a transfer lemma; the door with the explicit formula of `L(·, χ₋₄)` as its one stated hypothesis. Then a `PFLevelK`
   certificate at levels 4 and 5 (margin ≈ 1.4 against `ζ`'s 1e−7). *Built 2026-11-11 in `plans_2026-11-11/qi_chain/`
   (the hypothesis stated as `WeilCriterionK`, the explicit formula's consequence). Level 4 proved 2026-11-11 in `plans_2026-11-11/qi_level_four/`; level 5 proved 2026-11-12 in `plans_2026-11-12/qi_level_five/`
   (`RH.QiCheck5.pfLevelK_five`, 664 kernel-checked pieces); level 6 remains.*
2. The Brandt sites/couplings door file onto the Lee–Yang doors.
3. The P2 files: compiled at the pin, their gaps stated as open inputs, doors onto the Lee–Yang route.
4. The sampled-Pólya-kernel test for the Lee–Yang route (registered Sage run: roots of `Σ_k Φ(σ(k − N/2)) z^k` on the circle, then
   the inverse fit, starts in parallel).
5. The Stacks module for Weil–Eichler.
Each route's chain is checked by compiling it at the pin; a route is frozen when Tom says so.
