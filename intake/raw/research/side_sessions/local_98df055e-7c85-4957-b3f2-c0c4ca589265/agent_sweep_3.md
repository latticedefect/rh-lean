# Sweep 3: Bridge slice_03 (29 files) + Thesis/RHProof (29 files)

Read-only. All 29 files of `slice_03` and all 29 files of `lean/OAI/Thesis/RHProof/` were read in full (Bridge files
by `Read`; `PhotonPrincipalSplit` and the long proof bodies of `LeeYangProof`/`TailEventually` were read for statements and
docstrings, bodies skimmed). To get exact statements of the neighbouring inputs I also read `ContractSpine`, `ForceHalf`
(head), `EulerHalf` (docstring + defs), `MotiveSpine`, `MotiveHecke`, `HalfRange`, `HilbertPolya`, `LeeYangPrimes`,
`ArchimedeanJoin`, `Archimedean`, `PhotonLevelsRH`, `PhotonContinuation` (outline), `DescentBMotive`, and the generated
leaf files `DescentA/B` + `HalfChain` `CentralExponent`, `LowGramScale`, `LowSourceScales`.

Verification tags used below:
* **[LV]** = checked in a scratch `lean_run_code` snippet (no project file touched, no `lake build`). Snippets are in the Appendix.
* **[num]** = checked numerically (Python, exact rationals where stated). Not Lean.
* untagged = from reading.

`lean_hover_info` on the `: Prop` defs returns only the type and docstring, not the body. The exact statements below are
taken from the source text of the definitions.

---------------------------------------------------------------------------------------------------------------------

## 0. Headline findings (read these first)

1. **Nothing in the 58 files proves, refutes or reduces any of the 16 provider-less inputs.** The nearest things are
   equivalences or one-way implications among the inputs themselves (Section 2).
2. **Thesis `RHProof`: every RH-bearing object that matters is an opaque `axiom X : Prop`.** `WeilPositivity`, `LemmaL`,
   `CKMRVd32`, `throat_identification`, `weil_is_lee_yang_partition` have no content. No Bridge theorem can prove or
   reduce them; they can only be *replaced by a definition* (Section 4, C6). 68 `axiom` declarations in total, many `: True`.
3. **Three thesis axioms are inconsistent [LV]** (each derives `False`): `GraphRH.deligne_bound` (states `lam^2 ≤ 4q` for
   every real `lam`), `LeeYang.lee_yang_circle_theorem` (n=3, all off-diagonal `A_ij = -1`, `z_k = -2+√3`; the partition sum is
   `(1-t)(t²+4t+1) = 0`), and `GramPoints.gramPoint_exists_unique` (the thesis' `riemannSiegelTheta` uses principal
   `Complex.arg ≤ π`, so for `t > 2π` it is `< π − π log π < 0` and never equals `nπ`, `n ≥ 1`). Only the last is on a wiring-report
   path (`Main.riemann_hypothesis_via_gram`, `CCMDiscretization.rh_of_gram_nonneg`). Every thesis theorem that consumes the
   axiom set is vacuous. This also means `ArchimedeanJoin`'s link to the thesis `riemannSiegelTheta` is only local (see C7).
4. **Outside my slice, but found while checking the "19 leaves": 12 of the 13 non-Euler leaves are false as stated [LV].**
   Each of `balanced/high/floor_source_margin_{descA,descB,half}` (9), `source_gram_power_{descA,descB}` (2) and
   `source_compensated_gram_sqrt_half` (1) has a closed-form witness that derives `False` from the leaf. The 13th,
   `noCommonZero_descB`, is implied by the chain's own hypothesis `NoCommonZeroAt (1/2)` (trivial monotonicity [LV]).
   With the six ½ Euler leaves that `HalfEulerWalls` refutes, **all 19 leaves are either refuted as stated or redundant.**
   Mechanism: the generator shifts the threshold constants (`8999/48000 → 1501/24000, −2999/48000, −3/16`;
   `2(θ−11/16)` in the power identities) but keeps OpenAI's fixed geometry (`17/48`, `499/4000`, `5747/12000`, `d = 13/16`).
   At the tight witness the θ=7/8 original holds with equality, so the shifted statement is off by `8999/48000 − T`.
   Details in Section 3.

---------------------------------------------------------------------------------------------------------------------

## 1. One line per file

### 1a. Bridge slice_03

| file | main proved results | own open inputs |
|---|---|---|
| PhotonLightUp | `eventually_zeroFree`, `limit_of_zeros`, `zeros_light_up` (Hurwitz), `strip_zeroFree_iff` (L(η₀) zero-free on ½<Re<1 ⟺ levels eventually zero-free on compacts), `photonLevels_*` instances, `photonLevels_zeroFree_above_openai`, `photonLevels_narrow_iff`, `riemannHypothesis_of_levels_zeroFree`, `riemannHypothesis_of_narrow` | plain hyps: strip zero-freeness of the levels / `L(η₀)≠0` on ½<Re≤41999/48000. No sorry. |
| PhotonPrincipalSplit | `photonLow_eq_rows`, `cuspLow_eq_rows`, `photon_add_cusp_eq_split`, `photon_defect`, `photon_principal_iff_cusp_free` (A⟺B), `photonLow_sample_local`, `aliasing_identity`, `block_poisson_filtered`, `blockPhotonClass_{anti,mul}`, `actualCongruenceCoefficient_photon`, `block_photon_eq_class_one`; `no_windowFree_{photon,cusp}` conditional on the named Props | `PrincipalRowSampleSensitive`, `PrincipalRowGapSensitive` (paper-level, hypotheses of `no_windowFree_*`). No sorry. |
| PhotonProbe | gain-1 probe: `gainMultiplier_sextic`, `principalRowIntegral_eq_gain` (OpenAI's principal row = `gainRowIntegral 6 (1/6)`), `photonRowIntegral_eq_photon`, `photon_ordered_double_shift`, `photon_double_residue`, `photon_residue_signal`, `photonProbe_decomposition`, `photon_high_clause`, `photonCorrection_clause`, `photon_residue_signal_openai`, `coordR_photon` | **2 sorry:** `photonContour_holds`, `photon_remainder_isBigO` |
| PhotonProbeLow | `untwisted_*` (cusp = 0, CS attained), `lowClause_iff_signal_of_high`, `photon_low_iff_signal`, `photonSignalInput_iff`, `photon_low_iff_photonSignal`, `euler_one`, `free_one`, `principal_one`, `primitiveContractAt_of_photonOne`, `photonOne_low_iff_signal_all` | none of its own; inherits PhotonProbe's 2 sorries through `principal_one`; the low clause is a hypothesis |
| PhotonRenorm | `heckePoly_ne_zero`, `E_ne_zero`, `E_zero`, `heckePoly_two/three`, `ward_one`, `RenormalizedTower`, `toPhotonTower(_locallyZeroFree)`, `riemannHypothesis_of_renormalized` | **sorry** `renormalizedTower_exists`; **open input** `RenormalizedTower.LocallyZeroFree` |
| PhotonSector | `photon_LSeries` (Σσ₁(n)n^{-s}=ζ(s)ζ(s−1)), `cm_dual_cancel_orthogonal_photon`, `cm_char_cusp`, `PhotonTower`, `riemannHypothesis_of_photonTower` | **sorry** `photonTower_exists` (so `riemannHypothesis_of_photon` is conditional) |
| PhotonSignal | `LFunction_ne_zero_of_signal_small`, `riemannHypothesis_of_eta0_signal`, `tendsto_Lstar`, `PhotonSignalTower`, `photonSignalShift_tendsto`, `riemannHypothesis_of_photon_signal` | **sorry** `photonSignalTower_exists`; hyp `∀ω>0, signal η₀ 1 c = O(x^{½+c+ω})` |
| PhotonTargetEta0 | `photonTargetEta0`, theta identity and FE, `completed_eq`, `photonTarget_eta0_L` (`L_b(s)=L(η₀,s)`) | none |
| PhotonWallBox | `level_window`, `photonWall_of_boxes`, `riemannHypothesis_of_boxes` (rectangle contour shift) | hyp `hbox` (zero-free box + bound, per level) |
| PoleCheck | `regularizedL_eta0_one` (= L(1,χ₋₃)), `_ne_zero`, `rreg_one_ne_product`, `constTower`, `renormalizedTower_nonempty` | none |
| PrincipalPhoton | `fixedSourcePrincipal_mask`, `LFunction_fixedSourcePrincipal_eq_photon`, `principalRowIntegral_eq_photon` | none |
| ProbeBraid | `lowSeparatedIntegrand_eq_photon_add_cusp`, `probe_braid` | none |
| ProbeOnly | `contract_of_probe_bounds`, `zeta_ne_zero_of_probe_bounds` (2/3<θ≤7/8) | **open input** `ProbeBoundsAt`; structure `TailTheta` |
| QuadraticSwing | `quadratic_low_wall` (23/40), `quadratic_low_attained`, `quadratic_row_norm`, `low_bound_of_energies`, `coordRn_*`, `defect_not_summable`, `quadratic_contract : UniformCommonProbeAt (3/4) (−2/5)`, `zeta_ne_zero_quadratic_swing` | **3 sorry:** `quadraticProbe` (a sorry'd def), `quadratic_probe_low`, `quadratic_probe_high` |
| RHTie | `PhotonWall`, `riemannHypothesis_of_photonWall`, `eta0_ne_zero_of_photonWall`, `riemannHypothesis_of_zeroFree_levels` | `PhotonWall P c`, `LocallyZeroFree` |
| Socket | `nonzero_of_common_signal_at` (OpenAI's criterion, boundary θ), `_seven_eighths`, `sSup_le_of_uniform_margin`, `sSup_le_half_of_forall` | none |
| SplitWall | `split_low_wall` (σ₀ ≥ 1−147z₀/160), `split_sextic` (271/320), `split_not_half` (≥ 9/16), `low_with_gram_eq_chain` | none (hypotheses model the cost system) |
| StrongFront | `norm_F_sub_L_le_of`, `lattice_theta_small_pow`, `strip_zero_pinned_pow`, `lattice_theta_exp_small` | none |
| StrongFrontExp | `norm_smallPiece_le_exp`, `strip_zero_pinned_exp`, `strip_zero_pinned_sqrt` (√q front) | none |
| SymmetricLevels | `SymmetricLevelTower`, `real_on_line`, `zero_quadruple`, `locallyZeroFree`, `toPhotonTower(_locallyZeroFree)`, `riemannHypothesis_of_symmetricLevels` | **sorry** `symmetricLevelTower_exists` |
| TailEventually | `window_at`, `box_mono`, `tailEventually_of_golden`, `riemannHypothesis_of_tailEventually`, `riemannHypothesis_of_tailGolden` | **open inputs** `TailEventually`, `TailGolden` (+ level hyps `hS hN hq`) |
| TailOpenAI | `beta_le` (**closed**: β ≤ 41999/48000), `tail_above_openai`, `tailEventually_of_strip`, `riemannHypothesis_of_strip` | `LevelContinuation levels` (proved for `photonLevels`), `hstrip` |
| TeethContour | `teeth_fit_low_contour` (29/40), `teeth_fit_openai_contour` (2455/3328), `teeth_wall` (29/40), `low_side_wall` (31/36), `openai_geometry_low` | none (arithmetic model) |
| TeethFit | `teeth_fit_three_quarters`, `floor_only_bound` (5/6), `counts_only_bound` (37/42) | none (arithmetic model) |
| Throat | `throat` (⟨ξ,U_xξ⟩ = 1/√cosh x), `throat_pair`, `xi_normalized`, `dilate_pairing`, `dilate_add`, `throat_posDef` | none |
| TowerProbe | `hidden_zero_le`, `visible_zero_le`, `TowerZeros`, `TowerZeros.windowBound`, `riemannHypothesis_of_photon_towerZeros`, `hecke_family_of_towerZeros` | **sorry** `photon_towerZeros_exists` |
| WardGrassmann | `wardCounter_differentiable`, `frullani`, `tendsto_wardProduct`, `Z_differentiable`, `zeta_ne_zero_of_wardConvergence`, `riemannHypothesis_of_wardConvergence` | **open input** `WardConvergence` (1 provider elsewhere) |
| WeilParity | `weil_comp_neg`, `weil_odd`, `weil_add_odd`, `conv_*`, `weil_parity_split`, `weil_lee_yang_partition` (h = 0), `parity_oddPart_zero`, `parity_nonvanishing`, `blaschke_*`, `weil_add`, `primeSummable`, `isTest_parts`, `weilPositive_of_sectors`, `sectors_of_weilPositive`, `riemannHypothesis_of_sectors` | **open inputs** `WeilCriterion`, `ArchIntegrable (conv g g)`, `EvenSectorPositive`, `OddSectorPositive` |
| WilsonPencil | `kernel_minus/plus`, `pencil_eq_heckePoly`, `pencil_massless_photonPoly`, `transfer_metric`, `det_metric`, `ramanujan_of_metric`, `photon_metric_indefinite` | none |

Sorry/axiom cross-check by text count: sorry-lines only in PhotonProbe (2), PhotonRenorm (1), PhotonSector (1), PhotonSignal (1),
QuadraticSwing (3), SymmetricLevels (1), TowerProbe (1). No `axiom` declaration in any of the 29 files.

### 1b. Thesis `lean/OAI/Thesis/RHProof/` (29 files)

| file | content | status |
|---|---|---|
| WeilReduction | `axiom WeilPositivity : Prop`, `axiom LemmaL : Prop`, `axiom theorem_R : WeilPositivity ↔ RH`, `axiom theorem_P : LemmaL → WeilPositivity`; `rh_of_lemmaL`, `rh_of_lemmaL_skeleton {W Lm} (W↔RH) (Lm→W) Lm`, `sigma_localization` | 4 axioms (opaque Props) |
| Main | `zero_free_half` (closed), `rh_via_lee_yang_schur/lp/transport`, `axiom weil_is_lee_yang_partition_holds`, `riemann_hypothesis`, `ccmMu_nonneg_at_gram`, `riemann_hypothesis_via_gram` | 1 axiom; both RH theorems axiom-gated |
| SchurClosure | `schur_nonneg_of_norm_le`, `schur_iff_norm_le`, `lee_yang_is_schur`, `eichler_to_schur`, `full_closure`, `rank_one_frobenius_factorizes`, `rank_one_cross_identity`; `axiom weil_is_lee_yang_partition : Prop`, `axiom schur_closure_yields_lemmaL` | 2 axioms |
| LeeYang | single-site base cases; `axiom lee_yang_circle_theorem` | 1 axiom, **false [LV]** |
| LeeYangProof | `no_zeros_outside_of_no_zeros_inside`, `zeros_on_unit_circle`, `nonvanishing_of_ratio_bound`, `blaschke_identity`, `blaschke_norm_le`, `lee_yang_two_spins`, `lee_yang_three_spins_real`, `lee_yang_four_spins_real`, `asano_chain`, `lee_yang_induction`, `uncoupled_nonvanishing` | proved (2-, 3-real-, 4-real-spin cases; general n open, replaced by the false axiom in `LeeYang`) |
| Transport | `positivity_at_integer_q`, `positivity_closed`, `indicial_on_line`, `rh_via_transport`; `axiom throat_identification : Prop`, `axiom transport_yields_lemmaL` | 2 axioms (opaque) |
| LPBridge | `rh_via_lp`; `axiom CKMRVd32 : Prop`, `axiom lp_yields_lemmaL` | 2 axioms (opaque) |
| CKMRV | `RHProof.SpherePackingStandIn.*` (opaque stand-ins + 3 copied predicates); 6 `sorry` re-exports (`e8_optimal`, `leech_optimal`, `leech_unique`, `leech_is_rootless`, `leech_has_even_norms`, `leech_is_unimodular`); `axiom ckmrv_d32 : True` | 6 sorry + 1 vacuous axiom |
| CKMRV32 | `weight_16_dim_2`; `bw32_density_from_factors : True`, `lp_bound_is_generic` (trivial) | text only |
| BW32Rootless | `dim_M16` (proved from Mathlib's `dimension_level_one`), kissing-number arithmetic, `bernoulli_prime_{691,3617}` by `native_decide`; `axiom bw32_rootless : True` | 1 vacuous axiom |
| MagicFunction32 | `cusp_16_iso_mod_4`, `dim_M4_one`, `E4_const`, `E4_linear`, `Delta_linear`, `E4_nz` (all Mathlib re-exports) | proved |
| LogDictionary | `mellin_is_dirichlet` (Mathlib `hasSum_mellin`); `explicit_formula_is_poisson : True` | trivial |
| ThroatMeasure | `gammaArg`, `throatMeasure t = normSq Γ(¼+it/2)`, `riemannSiegelTheta t = arg Γ(¼+it/2) − (t/2)log π` (principal `arg`), nonneg/pos lemmas | proved; `riemannSiegelTheta` is not the continuous RS θ |
| GramPoints | `N₀`, `gramPoint`, `gramPoint_eq`, `_gt_two_pi`, `_gt_one`, `_unique`; `axiom gramPoint_exists_unique` | 1 axiom, **false [LV]** |
| CCMDiscretization | `ccmMu_antitoneOn`, `ccmMu_tendsto_zero`, `ccmPincer`, `rh_iff_ccmMu_nonneg_at_gram`, `rh_of_gram_nonneg`; `axiom ccmMu`, `ccmMu_eq_prolate`, `gramPoint_tendsto_atTop` | 3 axioms |
| Prolate | `ProlateLambda`; 11 axioms incl. `prolateMinPositiveEigenvalue(_antone,_tendsto_zero)`, `prolate_trace_nonneg`, `prolate_rh_iff_min_nonneg`; `prolate_weil_bridge` | axiom set already yields RH: `_antitone` + `_tendsto_zero` give `μ_l ≥ 0` for `l > 1`, then `prolate_weil_bridge` (from reading, not Lean-checked); `prolate_trace_nonneg` alone would also do it and is unused (`lean_references`) |
| Sonin | `lemma_l_archimedean_closure`; 6 axioms (types + `True` placeholders) | placeholders |
| Metaplectic | 15 axioms, all `True`/opaque types | placeholders |
| QuartetForcing | 11 axioms incl. `quartet_forcing_rule : Receipts → RH`; `quartet_forcing_yields_rh : RH` | axiom-derived RH |
| GraphRH | `ihara_discriminant_nonpos`, `mass_gap`, `eisenstein_discriminant`; `axiom deligne_bound`, `ihara_roots_verified : True`, `lee_yang_verified : True` | `deligne_bound` **false [LV]** (unused) |
| Pincer | `infimum_nonneg`, `nonneg_of_tendsto_of_nonneg`, `pincer_topology` | proved (topology only) |
| SumOfSquares | `sum_sq_nonneg` | proved |
| OS3 | `os3_ferromagnetic` and L-series re-exports | proved (Mathlib) |
| EulerProduct | Euler product re-exports, `os3_to_zero_free` | proved (Mathlib), closed |
| FunctionalEquation | `functional_equation`, special values | proved (Mathlib) |
| ZeroFreeRegion | `zeta_ne_zero_of_one_le_re` (closed), Chebyshev re-exports | proved (Mathlib) |
| Connes | `connes_thm4_for_re_gt_1`; 4 `True` axioms | placeholders |
| Substrate | `eichler_nonneg`, dimension arithmetic by `decide` | trivial |
| GoldenEigenform | golden-ratio identities (Mathlib) | trivial |

---------------------------------------------------------------------------------------------------------------------

## 2. The 16 provider-less inputs: exact statement and relation to my files

Convention: `β` = `HeckeZeroSupremum.beta`; `signal` = `HeckeSignal.signal`.

### 2.1 `ContractSpine.PhotonSplitAt θ c`
`θ < β → ∃ ω σ, 0<ω ∧ ω<β−θ ∧ 0<σ ∧ ∃ Δ D, ∃ F : SourceData D, ∃ H : Character → ℂ → ℂ,
 (∀η, AnalyticOnNhd ℂ (H η) {θ<Re}) ∧ (∀η s, θ<Re s → ‖H η s − 1‖ ≤ ½) ∧ (∀η, F.probe η = O(x^{θ+c+ω})) ∧
 (∀η, sourcePhotonPrincipal F η Z / sourceNorm F Z − signal (η.excludePrimes F.S _) (H η) c Z = O(x^{β+c−σ})) ∧
 (∀η, sourceFree F η Z / sourceNorm F Z = O(x^{β+c−σ}))`.
* Proves it / special case / conjunct: **nothing.**
* Same-shape objects for a *different probe J*: `PhotonProbeLow.euler_one` (H = 1, all θ), `free_one` (no free rows), `principal_one`
  (modulo PhotonProbe's two sorries), and `primitiveContractAt_of_photonOne`, which lands in `ForceHalf.PrimitiveContractAt θ (−1/8) ω (267/800)`.
  That is the gain-1 probe `photonJ₁` with mask η and H = 1, not `F.probe` with OpenAI's pools. It does not give `PhotonSplitAt`.
* Negative evidence only: `SplitWall.split_not_half` (9/16 wall after the b/12 removal), `TeethContour.low_side_wall` (31/36), `QuadraticSwing.quadratic_low_wall` (23/40).
  These are hand-built cost models, not OpenAI's constraint system, so they do not refute the Prop.

### 2.2 `EulerHalf.PhotonSplitMotiveHalf c`
`1/2 < β → ∃ ω σ …, ∃ Δ D F, MotiveClauseHalf F.S ∧ (F.probe η = O(x^{½+c+ω})) ∧ (principal − signal(…, sourceCorrection η F.S) c = O(x^{β+c−σ})) ∧ (free = O(x^{β+c−σ}))`.
It is `PhotonSplitMotiveAt (1/2) c` by `Iff.rfl`. Nothing in my files proves it, a special case, or a conjunct.

### 2.3 `HalfRange.PhotonSplitZeroRange`
`∀θ, ½<θ → θ ≤ 41999/48000 → ∃ c, PhotonSplitZeroAt θ c`. Nothing proves it. Aside: `Socket.sSup_le_half_of_forall`
(∀θ>½, sSup(insert ½ S) ≤ θ ⟹ ≤ ½) is a second way to turn a range of θ into ½ (HalfRange argues pointwise instead).
For θ ≥ 2/3 the `NoCommonZeroAt` conjunct is vacuous (`MotiveHecke.noCommonZeroAt_of_two_thirds_le`), so on `[2/3, 41999/48000]` the range is `PhotonSplitThreeAt`.

### 2.4 `HilbertPolya.LemmaA`
`LemmaA T η c := ∃ u v : ℕ → E, ∃ B, (∀k, ‖u k‖≤B ∧ ‖v k‖≤B) ∧ ∀ᶠ x in atTop, Tendsto (k ↦ x^{½+c}⟪u k, e^{i·log x·A_k}(v k)⟫) atTop (𝓝 (signal η 1 c x))`
(used as `∀ primitive η, LemmaA T η c`). Nothing proves it.
* Direction that exists (in HilbertPolya): `LemmaA T η c ⟹ signal η 1 c = O(x^{½+c})` (`signal_isBigO_of_lemmaA`). For η = η₀ this implies
  `PhotonProbeLow.PhotonSignalInput c`, the hypothesis of `PhotonSignal.riemannHypothesis_of_eta0_signal`. So `LemmaA` is the **stronger** hypothesis.
  The converse (a signal bound ⟹ a tower with that limit) is in no file.
* `TowerProbe.TowerZeros` is the explicit-formula analogue (a diagonal tower `A_k = diag(γ_j)` would realize it only for the on-line part with `rest = 0`); no theorem produces `LemmaA` from it.
* **Name trap:** `Throat.lean` calls `throat_posDef` "Lemma A" (thesis receipt 029, `1/√cosh` positive-definite). `HilbertPolya.LemmaA` is a different statement.

### 2.5 `LeeYangPrimes.TailSubordinate levels`
`∀ω∈(0,1], ∃M≥0, ∀k, ∃Gt, DifferentiableOn Gt (box (½+ω) 0 √(5 log N_k)) ∧ Gt = (R_k)⁻¹ on Re=3 ∧ ‖Gt w‖ ≤ M e^{(Im w)²/2} on the box`.
Nothing proves it. Relation: **`TailSubordinate levels` with `N_k → ∞` implies `TailEventually levels` [LV]** (restrict the box with `TailEventually.box_mono`; early levels are no longer needed).
So it is strictly stronger than the `TailEventually`/`TailGolden` input and redundant for the RH conclusion; the converse fails (early levels).

### 2.6 `MotiveHecke.PhotonSplitZeroAt θ c` = `NoCommonZeroAt θ ∧ PhotonSplitThreeAt θ c`
Nothing in my files proves it, a special case or a conjunct. See 2.7 and Section 3 for the conjunct `NoCommonZeroAt`.

### 2.7 `MotiveSpine.PhotonSplitThreeAt θ c`
`θ<β → ∃ω σ …, ∃Δ D F, (F.probe η = O(x^{θ+c+ω})) ∧ (principal/N − signal(η.excludePrimes F.S _)(sourceCorrection η F.S) c = O(x^{β+c−σ})) ∧ (free/N = O(x^{β+c−σ}))`.
Nothing proves it. One relation to a file of mine: **`PhotonSplitThreeAt θ c ⟹ ∃ S hS, ProbeOnly.ProbeBoundsAt θ c S hS`** (for θ<β; take S = F.S, J = F.probe η, use `ContractSpine.probe_eventually_eq`) **[LV]**.
So `ProbeBoundsAt` is the existential-J generalisation of the same two bounds (free/principal merged).

### 2.8 `PhotonRenorm.RenormalizedTower.LocallyZeroFree T`
`∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Rreg k z ≠ 0`, `U = {Re s > ½}`. Nothing proves it. Relations:
* `RenormalizedTower.toPhotonTower_locallyZeroFree` gives `PhotonTower.LocallyZeroFree` from it (and back: `Φ = Rreg/E`, `E ≠ 0`), so the two are equivalent.
* `SymmetricLevels.SymmetricLevelTower.locallyZeroFree` proves the same shape for `Ξ_k` from the field `visible_on_line` with `H_k → ∞`.
  With `Rreg k := Ξ k / g`, `R k s := Rreg k s/(s−1)`, any `SymmetricLevelTower` yields a `RenormalizedTower` with `LocallyZeroFree` (routine, not stated in Lean).
  So `symmetricLevelTower_exists ⟹ renormalizedTower_exists ⟹ photonTower_exists` (three sorries, one chain).
* `PoleCheck.constTower` is inhabited; for it `LocallyZeroFree` ⟺ `regularizedL η₀ z ≠ 0` on `U` ⟺ **`ζ(s)L(s,χ₋₃) ≠ 0` for Re s>½** (the Dedekind zeta of ℚ(ω)). That is **stronger than RH for ζ**;
  the docstrings of `PhotonSector` ("equivalent to RH") and `PoleCheck` ("true iff RH") are loose by the factor `L(s,χ₋₃)`. Lean's `riemannHypothesis_of_photonTower` only extracts the ζ factor.
* `PhotonLightUp.photonLevels_strip_zeroFree_iff` is the analogue for the constructed levels `photonLevels` (normalised to `L(η₀)`, strip ½<Re<1): equivalent to `L(η₀)≠0` on the strip.
  Not the same object: `photonLevels` converge to `L(η₀)` on `0<Re<4` only (`LevelContinuation`), a `RenormalizedTower` needs convergence to `(s−1)L(η₀)E` on all of `Re>½`.

### 2.9 `ProbeOnly.ProbeBoundsAt θ c S hS`
`θ<β → ∃ω σ, 0<ω ∧ ω<β−θ ∧ 0<σ ∧ ∀η primitive, ∃J, J = O(x^{θ+c+ω}) ∧ (J − signal(η.excludePrimes S _)(sourceCorrection η S) c) = O(x^{β+c−σ})`.
Nothing proves it. Closest: `PhotonProbe.photon_high_clause` + `PhotonProbeLow.photon_low_iff_signal`, for J = `photonJ`, mask η, **H = 1**, offset `c₁ = −l_x/2`.
Different mask, different H, so not a special case. The gain-1 Euler clause is trivial at every θ (`euler_one`), which is the only thing that route gains over ProbeOnly.
See 2.7 for `ThreeAt ⟹ ProbeBoundsAt`.

### 2.10 `TailEventually.TailGolden levels`
`∀ω∈(0,1], ∃M≥0, ∀n:ℕ, ∀ᶠk, ∃Gt, DifferentiableOn Gt (box (½+ω) 0 φⁿ) ∧ Gt = (R_k)⁻¹ on Re=3 ∧ ‖Gt w‖ ≤ M e^{(Im w)²/2}` (φ = golden ratio; unrelated to `GoldenEigenform`).
* `tailEventually_of_golden` (proved): `TailGolden ⟹ TailEventually`; the converse is a one-line instantiation `Y = φⁿ` **[LV]**.
* For `levels = photonLevels`: **`TailGolden ↔ TailEventually ↔ hstrip` [LV]**, where `hstrip` is the hypothesis of `TailOpenAI.riemannHypothesis_of_strip`,
  `PhotonContinuation.riemannHypothesis_of_photonLevels_strip_only` and `PhotonLevelsRH.riemannHypothesis_of_photonLevels_strip`.
  Proof: `TailOpenAI.tailEventually_of_strip` + `PhotonContinuation.levelContinuation_photonLevels` one way, restriction ω ≤ 17999/48000 ≤ 1 the other.
* Conjunct already proved: for ω > 17999/48000 the clause holds for any `levels` with `LevelContinuation` (`TailOpenAI.tail_above_openai`, instantiate `Y = φⁿ`). Open part: ω ∈ (0, 17999/48000].
* Strength: `riemannHypothesis_of_tailEventually` goes through `PhotonLevelSignal.riemannHypothesis_of_photonLevels`, which calls `PhotonSignal.riemannHypothesis_of_eta0_signal 0`.
  So `TailEventually ⟹ PhotonSignalInput 0 ⟹ L(η₀) ≠ 0` on Re>½ (`LFunction_ne_zero_of_signal_small`); the ζ_K-strength remark of 2.8 applies.

### 2.11 `WeilParity.WeilCriterion`
`WeilPositive → RiemannHypothesis`, `WeilPositive := ∀ g, IsTest g → 0 ≤ weil (conv g g)`. Nothing proves it.
Thesis counterpart: `WeilReduction.theorem_R.mp : WeilPositivity → RH` (axiom). The two are the same shape, but the thesis `WeilPositivity` is an opaque `Prop`, so
`WeilCriterion` is derivable from `theorem_R` only after the definition `WeilPositivity := WeilParity.WeilPositive` (C6).

### 2.12 `WeilParity.ArchIntegrable` (report form: `∀ g, IsTest g → ArchIntegrable (conv g g)`, `ArchIntegrable f := Integrable (r ↦ cosTransform f r * archWeight r)`)
Nothing proves it. `ArchimedeanJoin.archWeight_eq : archWeight r = 2·phaseVelocity r + log π` gives, **[LV]**:
`ArchIntegrable f ⟸ Integrable (cosTransform f) ∧ Integrable (cosTransform f · phaseVelocity)`, and given `Integrable (cosTransform f)` it is **equivalent** to `Integrable (cosTransform f · phaseVelocity)`.
These are exactly the two hypotheses `hC`, `hCθ` of `ArchimedeanJoin.archTerm_eq_phase` / `weil_eq_phase`. Neither is proved for `C_c^∞` (needs Schwartz decay of `cosTransform` and a log bound on `Re ψ`, not in the files).

### 2.13–2.14 `WeilParity.EvenSectorPositive`, `OddSectorPositive`
`∀ g, IsTest g → (∀u, g(−u)=g u) [resp. g(−u)=−g u] → 0 ≤ weil (conv g g)`. Nothing proves either.
Proved reductions: `weilPositive_of_sectors` (given `ArchIntegrable`) and `sectors_of_weilPositive`, so **`Even ∧ Odd ⟺ WeilPositive`**; `weil_parity_split`/`weil_odd` show the cross term is odd and invisible to `W`.
`WeilPositive` itself is not reduced (`WeilCriterion` is only the mp half of Weil 1952; RH ⟹ positivity needs the unformalised explicit formula).

### 2.15 `RHProof.LPBridge.CKMRVd32` (`axiom CKMRVd32 : Prop`) — nothing. The only Lean content near it is `BW32Rootless.dim_M16`, `MagicFunction32.*` (Mathlib modular-form facts) and 6 `sorry`'d SpherePacking stand-ins. No Bridge file touches lattices or sphere packing.

### 2.16 `RHProof.Transport.throat_identification` (`axiom throat_identification : Prop`) — nothing.
`Bridge.Throat.throat` is the concrete Lemma A (position-space `⟨ξ,U_xξ⟩ = 1/√cosh x`); it says nothing about the `q→1` limit of graph ledgers that the axiom's docstring describes.

---------------------------------------------------------------------------------------------------------------------

## 3. The 19 leaves and `NoCommonZeroAt (1/2)` against my files

**Nothing in my 58 files proves, reduces or specialises any of them.** Files that live in the same variables:
`SplitWall`, `TeethFit`, `TeethContour`, `QuadraticSwing` (arithmetic cost models: `highE` is a cousin of `ProbeCentralExponent.sourceExponent`,
with `h = 13/16` at OpenAI's geometry, `TeethContour.openai_geometry_low`), but they are separate `Design` structures, not the leaf statements.
In particular `TeethFit.counts_only_bound` has `δ_f = 1/5, c = 2`; the descent leaves are at `δ_f = 1/50` (`a = 51/100`), counts `R ≤ 1−δ+loss`.
`QuadraticSwing.low_bound_of_energies` is plain Cauchy–Schwarz with the Gram and row energies as hypotheses; it does not touch `source_gram_power_*`.

### 3.1 The leaves are false as stated (outside my slice; found while checking)
Leaf files: `DescentA/Detector/{CentralExponent,LowGramScale}.lean`, `DescentB/Detector/{CentralExponent,LowGramScale}.lean`,
`HalfChain/Detector/{CentralExponent,LowGramScale,LowSourceScales}.lean`. `sourceExponent a d R q` is explicit
(`(17/48)(½−17/50)+a+17/50−1−a·5747/12000−d·17/50+dR+d(a−½)+(1/6)(17/50−½+q)`), and `original_exponent_identity` says
`sourceExponent a d R q = 8999/48000 + relativeExponent (2a−1) d R q`. So each `*_source_margin_*` leaf reads
`relativeExponent(…) + (8999/48000 − T) − Δ ≤ (θ=7/8 margin RHS)`: the left side is raised by `8999/48000 − T > 0` (≈ 0.125, 0.25, 0.375) and nothing else changed.

| leaf (threshold T) | witness | result |
|---|---|---|
| `high_source_margin_{descA,descB,half}` (T = 1501/24000, −2999/48000, −3/16) | δ=0, R=1, q=0, Δ=loss=ζ=0, d=13/16 | LHS−RHS = 0.1250, 0.2500, 0.3750 > 0: **[LV] `False`** |
| `floor_source_margin_{…}` | q=1/100, Δ=ζ=0, d=13/16 (tight at θ=7/8: equality) | **[LV] `False`** |
| `balanced_source_margin_{…}` | δ=0, x=0, R=1 (=`balancedRowCount 0 ½`), Δ=loss=ζ=0, d=13/16 | **[LV] `False`**; grid search gives max(LHS−RHS) = 0.12493, 0.24995, 0.37497 |
| `source_gram_power_descA` | Z=2, δ=0: LHS exponent `17/48 + 499/24000 = 8999/24000`, RHS `1501/12000` | **[LV] `False`** |
| `source_gram_power_descB` | RHS exponent `−2999/24000` | **[LV] `False`** |
| (`source_gram_power_half`, not in the 19) | RHS exponent `−3/8` | **[LV] `False`** |
| `source_compensated_gram_sqrt_half` | q=1, L=1, δ=0, Z=8: LHS ≥ √(Z^{17/48}) = 8^{17/96} > √3·8^{−3/16} | **[LV] `False`** (numerically LHS/RHS = 4.8, 25, 137 at Z=1e2,1e4,1e6) |

The RHS exponent in the power identities is `2(θ − 11/16)` (`1501/12000`, `−2999/24000`, `−3/8`), while the LHS `17/48 + 499/24000 = 8999/24000 = 2(41999/48000 − 11/16)` is θ-free.
`gen_half.py` rewrites the RHS but the geometry is fixed in the LHS, so the equalities hold only at θ = 41999/48000.
The six ½ Euler leaves are refuted by `HalfEulerWalls` (per the brief, not rechecked).

### 3.2 `NoCommonZeroAt (1/2)` and `noCommonZero_descB`
`NoCommonZeroAt θ := ∀ η primitive, ∀ s, θ<Re s → Re s ≤ 2/3 → L(η,s)=0 → primL η (6s−3) ≠ 0`.
* `noCommonZero_descB : NoCommonZeroAt (30001/48000)` follows from `NoCommonZeroAt (1/2)` by shrinking the band **[LV]**. No lemma for it exists (`NoCommonZeroAt` has no `.mono`).
  In `riemannHypothesis_half_motive` the hypothesis `NoCommonZeroAt (1/2)` is therefore already enough for this leaf; the leaf is a separate `sorry` only because `uniformCommonProbeMotive_of_chosen_descB` hard-codes it.
* `NoCommonZeroAt (1/2)` is implied by family GRH at ½, `∀ η s, ½<Re s → (s≠1 ∨ η.residue≠1) → LFunction η s ≠ 0` **[LV]**.
  That statement is the conclusion of `TowerProbe.hecke_family_of_towerZeros` (given its `TowerZeros` structures) and the hypothesis of `HeckeDirichlet.zeta_seven_eighths_of_hecke_half`. So the family-GRH route is strictly stronger than the chain's input.
* Nothing in my files proves `NoCommonZeroAt (1/2)` itself. `PhotonLightUp` and the `heckePoly_ne_zero`/`WilsonPencil` results are about `L(η₀)` and local factors, not about `primL η (6s−3)`.

---------------------------------------------------------------------------------------------------------------------

## 4. Cross-connections not yet wired

C1. **One open Prop under three names.** `TailEventually.TailGolden photonLevels` ⟺ `TailEventually photonLevels` ⟺ `hstrip` (hypothesis of `PhotonContinuation.riemannHypothesis_of_photonLevels_strip_only` and of
`PhotonLevelsRH.riemannHypothesis_of_photonLevels_strip`) **[LV]**. Connect with: `tailEventually_of_strip photonLevels levelContinuation_photonLevels`, `tailEventually_of_golden`, and the two one-line converses (restriction).
After that the wiring report's `[OPEN TailEventually]` and `TailGolden` (0 providers) collapse to the plain `hstrip`.

C2. **`TailSubordinate ⟹ TailEventually`** (`LeeYangPrimes` ⟹ `TailEventually`), needs `hN` + `box_mono` **[LV]**. Makes `LeeYangPrimes.riemannHypothesis_of_tailSubordinate` and `LevelTower.riemannHypothesis_of_level_boxes` special cases of the `TailEventually` route.

C3. **`PhotonSplitThreeAt ⟹ ProbeBoundsAt`** (`MotiveSpine` → `ProbeOnly`) **[LV]**. Different providers of `UniformCommonProbeAt` then share one source.

C4. **Gain-1 probe into `ForceHalf.UniformCommonProbeAt`.** `PhotonProbeLow.primitiveContractAt_of_photonOne` gives `PrimitiveContractAt θ (−1/8) ω (267/800)`.
`UniformCommonProbeAt θ c := θ<β → ∃ω σ, 0<ω ∧ ω<β−θ ∧ 0<σ ∧ PrimitiveContractAt θ c ω σ`, so a wrapper `UniformCommonProbeAt θ (−1/8)` (choose ω < β−θ, σ = 267/800, supply `hlow` at that ω) matches the hypothesis of `ForceHalf.{beta_le_of_probe_at, zeta_ne_zero_of_probe_at, rh_of_probe_half}`.
It needs the 2 PhotonProbe sorries and the low clause, and `photon_low_iff_photonSignal` says the low clause at ½ **is** `PhotonSignalInput`, i.e. the hypothesis of `PhotonSignal.riemannHypothesis_of_eta0_signal`. So this route is circular: it buys no leaf.
It does bypass the Euler clause (and so the 6 ½ Euler leaves and the 12 false margin/power leaves), because `H = 1`.

C5. **Three equivalent/ordered zero-freeness hypotheses for η₀.** (a) `PhotonLightUp.riemannHypothesis_of_narrow` hyp: `L(η₀)≠0` on ½<Re≤41999/48000; (b) `riemannHypothesis_of_levels_zeroFree` hyp: levels eventually zero-free on compacts of ½<Re<1;
(c) `PhotonSignal.riemannHypothesis_of_eta0_signal` hyp (signal bound). (a)⟺(b) is `photonLevels_narrow_iff`; (c)⟹(a) is `LFunction_ne_zero_of_signal_small`. Also `TailEventually ⟹ (c) ⟹ (a)`.
Missing converse: (a) ⟹ `TailEventually`. `tail_above_openai` handles ω>17999/48000 using `polynomial_reciprocal_bound (β < a)` for the whole Hecke family; for ω ≤ 17999/48000 it would need a polynomial bound on `1/L(η₀)` from zero-freeness of η₀ alone (classical, not in Lean).

C6. **Thesis opaque Props ↔ concrete Bridge objects (WeilParity).** To make the thesis axioms about the Bridge's objects, replace
`axiom WeilPositivity : Prop` by `def WeilPositivity := WeilParity.WeilPositive`. Then `theorem_R.mp` is literally `WeilParity.WeilCriterion` (and `theorem_R.mpr`, RH ⟹ positivity, is the missing explicit-formula half).
`WeilParity.riemannHypothesis_of_sectors` is `WeilReduction.rh_of_lemmaL_skeleton` with `W := WeilPositive`, `Lm := ArchIntegrable ∧ Even ∧ Odd`, but the skeleton wants `W ↔ RH` and WeilParity only has `W → RH`.
`SchurClosure.weil_is_lee_yang_partition` is an opaque Prop; `WeilParity.weil_lee_yang_partition` + `parity_oddPart_zero` prove the concrete content with `h = 0`, so `Main.weil_is_lee_yang_partition_holds` cannot be discharged by it, and by `h = 0` the Schur/Lee–Yang step is trivial and `schur_closure_yields_lemmaL` carries all of Lemma L.
Literal duplicates (WeilParity does not import the thesis): `WeilParity.{ne_zero_of_norm_lt, nonvanishing_of_ratio_bound, blaschke_identity, blaschke_norm_le}` ≡ `LeeYangProof.*`.
`SchurClosure.rank_one_cross_identity` is the algebraic fact WeilParity cites to explain receipt 209's "cross/√(ee·oo) = 1".

C7. **ArchimedeanJoin ↔ thesis Gram clock.** `ArchimedeanJoin` is the only Bridge file importing `RHProof.ThroatMeasure` (`throatMeasure` and `riemannSiegelTheta` have no other Bridge user; `gramPoint` has none).
`riemannSiegelTheta_hasDerivAt` needs `gammaArg t ∈ slitPlane` because the thesis θ is built on the principal `arg`; globally it is not the Riemann–Siegel θ (finding 3). The global statement in `weil_eq_phase` uses `phaseVelocity`, which is branch-free, so that theorem is fine.
To discharge `GramPoints.gramPoint_exists_unique` one needs a continuous branch of θ (an antiderivative of `phaseVelocity`) and `θ' > 0` for `t > 2π`; neither exists. `CosineInversion g` (named hypothesis of `weil_eq_phase`) is not proved either.

C8. **Throat ↔ ThroatMeasure/CCM measure.** `Throat.throat_pair` is the position-space statement `⟨U_aξ,U_bξ⟩ = 1/√cosh(a−b)`; `Prolate`/`Transport` docstrings say the CCM measure is `dm = (2π)^{-3/2}|Γ(¼+is/2)|²ds`.
The identity `∫ e^{itx}(cosh x)^{−1/2} dx = |Γ(¼+it/2)|²/√(2π)` (equivalently Mellin–Plancherel for `ξ` with `Mξ(s) = 2^{1/4}·½π^{−s/2}Γ(s/2)`) is in no file; `Archimedean.mellin_dilate` (the flow is diagonal on the Mellin side, unimodular on Re s=½) and `ArchimedeanJoin.gammaArg_polar` are the ingredients.
Note that positivity of `1/√cosh` (`throat_posDef`) is then Bochner-dual to `throatMeasure ≥ 0` (`ThroatMeasure.throatMeasure_nonneg`), which is trivial; so Lemma A adds no RH content by itself.

C9. **Existence sorries form one chain.** `symmetricLevelTower_exists ⟹ renormalizedTower_exists ⟹ photonTower_exists`; `photonSignalTower_exists` and `photon_towerZeros_exists` are separate (window-bound forms).
All are ζ_K-strength (2.8), and each fails the "no restatement spines" rule: the constant tower satisfies them iff the statement already holds.

C10. **`TowerProbe.TowerZeros.windowBound`** concludes `T.WindowBound c 0 ω (4M) 1`, which is exactly the clause `∃ B X, 0<X ∧ (tower η hp).WindowBound 0 0 ω B X` in `HalfConnect.riemannHypothesis_of_towers` (for `SignalTower.ofPhoton P`). `TailEventually.riemannHypothesis_of_tailEventually` produces the same `WindowBound`-type clause inline for `PhotonLevelSignal.riemannHypothesis_of_photonLevels`; it could be extracted as a lemma.

C11. **Quadratic route.** `QuadraticSwing.quadratic_contract : UniformCommonProbeAt (3/4) (−2/5)` is already listed as a provider; its three sorries are RH-strength-or-worse only if `quadraticProbe` is chosen as `signal`, so they are not leaves of the ½ chain.

---------------------------------------------------------------------------------------------------------------------

## Appendix: scratch Lean checks (all via `lean_run_code`, no project file edited)

```lean
-- thesis axioms are inconsistent
import OAI.Thesis.RHProof.GramPoints
import OAI.Thesis.RHProof.GraphRH
import Mathlib.Analysis.Complex.ExponentialBounds
open RHProof.ThroatMeasure RHProof.GramPoints
example : False := by
  have h := RHProof.GraphRH.deligne_bound 1 one_pos 3 trivial; norm_num at h
example : False := by
  obtain ⟨t, ⟨h1, h2⟩, _⟩ := gramPoint_exists_unique 1 (le_refl _)
  have ha : Complex.arg (gammaArg t) ≤ Real.pi := Complex.arg_le_pi _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hl : (1 : ℝ) < Real.log Real.pi := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; have := Real.exp_one_lt_d9; linarith
  unfold riemannSiegelTheta at h2
  have h3 : Real.pi < t / 2 * Real.log Real.pi := by nlinarith [Real.pi_pos]
  push_cast at h2; nlinarith [Real.pi_pos]
-- lee_yang_circle_theorem: n = 3, A_ij = -1 (i ≠ j), z_k = t = -2+√3; sum = (1-t)(t^2+4t+1) = 0
--   (full proof compiled; uses hpw : univ.powerset = {∅,{0},…,{0,1,2}} := by decide, then `linear_combination (1 - t) * ht2`)
```
```lean
-- TailGolden / TailEventually / TailSubordinate / hstrip
example (levels) (h : TailEventually levels) : TailGolden levels := by
  intro ω hω hω1; obtain ⟨M, hM, hY⟩ := h ω hω hω1; exact ⟨M, hM, fun n => hY _ (by positivity)⟩
example (levels) (hN : Tendsto (fun k => (levels k).N) atTop atTop) (h : TailSubordinate levels) : TailEventually levels := by
  intro ω hω hω1; obtain ⟨M, hM, hk⟩ := h ω hω hω1; refine ⟨M, hM, fun Y hY => ?_⟩
  have h1 : Tendsto (fun k => Real.sqrt (5 * Real.log ((levels k).N : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul_atTop (by norm_num))
  filter_upwards [h1.eventually_ge_atTop Y] with k hYk
  obtain ⟨Gt, hGt, hGe, hGb⟩ := hk k; have hsub := box_mono (a := 1/2+ω) (T := 0) hY hYk
  exact ⟨Gt, hGt.mono hsub, hGe, fun w hw => hGb w (hsub hw)⟩
-- photonLevels: TailEventually ↔ hstrip  and  TailGolden ↔ hstrip
--   ⟨fun h ω hω hω1 => h ω hω (by linarith), fun hs => tailEventually_of_strip photonLevels levelContinuation_photonLevels hs⟩
```
```lean
-- ThreeAt ⟹ ProbeBoundsAt
example {θ c} (h : PhotonSplitThreeAt θ c) (hβ : θ < beta) : ∃ S, ∃ hS : ProbePhysical.SourceExclusions S, ProbeBoundsAt θ c S hS := by
  obtain ⟨ω, σ, hω, hωβ, hσ, Δ, D, F, hlow, hprin, hfree⟩ := h hβ
  refine ⟨F.S, F.exclusions, fun _ => ⟨ω, σ, hω, hωβ, hσ, fun η _ => ⟨F.probe η, hlow η, ?_⟩⟩⟩
  refine ((hprin η).add (hfree η)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [probe_eventually_eq F η] with Z hZ; rw [hZ, add_div]; ring
-- NoCommonZeroAt monotone and implied by family GRH
example : NoCommonZeroAt (1/2) → NoCommonZeroAt (30001/48000) := fun h η hp s hs h23 hz => h η hp s (by linarith) h23 hz
example (hG : ∀ η s, 1/2 < s.re → s ≠ 1 ∨ η.residue ≠ 1 → LFunction η s ≠ 0) : NoCommonZeroAt (1/2) := by
  intro η hp s hs h23 hz; exact absurd hz (hG η s hs (Or.inl (by intro h; rw [h] at h23; norm_num at h23)))
-- ArchIntegrable via phaseVelocity
example (f) (hC : Integrable (cosTransform f)) (hCθ : Integrable fun r => cosTransform f r * phaseVelocity r) : ArchIntegrable f := by
  unfold ArchIntegrable
  have : (fun r => cosTransform f r * archWeight r) = fun r => 2 * (cosTransform f r * phaseVelocity r) + Real.log Real.pi * cosTransform f r := by
    funext r; rw [archWeight_eq]; ring
  rw [this]; exact (hCθ.const_mul 2).add (hC.const_mul _)
```
```lean
-- the leaves are false: each of these compiles
example : False := by
  have h := high_source_margin_descA 0 1 0 0 0 0 (13/16) (by norm_num) (by norm_num) (le_refl _) (by norm_num) (by norm_num) (by norm_num)
  unfold sourceExponent at h; norm_num at h                -- also _descB, _half
example : False := by
  have h := floor_source_margin_descA (1/100) 0 0 (13/16) (le_refl _) (le_refl _) (by norm_num)
  unfold sourceExponent at h; norm_num at h                -- also _descB, _half
example : False := by                                      -- balanced: R = balancedRowCount 0 (1/2) = 1
  have h := balanced_source_margin_descA 0 0 1 0 0 0 (13/16) (le_refl _) (by norm_num) (le_refl _) (by norm_num)
    (by rw [rc_zero]; norm_num) (le_refl _) (by norm_num) (by norm_num) (by norm_num)
  unfold sourceExponent at h; norm_num at h                -- also _descB, _half
-- source_gram_power_{descA,descB,half} at Z = 2, δ = 0: LHS = 2^(8999/24000), RHS = 2^(1501/12000 | -2999/24000 | -3/8); rpow strict monotone
-- source_compensated_gram_sqrt_half at q=1, L=1, δ=0, Z=8: √LHS ≥ 8^(17/96) and 8^(35/96) ≥ 2 > √3
```
