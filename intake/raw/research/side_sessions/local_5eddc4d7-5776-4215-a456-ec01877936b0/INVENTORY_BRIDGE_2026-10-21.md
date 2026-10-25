# Inventory of OAI/Bridge, 2026-10-20/21

Generated from the Lean source on `thesis-bridge`. For each file: when it was added, its title, its imports, the files that use it, and every declaration (`theorem`/`lemma`/`def`/`abbrev`/`structure`/`axiom`). A declaration is marked **sorry** if its body contains `sorry`.

Totals: 66 files, 625 theorems/lemmas, 8 with `sorry`.

## Boundary0874
*The endpoint certificate at boundary 0.874 (scratch test, 2026-10-20)*  
added: 10-20 01:01 733ca62a0 · imports Bridge: — · imports OpenAI: Endpoint · used by: — (leaf)

- `def exponentAt`
- `theorem exponentAt_openai`
- `theorem certificate_fails_at_0874`

## CMLevels
*RH from the finite levels of the twisted CM tower (2026-10-20)*  
added: 10-20 15:23 f8084c966 · imports Bridge: CMTower, CMWindow · imports OpenAI: — · used by: CMShift

- `def towerOfLevels`
- `theorem towerSignal_eq_levelSignal`
- `theorem riemannHypothesis_of_levels`

## CMShift
*Complex time: un-hiding the zeros in OpenAI's signal (2026-10-20)*  
added: 10-20 16:19 aec5b2dc2 · imports Bridge: CMLevels · imports OpenAI: — · used by: PhotonSignal

- `def eulerShift`
- `theorem eulerShift_zero`
- `theorem amplitude_eulerShift`
- `def shiftedSignal`
- `theorem shiftedSignal_zero`
- `def signalOf`
- `theorem shiftedSignal_translate`
- `def levelSignalShift`
- `theorem levelSignalShift_zero`
- `def WindowBoundShift`
- `def shiftedIntegrand`
- `theorem norm_shiftedIntegrand`
- `theorem line_rep_shift`
- `theorem vertical_integral_eq_of_shifted_gaussian_bound`
- `theorem shiftedSignal_eq_line`
- `theorem tower_integral_tendsto`
- `theorem levelSignalShift_tendsto`
- `theorem windowBoundShift_zero`
- `theorem riemannHypothesis_of_shifted_levels`

## CMStrip
*The strip connection: the CM levels converge to `L(η, s)` on `Re s > ½` (2026-10-20)*  
added: 10-20 17:30 4cf08c05b · imports Bridge: CMStripLevel · imports OpenAI: — · used by: FrontStrip

- `def scale`
- `lemma scale_pos`
- `lemma exp_theta_eq`
- `lemma sq_mul_exp_le`
- `lemma inv_one_sub_exp_le`
- `lemma norm_theta_le`
- `lemma integrableOn_rpow_mul_exp`
- `lemma summable_theta_term`
- `lemma theta_decomp`
- `lemma continuousOn_theta`
- `lemma norm_theta_cpow_le`
- `lemma integrableOn_theta_cpow`
- `lemma norm_integral_theta_le`
- `lemma elementCoeff_zero_of_nonprincipal`
- `lemma summable_generator`
- `theorem hasSum_normFiber_of_element`
- `theorem hasSum_normFiber_theta`
- `lemma isStrongFEPair`
- `lemma theta_a_eq`
- `lemma mellin_theta_a`
- `lemma integral_Ioi_one_theta_a`
- `lemma lattice_theta_small`
- `lemma norm_integral_Ioc_theta_a_le`
- `lemma cpow_two_div_sqrt`
- `def diffCoeff`
- `lemma diffCoeff_window`
- `lemma rpow_three_halves_le_sq`
- `lemma diffCoeff_bound`
- `lemma dual_bound_sq`
- `lemma F_sub_L_eq`
- `def tailConst`
- `lemma norm_F_sub_L_le`
- `lemma eventually_N_gt`
- `lemma normFiber_bound`
- `def LogWindow`
- `lemma logWindow_of_div_log`
- `lemma tail_term_le`
- `theorem strip_tendsto_of_log`
- `theorem strip_tendsto`
- `theorem LFunction_ne_zero_of_strip_levels`

## CMStripLevel
*The strip levels: theta functions, the completed function, the continued evolution (2026-10-20)*  
added: 10-20 17:30 4cf08c05b · imports Bridge: Hurwitz, CMWindow · imports OpenAI: — · used by: CMStrip

- `def theta`
- `def completed`
- `lemma a_zero`
- `lemma norm_le_sq`
- `lemma rate_pos`
- `lemma exp_term`
- `lemma summable_term`
- `lemma theta_bound`
- `lemma theta_continuousOn`
- `lemma tail_mellin`
- `lemma mellin_indicator_Ioi_one`
- `lemma integrableOn_tail`
- `lemma completed_eq_mellin`
- `lemma completed_differentiable`
- `lemma mellin_theta_eq`
- `lemma mellin_theta_split`
- `structure StripLevel`
- `def F`
- `theorem F_differentiableOn`
- `theorem F_eq_LSeries`

## CMTower
*The twisted CM tower, wired into OpenAI's L-functions (2026-10-20)*  
added: 10-20 15:23 f8084c966 · imports Bridge: HilbertPolya · imports OpenAI: Hecke.Euler · used by: CMLevels, Hurwitz

- `def lCoeff`
- `structure Tower`
- `theorem Tower.C_nonneg`
- `theorem coeff_tendsto`
- `theorem LSeries_tendsto`
- `theorem complexTime_tendsto`
- `theorem inverse_tendsto`
- `def towerAmplitude`
- `def towerSignal`
- `theorem lCoeff_norm_le`
- `theorem normalized_norm_le`
- `def tdiff`
- `theorem tdiff_norm_le`
- `theorem summable_of_bound`
- `def tailErr`
- `theorem tailErr_tendsto`
- `theorem line_close`
- `theorem inverse_bound`
- `theorem line_rep`
- `theorem signal_eq_line`
- `theorem towerSignal_tendsto`
- `theorem riemannHypothesis_of_zeta_ne_zero`
- `theorem riemannHypothesis_of_window_bounds`

## CMWindow
*One level of the twisted CM tower, in spectral form (2026-10-20)*  
added: 10-20 15:23 f8084c966 · imports Bridge: — · imports OpenAI: Hecke.Euler · used by: CMLevels, CMStripLevel, GraphRH

- `structure Level`
- `def coeff`
- `theorem coeff_one`
- `theorem norm_coeff_le_deligne`
- `theorem norm_coeff_le`
- `theorem norm_term_le`
- `theorem summable_term`
- `theorem norm_LSeries_sub_six_lt`
- `theorem LSeries_ne_zero`
- `structure LevelOf`
- `def levelSignal`
- `def WindowBound`

## Ceiling
*Where OpenAI's architecture stops (2026-10-20)*  
added: 10-20 01:57 e500143ff · imports Bridge: — · imports OpenAI: — · used by: — (leaf)

- `structure Design`
- `def highExponent`
- `theorem floor_eq`
- `theorem floor_le_bin`
- `theorem ceiling_rowwise`
- `theorem ceiling_bias`
- `theorem ceiling_any_cancellation`
- `theorem ceiling_bias_any_contour`
- `theorem bias_third_attained`
- `theorem half_needs_long_rows`
- `theorem half_needs_three`
- `theorem small_rows_cap`
- `theorem rowwise_attained`
- `theorem bias_attained`
- `theorem any_attained`

## Chirality
*Chirality on OpenAI's cubic objects (scratch test, 2026-10-20)*  
added: 10-20 00:38 22ce41883 · imports Bridge: — · imports OpenAI: GaussSum.CubicNormalization, QuadraticSieve.InitialBound · used by: — (leaf)

- `theorem breveGamma2_star_cube`

## ConnectPhoton
*Connecting OpenAI's theorem to the photon tower (2026-10-20)*  
added: 10-20 21:48 cbfe01fb3 · imports Bridge: PhotonFrontAny · imports OpenAI: Nonvanishing · used by: — (leaf)

- `def err`
- `theorem photonLevels_eventually_zeroFree`
- `theorem eta0_ne_zero_openai`
- `theorem photonLevels_zeroFree_openai`

## Constant232
**  
added: 10-20 13:46 08ed419de · imports Bridge: — · imports OpenAI: Detector.GlobalRegion · used by: — (leaf)

- `theorem unramifiedClosed_open_region_bound_232`

## CrossBlockPhoton
*The photon class across blocks, in OpenAI's sextic rows (2026-10-20)*  
added: 10-20 23:04 6f0247cca · imports Bridge: PhotonPrincipalSplit · imports OpenAI: GaussSum.SexticRadialPoisson · used by: — (leaf)

- `def powers`
- `theorem indicator_nsmul_eq_avg`
- `theorem cross_block_photon`
- `theorem canonicalSextic_unit_eq_one_iff`
- `theorem sixth_indicator_local`
- `theorem mem_photonResidues_iff_local`
- `theorem blockPhotonClass_eq_sexticRows`
- `theorem cross_block_sexticRows`
- `theorem sexticRows_signal`

## DeBruijnLadder
*OpenAI's 7/8 as a zero strip, for the thesis's de Bruijn–Newman ladder (2026-10-20)*  
added: 10-20 02:10 a40afedc8 · imports Bridge: — · imports OpenAI: Detector.FinalAssemblyUnconditional · used by: HalfFill

- `def IsNontrivialZero`
- `theorem zeta_one_sub_eq_zero`
- `theorem near_line_of_zero_free`
- `theorem zeros_near_line`
- `theorem ladder`

## DualCancel
*Which characters a CM vector can carry with its dual cancelled; ζ lives in the photon (2026-10-20)*  
added: 10-20 17:59 a4af079bc · imports Bridge: — · imports OpenAI: — · used by: — (leaf)

- `def mainCoeff`
- `def dualCoeff`
- `def A`
- `def B`
- `theorem mainCoeff_eq`
- `theorem dualCoeff_eq`
- `theorem dualCoeff_eq_zero_of_antisymm`
- `theorem sum_B_mul_char`
- `theorem sum_mul_char_eq_zero_of_antisymm`
- `theorem sum_eq_zero_of_antisymm`
- `theorem sum_A_mul_char`
- `theorem main_weight_real_char_eq_zero`
- `theorem B_char_eq_zero`
- `theorem dualCoeff_char_eq_zero`
- `theorem mainCoeff_char`

## EndpointTheta
*OpenAI's endpoint certificate at boundary `7/8 − 1/48000` (2026-10-20)*  
added: 10-20 13:46 08ed419de · imports Bridge: — · imports OpenAI: Endpoint · used by: SplitWall

- `def thetaNew`
- `def lyNew`
- `def highExponent`
- `theorem highExponent_openai`
- `def newExponent`
- `theorem newExponent_eq`
- `theorem low_side_new`
- `def nA`
- `def nB`
- `def nD`
- `def newPoly`
- `theorem new_square`
- `theorem nA_pos`
- `theorem nD_pos`
- `theorem newPoly_pos`
- `theorem new_endpoint_margin`
- `theorem new_row_length`
- `theorem low_tuple_exponent_new`
- `theorem new_low_lengths`

## EulerClauseTheta
*The Euler-correction clause of the forced contract, below 7/8 (2026-10-20)*  
added: 10-20 08:50 cef83fd2f · imports Bridge: — · imports OpenAI: Detector.SourceExclusions, PrimeRows.MarkedExclusions, PrincipalSignalComparison · used by: MotiveEuler, ProbeOnly

- `def gam`
- `lemma gam_gt_one`
- `lemma gam_le_six`
- `lemma gam_le_one_add`
- `theorem unramifiedClosed_theta_bound`
- `def defectTheta`
- `lemma defectTheta_nonneg`
- `lemma defectTheta_summable`
- `structure TailTheta`
- `lemma TailTheta.summable`
- `lemma TailTheta.half`
- `lemma idealClosed_theta_bound`
- `theorem globalCorrection_theta_bound`
- `lemma denominators_theta`
- `theorem globalCorrection_theta_analytic`
- `theorem exists_theta_cutoff`
- `theorem euler_clause_theta`

## FieldWall
*The low-side wall as a function of the theta gain, and √2, √3, √5 together (2026-10-20)*  
added: 10-20 13:46 08ed419de · imports Bridge: — · imports OpenAI: — · used by: — (leaf)

- `theorem theta_gain_wall`
- `theorem openai_sextic`
- `theorem all_three`
- `theorem golden_only`
- `theorem sqrt_two_only`

## FifthFrequency
*The fifth-power analogue of OpenAI's sixth-power amplification step (scratch test, 2026-10-20)*  
added: 10-20 01:01 733ca62a0 · imports Bridge: — · imports OpenAI: Moments.Amplification, Detector.CalibrationRemoval · used by: — (leaf)

- `theorem gauss_fifth_frequency`
- `theorem gauss_fifth_frequency_ne`

## ForceHalf
*OpenAI's quasi-RH forced to the full RH (2026-10-20)*  
added: 10-20 02:23 f9303bfa9 · imports Bridge: Socket · imports OpenAI: Hecke.CommonProbe, Detector.EulerCoordinates · used by: HalfFill, MotiveEuler, PhotonSignal, ProbeOnly, QuadraticSwing

- `theorem nonzero_of_probe_bounds_at`
- `def PrimitiveContractAt`
- `def UniformCommonProbeAt`
- `theorem uniformCommonProbe_iff`
- `theorem beta_le_of_probe_at`
- `theorem hecke_ne_zero_of_probe_at`
- `theorem zeta_ne_zero_of_probe_at`
- `theorem rh_of_probe_half`
- `theorem openai_through_chain`
- `theorem marked_plus_D_eq`
- `theorem coordR_principal`

## Front
*The front: where a level's zeros can be (2026-10-20)*  
added: 10-20 20:06 00108b088 · imports Bridge: — · imports OpenAI: — · used by: FrontStrip

- `theorem zero_near_limit_or_above_front`
- `theorem front`
- `theorem zero_free_below_front`

## FrontStrip
*The front at the CM strip levels, from the level data (2026-10-20)*  
added: 10-20 20:06 00108b088 · imports Bridge: Front, CMStrip · imports OpenAI: — · used by: StrongFront

- `theorem strip_zero_pinned`
- `theorem strip_zero_free`

## GeneralRowNorm
*OpenAI's compensated row norm in general geometry (2026-10-20)*  
added: 10-20 13:46 08ed419de · imports Bridge: — · imports OpenAI: Detector.LowReflectedLength · used by: QuadraticSwing, SplitWall

- `theorem general_reflected_exponent`
- `lemma gives`
- `theorem general_recovers_openai`
- `theorem long_dual_breaks_row_norm`
- `theorem thirtyone_design_penalty`

## GoldenEndpoint
*OpenAI's endpoint certificate with golden row-count inputs (2026-10-20)*  
added: 10-20 01:45 eb172a53a · imports Bridge: — · imports OpenAI: Endpoint · used by: — (leaf)

- `def inverseFactor`
- `def plainFactor`
- `def den`
- `def weight`
- `def balance`
- `def rowCount`
- `theorem rowCount_openai`
- `theorem frac_mono`
- `theorem rowCount_mono_al`
- `theorem rowCount_mono_cM`
- `theorem golden_al_eq_cos`
- `theorem golden_cM_eq`
- `theorem sqrt5_upper`
- `theorem sqrt5_lower`
- `theorem golden_al_le`
- `theorem golden_cM_ge`
- `def exponent`
- `def surAl`
- `def surCM`
- `def cA`
- `def cB`
- `def cD`
- `def certPoly`
- `theorem cert_square`
- `theorem cA_pos`
- `theorem cD_pos`
- `theorem certPoly_pos`
- `theorem balance_pos`
- `theorem surrogate_certificate`
- `def goldenRowCount`
- `def goldenExponent`
- `theorem golden_inv_lt_one`
- `theorem golden_le_surrogate`
- `theorem golden_certificate`
- `theorem openai_fails_at_8741`
- `theorem golden_boundary_below_seven_eighths`

## GoldenPhase
*The golden plane carries phase `π`, with `e` and `φ` (2026-10-20)*  
added: 10-20 13:46 08ed419de · imports Bridge: — · imports OpenAI: — · used by: — (leaf)

- `theorem golden_block_trace_det`
- `theorem golden_roots`
- `theorem golden_det_is_exp_pi_I`
- `theorem cos_pi_div_five_eq_half_phi`

## GramPhotonSplit
*The exact photon split at OpenAI's Gram step (2026-10-20)*  
added: 10-20 19:28 76859672a · imports Bridge: — · imports OpenAI: — · used by: LowPhotonCauchy, RHTie

- `def photon`
- `theorem inner_photon_left`
- `theorem inner_photon_right`
- `theorem inner_photon_photon`
- `theorem inner_eq_photon_add_cusp`
- `theorem norm_sq_cusp`
- `theorem photon_energy_le`
- `theorem norm_inner_le_split`
- `theorem low_bound_of_split`
- `theorem low_exponent_of_split`

## GraphRH
*GraphRH at every level, from Deligne (2026-10-20)*  
added: 10-20 20:06 00108b088 · imports Bridge: PhotonRenorm, CMWindow · imports OpenAI: — · used by: — (leaf)

- `theorem deligne_sq_le`
- `theorem level_cusp_heckePoly_ne_zero`
- `theorem level_graphRH`

## HalfConnect
*OpenAI's chain at `½`, connected to the towers (2026-10-20)*  
added: 10-20 19:15 5fd551c3f · imports Bridge: PhotonSignal · imports OpenAI: — · used by: PhotonLevelSignal, RHTie, TowerProbe

- `structure SignalTower`
- `def signalShift`
- `theorem signalShift_tendsto`
- `def WindowBound`
- `theorem shiftedSignal_isBigO`
- `theorem signal_isBigO`
- `def SignalTower.ofTower`
- `def SignalTower.ofPhoton`
- `theorem windowBound_ofPhoton`
- `theorem uniformCommonProbe_half`
- `theorem hecke_family_ne_zero_of_towers`
- `theorem riemannHypothesis_of_towers`

## HalfFill
*Filling OpenAI's contract forced to `½`, clause by clause (2026-10-20)*  
added: 10-20 13:46 08ed419de · imports Bridge: ForceHalf, DeBruijnLadder · imports OpenAI: — · used by: HilbertPolya, QuadraticSwing

- `theorem idealCoeff_mask_self`
- `def ProbePairAt`
- `theorem contract_of_probePair`
- `theorem rh_of_probePair_half`
- `lemma rpow_bigO_add_left`
- `lemma rpow_bigO_add_right`
- `theorem signal_small_of_probePair`
- `theorem probePair_of_signal_small`
- `theorem casimir_level_of_contract`
- `theorem casimirFloor_of_contract_half`

## HilbertPolya
*Lemma A through OpenAI's machinery (2026-10-20)*  
added: 10-20 14:11 1f9044247 · imports Bridge: HalfFill · imports OpenAI: — · used by: CMTower, JacobiTower

- `structure Tower`
- `def Tower.evolution`
- `theorem Tower.evolution_coe`
- `theorem coefficient_bound`
- `def LemmaA`
- `theorem signal_isBigO_of_lemmaA`
- `lemma rpow_isBigO_rpow_of_le`
- `theorem probePair_of_lemmaA`
- `theorem zeta_ne_zero_of_lemmaA`
- `theorem trivial_of_zero_of_re_nonpos`
- `theorem riemannHypothesis_of_lemmaA`

## Hurwitz
*The forcing condition: Hurwitz's theorem, and RH from zero-free levels (2026-10-20)*  
added: 10-20 16:39 a5294448c · imports Bridge: CMTower · imports OpenAI: — · used by: CMStripLevel, PhotonSector

- `theorem hurwitz_ne_zero_local`
- `theorem hurwitz_ne_zero`
- `theorem LFunction_ne_zero_of_zeroFree_limit`
- `theorem LFunction_ne_zero_of_locally_zeroFree_limit`
- `abbrev η₀`
- `theorem riemannHypothesis_of_zeroFree_limit`

## JacobiTower
*The Jacobi tower of the throat: a concrete `HilbertPolya.Tower` (2026-10-20)*  
added: 10-20 14:28 8d48afdcd · imports Bridge: HilbertPolya, Throat · imports OpenAI: — · used by: — (leaf)

- `abbrev E`
- `def e`
- `def shiftUp`
- `def b`
- `def jacobi`
- `theorem combo_selfAdjoint`
- `theorem jacobi_selfAdjoint`
- `def jacobiTower`
- `theorem jacobi_throat` **sorry**
- `theorem jacobi_throat_closed`

## JoinUp
*Joined: OpenAI's probe, low photon split = photon principal row + free rows (2026-10-20)*  
added: 10-20 21:59 fb10db6f2 · imports Bridge: ProbeBraid, PrincipalPhoton · imports OpenAI: — · used by: PhotonPrincipalSplit

- `theorem probe_joined`

## LeeYangPrimes
*Lee–Yang over the primes, and the window tail (2026-10-21)*  
added: 10-21 00:55 26b8ef94e · imports Bridge: LevelTower · imports OpenAI: — · used by: — (leaf)

- `def LeeYang`
- `theorem site`
- `theorem prod_sites`
- `def fugacity`
- `theorem norm_fugacity`
- `theorem norm_fugacity_lt_one`
- `theorem site_eq_heckePoly`
- `theorem euler_sites_nonzero`
- `def TailSubordinate`
- `theorem riemannHypothesis_of_tailSubordinate`

## LevelTower
*The concrete photon levels as a `PhotonSignalTower` (2026-10-21)*  
added: 10-21 00:55 26b8ef94e · imports Bridge: PhotonWallBox, PhotonLevelSignal · imports OpenAI: — · used by: LeeYangPrimes

- `theorem norm_heckePoly_ge_three`
- `theorem rpow_neg_three`
- `theorem norm_E_ge_three`
- `theorem eventually_line_lower`
- `def start`
- `theorem start_spec`
- `theorem R_tendsto`
- `def levelTower`
- `theorem levelTower_G`
- `theorem riemannHypothesis_of_level_boxes`

## LongDualObstruction
*Removing one line cannot shorten a long dual sum (2026-10-20)*  
added: 10-20 13:46 08ed419de · imports Bridge: — · imports OpenAI: — · used by: — (leaf)

- `def energy`
- `theorem row_test_after_line`
- `theorem line_removal_floor`

## LowContour
*OpenAI's 27/80 contour is the motive factor `(1 − R)⁻¹` (2026-10-20)*  
added: 10-20 09:48 65eb8fc6e · imports Bridge: — · imports OpenAI: PrimeRows.FirstBoundary · used by: — (leaf)

- `def residualClosed`
- `theorem unramifiedClosed_mul_one_sub_R`
- `theorem coordR_bound_sharp`
- `theorem residualClosed_low_bound`
- `lemma one_sub_coordD_ne`
- `theorem residualClosed_differentiable_z`
- `def residualFactor`
- `def residualProduct`
- `def motiveFactor`
- `def motiveProduct`
- `theorem residualFactor_bound`
- `theorem residualFactor_differentiable_z`
- `theorem residualProduct_analytic_z`
- `theorem unramifiedFactor_split`
- `lemma multipliable_of_bound`
- `theorem unramifiedProduct_eq_mul`
- `def MotiveContinuation`
- `theorem unramifiedProduct_continues_low_z`

## LowPhotonBound
*OpenAI's low integrand through the exact photon split, with the inputs named (2026-10-20)*  
added: 10-20 21:18 563c0e7be · imports Bridge: LowPhotonCauchy · imports OpenAI: — · used by: — (leaf)

- `theorem lowSeparatedIntegrand_le_of_photon_split`

## LowPhotonCauchy
*The photon split inside OpenAI's low Cauchy–Schwarz step (2026-10-20)*  
added: 10-20 19:44 001e07fa9 · imports Bridge: GramPhotonSplit · imports OpenAI: Detector.LowCauchy · used by: LowPhotonBound, ProbeBraid

- `def ampVec`
- `def rowVec`
- `theorem inner_ampVec_rowVec`
- `theorem lowSeparatedIntegrand_photon_cauchy`

## MotiveEuler
*The 2/3 wall of OpenAI's Euler correction is the chapter 9 motive's L-function (2026-10-20)*  
added: 10-20 09:31 8085f8a63 · imports Bridge: ForceHalf, EulerClauseTheta · imports OpenAI: CubicSieve.CutoffOrders, Arithmetic.IdealMobius · used by: — (leaf)

- `theorem unramifiedClosed_motive`
- `lemma angularFactor_unit_pow_six`
- `theorem actualAPhase_unit`
- `def gam1`
- `lemma gam1_gt_one`
- `theorem residual_bound`
- `theorem residual_summable`
- `theorem walls`
- `theorem nonzero_of_probe_bounds_motive`
- `def PrimitiveContractMotive`
- `def UniformCommonProbeMotive`
- `theorem contractAt_imp_motive`
- `theorem uniformAt_imp_motive`
- `theorem beta_le_of_probe_motive`
- `theorem zeta_ne_zero_of_probe_motive`
- `theorem rh_of_probe_motive_half`

## MotiveLocal
*The chapter 9 CM motive is the cube of OpenAI's Gauss sum (fit test, 2026-10-20)*  
added: 10-20 09:23 70d1bf6df · imports Bridge: — · imports OpenAI: TraceCharacter · used by: — (leaf)

- `theorem gauss_norm_sq`
- `theorem gauss_ne_zero`
- `theorem orderOf_cubic`
- `theorem cubic_neg_one`
- `theorem gauss_cube`
- `theorem jacobi_norm_sq`
- `theorem omega_frobenius`
- `theorem gauss_cube_mulShift`
- `theorem gauss_mulShift_ne`
- `def localFactor`
- `theorem localFactor_eq`
- `theorem ihara_discriminant_nonpos`
- `theorem localFactor_ne_zero`
- `theorem localFactor_root_norm`
- `theorem motive_roots_on_circle`
- `theorem openai_gaussScalar_cube`

## PhotonFrontAny
*The photon front at every scale, on OpenAI's `L(η₀)` (2026-10-20)*  
added: 10-20 21:48 cbfe01fb3 · imports Bridge: PhotonLevelBound, PhotonTargetEta0 · imports OpenAI: — · used by: ConnectPhoton, PhotonLevelSignal

- `lemma B'_nonneg`
- `lemma decayConst_nonneg`
- `def tailKA`
- `lemma tailKA_nonneg`
- `lemma norm_farTail_integrand_le_any`
- `lemma norm_farTail_le_any`
- `theorem norm_R_sub_L_le_any`
- `theorem photon_zero_pinned_any`
- `theorem photon_zero_pinned_eta0`

## PhotonLevel
*The photon level structure (2026-10-20)*  
added: 10-20 21:18 563c0e7be · imports Bridge: StrongFrontExp · imports OpenAI: — · used by: PhotonLevelBound, PhotonTargetEta0

- `def zap`
- `lemma zap_bound`
- `lemma bound_nonneg`
- `lemma theta_sub`
- `lemma continuousOn_theta_Ici`
- `def decayConst`
- `lemma norm_theta_le_exp`
- `lemma integrableOn_theta_cpow_Ioi`
- `lemma rescale`
- `lemma subst_Ioi`
- `lemma J_eq_gen`
- `structure PhotonTarget`
- `def completed`
- `def L`
- `def farTail`
- `def B'`
- `lemma zap_b_bound`
- `lemma theta_sub_eq`
- `lemma continuousOn_theta_sub`
- `lemma integrableOn_theta_sub`
- `lemma integral_Ioi_eq`
- `structure PhotonLevel`
- `def lam`
- `def M`
- `def F`
- `def R`
- `def Δ`
- `lemma lam_pos`
- `lemma lam_le_one`
- `lemma lam_mul_scale`
- `lemma integral_level_eq`
- `lemma M_eq`
- `theorem R_sub_L_eq`

## PhotonLevelBound
*The strong front on the photon tower (2026-10-20)*  
added: 10-20 21:18 563c0e7be · imports Bridge: PhotonLevel · imports OpenAI: — · used by: PhotonFrontAny

- `def tailK`
- `lemma norm_dropConst_le`
- `lemma theta_sub_const_eq`
- `lemma norm_farTail_integrand_le`
- `lemma norm_farTail_le`
- `lemma norm_Δ_le`
- `lemma lam_pos`
- `lemma lam_le_one`
- `lemma one_div_lam`
- `lemma lam_rpow_le`
- `theorem norm_R_sub_L_le`
- `theorem photon_zero_pinned`

## PhotonLevelSignal
*Photon levels over the `ℤ[ω]` target as OpenAI-chain input (2026-10-20)*  
added: 10-20 21:48 cbfe01fb3 · imports Bridge: PhotonFrontAny, HalfConnect · imports OpenAI: — · used by: LevelTower, TailEventually

- `lemma mellin_theta_eq_LSeries`
- `lemma mellin_fold_two`
- `lemma zap_eq`
- `lemma zap_zero`
- `lemma S_bound`
- `lemma zapS_bound`
- `lemma M_eq_mellin`
- `lemma F_eq_LSeries`
- `lemma LFunction_eta0_eq_LSeries`
- `lemma norm_LFunction_le`
- `lemma completed_one_sub`
- `lemma norm_F_sub_R_le`
- `def tailW`
- `lemma summable_tailW`
- `lemma norm_F_sub_L_le`
- `def err`
- `theorem norm_R_sub_L_le`
- `theorem err_tendsto`
- `lemma LFunction_eta0_lower`
- `lemma bound_three_pos`
- `lemma A_nonneg`
- `lemma bEta0_bound_of_levels`
- `def corr`
- `lemma corr_differentiableAt`
- `lemma line_continuous`
- `theorem eventually_line_bound`
- `theorem line_tendsto`
- `def signalTowerOfPhotonLevels`
- `theorem riemannHypothesis_of_photonLevels`

## PhotonPrincipalSplit
*Photon half vs principal row: the split does not match term by term (2026-10-20)*  
added: 10-20 22:48 ec7f5b459 · imports Bridge: JoinUp · imports OpenAI: — · used by: CrossBlockPhoton

- `def LowSupport`
- `theorem lowSupport_exists`
- `def projRows`
- `theorem rowVec_projRows`
- `theorem rowVec_sub_projRows`
- `theorem lowSeparatedIntegrand_eq_inner_of`
- `def photonLow`
- `def cuspLow`
- `theorem inner_cusp_eq`
- `theorem photonLow_eq_rows`
- `theorem cuspLow_eq_rows`
- `theorem joined_eq_photon_add_cusp`
- `theorem rows_add_rows`
- `theorem probeRows_sum_eq_split`
- `theorem photon_add_cusp_eq_split`
- `theorem photon_defect`
- `theorem photon_principal_iff_cusp_free`
- `def samplePoint`
- `def SampleEquiv`
- `theorem physicalRowWeight_sample`
- `theorem photonLow_sample_local`
- `theorem aliasing_identity`
- `theorem principal_sample_local_of_windowFree`
- `def PrincipalRowSampleSensitive`
- `theorem principalRowIntegral_zero_window`
- `def PrincipalRowGapSensitive`
- `theorem sampleSensitive_of_gapSensitive`
- `theorem no_windowFree_photon`
- `theorem no_windowFree_cusp`
- `def dualCoeff`
- `def filtered`
- `theorem sum_trace`
- `theorem sum_trace_pair`
- `theorem dualCoeff_filtered`
- `theorem filtered_one`
- `theorem filtered_add_compl`
- `theorem quotientTrace_isPrimitive`
- `theorem dualCoeff_physicalQuotient`
- `theorem block_poisson_filtered`
- `def photonResidues`
- `def blockPhotonClass`
- `def photonFilter`
- `theorem unit_sixth_mul_iff`
- `theorem mul_sixth_mem_photonResidues_iff`
- `theorem sixthFrequency_mem_photonResidues_iff`
- `theorem zero_not_mem_photonResidues`
- `theorem blockPhotonClass_anti`
- `theorem mk_mem_photonResidues_iff`
- `theorem blockPhotonClass_mul`
- `def blockPhoton`
- `def blockCusp`
- `theorem blockPhoton_add_blockCusp`
- `theorem block_photon_eq_class`
- `theorem block_cusp_eq_compl`
- `theorem block_photon_add_cusp`
- `theorem dualCoeff_mul_unit`
- `theorem dualCoeff_photon`
- `theorem outerQuotient_mk`
- `theorem outerQuotient_sixth`
- `theorem sexticGauss_sixth`
- `theorem calibratedNumerator_sixth`
- `theorem physicalQuotient_sixth`
- `theorem actualCongruenceCoefficient_photon`
- `theorem block_photon_eq_class_one`

## PhotonRenorm
*The renormalized photon tower lands on OpenAI's `L(η₀, s)` (2026-10-20)*  
added: 10-20 18:39 53261bb0f · imports Bridge: PhotonSector · imports OpenAI: — · used by: GraphRH, PhotonSignal, PoleCheck, SymmetricLevels

- `def heckePoly`
- `theorem quad_ne_zero`
- `theorem heckePoly_ne_zero`
- `def E`
- `theorem E_ne_zero`
- `theorem E_zero`
- `theorem heckePoly_differentiable`
- `theorem E_differentiable`
- `def photonPoly`
- `theorem photonPoly_eq`
- `theorem heckePoly_two`
- `theorem heckePoly_three`
- `def ward`
- `theorem ward_two`
- `theorem ward_three`
- `theorem ward_one`
- `theorem E_eq_photon_div_ward`
- `def Lstar`
- `structure RenormalizedTower`
- `def RenormalizedTower.LocallyZeroFree`
- `def RenormalizedTower.toPhotonTower`
- `theorem RenormalizedTower.toPhotonTower_locallyZeroFree`
- `theorem riemannHypothesis_of_renormalized`
- `theorem renormalizedTower_exists` **sorry**

## PhotonSector
*The photon sector: where ζ has to come from (2026-10-20)*  
added: 10-20 18:07 4370b6a8f · imports Bridge: Hurwitz · imports OpenAI: — · used by: PhotonRenorm

- `theorem photon_LSeries`
- `abbrev U`
- `structure PhotonTower`
- `def PhotonTower.LocallyZeroFree`
- `theorem riemannHypothesis_of_photonTower`
- `theorem photonTower_exists` **sorry**
- `theorem riemannHypothesis_of_photon`

## PhotonSignal
*Complex time on the photon tower: OpenAI's η₀ signal from the renormalized levels (2026-10-20)*  
added: 10-20 19:01 f03dc945c · imports Bridge: PhotonRenorm, CMShift, ForceHalf · imports OpenAI: — · used by: HalfConnect

- `theorem LFunction_ne_zero_of_signal_small`
- `theorem riemannHypothesis_of_eta0_signal`
- `theorem norm_heckePoly_le`
- `theorem norm_E_le`
- `theorem RenormalizedTower.tendsto_Lstar`
- `structure PhotonSignalTower`
- `def G`
- `theorem inverse_tendsto`
- `theorem norm_G_le`
- `def photonSignalShift`
- `theorem photonSignalShift_tendsto`
- `def WindowBoundShift`
- `theorem shiftedSignal_isBigO`
- `theorem riemannHypothesis_of_photon_signal`
- `theorem photonSignalTower_exists` **sorry**
- `theorem riemannHypothesis_of_photon_complexTime`

## PhotonTargetEta0
*The photon target of the trivial character `η₀` (2026-10-20)*  
added: 10-20 21:18 563c0e7be · imports Bridge: PhotonLevel · imports OpenAI: — · used by: PhotonFrontAny, PrincipalPhoton

- `lemma eta0_modulus`
- `lemma elementCoeff_eta0`
- `lemma coefficients_eta0`
- `lemma card_quot_top`
- `lemma period_eta0`
- `lemma pair_f_hasSum`
- `lemma pair_f₀_eq`
- `lemma rect_g_hasSum`
- `lemma parityPair_ε`
- `lemma pair_g_hasSum_aux`
- `lemma pair_g_eq`
- `def normNat`
- `lemma normInt_nonneg`
- `lemma normNat_cast_int`
- `lemma normNat_cast`
- `def bEta0`
- `lemma theta_bEta0`
- `lemma theta_bEta0_eq`
- `lemma theta_bEta0_fe`
- `lemma card_fiber_le`
- `lemma norm_bEta0`
- `lemma bEta0_bound`
- `def photonTargetEta0`
- `def psi`
- `lemma completed_eq_mellin`
- `lemma normNat_eq_zero_iff`
- `lemma bEta0_zero`
- `abbrev cη`
- `lemma cη_pos`
- `abbrev Pη`
- `lemma Pη_f₀`
- `lemma psi_eq`
- `lemma psi_isBigO`
- `lemma psi_mellinConvergent`
- `lemma psi_mellin`
- `lemma psi_integrableOn`
- `lemma completed_eq_tail`
- `lemma tail_differentiableAt`
- `lemma completed_differentiableAt`
- `lemma rhs_differentiableAt`
- `theorem completed_eq`
- `theorem photonTarget_eta0_L`

## PhotonWallBox
*The photon wall from a zero-free box and a bound on the box (2026-10-20)*  
added: 10-20 23:54 01b7df408 · imports Bridge: RHTie · imports OpenAI: — · used by: LevelTower, TailEventually

- `def box`
- `def K₀`
- `theorem K₀_pos`
- `theorem exp_half_mul`
- `theorem exp_sq_le_K₀`
- `theorem mem_box`
- `theorem integral_gauss_half`
- `theorem integrable_gauss_half`
- `abbrev f`
- `theorem norm_line_three`
- `theorem continuous_line_three`
- `theorem integrable_line_three`
- `theorem norm_tail`
- `theorem norm_middle_le`
- `theorem norm_edge`
- `theorem norm_left`
- `def bound`
- `theorem level_window`
- `def height`
- `theorem height_sq`
- `theorem photonWall_of_boxes`
- `theorem riemannHypothesis_of_boxes`

## PoleCheck
*The photon pole at `s = 1` and `RenormalizedTower` (2026-10-21)*  
added: 10-21 00:24 8a562ecd6 · imports Bridge: PhotonRenorm · imports OpenAI: — · used by: — (leaf)

- `abbrev ψ`
- `theorem ψ_ne_one`
- `theorem regularizedL_eta0_one`
- `theorem regularizedL_eta0_one_ne_zero`
- `theorem renormalizedTower_isEmpty`
- `theorem not_renormalizedTower_exists`

## PrincipalPhoton
*OpenAI's principal row is the photon (2026-10-20)*  
added: 10-20 21:54 dce80f795 · imports Bridge: PhotonTargetEta0 · imports OpenAI: Detector.PrincipalInput, Detector.FixedEuler, Hecke.FiniteDeletion · used by: JoinUp

- `theorem photon_eq_eta0`
- `theorem fixedSourcePrincipal_mask`
- `theorem LFunction_fixedSourcePrincipal_eq_photon`
- `theorem principalRowIntegral_eq_photon`

## ProbeBraid
*The braid: OpenAI's probe, low photon split = high principal split (2026-10-20)*  
added: 10-20 21:48 cbfe01fb3 · imports Bridge: LowPhotonCauchy · imports OpenAI: Detector.CompensatedTriple, Detector.PrincipalSplit · used by: JoinUp

- `def probeRows`
- `theorem lowSeparatedIntegrand_eq_inner`
- `theorem lowSeparatedIntegrand_eq_photon_add_cusp`
- `theorem probe_braid`

## ProbeOnly
*Below 7/8 the forced contract is only the probe bounds (2026-10-20)*  
added: 10-20 08:50 cef83fd2f · imports Bridge: ForceHalf, EulerClauseTheta · imports OpenAI: Detector.FinalAssemblySource · used by: — (leaf)

- `def ProbeBoundsAt`
- `theorem contract_of_probe_bounds`
- `theorem zeta_ne_zero_of_probe_bounds`

## QuadraticSwing
*The quadratic swing: OpenAI's architecture on quadratic symbols (2026-10-20)*  
added: 10-20 13:46 08ed419de · imports Bridge: ForceHalf, GeneralRowNorm, HalfFill · imports OpenAI: — · used by: — (leaf)

- `theorem quadratic_low_wall`
- `theorem quadratic_low_attained`
- `theorem quadratic_row_norm`
- `def quadraticProbe` **sorry**
- `theorem quadratic_probe_low` **sorry**
- `theorem quadratic_probe_high` **sorry**
- `theorem quadratic_probe_low_34`
- `theorem quadratic_contract`
- `theorem low_bound_of_energies`
- `def coordRn`
- `theorem coordRn_six`
- `theorem coordRn_principal_norm`
- `theorem defect_not_summable`
- `theorem quadratic_defect_not_summable`
- `theorem zeta_ne_zero_quadratic_swing`

## RHTie
*The tie: from the photon levels through OpenAI's chain to `RiemannHypothesis` (2026-10-20)*  
added: 10-20 19:44 001e07fa9 · imports Bridge: HalfConnect, GramPhotonSplit · imports OpenAI: — · used by: PhotonWallBox

- `def PhotonWall`
- `theorem riemannHypothesis_of_photonWall`
- `theorem eta0_ne_zero_of_photonWall`
- `theorem riemannHypothesis_of_zeroFree_levels`

## Socket
*OAI.Bridge.Socket — OpenAI's continuation criterion with the boundary as a parameter*  
added: 10-20 00:01 80197a2d7 · imports Bridge: — · imports OpenAI: Continuation · used by: ForceHalf

- `def margin`
- `theorem margin_seven_eighths`
- `theorem margin_pos`
- `theorem margin_le_gap`
- `theorem boundary_gt`
- `theorem max_exponents`
- `theorem nonzero_of_common_signal_at`
- `theorem nonzero_of_common_signal_seven_eighths`
- `theorem sSup_le_of_uniform_margin`
- `theorem sSup_le_half_of_forall`

## SplitWall
*The low side if the photon split removes `b/12` (2026-10-20)*  
added: uncommitted · imports Bridge: GeneralRowNorm, EndpointTheta · imports OpenAI: — · used by: — (leaf)

- `theorem low_with_gram_eq_chain`
- `theorem split_low_wall`
- `theorem split_low_wall_attained`
- `theorem split_sextic`
- `theorem split_not_half`

## StrongFront
*The strong front (2026-10-20)*  
added: 10-20 20:19 784a0707c · imports Bridge: FrontStrip · imports OpenAI: — · used by: StrongFrontExp

- `def smallPiece`
- `theorem norm_F_sub_L_le_of`
- `lemma lattice_theta_small_pow`
- `lemma norm_integral_Ioc_theta_a_le_pow`
- `theorem strip_zero_pinned_pow`
- `def ExpDecayAtTop`
- `lemma isBigO_exp_neg_mul_of_le`
- `lemma ExpDecayAtTop.add`
- `lemma ExpDecayAtTop.const_mul`
- `lemma ExpDecayAtTop.zero`
- `lemma ExpDecayAtTop.sum`
- `lemma ExpDecayAtTop.isBigO_one`
- `lemma ExpDecayAtTop.mul`
- `lemma ExpDecayAtTop.comp_mul`
- `lemma expDecayAtTop_hurwitzEven`
- `lemma expDecayAtTop_rescale`
- `lemma expDecayAtTop_product`
- `lemma expDecayAtTop_parityPair`
- `lemma expDecayAtTop_finitePair`
- `lemma expDecayAtTop_pair`
- `lemma mul_exp_neg_le`
- `lemma lattice_theta_exp_small`

## StrongFrontExp
*The `√q` front (2026-10-20)*  
added: 10-20 20:19 784a0707c · imports Bridge: StrongFront · imports OpenAI: — · used by: PhotonLevel

- `lemma exp_neg_div_le`
- `lemma norm_smallPiece_le_exp`
- `theorem strip_zero_pinned_exp`
- `theorem strip_zero_pinned_sqrt`

## SymmetricLevels
*Symmetric photon levels with their visible zeros on the line (2026-10-20)*  
added: 10-20 23:35 33287d0c7 · imports Bridge: PhotonRenorm · imports OpenAI: — · used by: — (leaf)

- `structure SymmetricLevelTower`
- `theorem real_on_line`
- `theorem zero_quadruple`
- `theorem locallyZeroFree`
- `def toPhotonTower`
- `theorem toPhotonTower_locallyZeroFree`
- `theorem riemannHypothesis_of_symmetricLevels`
- `theorem symmetricLevelTower_exists` **sorry**
- `theorem riemannHypothesis_of_symmetric`

## TailEventually
*The window tail, eventually: each fixed box (2026-10-21)*  
added: uncommitted · imports Bridge: PhotonWallBox, PhotonLevelSignal · imports OpenAI: — · used by: — (leaf)

- `theorem norm_line_three_g`
- `theorem integrable_line_three_g`
- `theorem norm_tail_g`
- `def boundG`
- `theorem boundG_nonneg`
- `theorem window_at`
- `def TailEventually`
- `theorem riemannHypothesis_of_tailEventually`
- `theorem box_mono`
- `def TailGolden`
- `theorem tailEventually_of_golden`
- `theorem riemannHypothesis_of_tailGolden`

## TeethContour
*The thesis's teeth with the motive-moved contour (2026-10-20)*  
added: 10-20 09:58 d15244e78 · imports Bridge: — · imports OpenAI: — · used by: — (leaf)

- `def highE`
- `structure Design`
- `theorem teeth_fit_low_contour`
- `theorem teeth_fit_openai_contour`
- `theorem teeth_wall`
- `theorem low_side_wall`
- `theorem low_side_wall_attained`
- `theorem openai_geometry_low`

## TeethFit
*The thesis's teeth as inputs to OpenAI's probe (2026-10-20)*  
added: 10-20 09:23 70d1bf6df · imports Bridge: — · imports OpenAI: — · used by: — (leaf)

- `def highE`
- `structure TeethDesign`
- `theorem teeth_fit_three_quarters`
- `theorem floor_only_bound`
- `theorem counts_only_bound`

## Throat
*The throat identity `⟨ξ|U_x|ξ⟩ = 1/√cosh x` (2026-10-20)*  
added: 10-20 14:17 9bf8b39f7 · imports Bridge: — · imports OpenAI: — · used by: JacobiTower

- `def xi`
- `def dilate`
- `theorem dilate_zero`
- `theorem dilate_add`
- `theorem dilate_pairing`
- `theorem dilate_mul_dilate_xi`
- `theorem integrable_dilate_mul_dilate_xi`
- `theorem throat_pair`
- `theorem throat`
- `theorem xi_normalized`
- `theorem throat_posDef`

## TowerProbe
*The tower probe at `½`: hidden zeros and visible zeros (2026-10-20)*  
added: 10-20 19:44 001e07fa9 · imports Bridge: HalfConnect · imports OpenAI: — · used by: — (leaf)

- `theorem norm_zero_term`
- `theorem hidden_zero_le`
- `theorem visible_zero_le`
- `structure TowerZeros`
- `theorem zero_term_le`
- `theorem windowBound`
- `theorem riemannHypothesis_of_photon_towerZeros`
- `theorem hecke_family_of_towerZeros`
- `theorem photon_towerZeros_exists` **sorry**
- `theorem riemannHypothesis_at_half`

---

# How the files connect

Every arrow below is an import together with the theorem that uses it. "⟹ RH" means a proved theorem ending in Mathlib's
`RiemannHypothesis`. Each chain is proved as an implication; its open target is the last item listed.

**A. OpenAI's criterion at ½ (the spine).**
`Socket` (their continuation criterion with the boundary θ as a parameter) → `ForceHalf` (`UniformCommonProbeAt θ`; OpenAI's
`UniformCommonProbe` is θ = 7/8) → `HalfFill` (mask and Euler clauses filled with χ = η, H = 1; at ½ the probe pair is the
signal bound) → `PhotonSignal.LFunction_ne_zero_of_signal_small`, `riemannHypothesis_of_eta0_signal` ⟹ RH from
"OpenAI's η₀ signal is O(x^{½+c+ω})".

**B. Photon levels → signal bound (HalfConnect form, eventually in k).**
`PhotonTargetEta0` (target = OpenAI's `LFunction η₀`) → `PhotonLevel` (level structure, exact `R − L` identity, Ward) →
`PhotonLevelBound`, `StrongFront`, `StrongFrontExp`, `PhotonFrontAny` (the fronts) → `PhotonLevelSignal`
(levels → `HalfConnect.SignalTower`) → `HalfConnect.riemannHypothesis_of_towers` / `PhotonLevelSignal.riemannHypothesis_of_photonLevels`
⟹ RH. Inputs supplied by: `TowerProbe` (explicit formula, hidden/visible zeros), `TailEventually` (boxes tied to x; φⁿ ladder).
**Open:** `TowerProbe.photon_towerZeros_exists`; `TailEventually.TailEventually`; and the levels themselves (no `PhotonLevel` term
is constructed).

**C. Photon levels → PhotonWall (PhotonSignalTower form, every k).**
`PhotonRenorm` (E, Ward factors) → `PhotonSignal` (`PhotonSignalTower`, complex time) → `RHTie` (`PhotonWall` ⟹ RH) ←
`PhotonWallBox` (rectangle shift: boxes (i)+(ii) ⟹ PhotonWall) ← `LevelTower` (concrete levels → `PhotonSignalTower`) ←
`LeeYangPrimes` (`TailSubordinate` ⟹ RH). **Open:** `PhotonSignal.photonSignalTower_exists`, `LeeYangPrimes.TailSubordinate`
(every k; superseded by B's eventual form), and the levels.

**D. Hurwitz towers.**
`CMTower` → `Hurwitz` (Hurwitz's theorem, local form) → `PhotonSector` (`PhotonTower`, ζ(s)ζ(s−1)) → `PhotonRenorm`
(`RenormalizedTower`) and `SymmetricLevels` (`SymmetricLevelTower`, Ξ_k symmetric) ⟹ RH. **Open:** `photonTower_exists`,
`symmetricLevelTower_exists`. `renormalizedTower_exists` is **false** (`PoleCheck.not_renormalizedTower_exists`).

**E. The CM cusp towers (family GRH).**
`CMWindow` → `CMTower` → `CMLevels`, `CMShift` (complex time) → `CMStripLevel` → `CMStrip` → `FrontStrip`, `GraphRH`
⟹ RH / GRH for the Hecke family from window bounds or zero-free levels. **Open:** the window bounds, the levels.

**F. Lemma A.** `HilbertPolya` (unitary tower coefficients → OpenAI's signal ⟹ RH) ← `JacobiTower` (self-adjoint tower from
the Γ-measure) ← `Throat` (⟨ξ|U_x|ξ⟩ = 1/√cosh x, positive-definite). **Open:** `LemmaA` for an actual tower;
`JacobiTower.jacobi_throat`.

**G. The probe side (OpenAI's actual probe J, exact identities).**
`GramPhotonSplit` (photon/cusp split before Cauchy–Schwarz) → `LowPhotonCauchy` → `LowPhotonBound`; `ProbeBraid` (low photon
split = high principal split) → `PrincipalPhoton` (principal row = photon target) → `JoinUp` (`probe_joined`) →
`PhotonPrincipalSplit` (per-block photon class) → `CrossBlockPhoton` (classes across blocks in OpenAI's sextic rows).
Ends in identities and named estimates (κ, the j ≠ 0 rows); not connected to chain A at ½, where the contract runs on the signal.

**H. OpenAI's architecture, edited and measured.** 163 files of OpenAI's chain edited in place → their theorem at 41999/48000
(`QuasiRiemannCheck`); `EndpointTheta`, `GeneralRowNorm` (row norm in general geometry; the long-dual penalty), `DeBruijnLadder`
(zeros within 3/8 of the line), `ConnectPhoton` (their region carried onto the levels), `EulerClauseTheta`, `ProbeOnly` (Euler
clause down to 2/3), `MotiveEuler`, `MotiveLocal`, `LowContour` (the 2/3 and 27/80 walls are the ch9 motive), the walls
`Ceiling`, `TeethFit`, `TeethContour`, `FieldWall`, `SplitWall`, `GoldenEndpoint`, `Boundary0874`, `QuadraticSwing`,
`FifthFrequency`, `Chirality`, `Constant232`.

**I. Standalone exact algebra.** `DualCancel` (ζ must come from the photon), `GoldenPhase`, `LongDualObstruction`,
`PoleCheck`, `LeeYangPrimes` (prime-by-prime Lee–Yang induction).

**The open targets, all in one place (the 8 `sorry`s plus the named inputs):**
`PhotonSector.photonTower_exists`, `PhotonRenorm.renormalizedTower_exists` (false), `PhotonSignal.photonSignalTower_exists`,
`TowerProbe.photon_towerZeros_exists`, `SymmetricLevels.symmetricLevelTower_exists`, `JacobiTower.jacobi_throat`,
`QuadraticSwing` (3), and the hypotheses `TailEventually`, `TailSubordinate`, `LemmaA`, `PhotonWall`, together with the
construction of the `PhotonLevel` sequence.

---

# Connections to build (from reading the files, 2026-10-21)

1. **Probe side → spine (G → A).** `ForceHalf.nonzero_of_probe_bounds_at` wants a probe J with a low bound and a high bound
   `J − signal`. OpenAI's actual J is exactly what G decomposes. Low side: `probe_braid`/`LowPhotonBound` give photon + cusp,
   with the inputs D, X, R, ρ (κ). High side: `probe_joined` gives J = principal + free rows, and `PrincipalPhoton` gives
   principal = the photon target's flavours. `PhotonPrincipalSplit` and `CrossBlockPhoton` give the free rows per block
   (photon class = aliasing class of 1) and across blocks (density + j ≠ 0 sextic rows). Theorem to write:
   `ProbeBoundsAt θ` from G's pieces with their named estimates. That puts OpenAI's own prime-built probe into the spine at
   every θ, not the `J := signal` filling of `HalfFill`.
2. **Walls → probe side (H → G).** The LP constraints of `Ceiling`, `TeethFit`, `TeethContour`, `FieldWall` and `SplitWall` are
   the exponent bookkeeping of connection 1. Once 1 exists, each constraint can be derived from the actual J pieces, and
   `GeneralRowNorm`/`EndpointTheta` supply the parametric row norm and high exponent. Then the walls are theorems about
   OpenAI's real J, with the corrected losses of §4u.
3. **Archimedean → levels and signal (F → B/A).** `Throat`'s state ξ is a Gaussian, and its Mellin transform is the Γ-factor
   π^{−s/2}Γ(s/2). For ℤ[ω] the 2-d Gaussian gives Γ(s), which is exactly the `X^s Γ(s)` dividing every photon level
   (`PhotonLevel.F = M/(6 X^s Γ(s))`) and the `‖1/Γ‖` in the front. The dilation flow `U_x` (unitary, `dilate_pairing`) acts on
   Mellin transforms by e^{x(½ − s)}. So the signal is a dilation coefficient: the archimedean state paired with a vector built
   from the completed 1/Λ. That is `HilbertPolya.LemmaA`'s shape with the dilation group as the tower. Identities to write:
   Mellin(ξ) = Γ-factor; the photon level's completed `M` as a dilation pairing of θ_S; the signal through it.
4. **OpenAI's region → the tail (`ConnectPhoton` → `TailEventually`).** On the part of each box with Re > 41999/48000,
   `ConnectPhoton` (levels eventually zero-free on compacts) plus OpenAI's `polynomial_reciprocal_bound` (the height) supply
   `TailEventually` there. The open part is the strip ½ + ω ≤ Re ≤ 41999/48000.
5. **Per-level Ramanujan → Lee–Yang (`GraphRH` → `LeeYangPrimes`).** `euler_sites_nonzero` takes a_p² ≤ 4p, and
   `GraphRH.level_graphRH` gives exactly that for every level's Hecke eigenvalues (Deligne). So the Lee–Yang induction runs on
   each level's own local data.
6. **Why the photon (`DualCancel` → `PhotonSector`).** `DualCancel` proves that a CM vector with its dual cancelled carries no
   real character, so the η₀ target cannot come from CM cusp vectors and needs the photon. Wire it as the theorem that the CM
   cusp towers of E cannot reach η₀; that is the reason chain B/C exists.
7. **Fix the renormalized route (`PoleCheck` → `PhotonRenorm`).** Give `RenormalizedTower` its regularized level
   `(s − 1)R_k` as a field, so the structure can be inhabited.
8. **Cross-tree.** `DeBruijnLadder.zeros_near_line` is consumed as `Strip38` by the thesis's `RHClose.OpenAIStrip`
   (Λ ≤ 9/128). The ported `OAI/Thesis` close (`rh_of_norm_identity`, the payment lemma) can now be joined in the fork:
   the payment's rank-one photon is `GramPhotonSplit`'s photon line.

## Update 2026-10-21 (late): contract probe, both sides
- `ContractProbe.lean` (df5c79b21): low side of OpenAI's contract J = F.probe η = compPC (slot sum of photon + cusp) / N.
- `ContractHigh.lean` (uncommitted, builds, standard axioms): high side for K = D.N slots. OpenAI's
  `compensatedPhysicalProbe_principal_pool_split` with every principal row through `photonTargetEta0.L` (`photonPrincipal`).
  `sourceProbe_high_photon_eventually`: J = (Σ_P w·photonPrincipal + Σ'_{u≠1} free rows) / sourceNorm for all large Z
  (distinctness from `power_pool_tuples_eventually_injective`, `D.slots_injective`).
  `sourceProbe_joined_eventually`: low (photon + cusp) = high (photon principal + free rows) on the contract probe.
- Still open on this route: the contract's bounds, i.e. OpenAI's `physical_principal_residue_remainder` read through
  `photonPrincipal`, and the free-row bound.

## Update 2026-10-22: connections wired (all build together, 84 modules, 7211 jobs; no new sorry)
- #5 GraphRH → LeeYangPrimes: `level_sites_nonzero`, `level_euler_sites_nonzero` (Deligne feeds the Lee–Yang induction).
- #6 DualCancel → PhotonSector: `cm_dual_cancel_orthogonal_photon`, `cm_char_cusp`.
- #7 RenormalizedTower fixed: field `Rreg` + `reg_eq`; PoleCheck now `rreg_one_ne_product`, `constTower`,
  `renormalizedTower_nonempty` (PhotonSignal.tendsto_Lstar updated).
- #4 TailOpenAI.lean: `beta_le` (OpenAI's unconditional β ≤ 41999/48000), `tail_above_openai` (TailEventually clause for
  ω > 17999/48000 from polynomial_reciprocal_bound + pole fix + zero-free region), `riemannHypothesis_of_strip`.
  Named classical input: `LevelContinuation` (R_k − L continues analytically on Re>0, → 0 locally uniformly). Not proved.
- #1 ContractSpine.lean: `primitiveContractAt_of_photon`, `PhotonSplitAt`, `rh_of_photonSplit_half` — OpenAI's own probe
  J in ForceHalf at every θ through photon principal + free rows.
- #3 Archimedean.lean: `mellin_dilate` (dilation diagonal on Mellin, factor e^{x(½−s)}, unimodular iff Re s = ½),
  `mellin_heat` (X^sΓ(s)), `heat_eq_dilate`, `level_F_eq_mellin`.
- #8 PaymentPhoton.lean: `paid_nonneg` (payment lemma on GramPhotonSplit's photon), `rh_of_photon_payment` (thesis close;
  carries cited axiom weil_criterion_windows).
- Not done: #2 walls derived from J's pieces (needs bounds on the pieces); LevelContinuation proof; signal as dilation
  coefficient; spectral side of the throat.
