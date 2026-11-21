-- Scratch for paper/path_2026-11-20.md: #print axioms on built modules only. Run from the repository root:
-- LEAN_NUM_THREADS=4 lake env lean paper/scratch_path/AxiomsBuilt.lean > paper/scratch_path/AxiomsBuilt.out 2>&1
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Thesis_Transfer_zeta_ne_zero_of_base_and_transfer
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree
import Theorems.Thm_RH_zeta_ne_zero_of_half_lt_re
import Theorems.Thm_RH_Thesis_PhotonFree_photonFree_iff_rh
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_two
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_ge_three
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_of_ge_three
import Theorems.Thm_RH_Connections_rungDefinite_all_iff_rh
import Theorems.Thm_RH_Counting_D_rh_iff_strip
import Theorems.Thm_RH_FoldOrbits_rh_iff_strip
import Theorems.Thm_RH_Paths_Scattering_rh_iff_resonances_quarter
import Theorems.Thm_RH_Paths_Scattering_isPole_phi_iff
import Theorems.Thm_RH_Window_zeta_ne_zero_of_golden_fold
import Theorems.Thm_RH_GoldenFold_zeta_ne_zero_of_linearGoldenFold
import Theorems.Thm_RH_FoldOrbits_rungDefinite_four
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_gt_four
import Theorems.Thm_RH_BrandtTower_pen_cusp_nonneg
import Theorems.Thm_RH_BrandtTower_T_photon
import Theorems.Thm_RH_DLadder_Four_ZZ4_eq_zeta
import Theorems.Thm_RH_DLadder_ZE8_eq_zeta
import Theorems.Thm_RH_DimensionCollapse_rh_iff_e8Lines
import Theorems.Thm_RH_DimensionCollapse_rh_iff_d4Lines
import Theorems.Thm_RH_DimensionCollapse_d2Lines_iff
import Theorems.Thm_RH_Connections_Wire_widen_core_iff_li_nonneg
import Theorems.Thm_RH_Connections_Wire_widen_core_iff_lambdaT_le_zero
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
import Theorems.Thm_RH_ConnesVS_theorem_6_1
import Theorems.Thm_GoldenIcosian_Uset_ncard
import Theorems.Thm_RH_Connect_E8Fold_c5_orbit_card_six
import Theorems.Thm_RH_Thesis_GoldenFive_coxE8_pow_thirty
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four
import Theorems.Thm_RH_Golden_goldenRH
import Vendor.Whole.Nov19.BoundGivesHeat
import Vendor.Whole.Nov19.HeatStep
import Vendor.Whole.Nov19.CoinDoor
import Vendor.Whole.Nov19.HeatRamanujan
import Vendor.Whole.Nov19.BrandtLatch
import Vendor.Whole.Nov19.PinnedLatch
import Vendor.Whole.Nov19.KernelBlock4.Block4Kernel
import Vendor.Whole.Nov18.BandFour
import Vendor.Whole.Nov18.CodeHodge
import Vendor.Whole.Nov18.SheetIdentity
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Nov16.HorizonWindow
import Vendor.Whole.Nov16.LightCone
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Whole.Nov16.StepThree
import Vendor.Whole.Nov16.Winding
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Nov17.HeckeReality
import Vendor.Whole.Nov17.GrossKeatingHeight
import Vendor.Whole.Nov08.KnotsPrimes
import Vendor.Whole.Nov08.GoldenResidue
import Vendor.Whole.Nov20.GzDoor
import Vendor.Whole.Nov20.StepanovM5
import Vendor.Whole.Nov20.AlpoClose
import Vendor.Whole.Nov01.E8Theta
import Vendor.Whole.Nov07.GrossLattice
import Vendor.Whole.Nov07.Gross23
import Theorems.Thm_RH_RHCurves_klein_hasse_weil_counts

-- section 2: the path
#print axioms RH.riemann_hypothesis
#print axioms RH.Stitch.TransferStep.widen_core_ge_three
#print axioms RH.Stitch.riemannHypothesis_of_widen_core
#print axioms RH.Stitch.TransferStep.widen_core_of_ge_three
#print axioms RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer
#print axioms RH.riemann_hypothesis_of_zeta_ne_zero
#print axioms RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree
#print axioms RH.zeta_ne_zero_of_half_lt_re
#print axioms RH.Thesis.PhotonFree.photonFree_iff_rh
#print axioms RH.Hub.leaf_iff_mathlibRH
#print axioms RH.Stitch.TransferStep.widen_core_two
#print axioms RH.LevelFour.KernelBlock.widen_core_three
#print axioms RH.LevelFour.KernelBlock.block4_kernel
#print axioms RH.LevelFour.Band.widen_core_three_of_block
#print axioms RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four
#print axioms RH.Golden.goldenRH
-- section 3: Kerr dictionary
#print axioms RH.BoundGivesHeat.pairWithin_iff
#print axioms RH.BoundGivesHeat.pairWithin_onLine
#print axioms RH.BoundGivesHeat.not_pairWithin_of_band
#print axioms RH.BoundGivesHeat.rh_iff_pairsWithin
#print axioms RH.BoundGivesHeat.rh_iff_ramanujanAt
#print axioms RH.BoundGivesHeat.rh_iff_ramanujanBound
#print axioms RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt
#print axioms RH.HeatStep.rh_iff_paysHeat
#print axioms RH.HeatStep.riemannHypothesis_of_paysHeat
#print axioms RH.CoinDoor.rh_iff_coin_pays
#print axioms RH.CoinDoor.riemannHypothesis_of_flips_pay
#print axioms RH.HawkingPage.rh_iff_confined_rungs
#print axioms RH.HawkingPage.rh_iff_strictly_confined_rungs
#print axioms RH.HorizonWindow.rh_iff_window_rungs
#print axioms RH.HorizonWindow.rh_iff_zero_horizons_coincide
#print axioms RH.LightCone.re_half_iff_confined
#print axioms RH.LightCone.rh_iff_zeros_confined
#print axioms RH.Connections.rungDefinite_all_iff_rh
#print axioms RH.Counting.D.rh_iff_strip
#print axioms RH.FoldOrbits.rh_iff_strip
#print axioms RH.Paths.Scattering.rh_iff_resonances_quarter
#print axioms RH.Paths.Scattering.isPole_phi_iff
#print axioms RH.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_gap
#print axioms RH.Bootstrap.Kerr.rh_iff_zeros_in_gap
#print axioms RH.Bootstrap.Winding.rh_iff_winding_bound
#print axioms RH.WalkAngle.TwoPrimes.riemannHypothesis_iff_real_hecke_two_three
#print axioms RH.Connections.thesisRH_iff_rh
-- mechanism: Kerr rung, orbits touching
#print axioms RH.Bootstrap.StepThree.kerr_flip_term
#print axioms RH.Bootstrap.StepThree.kerr_one_add_poisson
#print axioms RH.Bootstrap.StepThree.flip_is_half_period
#print axioms RH.Bootstrap.StepThree.euler_pole_at_touch
#print axioms RH.Bootstrap.StepThree.touch_is_photon
#print axioms RH.KerrComplexTime.ergo_touch
#print axioms RH.Bootstrap.Kerr.kerr_poisson
#print axioms RH.Bootstrap.Kerr.euler_term_kerr
#print axioms RH.Bootstrap.Kerr.spectral_curve_kw
#print axioms RH.Bootstrap.Winding.kerrRung_pow
#print axioms RH.Bootstrap.Winding.winding_rung
#print axioms RH.Bootstrap.Winding.winding_mul
#print axioms RH.Bootstrap.Winding.prime_is_kappa_ratio
#print axioms RH.HawkingPage.yRung_eq_tanh_touch
#print axioms RH.HawkingPage.sech_betaRung
#print axioms RH.HawkingPage.tanh_betaRung
#print axioms RH.HawkingPage.kw_duality
#print axioms RH.HawkingPage.yRung_eq_dual
#print axioms RH.HawkingPage.twist_dual_rung
#print axioms RH.HawkingPage.letters_hasSum
#print axioms RH.HawkingPage.primeSym_eq_re
#print axioms RH.HawkingPage.rungDefinite_reflect
#print axioms RH.HawkingPage.duality_preserving_refutes_rh
#print axioms RH.FoldOrbits.rungDefinite_four
#print axioms RH.FoldOrbits.rungDefinite_of_gt_four
-- codes
#print axioms RH.CodeHodge.codeMat_mul_self
#print axioms RH.CodeHodge.quad_nonneg_of_codeBasis
#print axioms RH.CodeHodge.riemannHypothesis_of_code_cells
-- E8, theta, icosians
#print axioms RH.HawkingPage.rung_four_is_Z4
#print axioms RH.HawkingPage.rung_eight_is_E8
#print axioms RH.HawkingPage.e8_glue_all_shells
#print axioms RH.HawkingPage.e8_glue_three
#print axioms RH.HawkingPage.triality
#print axioms RH.HawkingPage.jacobi_theta_identity
#print axioms RH.HawkingPage.harmonics_join
#print axioms RH.HawkingPage.scalar_join
#print axioms RH.HawkingPage.rung_join
#print axioms RH.DLadder.Four.ZZ4_eq_zeta
#print axioms RH.DLadder.ZE8_eq_zeta
#print axioms RH.DimensionCollapse.rh_iff_e8Lines
#print axioms RH.DimensionCollapse.rh_iff_d4Lines
#print axioms RH.DimensionCollapse.d2Lines_iff
#print axioms RH.Connect.E8Fold.c5_orbit_card_six
#print axioms RH.Thesis.GoldenFive.coxE8_pow_thirty
#print axioms GoldenIcosian.Uset_ncard
#print axioms RH.Thesis.PackingE8.e8Count_one_eq_sigma
-- letters, coins
#print axioms RH.KnotsPrimes.quadCover_weight
-- golden ladder
#print axioms RH.Window.zeta_ne_zero_of_golden_fold
#print axioms RH.GoldenFold.zeta_ne_zero_of_linearGoldenFold
#print axioms RH.GoldenResidue.regulator_K
#print axioms RH.GoldenResidue.residue
-- number theory
#print axioms RH.BrandtTower.pen_cusp_nonneg
#print axioms RH.BrandtTower.T_photon
#print axioms RH.HeatRamanujan.ramanujanBound_of_rh
#print axioms RH.BrandtLatch.riemannHypothesis_of_pencil_limit
#print axioms RH.PinnedLatch.riemannHypothesis_of_pinned_limit
#print axioms RH.PinnedLatch.free_pencil_limit_iff_rh
#print axioms RH.Connect.SheetIdentity.weilFormK_eq_sheets
#print axioms RH.Connect.SheetIdentity.riemannHypothesis_of_sheetExcess
#print axioms RH.Connections.Wire.widen_core_iff_li_nonneg
#print axioms RH.Connections.Wire.widen_core_iff_lambdaT_le_zero
#print axioms RH.ConnesVS.theorem_6_1
#print axioms RH.GrossLattice.grossQ_minimal_vectors
#print axioms RH.GrossLattice.gross_twentyThree
#print axioms RH.Gross23.isMaximalOrder_O19
#print axioms RH.GrossKeatingHeight.riemannHypothesis_of_gkHeight
#print axioms RH.GrossKeatingHeight.nonempty_gkHeight_iff
#print axioms RH.GzDoor.riemannHypothesis_of_Gz_bound
#print axioms RH.StepanovM5.sum_mult_log_le_log_abs
#print axioms RH.StepanovM5.riemannHypothesis_of_auxiliaries
#print axioms RH.AlpoClose.riemannHypothesis_of_everyCharacter
#print axioms RH.AlpoClose.widen_core_ge_three_of_everyCharacter
#print axioms RH.RHCurves.klein_hasse_weil_counts
#print axioms RH.CoinDoor.coin_eq
#print axioms RH.CoinDoor.coin_eq_zero_iff
