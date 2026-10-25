import RHClose.Main
import RHClose.PrimonFerromagnet
import RHClose.WidthWard
import RHClose.ThetaZerosLattice
import RHClose.TypedDoorUnsatisfiable
import RHClose.MoebiusDoor
import RHClose.WardPositivity
import RHClose.GoldenLadder
import RHClose.Reflection
import RHClose.LaguerrePolya
import RHClose.AngleFamilies
import RHClose.SpectralDoor
import RHClose.DeBruijnNewman
import RHClose.GraphCasimir
import RHClose.CasimirHinge
import RHClose.CasimirTransport
import RHClose.CasimirPlaces
import RHClose.CasimirHeat
import RHClose.CasimirHub
import RHClose.Interlacing
import RHClose.HankelTower
import RHClose.HankelGrowth
import RHClose.BoundedSpectrumObstruction
import RHClose.GroundEnergySequence
import RHClose.LevyFloor
import RHClose.ArchDominance
import RHClose.CombCeiling
import RHClose.RuellePencil
import RHClose.ThetaBridge
import RHClose.PhiPositivity
import RHClose.PoleCombLimit
import RHClose.CosTransformBridge
import RHClose.BochnerWindow
import RHClose.ArchKernel45
import RHClose.ScaffoldTmRetired
import RHClose.SquareWaveConvergence
import RHClose.Curves.RiemannHypothesisHEC
import RHClose.HeckeLOperator
import RHClose.BrandtUnitary
import RHClose.PhotonLine
import RHClose.RealRootedClosed
import RHClose.FrobeniusTrace
import RHClose.NewmanMonotone
import RHClose.WaveDoor
import RHClose.StripApproxAlgebra
import RHClose.XiStripApprox
import RHClose.DeBruijnBudget
import RHClose.BudgetRootReality
import RHClose.BudgetPositiveRoot
import RHClose.BudgetReduction
import RHClose.DeBruijnStrip
import RHClose.LambdaClass
import RHClose.PhaseDoor
import RHClose.DeBruijnGeneral
import RHClose.CanonicalForm
import RHClose.NewmanGeneral

import RHClose.BudgetNormalization
import RHClose.BudgetKernel
import RHClose.BudgetProductLimit
import RHClose.BudgetTransformLimit
import RHClose.BudgetProfile
import RHClose.BudgetDifferential
import RHClose.PhiAsymptoticObstruction
import RHClose.NonnegativeSpectrumObstruction
import RHClose.XiFourierDecay
import RHClose.HankelConvergenceObstruction
import RHClose.FiniteLogGas
import RHClose.GraphRelativeEntropy
import RHClose.BrandtGraphEntropy
import RHClose.BrandtSquaredFlowObstruction
import RHClose.EvolvingBrandtEntropy

import RHClose.HomShellArithmetic167
import RHClose.PointSampleTransferObstruction
import RHClose.KestenMcKayNormalizationObstruction
import RHClose.SupportOverlapBound
import RHClose.WeightedJumpIdentity
import RHClose.WeightedWeilIdentity
import RHClose.MixedMellinControl
import RHClose.MixedWeilBridge
import RHClose.PolyaMixedCutoff
import RHClose.PolyaCutoffMoments
import RHClose.PolyaWeightedJumpLimit
import RHClose.PolyaWeightedEnergyLimit
import RHClose.PolyaLevyEnergyLimit
import RHClose.PolyaPrimeEnergyLimit
import RHClose.PolyaWeightedIdentity
import RHClose.PolyaProbability
import RHClose.PolyaContraction
import RHClose.PolyaKernelComparisonObstruction
import RHClose.PolyaPrimeNumberTheorem
import RHClose.PolyaContinuousPrimeTail
import RHClose.PolyaPrimeEscape
import RHClose.PolyaPrimeBlocks
import RHClose.PolyaPrimeAbel
import RHClose.PolyaPrimeAbelBound
import RHClose.PolyaMovingWeight
import RHClose.PolyaMovingIntegral
import RHClose.PolyaMovingPrime
import RHClose.PolyaMovingRate

/-!
# RHClose.Gate — the axiom gate

`#print axioms` on every theorem the base stands on. These run at build time, so a regression
(a sorry or a new axiom anywhere upstream) shows in the build log of `RHClose`. Expected on
every line except the last: `[propext, Classical.choice, Quot.sound]`. The last line is the
canonical close of the old tree and is expected to carry exactly its one axiom
`Closed.tower_limit_identity_2026` — it is listed here as the record of the joint, not as
something this base stands on.
-/

-- the frame
#print axioms RiemannHypothesis.TheSwing.stability_iff_rh
#print axioms RiemannHypothesis.Assembly.explicit_formula_windows_weighted
#print axioms RiemannHypothesis.AnnihilatorAssembly.domination_annihilator
#print axioms RiemannHypothesis.weil_criterion_of_domination
#print axioms RiemannHypothesis.TheSwing.exists_stability_region_unconditional
-- the drive
#print axioms RiemannHypothesis.zeroForm_cutIn_eq_cutOut
#print axioms RiemannHypothesis.TheClose.stability_of_step_closure
#print axioms RiemannHypothesis.KappaNoncollapsing.rh_of_kappaLaw
#print axioms RiemannHypothesis.PolyaKernel.polyaTransform_holds
#print axioms RiemannHypothesis.PolyaKernel.groundEnergy_le_tail_unconditional
#print axioms RiemannHypothesis.LeeYangBridge.rh_of_leeYangRepresentation
#print axioms RiemannHypothesis.PairCorrelationKey.keyProposition_holds
#print axioms ClassicalRH.LeeYang.Brandt167.brandt167_zeros_on_circle
-- this base
#print axioms RHClose.two_polya_eq_casimir_theta
#print axioms RHClose.two_polya_eq_neg_half_creA_annA
#print axioms RHClose.thetaKernel_pos
#print axioms RHClose.mellinWindow_thetaKernel_eq
#print axioms RHClose.xi_eq_casimir_symbol_mul_mellinWindow_thetaKernel
#print axioms RHClose.riemann_hypothesis_of_representation
#print axioms RHClose.riemann_hypothesis_of_stability
-- the old tree's canonical close (one axiom, by design)
#print axioms RiemannHypothesis.Closed.riemann_hypothesis_closed_ours

-- 2026-09-03: the corrected doors (RHClose/LeeYangDoor.lean) and their Main wrappers
#print axioms RHClose.LeeYangDoor.rh_of_leeYangRepresentationWeighted
#print axioms RHClose.LeeYangDoor.rh_of_leeYangRepresentationCentered
#print axioms RHClose.LeeYangDoor.typedApproximant_phase_real
#print axioms RHClose.riemann_hypothesis_of_weighted_representation
#print axioms RHClose.riemann_hypothesis_of_centered_representation
#print axioms RHClose.PrimonFerromagnet.primonZ_zero_re
#print axioms RHClose.PrimonFerromagnet.free_gas_zero_re_half
#print axioms RHClose.WidthWard.ward_line_width
#print axioms RHClose.WidthWard.cusp_remainder_values
#print axioms RHClose.WidthWard.cusp_remainder_11_13
-- 2026-09-03: the triple-product converse (RHClose/ThetaZerosLattice.lean)
#print axioms RHClose.ThetaZerosLattice.thetaProd_add_tau
#print axioms RHClose.ThetaZerosLattice.analyticOrderAt_thetaProd_eq_one
#print axioms RHClose.ThetaZerosLattice.jacobiTheta₂_eq_const_mul_thetaProd
#print axioms RHClose.ThetaZerosLattice.thetaZerosLattice_holds
#print axioms RHClose.ThetaZerosLattice.theta_zeros_re_half_unconditional
-- 2026-09-03: the typed door cannot be entered (RHClose/TypedDoorUnsatisfiable.lean)
#print axioms RHClose.TypedDoor.Xi_line_real
#print axioms RHClose.TypedDoor.Xi_line_not_const_on_real
#print axioms RHClose.TypedDoor.phase_increment_small
#print axioms RHClose.TypedDoor.typed_door_unsatisfiable
-- 2026-09-03: the Möbius door (RHClose/MoebiusDoor.lean)
#print axioms RHClose.MoebiusDoor.moebiusIntegral_eq_LSeries
#print axioms RHClose.MoebiusDoor.zeta_mul_moebiusIntegral_eq_one
#print axioms RHClose.MoebiusDoor.rh_of_mertensSqrt
-- 2026-09-04: Ward positivity and the golden ladder
#print axioms RHClose.WardPositivity.posSemidef_smul_one_sub
#print axioms RHClose.WardPositivity.eigenvalue_le_of_rowSum_le
#print axioms RHClose.GoldenLadder.rh_of_goldenStepClosure
#print axioms RHClose.GoldenLadder.groundEnergy_antitone_on_goldenLadder
#print axioms RHClose.GoldenLadder.groundEnergy_nonneg_iff_rh
#print axioms RHClose.WardPositivity.dotProduct_mulVec_le_of_rowSum_le_weighted
#print axioms RHClose.WardPositivity.eichler_quadratic_form_le
#print axioms RHClose.WardPositivity.eichlerWeights_eq_one_on_core
#print axioms RHClose.WardPositivity.B167_symm_on_core
-- 2026-09-04: RH as a fixed-point statement
#print axioms RHClose.Reflection.isNontrivialZero_reflect
#print axioms RHClose.Reflection.rh_iff_reflect_fixed
-- 2026-09-04: the Laguerre-Polya door and the two angle families
#print axioms RHClose.LaguerrePolya.rh_of_realRootedApprox
#print axioms RHClose.AngleFamilies.meetFreq_nonneg_iff
#print axioms RHClose.AngleFamilies.eisenstein_meetFreq_neg
#print axioms RHClose.AngleFamilies.golden_meetFreq_two
-- 2026-09-04: the spectral door (symmetry as the third source of real-rootedness)
#print axioms RHClose.SpectralDoor.charpoly_roots_real_of_isHermitian
#print axioms RHClose.SpectralDoor.brandt167_charpoly_roots_real
#print axioms RHClose.SpectralDoor.rh_of_spectralApprox
-- 2026-09-04: the de Bruijn-Newman heat flow (analysis core)
#print axioms RHClose.DeBruijnNewman.integrable_integrand
#print axioms RHClose.DeBruijnNewman.H_differentiable
#print axioms RHClose.DeBruijnNewman.H_even
#print axioms RHClose.DeBruijnNewman.H_real_on_real
#print axioms RHClose.DeBruijnNewman.H_heat_equation
-- 2026-09-04: the graph Casimir (Tom's BENCH-168a replacement)
#print axioms RHClose.GraphCasimir.cosh_half_log
#print axioms RHClose.GraphCasimir.photon_eigenvalue
#print axioms RHClose.GraphCasimir.casimir_critical_line
#print axioms RHClose.GraphCasimir.casimir_critical_line_ge_quarter
#print axioms RHClose.GraphCasimir.casimir_im
-- 2026-09-04: Cauchy interlacing / Poincare separation (absent from Mathlib)
#print axioms RHClose.Interlacing.minmaxEig_compress_le
#print axioms RHClose.Interlacing.le_minmaxEig_compress
#print axioms RHClose.Interlacing.cauchy_interlacing
#print axioms RHClose.DeBruijnNewman.H_zero_eq_XiLine
#print axioms RHClose.DeBruijnNewman.rh_of_H_zero_real_rooted
#print axioms RHClose.DeBruijnNewman.lambda_le_half
#print axioms RHClose.DeBruijnNewman.rh_of_lambda_nonpos
#print axioms RHClose.GraphCasimir.rh_iff_casimir_real
#print axioms RHClose.GraphCasimir.rh_iff_casimir_ge_quarter
#print axioms RHClose.SpectralDoor.rh_of_hermitianApprox
#print axioms RHClose.SpectralDoor.rh_of_eichlerApprox
-- The Hankel moment tower; the earlier bounded-spectrum rejection is corrected by HankelGrowth.
#print axioms RHClose.HankelTower.integrable_moment
#print axioms RHClose.HankelTower.integrable_poly
#print axioms RHClose.HankelTower.hankel_isHermitian
#print axioms RHClose.HankelTower.hankel_submatrix
#print axioms RHClose.HankelTower.hankel_posSemidef
#print axioms RHClose.HankelTower.hankel_charpoly_roots_real
#print axioms RHClose.HankelTower.rh_of_hankel_converges
-- 2026-09-04: the bounded-spectrum obstruction (no door can have bounded spectra)
#print axioms RHClose.BoundedSpectrumObstruction.pow_card_le_norm_prod
#print axioms RHClose.BoundedSpectrumObstruction.norm_prod_le_pow_card
#print axioms RHClose.BoundedSpectrumObstruction.eval_eq_prod_roots
#print axioms RHClose.BoundedSpectrumObstruction.card_roots_eq_natDegree
#print axioms RHClose.BoundedSpectrumObstruction.not_tendstoLocallyUniformly_of_bounded_roots
#print axioms RHClose.BoundedSpectrumObstruction.not_hermitian_door_of_bounded_spectrum
-- 2026-09-04: the strongest close in the tree, assembled into Main (unconditional base)
#print axioms RHClose.riemann_hypothesis_of_step_closure
#print axioms RHClose.riemann_hypothesis_of_atomic_zero_side
#print axioms RHClose.knife_pair_minor
-- 2026-09-04: RH as the sign of ONE antitone sequence (pure assembly, no new mathematics)
#print axioms RHClose.GroundEnergySequence.gseq_antitone
#print axioms RHClose.GroundEnergySequence.rh_iff_gseq_nonneg
#print axioms RHClose.GroundEnergySequence.not_rh_iff_exists_neg
#print axioms RHClose.GroundEnergySequence.gseq_nonneg_below_band
-- 2026-09-04: the head of the sequence is irrelevant; RH is the sign of one limit
#print axioms RHClose.GroundEnergySequence.rh_iff_gseq_nonneg_tail
#print axioms RHClose.GroundEnergySequence.rh_iff_gseq_frequently_nonneg
#print axioms RHClose.GroundEnergySequence.rh_iff_limit_nonneg
#print axioms RHClose.GroundEnergySequence.gseq_le_head
-- 2026-09-04: the FIRST lower bounds on the ground energy (the shape rh_of_kappaLaw consumes)
#print axioms RHClose.GroundEnergySequence.neg_kappa_le_groundEnergy
#print axioms RHClose.GroundEnergySequence.neg_kappa_le_gseq
#print axioms RHClose.GroundEnergySequence.rh_of_exp_lower_bound
#print axioms RHClose.LevyFloor.tail_integral_eq
#print axioms RHClose.LevyFloor.integrable_levy_integrand
#print axioms RHClose.LevyFloor.levyTerm_zero_ge
#print axioms RHClose.LevyFloor.summable_levyTerm
#print axioms RHClose.LevyFloor.levyEnergy_ge
#print axioms RHClose.LevyFloor.groundEnergy_ge_levyFloor
-- 2026-09-04: the comb-discarding cap (Tom's flip: the primes are what stop it at zero)
#print axioms RHClose.LevyFloor.energy_eq_vacuum_add_comb
#print axioms RHClose.LevyFloor.comb_discarding_cap
#print axioms RHClose.LevyFloor.comb_discarding_cap_neg
-- 2026-09-04: RH with every growing term removed (the 2S_x cancels identically)
#print axioms RHClose.ArchDominance.weilForm_eq_levy_form
#print axioms RHClose.ArchDominance.rh_iff_archDominatesComb
#print axioms RHClose.ArchDominance.groundState_eq_levy_form
-- 2026-09-04: the missing half of Cauchy-Schwarz, and the comb ceiling it unlocks
#print axioms RHClose.CombCeiling.sq_add_autocorr_nonneg
#print axioms RHClose.CombCeiling.abs_autocorr_le
#print axioms RHClose.CombCeiling.abs_primeComb_le
-- 2026-09-04: the Ihara pencil template (Tom: "it can't give it, but it's a map to getting there")
#print axioms RHClose.RuellePencil.pencil_root_on_circle
#print axioms RHClose.RuellePencil.circle_iff_re_eq_half
-- 2026-09-04: the theta bridge — the sphere-packing corpus and this tree share jacobiTheta
#print axioms RHClose.ThetaBridge.theta3_eq_jacobiTheta
#print axioms RHClose.ThetaBridge.theta3_imAxis_eq
#print axioms RHClose.ThetaBridge.theta3_ne_zero
#print axioms RHClose.ThetaBridge.jacobiTheta_ne_zero
#print axioms RHClose.ThetaBridge.one_add_two_psi_ne_zero
#print axioms RHClose.ThetaBridge.jacobiTheta_tendsto_atImInfty
#print axioms RHClose.ThetaBridge.jacobi_quartic
#print axioms RHClose.ThetaBridge.delta_eq_theta_product
-- 2026-09-04: PhiNonneg DISCHARGED (was a named unproved hypothesis)
#print axioms RHClose.PhiPositivity.term_nonneg
#print axioms RHClose.PhiPositivity.phi_nonneg_of_nonneg
#print axioms RHClose.PhiPositivity.phiNonneg_holds
#print axioms RHClose.PhiPositivity.hankel_posSemidef_unconditional
-- 2026-09-04: the 8/16/24 chain, and why 16 is the transition
#print axioms RHClose.ThetaBridge.heterotic_eq_jacobiTheta
#print axioms RHClose.ThetaBridge.weight_eight_rank_one
-- 2026-09-04: pole beats comb, landed (PoleCombDominance's unfinished composition)
#print axioms RHClose.PoleCombLimit.poleSharp_sub_combSharp_eq
#print axioms RHClose.PoleCombLimit.tendsto_ratio_half
#print axioms RHClose.PoleCombLimit.poleSharp_sub_combSharp_atTop
-- 2026-09-04: the Fourier/cosTransform bridge, copied public (Collapse.lean's is private)
#print axioms RHClose.CosTransformBridge.fourier_GC_eq_cosTransform
#print axioms RHClose.CosTransformBridge.cosTransform_nonneg_of_fourier_nonneg
-- 2026-09-04: the first window with a proved sign on the TRANSFORM ITSELF (magic-function shape, 1D)
#print axioms RiemannHypothesis.bochnerWindow_nonneg
#print axioms RiemannHypothesis.bochnerWindow_even
#print axioms RiemannHypothesis.bochnerWindow_cosTransform_nonneg
#print axioms RiemannHypothesis.isWindow_bochnerWindow
-- 2026-09-04: archKernel 45 numeral — the analytic core of the band's hdelta/hS
#print axioms RHClose.ArchKernel45.archKernel_zero_gt
#print axioms RHClose.ArchKernel45.archKernel_45_gt
#print axioms RHClose.ArchKernel45.farFloor_299_pos
-- 2026-09-04: scaffold_Tm167 RETIRED — the existential is witnessed by the constant family
#print axioms RHClose.ScaffoldTmRetired.scaffold_Tm167_holds
-- 2026-09-04: scaffold_squareWaveConverges RETIRED (Dirichlet's test + Abel's limit theorem)
#print axioms RHClose.SquareWaveConvergence.squareWaveConverges
#print axioms RHClose.SquareWaveConvergence.signSeriesOp_tendsto_specOp_sgnR
-- the decisive identity: the proved theorem IS the axiom's Prop
example : RiemannHypothesis.LeibnizChebyshev.scaffold_squareWaveConverges
        = RHClose.SquareWaveConvergence.squareWaveConverges := rfl
-- 2026-09-04: the finite-field RH (Bombieri–Stepanov), vendored verbatim into RHClose/Curves/ from
-- lean_2/ClassicalRH/RHCurves (math-inc/RiemannHypothesisCurves), ported v4.31 → v4.28 with one
-- tactic delta. Root namespace, as in the source. |q − #{y² = f(x)}| < 5m√q; and the three legs.
#print axioms riemann_hypothesis_hec
#print axioms hasse_vanishing_card_bound
#print axioms stepanov_polynomial
#print axioms exists_nonzero_solution_of_finrank_lt
#print axioms hasseDerivOp_mul_Xqpow
-- 2026-09-05: THE OPERATOR, tower form — Tom's e^{−iB₂t} with the Frobenius put back: L(s) = Σ T_n n^{−s} =
-- ∏_p (I − T_p p^{−s} + p^{1−2s})^{−1}; its photon eigenvalue is (1 − N^{−s})(1 − N^{1−s})ζ(s)ζ(s−1). Sonnet fill 13/13.
#print axioms RHClose.HeckeLOperator.ward_all
#print axioms RHClose.HeckeLOperator.localSeries_mul_pencil
#print axioms RHClose.HeckeLOperator.heckeL_summable
#print axioms RHClose.HeckeLOperator.heckeL_photon
#print axioms RHClose.HeckeLOperator.sigmaRestricted_eq_zeta
#print axioms RHClose.HeckeLOperator.heckeL_photon_zeta
#print axioms RHClose.HeckeLOperator.trace_partial
#print axioms RHClose.HeckeLOperator.ward_167_2
#print axioms RHClose.HeckeLOperator.recursion_167_2_0
-- 2026-09-05: THE OPERATOR ITSELF — Tom's U(t) = e^{−iSt} at 167: group law, unitarity from Eichler, Schrödinger
-- generator, phases on the circle, photon e^{−3it}, Fricke symmetry, similarity, heat-trace positivity — all trio.
-- frequency_gap prints Lean.ofReduceBool/trustCompiler: it stands on SharpRamanujan167's native_decide LDLᵀ
-- certificate (computation-grade, as that file is classed). Sonnet fill 19/19.
#print axioms RHClose.BrandtUnitary.U_add
#print axioms RHClose.BrandtUnitary.U_conjTranspose
#print axioms RHClose.BrandtUnitary.U_mul_conjTranspose
#print axioms RHClose.BrandtUnitary.U_mem_unitaryGroup
#print axioms RHClose.BrandtUnitary.hasDerivAt_U
#print axioms RHClose.BrandtUnitary.exp_smul_mulVec_eigen
#print axioms RHClose.BrandtUnitary.U_mulVec_psi
#print axioms RHClose.BrandtUnitary.norm_phase_eq_one
#print axioms RHClose.BrandtUnitary.gap_pos
#print axioms RHClose.BrandtUnitary.Wc_commute_UB
#print axioms RHClose.BrandtUnitary.U_eq_conj_UB
#print axioms RHClose.BrandtUnitary.heat_trace_pos
#print axioms RHClose.BrandtUnitary.frequency_gap
-- 2026-09-05: THE PHOTON LINE — RH ⟺ every zero of Λ(s)Λ(s−1) in 0 < Re s < 2 sits at |Re s − 1| = ½ (the photon's
-- zeros displaced exactly ½ from the cusp centre), the Fricke symmetry s ↦ 2−s, and the local defect at p = 2
-- (photon at Re s = 0, 1; cusps at Re s = ½ — the two cusp_pencil theorems inherit SharpRamanujan167's certificate).
#print axioms RHClose.PhotonLine.photonCompleted_two_sub
#print axioms RHClose.PhotonLine.completed_zero_strip
#print axioms RHClose.PhotonLine.completed_shift_zero_strip
#print axioms RHClose.PhotonLine.photon_zeros_iff_rh
#print axioms RHClose.PhotonLine.photon_pencil_roots
#print axioms RHClose.PhotonLine.photon_roots_off_circle
#print axioms RHClose.PhotonLine.photon_roots_re
#print axioms RHClose.PhotonLine.cusp_pencil_on_circle_167
#print axioms RHClose.PhotonLine.cusp_pencil_critical_line_167
-- 2026-09-05: THE DE BRUIJN–NEWMAN DOOR, SHARPENED — IsClosed RealRootedTimes PROVED (Hurwitz + the majorant), PolyaTransform
-- already proved; rh_of_lambda_nonpos' : NewmanMonotone → DeBruijnLargeTime → Λ ≤ 0 → RH cites the two classical theorems only.
#print axioms RHClose.RealRootedClosed.phi_pos_of_nonneg
#print axioms RHClose.RealRootedClosed.H_apply_zero_pos
#print axioms RHClose.RealRootedClosed.tendsto_H_locallyUniformly
#print axioms RHClose.RealRootedClosed.realRootedTimes_isClosed
#print axioms RHClose.RealRootedClosed.rh_of_lambda_nonpos'
#print axioms RHClose.RealRootedClosed.rh_of_zero_mem

-- 2026-09-05: THE OPERATOR EXPONENTIATES THE TRACE OF FROBENIUS (FrobeniusTrace, 12/12): the companion F_p = [[T_p, −p],[1, 0]],
-- its power sums as Mathlib's first-kind Dickson polynomials in T_p, Tr(F_p^k) = frobTrace k, Newton's identity with the Ihara
-- pencil (the log-derivative of the Euler factor as a finite identity), the photon's 1 + p^k, the photon companion's (X−1)(X−p)
#print axioms RHClose.FrobeniusTrace.frobTrace_add_two
#print axioms RHClose.FrobeniusTrace.T_prime_pow_eq_dickson
#print axioms RHClose.FrobeniusTrace.frobTrace_eq_T_sub
#print axioms RHClose.FrobeniusTrace.frobenius_sq
#print axioms RHClose.FrobeniusTrace.trace_frobenius_pow
#print axioms RHClose.FrobeniusTrace.frobSeries_mul_pencil
#print axioms RHClose.FrobeniusTrace.pencil_mul_localSeries
#print axioms RHClose.FrobeniusTrace.frobSeries_eq
#print axioms RHClose.FrobeniusTrace.frobTrace_photon
#print axioms RHClose.FrobeniusTrace.photon_frobenius_charpoly
#print axioms RHClose.FrobeniusTrace.frob2_167

-- 2026-09-05: NEWMAN'S MONOTONICITY ON THE APPROXIMATION CLASS, NO HADAMARD (NewmanMonotone, 18/18 after one statement
-- correction): Hermite–Poulain over ℂ[X] with real roots; f ↦ f + a f' and f ↦ f − c f'' act on RealRootedApprox; the Trotter
-- approximants ∫ (1 + cu²/n)^m e^{t₀u²} Φ cos(zu) du stay in the class and converge to H_{t₀+c}; closure under locally uniform
-- limits; newmanMonotone_approx; the door rh_of_realRootedApprox_H : t₀ ≤ 0 → RealRootedApprox (H t₀) → RH; the classical
-- NewmanMonotone from the one named Hadamard-direction hypothesis
#print axioms RHClose.NewmanMonotone.im_logDeriv_mul_im_neg
#print axioms RHClose.NewmanMonotone.im_eq_zero_of_add_deriv
#print axioms RHClose.NewmanMonotone.realRootedApprox_shiftDeriv
#print axioms RHClose.NewmanMonotone.realRootedApprox_sub_deriv2
#print axioms RHClose.NewmanMonotone.Hstep_succ
#print axioms RHClose.NewmanMonotone.deriv_deriv_Hstep
#print axioms RHClose.NewmanMonotone.realRootedApprox_Hstep
#print axioms RHClose.NewmanMonotone.tendsto_Hstep_diag
#print axioms RHClose.NewmanMonotone.realRootedApprox_of_tendstoLocallyUniformly
#print axioms RHClose.NewmanMonotone.newmanMonotone_approx
#print axioms RHClose.NewmanMonotone.mem_realRootedTimes_of_approx
#print axioms RHClose.NewmanMonotone.rh_of_realRootedApprox_H
#print axioms RHClose.NewmanMonotone.newmanMonotone_of_approx_of_realRooted

-- 2026-09-05: THE WAVE DOOR (WaveDoor, 9/9): F_a = ξ(s−a) + ξ(s+a); RH ⟸ real-rooted for every a > 0 (Hurwitz only);
-- de Bruijn's Theorem 3 (disc-free) on real polynomials; the strip class; (7.4) ξ(s−½)+ξ(s+½) on the line modulo StripApprox ½
#print axioms RHClose.WaveDoor.waveAvg_tendsto_two
#print axioms RHClose.WaveDoor.rh_of_Xi_line_realRooted
#print axioms RHClose.WaveDoor.rh_of_waveAvg_realRooted_all
#print axioms RHClose.WaveDoor.pair_norm_sq_diff
#print axioms RHClose.WaveDoor.real_poly_waveAvg_realRooted
#print axioms RHClose.WaveDoor.waveAvg_realRooted_of_stripApprox
#print axioms RHClose.WaveDoor.deBruijn_seven_four_of_stripApprox
#print axioms RHClose.WaveDoor.waveAvg_realRooted_of_realRooted_class

-- 2026-09-05: THE STRIP CLASS ALGEBRA (StripApproxAlgebra, 10/10): StripApprox Δ closed under products, finite products, locally
-- uniform limits; contains e^{az} (a real), the real and conjugate-pair genus-1 factors; StripApprox 0 → RealRootedApprox
#print axioms RHClose.StripApproxAlgebra.stripApprox_mul
#print axioms RHClose.StripApproxAlgebra.stripApprox_of_tendstoLocallyUniformly
#print axioms RHClose.StripApproxAlgebra.stripApprox_exp_linear
#print axioms RHClose.StripApproxAlgebra.stripApprox_pair_factor
#print axioms RHClose.StripApproxAlgebra.stripApprox_finset_prod
#print axioms RHClose.StripApproxAlgebra.realRootedApprox_of_stripApprox_zero

-- 2026-09-05: DE BRUIJN (7.4) UNCONDITIONAL (XiStripApprox, 13/13): Xi_line ∈ StripApprox ½ from the kernel's own Hadamard product of ξ;
-- ξ(s−½) + ξ(s+½) has all its zeros on Re s = ½, no hypothesis
#print axioms RHClose.XiStripApprox.hadamard_B_real
#print axioms RHClose.XiStripApprox.tendsto_partialProduct
#print axioms RHClose.XiStripApprox.exists_real_zeroPoly
#print axioms RHClose.XiStripApprox.stripApprox_half_Xi_line
#print axioms RHClose.XiStripApprox.waveAvg_half_Xi_line_ne_zero
#print axioms RHClose.XiStripApprox.deBruijn_seven_four

-- 2026-09-05: THE QUANTITATIVE WAVE DOOR (DeBruijnBudget, 6/8; Theorems 26/27 remain targets): for every a ∈ (0, ½] the zeros of
-- ξ(s−a)+ξ(s+a) lie in |Re s − ½| ≤ √(¼ − a²), unconditional; the photon Hecke Gram is a perfect square (Rankin–Selberg obstruction)
#print axioms RHClose.DeBruijnBudget.real_poly_waveAvg_strip
#print axioms RHClose.DeBruijnBudget.waveAvg_strip_of_stripApprox
#print axioms RHClose.DeBruijnBudget.waveAvg_Xi_line_ne_zero
#print axioms RHClose.DeBruijnBudget.waveAvg_Xi_line_strip
#print axioms RHClose.DeBruijnBudget.heightGram_posSemidef
#print axioms RHClose.DeBruijnBudget.heightGram_photon_sq

-- 2026-09-05: DE BRUIJN'S THEOREM FOR ζ WITH NO CITATION (DeBruijnStrip, 15/15): Theorem 13 on the strip class (each cosh factor is one
-- waveAvg), RealRootedApprox (H ⅛), Λ ≤ ⅛ (our normalisation), DeBruijnLargeTime proved; the door NewmanMonotone → Λ ≤ 0 → RH
#print axioms RHClose.DeBruijnStrip.waveAvg_Hcosh
#print axioms RHClose.DeBruijnStrip.stripApprox_waveAvg
#print axioms RHClose.DeBruijnStrip.tendsto_Hcosh_diag
#print axioms RHClose.DeBruijnStrip.deBruijn_strip
#print axioms RHClose.DeBruijnStrip.stripApprox_half_H_zero
#print axioms RHClose.DeBruijnStrip.realRootedApprox_H_eighth
#print axioms RHClose.DeBruijnStrip.lambda_le_eighth
#print axioms RHClose.DeBruijnStrip.deBruijnLargeTime_sharp
#print axioms RHClose.DeBruijnStrip.deBruijnLargeTime_holds
#print axioms RHClose.DeBruijnStrip.rh_of_lambda_nonpos''

-- 2026-09-05: THE CITATION-FREE DOOR (LambdaClass, 8/10): Lambda' := sInf {t | RealRootedApprox (H t)}; rh_of_lambda'_nonpos : Λ' ≤ 0 → RH
-- with every input a kernel theorem; Λ' ≤ ⅛. (The two sorryAx dependants — Hadamard at Δ = 0 for ξ — are not printed here.)
#print axioms RHClose.LambdaClass.approxTimes_upward
#print axioms RHClose.LambdaClass.eighth_mem_approxTimes
#print axioms RHClose.LambdaClass.approxTimes_isClosed
#print axioms RHClose.LambdaClass.approxTimes_subset_realRootedTimes
#print axioms RHClose.LambdaClass.lambda'_le_eighth
#print axioms RHClose.LambdaClass.rh_of_lambda'_nonpos

-- 2026-09-05, end of night: RH ↔ Λ' ≤ 0 PURE TRIO, NO CITATION — the ξ assembly parametrised by the strip, Hadamard at Δ = 0 for ξ under RH
#print axioms RHClose.XiStripApprox.stripApprox_Xi_line_of_bound
#print axioms RHClose.LambdaClass.realRootedApprox_Xi_line_of_rh
#print axioms RHClose.LambdaClass.zero_mem_approxTimes_of_rh
#print axioms RHClose.LambdaClass.rh_iff_lambda'_nonpos
#print axioms RHClose.LambdaClass.lambda_le_lambda'_of_bddBelow

-- 2026-09-05: THE PHASE OPERATOR ALGEBRA (PhaseDoor, 9/9 after two statement corrections): de Bruijn's Theorems 3/4/5 with a unit phase on
-- the strip class; the i sinh and cosh − c strong universal factors — the operator algebra of his §6 proof of Theorems 26/27
#print axioms RHClose.PhaseDoor.phaseAvg_comm
#print axioms RHClose.PhaseDoor.real_poly_phaseAvg_strip
#print axioms RHClose.PhaseDoor.real_poly_phaseAvg_realRooted
#print axioms RHClose.PhaseDoor.stripApprox_phaseAvg
#print axioms RHClose.PhaseDoor.stripApprox_phaseIter
#print axioms RHClose.PhaseDoor.stripApprox_sinhShift
#print axioms RHClose.PhaseDoor.stripApprox_coshShift

-- 2026-09-05: DE BRUIJN'S THEOREM 13 FOR EVERY SUPER-GAUSSIAN KERNEL (DeBruijnGeneral, 11/11): the heat multiplier shrinks the strip class
-- for any kernel decaying faster than every Gaussian; Φ is in the class; DeBruijnStrip is the special case
#print axioms RHClose.DeBruijnGeneral.heat_integrable
#print axioms RHClose.DeBruijnGeneral.transform_heat_differentiable
#print axioms RHClose.DeBruijnGeneral.waveAvg_Kcosh
#print axioms RHClose.DeBruijnGeneral.stripApprox_Kcosh
#print axioms RHClose.DeBruijnGeneral.tendsto_Kcosh_diag
#print axioms RHClose.DeBruijnGeneral.deBruijn_thm13
#print axioms RHClose.DeBruijnGeneral.realRootedApprox_of_deBruijn_thm13
#print axioms RHClose.DeBruijnGeneral.phi_superGaussian
#print axioms RHClose.DeBruijnGeneral.H_eq_transform_heat_Phi
#print axioms RHClose.CanonicalForm.aeval_gaussPoly
#print axioms RHClose.CanonicalForm.gaussPoly_roots_real
#print axioms RHClose.CanonicalForm.tendsto_gaussPoly
#print axioms RHClose.CanonicalForm.stripApprox_exp_neg_sq
#print axioms RHClose.CanonicalForm.realRootedApprox_exp_neg_sq
#print axioms RHClose.CanonicalForm.eval_cosPoly
#print axioms RHClose.CanonicalForm.eval_sinPoly
#print axioms RHClose.CanonicalForm.binomial_norm_sq_diff
#print axioms RHClose.CanonicalForm.cosPoly_roots_real
#print axioms RHClose.CanonicalForm.sinPoly_roots_real
#print axioms RHClose.CanonicalForm.tendstoLocallyUniformly_one_add_div_pow_exp
#print axioms RHClose.CanonicalForm.tendsto_cosPoly_cos
#print axioms RHClose.CanonicalForm.tendsto_sinPoly_sin
#print axioms RHClose.CanonicalForm.realRootedApprox_cos
#print axioms RHClose.CanonicalForm.realRootedApprox_sin
#print axioms RHClose.CanonicalForm.stripApprox_pair_sq_factor
#print axioms RHClose.CanonicalForm.stripApprox_canonicalPartial
#print axioms RHClose.CanonicalForm.realRootedApprox_of_canonical
#print axioms RHClose.CanonicalForm.integral_gaussKernel_cos
#print axioms RHClose.CanonicalForm.H_eq_gaussian_avg
#print axioms RHClose.CanonicalForm.H_neg_eq_gaussian_avg
#print axioms RHClose.NewmanGeneral.Kstep_zero
#print axioms RHClose.NewmanGeneral.Kstep_integrable
#print axioms RHClose.NewmanGeneral.Kstep_differentiable
#print axioms RHClose.NewmanGeneral.deriv_deriv_Kstep
#print axioms RHClose.NewmanGeneral.Kstep_succ
#print axioms RHClose.NewmanGeneral.realRootedApprox_Kstep
#print axioms RHClose.NewmanGeneral.tendsto_Kstep_diag
#print axioms RHClose.NewmanGeneral.newmanMonotone_approx_general
#print axioms RHClose.NewmanGeneral.approxTimesK_upward
#print axioms RHClose.NewmanGeneral.mem_approxTimesK_of_strip
#print axioms RHClose.NewmanGeneral.lambdaDN_le_of_strip
#print axioms RHClose.NewmanGeneral.approxTimesK_Phi
#print axioms RHClose.NewmanGeneral.lambdaDN_Phi
#print axioms RHClose.NewmanGeneral.lambdaDN_Phi_le_eighth
#print axioms RHClose.NewmanGeneral.rh_iff_lambdaDN_Phi_nonpos

-- 2026-09-06: actual Pólya moments force unbounded Hankel eigenvalues.
#print axioms RHClose.HankelGrowth.exists_moment_exponential_lower
#print axioms RHClose.HankelGrowth.hankel_eigenvalues_unbounded_of_moment_lower
#print axioms RHClose.HankelGrowth.hankel_eigenvalues_unbounded
-- The finite-product algebra for de Bruijn's budget, independent of the two transform targets.
#print axioms RHClose.DeBruijnBudget.budgetPolynomial_eval_pos
#print axioms RHClose.DeBruijnBudget.budgetPolynomial_roots
#print axioms RHClose.DeBruijnBudget.budgetPolynomial_log_derivative
#print axioms RHClose.DeBruijnBudget.budgetPolynomial_admissible
-- Compatibility name now refers to the completed downstream proof.
#print axioms RHClose.LeeYangDoor.typed_door_unsatisfiable

-- 2026-09-06: finite-product polynomial reduction for de Bruijn 26; no transform sorry used.
#print axioms RHClose.BudgetRootReality.im_eq_zero_of_derivative_sub_mul_X
#print axioms RHClose.BudgetRootReality.im_eq_zero_of_gaussian_derivative
#print axioms RHClose.BudgetRootReality.negative_roots_of_gaussian_factor
#print axioms RHClose.BudgetPositiveRoot.reductionPolynomial_eval
#print axioms RHClose.BudgetPositiveRoot.reductionPolynomial_eq_zero_iff
#print axioms RHClose.BudgetPositiveRoot.rootEquation_strictAntiOn
#print axioms RHClose.BudgetPositiveRoot.exists_unique_nonneg_root
#print axioms RHClose.BudgetReduction.reducedBudgetPolynomial_eval
#print axioms RHClose.BudgetReduction.reducedBudgetPolynomial_eval_pos
#print axioms RHClose.BudgetReduction.reducedBudgetPolynomial_log_derivative_le
#print axioms RHClose.BudgetReduction.budgetPolynomial_derivative
#print axioms RHClose.BudgetReduction.budgetPolynomial_factor
#print axioms RHClose.BudgetReduction.reducedBudgetPolynomial_factor
#print axioms RHClose.BudgetReduction.reducedBudgetPolynomial_natDegree
#print axioms RHClose.BudgetReduction.reducedBudgetPolynomial_roots
#print axioms RHClose.BudgetReduction.exists_budget_reduction

-- 2026-09-06: general budget class, analytic limit, and precisely scoped kernel obstruction.
#print axioms RHClose.BudgetKernel.kernel
#print axioms RHClose.BudgetTransformLimit.envelope
#print axioms RHClose.BudgetTransformLimit.productKernel
#print axioms RHClose.BudgetNormalization.exists_positive_normalization
#print axioms RHClose.BudgetNormalization.log_derivative_C_mul
#print axioms RHClose.BudgetNormalization.eval_pos_of_negative_roots
#print axioms RHClose.BudgetNormalization.exists_budget_reduction_general
#print axioms RHClose.BudgetKernel.exponent_bound
#print axioms RHClose.BudgetKernel.budgetPolynomial_eval_le_exp
#print axioms RHClose.BudgetKernel.kernel_superGaussian
#print axioms RHClose.BudgetKernel.budget_integrable
#print axioms RHClose.BudgetKernel.budgetTransform_eq_two_transform
#print axioms RHClose.BudgetKernel.budgetTransform_differentiable
#print axioms RHClose.BudgetKernel.kernel_pos
#print axioms RHClose.BudgetKernel.budgetTransform_zero_re_pos
#print axioms RHClose.DeBruijnBudget.budgetProduct_multipliable
#print axioms RHClose.DeBruijnBudget.budgetProduct_pos
#print axioms RHClose.DeBruijnBudget.budgetProduct_finset_le_exp
#print axioms RHClose.DeBruijnBudget.budgetPolynomial_eval_le_exp
#print axioms RHClose.DeBruijnBudget.budgetPolynomial_eval_tendsto
#print axioms RHClose.DeBruijnBudget.budgetProduct_le_exp
#print axioms RHClose.DeBruijnBudget.budgetPolynomial_eval_tendstoUniformlyOn
#print axioms RHClose.DeBruijnBudget.budgetProduct_complex_tendstoUniformlyOn
#print axioms RHClose.DeBruijnBudget.budgetProduct_complex_tendstoLocallyUniformly
#print axioms RHClose.BudgetTransformLimit.envelope_superGaussian
#print axioms RHClose.BudgetTransformLimit.envelope_integrable
#print axioms RHClose.BudgetTransformLimit.integrable_cos_of_bound
#print axioms RHClose.BudgetTransformLimit.cosineTransform_tendstoLocallyUniformly
#print axioms RHClose.BudgetTransformLimit.productKernel_continuous
#print axioms RHClose.BudgetTransformLimit.productKernel_pos
#print axioms RHClose.BudgetTransformLimit.productKernel_bound
#print axioms RHClose.BudgetTransformLimit.budgetTransform_tendstoLocallyUniformly
#print axioms RHClose.BudgetTransformLimit.product_budgetTransform_differentiable
#print axioms RHClose.BudgetTransformLimit.product_budgetTransform_zero_re_pos
#print axioms RHClose.BudgetTransformLimit.deBruijn_budget_prod_of_poly
#print axioms RHClose.BudgetProfile.eval_ratio_ge_one
#print axioms RHClose.BudgetProfile.eval_ratio_le_exp
#print axioms RHClose.BudgetProfile.normalized_profile_bounds
#print axioms RHClose.BudgetDifferential.kernel_hasDerivAt_of_factor
#print axioms RHClose.BudgetDifferential.budgetTransform_reduction_ibp_of_integrable
#print axioms RHClose.PhiAsymptoticObstruction.lower_coefficient_pos
#print axioms RHClose.PhiAsymptoticObstruction.phi_lower_envelope
#print axioms RHClose.PhiAsymptoticObstruction.phi_two_sided_envelope
#print axioms RHClose.PhiAsymptoticObstruction.budget_exponent_identity
#print axioms RHClose.PhiAsymptoticObstruction.phi_budget_residual_envelope
#print axioms RHClose.PhiAsymptoticObstruction.no_fifth_exponential_lower
#print axioms RHClose.PhiAsymptoticObstruction.no_five_cosh_factors_lower
#print axioms RHClose.PhiAsymptoticObstruction.no_positive_product_representation_at_four_pi
#print axioms RHClose.NonnegativeSpectrumObstruction.eval_norm_mono_of_nonnegative_roots
#print axioms RHClose.NonnegativeSpectrumObstruction.no_pointwise_limit_of_nonnegative_root_polynomials
#print axioms RHClose.NonnegativeSpectrumObstruction.no_locally_uniform_limit_of_nonnegative_root_polynomials
#print axioms RHClose.XiFourierDecay.Xi_line_real_eq_fourier
#print axioms RHClose.XiFourierDecay.Xi_line_neg_real_tendsto_zero
#print axioms RHClose.XiFourierDecay.Xi_line_zero_ne_zero
#print axioms RHClose.HankelConvergenceObstruction.hankel_charpoly_roots_nonnegative
#print axioms RHClose.HankelConvergenceObstruction.no_hankel_convergence

-- 2026-09-06: finite logarithmic-gas dissipation; no infinite-zero or RH claim.
#print axioms RHClose.FiniteLogGas.force
#print axioms RHClose.FiniteLogGas.energy
#print axioms RHClose.FiniteLogGas.hasDerivAt_energy_ordered
#print axioms RHClose.FiniteLogGas.hasDerivAt_energy
#print axioms RHClose.FiniteLogGas.hasDerivAt_energy_force
#print axioms RHClose.FiniteLogGas.deriv_energy_force
#print axioms RHClose.FiniteLogGas.deriv_energy_force_nonpos

-- 2026-09-06: reverse relative entropy on a finite reversible graph.
#print axioms RHClose.GraphRelativeEntropy.densityVelocity
#print axioms RHClose.GraphRelativeEntropy.weightedLogBarrier
#print axioms RHClose.GraphRelativeEntropy.hasDerivAt_weightedLogBarrier
#print axioms RHClose.GraphRelativeEntropy.deriv_weightedLogBarrier
#print axioms RHClose.GraphRelativeEntropy.deriv_weightedLogBarrier_nonpos
#print axioms RHClose.GraphRelativeEntropy.weightedLogBarrier_nonneg

-- 2026-09-06: concrete Brandt entropy; all static graph hypotheses discharged.
#print axioms RHClose.BrandtGraphEntropy.brandtB
#print axioms RHClose.BrandtGraphEntropy.brandtPi
#print axioms RHClose.BrandtGraphEntropy.brandtWeightedMass
#print axioms RHClose.BrandtGraphEntropy.brandtWeightedLogBarrier
#print axioms RHClose.BrandtGraphEntropy.brandtPi_pos
#print axioms RHClose.BrandtGraphEntropy.brandtPi_sum
#print axioms RHClose.BrandtGraphEntropy.brandtB_nonneg
#print axioms RHClose.BrandtGraphEntropy.brandtB_threeRegular
#print axioms RHClose.BrandtGraphEntropy.brandtB_eichler_pointwise
#print axioms RHClose.BrandtGraphEntropy.brandt_detailed_balance
#print axioms RHClose.BrandtGraphEntropy.brandt_densityVelocity_eq
#print axioms RHClose.BrandtGraphEntropy.brandt_densityVelocity_one
#print axioms RHClose.BrandtGraphEntropy.brandt_weightedMass_velocity
#print axioms RHClose.BrandtGraphEntropy.hasDerivAt_brandtWeightedMass
#print axioms RHClose.BrandtGraphEntropy.hasDerivAt_brandtWeightedLogBarrier
#print axioms RHClose.BrandtGraphEntropy.deriv_brandtWeightedLogBarrier
#print axioms RHClose.BrandtGraphEntropy.deriv_brandtWeightedLogBarrier_nonpos

-- 2026-09-06: a preserved Ward mode does not make the squared flow Markov.
#print axioms RHClose.BrandtSquaredFlowObstruction.brandtSquaredKZ
#print axioms RHClose.BrandtSquaredFlowObstruction.brandtSquaredK
#print axioms RHClose.BrandtSquaredFlowObstruction.brandtSquaredK_entry_zero_two
#print axioms RHClose.BrandtSquaredFlowObstruction.brandtSquaredK_rowSum_zero
#print axioms RHClose.BrandtSquaredFlowObstruction.brandtSquaredK_not_offDiagonal_nonneg
#print axioms RHClose.BrandtSquaredFlowObstruction.rawDensity
#print axioms RHClose.BrandtSquaredFlowObstruction.rawDensity_pos
#print axioms RHClose.BrandtSquaredFlowObstruction.rawMass
#print axioms RHClose.BrandtSquaredFlowObstruction.rawMass_eq
#print axioms RHClose.BrandtSquaredFlowObstruction.witnessDensity
#print axioms RHClose.BrandtSquaredFlowObstruction.witnessDensity_pos
#print axioms RHClose.BrandtSquaredFlowObstruction.witnessDensity_mass_one
#print axioms RHClose.BrandtSquaredFlowObstruction.squaredEntropyRate
#print axioms RHClose.BrandtSquaredFlowObstruction.witness_squaredEntropyRate_eq
#print axioms RHClose.BrandtSquaredFlowObstruction.witness_squaredEntropyRate_pos

-- 2026-09-06: symmetric evolving Brandt raw rates retain entropy dissipation.
#print axioms RHClose.EvolvingBrandtEntropy.evolvingBrandtB
#print axioms RHClose.EvolvingBrandtEntropy.evolvingBrandtB_nonneg
#print axioms RHClose.EvolvingBrandtEntropy.evolvingBrandt_detailed_balance
#print axioms RHClose.EvolvingBrandtEntropy.evolvingBrandt_densityVelocity_one
#print axioms RHClose.EvolvingBrandtEntropy.evolvingBrandt_weightedMass_velocity
#print axioms RHClose.EvolvingBrandtEntropy.hasDerivAt_evolvingBrandtWeightedMass
#print axioms RHClose.EvolvingBrandtEntropy.hasDerivAt_evolvingBrandtWeightedLogBarrier
#print axioms RHClose.EvolvingBrandtEntropy.deriv_evolvingBrandtWeightedLogBarrier
#print axioms RHClose.EvolvingBrandtEntropy.deriv_evolvingBrandtWeightedLogBarrier_nonpos

-- 2026-09-06: complete quaternion shells and exact Brandt energy normalization.
-- All 773 Data/Finite public helpers were separately audited; see verification/September06HomShellRootAxiomAudit.json.
#print axioms RHClose.quadraticValue
#print axioms RHClose.quadraticValue_linear_combination
#print axioms RHClose.scaled_quadraticValue_eq_sum_sq
#print axioms RHClose.quadraticValue_nonneg_of_scaled_sos
#print axioms RHClose.coordinate_sq_bound_of_scaled_inverse
#print axioms RHClose.int_mem_Icc_of_sq_lt_sq_succ
#print axioms RHClose.int_mem_Icc_of_scaled_sq_bound
#print axioms RHClose.integerBox
#print axioms RHClose.quadraticShell
#print axioms RHClose.mem_integerBox_iff
#print axioms RHClose.mem_quadraticShell_iff
#print axioms RHClose.mem_quadraticShell_iff_of_scaled_inverse
#print axioms RHClose.HomShellData167.ClassIndex
#print axioms RHClose.HomShellData167.Coordinate
#print axioms RHClose.HomShellData167.normWeight
#print axioms RHClose.HomShellData167.normDiagonal
#print axioms RHClose.HomShellData167.hessian
#print axioms RHClose.HomShellData167.scaledInverse
#print axioms RHClose.HomShellData167.homBasis
#print axioms RHClose.HomShellData167.latticeNorm
#print axioms RHClose.HomShellData167.coordinateBound
#print axioms RHClose.HomShellData167.hessian_symmetric
#print axioms RHClose.HomShellData167.hessian_mul_scaledInverse
#print axioms RHClose.HomShellData167.latticeNorm_pos
#print axioms RHClose.HomShellData167.hessian_basis_factorization
#print axioms RHClose.HomShellData167.homBasis_det_ne_zero
#print axioms RHClose.HomShellData167.scaledInverse_diagonal_pos
#print axioms RHClose.HomShellData167.coordinateBound_nonneg
#print axioms RHClose.HomShellData167.coordinateBound_tight
#print axioms RHClose.HomShellFinite167.hessian_factorization_pointwise
#print axioms RHClose.HomShellFinite167.normDiagonal_diag_nonneg
#print axioms RHClose.HomShellFinite167.hessian_quadraticValue_nonneg
#print axioms RHClose.HomShellFinite167.homShell
#print axioms RHClose.HomShellFinite167.mem_homShell_iff
#print axioms RHClose.HomShellFinite167.homShell_card_eq_brandt
#print axioms RHClose.HomShellArithmetic167.AmbientQuaternion
#print axioms RHClose.HomShellArithmetic167.reducedNorm
#print axioms RHClose.HomShellArithmetic167.reducedNorm_eq_coordinates
#print axioms RHClose.HomShellArithmetic167.coefficientCoordinates
#print axioms RHClose.HomShellArithmetic167.beta
#print axioms RHClose.HomShellArithmetic167.normalizedReducedNorm
#print axioms RHClose.HomShellArithmetic167.normalizedReducedNorm_eq_quadraticValue_div_two
#print axioms RHClose.HomShellArithmetic167.beta_injective
#print axioms RHClose.HomShellArithmetic167.mem_homShell_iff_normalizedReducedNorm_eq_two
#print axioms RHClose.HomShellArithmetic167.quaternionShell
#print axioms RHClose.HomShellArithmetic167.mem_quaternionShell_iff
#print axioms RHClose.HomShellArithmetic167.quaternionShell_card_eq_brandt
#print axioms RHClose.HomShellArithmetic167.brandtConductance_eq_quaternionShell
#print axioms RHClose.HomShellArithmetic167.rawBrandtDirichlet
#print axioms RHClose.HomShellArithmetic167.quaternionShellEnergy
#print axioms RHClose.HomShellArithmetic167.rawBrandtDirichlet_eq_quaternionShellEnergy
#print axioms RHClose.HomShellArithmetic167.normalizedBrandtDirichlet
#print axioms RHClose.HomShellArithmetic167.normalizedBrandtDirichlet_eq_quaternionShellEnergy

-- 2026-09-06: the current point samples cannot recover the Weil prime comb.
#print axioms RHClose.PointSampleTransferObstruction.logTwo
#print axioms RHClose.PointSampleTransferObstruction.logTwo_pos
#print axioms RHClose.PointSampleTransferObstruction.log_four_div_two
#print axioms RHClose.PointSampleTransferObstruction.sampleBumpCore
#print axioms RHClose.PointSampleTransferObstruction.sampleBump
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_nonneg
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_isWindow
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_half_logTwo_eq_one
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_neg_half_logTwo_eq_one
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_at_log_nat_eq_zero
#print axioms RHClose.PointSampleTransferObstruction.cCoef_sampleBump_zero
#print axioms RHClose.PointSampleTransferObstruction.Zmat_sampleBump_zero
#print axioms RHClose.PointSampleTransferObstruction.eCoef_sampleBump_zero
#print axioms RHClose.PointSampleTransferObstruction.Q5_sampleBump_zero
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_autocorr_nonneg
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_autocorr_logTwo_pos
#print axioms RHClose.PointSampleTransferObstruction.primeComb_four_sampleBump_pos
#print axioms RHClose.PointSampleTransferObstruction.zeroWindow
#print axioms RHClose.PointSampleTransferObstruction.zeroWindow_isWindow
#print axioms RHClose.PointSampleTransferObstruction.cCoef_zeroWindow_zero
#print axioms RHClose.PointSampleTransferObstruction.primeComb_four_zeroWindow
#print axioms RHClose.PointSampleTransferObstruction.primeComb_four_not_factor_through_cCoef
#print axioms RHClose.PointSampleTransferObstruction.archPoleSide
#print axioms RHClose.PointSampleTransferObstruction.weilForm_eq_archPoleSide_sub_primeComb
#print axioms RHClose.PointSampleTransferObstruction.weilForm_four_sampleBump_lt_archPoleSide
#print axioms RHClose.PointSampleTransferObstruction.not_tendsto_Q5_add_archPoleSide

-- 2026-09-06: support overlap improvement and the KM constant-mass obstruction.
#print axioms RHClose.SupportOverlapBound.tailPrimeComb
#print axioms RHClose.SupportOverlapBound.tailPrimeWeight
#print axioms RHClose.SupportOverlapBound.tailPrimeWeight_nonneg
#print axioms RHClose.SupportOverlapBound.two_abs_autocorr_le_mass_of_support
#print axioms RHClose.SupportOverlapBound.two_abs_autocorr_le_mass_of_halfWidth
#print axioms RHClose.SupportOverlapBound.two_abs_tooth_le_mass_mul_weight_of_halfWidth
#print axioms RHClose.SupportOverlapBound.two_abs_tailPrimeComb_le_mass_mul_tailPrimeWeight
#print axioms RHClose.KestenMcKayNormalizationObstruction.scaledKMMass
#print axioms RHClose.KestenMcKayNormalizationObstruction.empiricalConstantMass
#print axioms RHClose.KestenMcKayNormalizationObstruction.empiricalConstantMass_le_one
#print axioms RHClose.KestenMcKayNormalizationObstruction.scaledKMMass_le_one_of_serre
#print axioms RHClose.KestenMcKayNormalizationObstruction.one_le_kmWeight_two
#print axioms RHClose.KestenMcKayNormalizationObstruction.scaledKMMass_two_ge_two
#print axioms RHClose.KestenMcKayNormalizationObstruction.not_serreWeakConvergence_two

-- 2026-09-06: weighted Weil identity and the actual Polya mixed-cutoff limit.
#print axioms RHClose.WeightedJumpIdentity.weightedJump
#print axioms RHClose.WeightedJumpIdentity.weighted_jump_identity
#print axioms RHClose.WeightedJumpIdentity.isWindow_mul_right
#print axioms RHClose.WeightedJumpIdentity.two_mul_crossCorr_sub_autocorr_eq_weightedJump
#print axioms RHClose.WeightedJumpIdentity.sqSubAutocorr_sub_pairSubCrossCorr_eq_half_weightedJump
#print axioms RHClose.WeightedWeilIdentity.weightedLevyTerm
#print axioms RHClose.WeightedWeilIdentity.weightedLevyEnergy
#print axioms RHClose.WeightedWeilIdentity.weightedPrimeEnergy
#print axioms RHClose.WeightedWeilIdentity.combEnergy_mul_sub_bilinear_eq_weightedJump
#print axioms RHClose.WeightedWeilIdentity.integrableOn_bilinear_levyIntegrand
#print axioms RHClose.WeightedWeilIdentity.weightedLevyTerm_eq_sub
#print axioms RHClose.WeightedWeilIdentity.summable_weightedLevyTerm
#print axioms RHClose.WeightedWeilIdentity.weightedLevyEnergy_eq_sub
#print axioms RHClose.WeightedWeilIdentity.weilForm_mul_eq_weighted_with_remainder
#print axioms RHClose.WeightedWeilIdentity.weightedJump_nonneg
#print axioms RHClose.WeightedWeilIdentity.weightedLevyEnergy_nonneg
#print axioms RHClose.WeightedWeilIdentity.weightedPrimeEnergy_nonneg
#print axioms RHClose.MixedMellinControl.summable_divisor_mul_norm_mellinWindow
#print axioms RHClose.MixedMellinControl.abs_zeroBilinear_le_of_uniform_mellin
#print axioms RHClose.MixedWeilBridge.mellinIntegrable_of_isWindow
#print axioms RHClose.MixedWeilBridge.summable_zeroBilinear_term
#print axioms RHClose.MixedWeilBridge.weilFormBilinear_eq_zeroBilinear
#print axioms RHClose.PolyaMixedCutoff.cutoff
#print axioms RHClose.PolyaMixedCutoff.cutoffPhi
#print axioms RHClose.PolyaMixedCutoff.cutoffLevel
#print axioms RHClose.PolyaMixedCutoff.cutoff_eventually_one
#print axioms RHClose.PolyaMixedCutoff.one_lt_cutoffLevel
#print axioms RHClose.PolyaMixedCutoff.cutoffPhi_isWindow
#print axioms RHClose.PolyaMixedCutoff.cutoff_mellin_tendsto_zero
#print axioms RHClose.PolyaMixedCutoff.zeroBilinear_cutoff_tendsto_zero
#print axioms RHClose.PolyaMixedCutoff.weilFormBilinear_cutoff_tendsto_zero

-- 2026-09-06: exact Pólya infinite-energy identity and all-window gap criterion.
#print axioms RHClose.PolyaCutoffMoments.poleMoment_Phi
#print axioms RHClose.PolyaCutoffMoments.poleMoment_cutoffPhi_tendsto
#print axioms RHClose.PolyaCutoffMoments.eventually_cutoff_mul_eq_of_hasCompactSupport
#print axioms RHClose.PolyaCutoffMoments.eventually_cutoffPhi_mul_eq_of_hasCompactSupport
#print axioms RHClose.PolyaCutoffMoments.eventually_cutoffPhi_mul_sq_eq_of_hasCompactSupport
#print axioms RHClose.PolyaWeightedJumpLimit.weightedJump_integrable
#print axioms RHClose.PolyaWeightedJumpLimit.cutoff_mono
#print axioms RHClose.PolyaWeightedJumpLimit.cutoffPhi_nonneg
#print axioms RHClose.PolyaWeightedJumpLimit.cutoffPhi_mono
#print axioms RHClose.PolyaWeightedJumpLimit.weightedJump_cutoff_nonneg
#print axioms RHClose.PolyaWeightedJumpLimit.weightedJump_cutoff_monotone
#print axioms RHClose.PolyaWeightedJumpLimit.weightedJump_cutoff_tendsto
#print axioms RHClose.PolyaWeightedEnergyLimit.cutoffWeightedEnergy
#print axioms RHClose.PolyaWeightedEnergyLimit.polya_mul_isWindow
#print axioms RHClose.PolyaWeightedEnergyLimit.polya_mul_sq_isWindow
#print axioms RHClose.PolyaWeightedEnergyLimit.eventually_cutoffWeightedEnergy_eq
#print axioms RHClose.PolyaWeightedEnergyLimit.cutoffWeightedEnergy_tendsto
#print axioms RHClose.PolyaWeightedEnergyLimit.cutoffWeightedEnergy_nonneg
#print axioms RHClose.PolyaWeightedEnergyLimit.weilForm_polya_mul_lower_bound
#print axioms RHClose.PolyaLevyEnergyLimit.fullWeightedLevyTerm
#print axioms RHClose.PolyaLevyEnergyLimit.fullWeightedLevyEnergy
#print axioms RHClose.PolyaLevyEnergyLimit.cutoff_weightedLevyIntegrand_integrableOn
#print axioms RHClose.PolyaLevyEnergyLimit.fullWeightedLevyIntegrand_integrableOn
#print axioms RHClose.PolyaLevyEnergyLimit.weightedLevyTerm_cutoff_tendsto
#print axioms RHClose.PolyaLevyEnergyLimit.summable_fullWeightedLevyTerm
#print axioms RHClose.PolyaLevyEnergyLimit.weightedLevyEnergy_cutoff_tendsto
#print axioms RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeTerm
#print axioms RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergy
#print axioms RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeTerm_nonneg
#print axioms RHClose.PolyaPrimeEnergyLimit.natCast_le_cutoffLevel
#print axioms RHClose.PolyaPrimeEnergyLimit.summable_fullWeightedPrimeTerm
#print axioms RHClose.PolyaPrimeEnergyLimit.weightedPrimeEnergy_cutoff_tendsto
#print axioms RHClose.PolyaWeightedIdentity.polyaWeightedEnergy
#print axioms RHClose.PolyaWeightedIdentity.polyaVarianceCorrection
#print axioms RHClose.PolyaWeightedIdentity.cutoffWeightedEnergy_tendsto_full
#print axioms RHClose.PolyaWeightedIdentity.weilForm_eq_polyaWeightedEnergy_sub_correction
#print axioms RHClose.PolyaWeightedIdentity.polyaWeightedEnergy_nonneg
#print axioms RHClose.PolyaWeightedIdentity.weilForm_polya_mul_nonneg_iff_gap
#print axioms RHClose.PolyaWeightedIdentity.polya_pos_everywhere
#print axioms RHClose.PolyaWeightedIdentity.polya_quotient_isWindow
#print axioms RHClose.PolyaWeightedIdentity.polya_mul_quotient
#print axioms RHClose.PolyaWeightedIdentity.PolyaGap
#print axioms RHClose.PolyaWeightedIdentity.polyaGap_iff_rh

-- Pólya probability, normal contraction, and pointwise obstruction (2026-09-06).
#print axioms RHClose.PolyaProbability.polyaDensity
#print axioms RHClose.PolyaProbability.polyaMeasure
#print axioms RHClose.PolyaProbability.polyaDensity_nonneg
#print axioms RHClose.PolyaProbability.polyaDensity_continuous
#print axioms RHClose.PolyaProbability.polyaDensity_integrable
#print axioms RHClose.PolyaProbability.integral_polyaDensity
#print axioms RHClose.PolyaProbability.polyaMeasure_univ
#print axioms RHClose.PolyaProbability.polyaMeasure_isProbabilityMeasure
#print axioms RHClose.PolyaProbability.integral_polyaMeasure_eq_four_poleMoment
#print axioms RHClose.PolyaProbability.window_memLp_polyaMeasure
#print axioms RHClose.PolyaProbability.window_integrable_polyaMeasure
#print axioms RHClose.PolyaProbability.variance_eq_polyaVarianceCorrection
#print axioms RHClose.PolyaContraction.normalContraction_continuous
#print axioms RHClose.PolyaContraction.normalContraction_hasCompactSupport
#print axioms RHClose.PolyaContraction.normalContraction_sq_sub_le
#print axioms RHClose.PolyaContraction.weightedJump_stronglyMeasurable
#print axioms RHClose.PolyaContraction.weightedJump_normalContraction_integrable
#print axioms RHClose.PolyaContraction.weightedJump_normalContraction_le
#print axioms RHClose.PolyaContraction.fullWeightedLevyIntegrand_normalContraction_integrableOn
#print axioms RHClose.PolyaContraction.fullWeightedLevyTerm_normalContraction_le
#print axioms RHClose.PolyaContraction.summable_fullWeightedLevyTerm_normalContraction
#print axioms RHClose.PolyaContraction.fullWeightedPrimeTerm_normalContraction_le
#print axioms RHClose.PolyaContraction.summable_fullWeightedPrimeTerm_normalContraction
#print axioms RHClose.PolyaContraction.fullWeightedLevyEnergy_normalContraction_le
#print axioms RHClose.PolyaContraction.fullWeightedPrimeEnergy_normalContraction_le
#print axioms RHClose.PolyaContraction.polyaWeightedEnergy_normalContraction_le
#print axioms RHClose.PolyaKernelComparisonObstruction.candidateKernel
#print axioms RHClose.PolyaKernelComparisonObstruction.foldedCandidate
#print axioms RHClose.PolyaKernelComparisonObstruction.logTwo_pos
#print axioms RHClose.PolyaKernelComparisonObstruction.candidateKernel_two_logTwo
#print axioms RHClose.PolyaKernelComparisonObstruction.candidateKernel_six_logTwo
#print axioms RHClose.PolyaKernelComparisonObstruction.cosh_logTwo
#print axioms RHClose.PolyaKernelComparisonObstruction.cosh_two_logTwo
#print axioms RHClose.PolyaKernelComparisonObstruction.foldedCandidate_interior_value
#print axioms RHClose.PolyaKernelComparisonObstruction.productKernel_interior_value
#print axioms RHClose.PolyaKernelComparisonObstruction.not_folded_pointwise_domination

-- Prime tails: isolated 26-declaration audit; no full Gate build.
#print axioms RHClose.PolyaPrimeNumberTheorem.psi_div_self_tendsto_one
#print axioms RHClose.PolyaPrimeNumberTheorem.psi_sub_id_isBigO
#print axioms RHClose.PolyaContinuousPrimeTail.continuousPrimeNumerator
#print axioms RHClose.PolyaContinuousPrimeTail.Qcont
#print axioms RHClose.PolyaContinuousPrimeTail.continuousPrimeIntegrand_integrableOn
#print axioms RHClose.PolyaContinuousPrimeTail.continuousPrimeNumerator_eq
#print axioms RHClose.PolyaContinuousPrimeTail.Qcont_tendsto
#print axioms RHClose.PolyaPrimeEscape.primeEscapeRate
#print axioms RHClose.PolyaPrimeEscape.finitePrimeEscapeRate
#print axioms RHClose.PolyaPrimeEscape.polyaEnvelope_tendsto_zero
#print axioms RHClose.PolyaPrimeEscape.phi_tendsto_zero_atTop
#print axioms RHClose.PolyaPrimeEscape.four_mul_cosh_half_tendsto_atTop
#print axioms RHClose.PolyaPrimeEscape.primeEscapeRate_nonneg
#print axioms RHClose.PolyaPrimeEscape.primeEscapeRate_tendsto_zero
#print axioms RHClose.PolyaPrimeEscape.finitePrimeEscapeRate_nonneg
#print axioms RHClose.PolyaPrimeEscape.finitePrimeEscapeRate_tendsto_zero
#print axioms RHClose.PolyaPrimeBlocks.primeBlockMass
#print axioms RHClose.PolyaPrimeBlocks.normalizedPrimeBlockMass
#print axioms RHClose.PolyaPrimeBlocks.primeBlockMass_nonneg
#print axioms RHClose.PolyaPrimeBlocks.primeBlockMass_eq_psi_sub
#print axioms RHClose.PolyaPrimeBlocks.normalizedPrimeBlockMass_tendsto
#print axioms RHClose.PolyaPrimeBlocks.primeBlockMass_eventually_lower
#print axioms RHClose.PolyaPrimeAbel.primeAbelDiscrepancy
#print axioms RHClose.PolyaPrimeAbel.primeAbelDiscrepancy_eq
#print axioms RHClose.PolyaPrimeAbelBound.primeAbelDiscrepancy_le_of_psi_bound
#print axioms RHClose.PolyaPrimeAbelBound.exists_uniform_primeAbelDiscrepancy_bound

-- Compact moving prime weights: selected combined audit, no full Gate build.
#print axioms RHClose.PolyaMovingWeight.movingWeight
#print axioms RHClose.PolyaMovingWeight.movingWeight_of_pos
#print axioms RHClose.PolyaMovingWeight.movingWeight_of_nonpos
#print axioms RHClose.PolyaMovingWeight.movingWeight_eq_zero_of_lt_lower
#print axioms RHClose.PolyaMovingWeight.movingWeight_eq_zero_of_upper_lt
#print axioms RHClose.PolyaMovingWeight.movingWeight_support_subset
#print axioms RHClose.PolyaMovingWeight.movingWeight_lower_endpoint
#print axioms RHClose.PolyaMovingWeight.movingWeight_upper_endpoint
#print axioms RHClose.PolyaMovingWeight.hasDerivAt_movingWeight_of_pos
#print axioms RHClose.PolyaMovingWeight.deriv_movingWeight_of_pos
#print axioms RHClose.PolyaMovingWeight.movingWeight_contDiff_one
#print axioms RHClose.PolyaMovingWeight.movingWeight_hasCompactSupport
#print axioms RHClose.PolyaMovingIntegral.movingLogIntegral_eq
#print axioms RHClose.PolyaMovingIntegral.movingPoleIntegral_eq
#print axioms RHClose.PolyaMovingIntegral.movingDerivativeWeightIntegral_eq
#print axioms RHClose.PolyaMovingPrime.movingPrimeSum
#print axioms RHClose.PolyaMovingPrime.compactPoleMoment
#print axioms RHClose.PolyaMovingPrime.compactDerivativeMoment
#print axioms RHClose.PolyaMovingPrime.exists_movingPrimeSum_error_bound
#print axioms RHClose.PolyaMovingPrime.movingPrimeSum_tendsto
#print axioms RHClose.PolyaMovingRate.movingPrimeRate
#print axioms RHClose.PolyaMovingRate.profile_add_log_eq_zero
#print axioms RHClose.PolyaMovingRate.movingPrimeRate_eq_movingPrimeSum
#print axioms RHClose.PolyaMovingRate.movingPrimeRate_tendsto

-- 2026-09-22: the Casimir hinge, one Casimir at every place. Route 3's Sturm operator is
-- PolyaCasimir's Liouville gauge; the Brandt eigenvalue is the archimedean eigenfunction at log q;
-- the gap measure's transform is de Bruijn's (7.4); the archimedean kernel is a Casimir resolvent
-- sum over the trivial zeros, with the photon pole at C = 0.
#print axioms RHClose.CasimirHinge.creA_annA_cosh
#print axioms RHClose.CasimirHinge.creA_annA_cosh_casimir
#print axioms RHClose.CasimirHinge.ihara_eq_casimir_eigenfunction
#print axioms RHClose.CasimirHinge.photon_is_ground_state
#print axioms RHClose.CasimirHinge.sturmOp_eq_gauge_casimir
#print axioms RHClose.CasimirHinge.integral_exp_sq_deriv_eq
#print axioms RHClose.CasimirHinge.integral_self_sturm_le_neg_quarter
#print axioms RHClose.CasimirHinge.H_zero_eq_quarter_Xi_line
#print axioms RHClose.CasimirHinge.cosTransform_polyaDensity
#print axioms RHClose.CasimirHinge.cosTransform_polyaDensity_zero_im
#print axioms RHClose.CasimirHinge.termK_eq_casimir
#print axioms RHClose.CasimirHinge.termK_eq_resolvent
#print axioms RHClose.CasimirHinge.archKernel_eq_archCasimir
#print axioms RHClose.CasimirHinge.archCasimir_mono
#print axioms RHClose.CasimirHinge.archCasimir_floor
#print axioms RHClose.CasimirHinge.archKernel_zero_le_archCasimir
#print axioms RHClose.CasimirHinge.archCasimir_term_zero
#print axioms RHClose.CasimirHinge.levy_mass_casimir

-- 2026-09-23: the July transport hypothesis in Casimir form. B = (A² + 1)/4: the Berry–Keating
-- operator squared plus a quarter; symmetric, bounded below by ¼ by construction; RH from it.
#print axioms RHClose.CasimirTransport.casimir_eq_bbm_sq
#print axioms RHClose.CasimirTransport.isSymmetric_casimirOf
#print axioms RHClose.CasimirTransport.hasEigenvalue_casimirOf
#print axioms RHClose.CasimirTransport.re_inner_casimirOf_eq
#print axioms RHClose.CasimirTransport.re_inner_casimirOf_ge
#print axioms RHClose.CasimirTransport.casimir_eigenvalue_ge_quarter
#print axioms RHClose.CasimirTransport.casimirTransport_of_transport
#print axioms RHClose.CasimirTransport.rh_of_casimirTransport
#print axioms RHClose.CasimirTransport.rh_of_transport_via_casimir

-- 2026-09-23: one Casimir at every place. ξ = −½·casimir·Λ; the Ward photon eigenvalue is the
-- Ihara value at Casimir 0; the pole moment is the overlap with the ground state cosh(w/2);
-- Ramanujan |λ| ≤ 2√q ⟺ tempered Ihara parameter with Casimir ≥ ¼; the photon sits off the circle.
#print axioms RHClose.CasimirPlaces.xi_eq_neg_half_casimir_mul
#print axioms RHClose.CasimirPlaces.sigma_one_prime_eq_iharaEig
#print axioms RHClose.CasimirPlaces.ward_prime_eq_ihara_photon
#print axioms RHClose.CasimirPlaces.poleMoment_eq_ground_overlap
#print axioms RHClose.CasimirPlaces.pole_term_eq_ground_overlap_sq
#print axioms RHClose.CasimirPlaces.iharaEigC_tempered
#print axioms RHClose.CasimirPlaces.iharaEigC_photon
#print axioms RHClose.CasimirPlaces.ramanujan_iff_casimir_floor
#print axioms RHClose.CasimirPlaces.photon_off_circle

-- 2026-09-23: route 3's heat flow in Casimir coordinates. A strip's level is casimir(½+Δ) = ¼ − Δ²;
-- heat time t raises it by 2t (de Bruijn's Theorem 13); the photon strip sits at 0, the floor ¼ is width 0,
-- and one photon step t = (¼ − 0)/2 = 1/8 reaches the floor.
#print axioms RHClose.CasimirHeat.stripCasimir_eq
#print axioms RHClose.CasimirHeat.stripCasimir_half
#print axioms RHClose.CasimirHeat.stripCasimir_eq_quarter_iff
#print axioms RHClose.CasimirHeat.deBruijn_strip_casimir
#print axioms RHClose.CasimirHeat.heat_time_to_floor
#print axioms RHClose.CasimirHeat.realRootedApprox_of_heat_to_floor
#print axioms RHClose.CasimirHeat.photon_step_to_floor

-- 2026-09-23: the ¼ Casimir floor in the RH hub. CasimirFloor ↔ RH ↔ PolyaGap ↔ SharpGap ↔
-- ground energy ≥ 0 ↔ Λ' ≤ 0 ↔ LambdaDN Φ ≤ 0 ↔ ArchDominatesComb; a floor-level strip at t = 0 and the
-- Casimir transport each give it.
#print axioms RHClose.CasimirHub.casimirFloor_iff_rh
#print axioms RHClose.CasimirHub.casimirFloor_iff_polyaGap
#print axioms RHClose.CasimirHub.casimirFloor_iff_sharpGap
#print axioms RHClose.CasimirHub.casimirFloor_iff_groundEnergy
#print axioms RHClose.CasimirHub.casimirFloor_iff_lambda'
#print axioms RHClose.CasimirHub.casimirFloor_iff_lambdaDN
#print axioms RHClose.CasimirHub.casimirFloor_iff_archDominance
#print axioms RHClose.CasimirHub.casimirFloor_of_strip_at_floor
#print axioms RHClose.CasimirHub.casimirFloor_of_casimirTransport
