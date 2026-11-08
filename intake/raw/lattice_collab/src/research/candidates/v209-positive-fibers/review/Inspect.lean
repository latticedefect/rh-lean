import PositiveFiber

set_option pp.proofs false

#print DesertOctavian.V209.plane
#print DesertOctavian.V209.blockNorm
#print DesertOctavian.V209.inPlane
#print DesertOctavian.V209.samePlane
#print DesertOctavian.V209.featureTransport
#print DesertOctavian.V209.entry_cm2_0_1
#print DesertOctavian.V209.entry_cm3_0_2
#print DesertOctavian.V209.entry_cm6_0_3
#print DesertOctavian.V209.recover_cross_0_1
#print DesertOctavian.V209.recover_cross_0_2
#print DesertOctavian.V209.recover_cross_0_3
#print DesertOctavian.V209.recover_cross_0_4
#print DesertOctavian.V209.recover_cross_0_5
#print DesertOctavian.V209.recover_cross_0_6
#print DesertOctavian.V209.recover_cross_1_2
#print DesertOctavian.V209.recover_cross_1_3
#print DesertOctavian.V209.recover_cross_1_4
#print DesertOctavian.V209.recover_cross_1_6
#print DesertOctavian.V209.recover_cross_1_7
#print DesertOctavian.V209.recover_cross_2_3
#print DesertOctavian.V209.recover_cross_2_5
#print DesertOctavian.V209.recover_cross_2_6
#print DesertOctavian.V209.recover_cross_2_7
#print DesertOctavian.V209.recover_cross_3_4
#print DesertOctavian.V209.recover_cross_3_5
#print DesertOctavian.V209.recover_cross_3_7
#print DesertOctavian.V209.recover_cross_4_5
#print DesertOctavian.V209.recover_cross_4_6
#print DesertOctavian.V209.recover_cross_4_7
#print DesertOctavian.V209.recover_cross_5_6
#print DesertOctavian.V209.recover_cross_5_7
#print DesertOctavian.V209.recover_cross_6_7
#print DesertOctavian.V209.recover_block_0
#print DesertOctavian.V209.recover_block_1
#print DesertOctavian.V209.recover_block_2
#print DesertOctavian.V209.recover_block_3
#print DesertOctavian.V209.positive_features
#print DesertOctavian.V209.blockNorm_zero_iff
#print DesertOctavian.V209.blockNorm_scale_on
#print DesertOctavian.V209.featureTransport_inPlane
#print DesertOctavian.V209.feature_fiber
#print DesertOctavian.V209.inPlane_cm2
#print DesertOctavian.V209.inPlane_cm3
#print DesertOctavian.V209.inPlane_cm6
#print DesertOctavian.V209.samePlane_positive_transport
#print DesertOctavian.V209.proportional_positive_transport
#print DesertOctavian.V209.actual_all_positive_fiber_iff
#print DesertOctavian.V209.proportional_norm_ratio
#print DesertOctavian.V205.entry_transport
#print DesertOctavian.V205.star_coord_0
#print DesertOctavian.V205.star_coord_1
#print DesertOctavian.V205.star_coord_2
#print DesertOctavian.V205.star_coord_3
#print DesertOctavian.V205.star_coord_4
#print DesertOctavian.V205.star_coord_5
#print DesertOctavian.V205.star_coord_6
#print DesertOctavian.V205.star_coord_7
#print DesertOctavian.V205.entry_cm2_0_0
#print DesertOctavian.V205.entry_cm2_0_2
#print DesertOctavian.V205.entry_cm2_0_3
#print DesertOctavian.V205.entry_cm2_0_4
#print DesertOctavian.V205.entry_cm2_0_5
#print DesertOctavian.V205.entry_cm2_0_6
#print DesertOctavian.V205.entry_cm2_0_7
#print DesertOctavian.V205.entry_cm2_2_2
#print DesertOctavian.V205.entry_cm2_2_4
#print DesertOctavian.V205.entry_cm2_2_5
#print DesertOctavian.V205.entry_cm2_2_6
#print DesertOctavian.V205.entry_cm2_2_7
#print DesertOctavian.V205.entry_cm2_4_4
#print DesertOctavian.V205.entry_cm2_4_6
#print DesertOctavian.V205.entry_cm2_4_7
#print DesertOctavian.V205.entry_cm2_6_6
#print DesertOctavian.V205.entry_cm3_0_0
#print DesertOctavian.V205.entry_cm3_0_1
#print DesertOctavian.V205.entry_cm3_0_4
#print DesertOctavian.V205.entry_cm3_0_5
#print DesertOctavian.V205.entry_cm3_0_6
#print DesertOctavian.V205.entry_cm3_0_7
#print DesertOctavian.V205.entry_cm3_4_4
#print DesertOctavian.V205.entry_cm3_4_5
#print DesertOctavian.star_add_right
#print DesertOctavian.star_smul_left
#print DesertOctavian.normSq_smul
#print DesertOctavian.cm2_smul
#print DesertOctavian.cm3_smul
#print DesertOctavian.cm6_smul
#print DesertOctavian.normSq_eq_zero_iff
#print DesertOctavian.normSq_nonneg
#print DesertOctavian.star_int_eq
#print DesertOctavian.normSq_int_eq
#print DesertOctavian.VecR
#print DesertOctavian.normSq
#print DesertOctavian.star
#print DesertOctavian.cm2
#print DesertOctavian.cm3
#print DesertOctavian.cm6
#print DesertOctavian.V205.coord
#print DesertOctavian.V205.cmEntry
#print DesertOctavian.V205.linkedTransport

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`FeatureDefs, `PositiveRecovery, `FeatureFiber, `PositiveFiber] then
        Lean.logInfo m!"V209_REVIEW_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V209_REVIEW_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

#print axioms DesertOctavian.V205.entry_transport
#print axioms DesertOctavian.V205.star_coord_0
#print axioms DesertOctavian.V205.star_coord_1
#print axioms DesertOctavian.V205.star_coord_2
#print axioms DesertOctavian.V205.star_coord_3
#print axioms DesertOctavian.V205.star_coord_4
#print axioms DesertOctavian.V205.star_coord_5
#print axioms DesertOctavian.V205.star_coord_6
#print axioms DesertOctavian.V205.star_coord_7
#print axioms DesertOctavian.V205.entry_cm2_0_0
#print axioms DesertOctavian.V205.entry_cm2_0_2
#print axioms DesertOctavian.V205.entry_cm2_0_3
#print axioms DesertOctavian.V205.entry_cm2_0_4
#print axioms DesertOctavian.V205.entry_cm2_0_5
#print axioms DesertOctavian.V205.entry_cm2_0_6
#print axioms DesertOctavian.V205.entry_cm2_0_7
#print axioms DesertOctavian.V205.entry_cm2_2_2
#print axioms DesertOctavian.V205.entry_cm2_2_4
#print axioms DesertOctavian.V205.entry_cm2_2_5
#print axioms DesertOctavian.V205.entry_cm2_2_6
#print axioms DesertOctavian.V205.entry_cm2_2_7
#print axioms DesertOctavian.V205.entry_cm2_4_4
#print axioms DesertOctavian.V205.entry_cm2_4_6
#print axioms DesertOctavian.V205.entry_cm2_4_7
#print axioms DesertOctavian.V205.entry_cm2_6_6
#print axioms DesertOctavian.V205.entry_cm3_0_0
#print axioms DesertOctavian.V205.entry_cm3_0_1
#print axioms DesertOctavian.V205.entry_cm3_0_4
#print axioms DesertOctavian.V205.entry_cm3_0_5
#print axioms DesertOctavian.V205.entry_cm3_0_6
#print axioms DesertOctavian.V205.entry_cm3_0_7
#print axioms DesertOctavian.V205.entry_cm3_4_4
#print axioms DesertOctavian.V205.entry_cm3_4_5
#print axioms DesertOctavian.star_add_right
#print axioms DesertOctavian.star_smul_left
#print axioms DesertOctavian.normSq_smul
#print axioms DesertOctavian.cm2_smul
#print axioms DesertOctavian.cm3_smul
#print axioms DesertOctavian.cm6_smul
#print axioms DesertOctavian.normSq_eq_zero_iff
#print axioms DesertOctavian.normSq_nonneg
#print axioms DesertOctavian.star_int_eq
#print axioms DesertOctavian.normSq_int_eq
#print axioms DesertOctavian.VecR
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.star
#print axioms DesertOctavian.cm2
#print axioms DesertOctavian.cm3
#print axioms DesertOctavian.cm6
#print axioms DesertOctavian.V205.coord
#print axioms DesertOctavian.V205.cmEntry
#print axioms DesertOctavian.V205.linkedTransport
