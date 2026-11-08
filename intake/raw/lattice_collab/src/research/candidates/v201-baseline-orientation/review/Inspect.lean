import OriginalBaseline

-- Independent compiled types and normalization definitions; proof limits unchanged.
set_option pp.proofs false

#print DesertOctavian.V201.squareNat

#print DesertOctavian.V201.squareNat_cast

#print DesertOctavian.V201.squareBudget

#print DesertOctavian.V201.squareBudget_cast

#print DesertOctavian.V201.headList

#print DesertOctavian.V201.mem_headList

#print DesertOctavian.V201.squareList

#print DesertOctavian.V201.mem_squareList

#print DesertOctavian.V201.nodup_headList

#print DesertOctavian.V201.nodup_squareList

#print DesertOctavian.V201.decidableFrameAdmissible

#print DesertOctavian.V201.frameList

#print DesertOctavian.V201.frameAdmissible_parity

#print DesertOctavian.V201.mem_frameList

#print DesertOctavian.V201.nodup_frameList

#print DesertOctavian.V201.frameFinset

#print DesertOctavian.V201.mem_frameFinset

#print DesertOctavian.V201.frameFinsetEquiv

#print DesertOctavian.V201.shell_card_eq_frameList_length

#print DesertOctavian.V201.shellCard_eq_frameList_length

#print DesertOctavian.V201.shell_sum_eq_frameFinset_sum

#print DesertOctavian.V201.frameAdmissible_iff_sum_four

#print DesertOctavian.V201.residueCount

#print DesertOctavian.V201.residueCount_eq_filter_length

#print DesertOctavian.V201.filter_admissible_squareList

#print DesertOctavian.V201.frameList_length_eq_residueCount

#print DesertOctavian.V201.shell_indicator_sum_eq_filter_length

#print DesertOctavian.V201.shell_indicator_real_sum_eq_filter_length

#print DesertOctavian.V201.frameList_two_length

#print DesertOctavian.V201.frameList_three_length

#print DesertOctavian.V201.shell_card_two

#print DesertOctavian.V201.shell_card_three

#print DesertOctavian.V201.shellCard_two

#print DesertOctavian.V201.shellCard_three

#print DesertOctavian.V201.outerMultiplier

#print DesertOctavian.V201.unitTest

#print DesertOctavian.V201.castQ_injective

#print DesertOctavian.V201.fieldGalois_fieldOne

#print DesertOctavian.V201.profile_fieldUnit

#print DesertOctavian.V201.unitTest_iff_modulus

#print DesertOctavian.V201.rawMultiplier

#print DesertOctavian.V201.rawUnitTest

#print DesertOctavian.V201.rawMultiplier_eq

#print DesertOctavian.V201.rawMultiplier_smul

#print DesertOctavian.V201.rawMultiplier_map

#print DesertOctavian.V201.cm2_map

#print DesertOctavian.V201.cm3_map

#print DesertOctavian.V201.cm6_map

#print DesertOctavian.V201.rawUnitTest_map_iff

#print DesertOctavian.V201.rawUnitTest_smul_iff

#print DesertOctavian.V201.unitTest_iff_rawUnitTest

#print DesertOctavian.V201.rawUnitTest_physicalQ_iff

#print DesertOctavian.V201.preservingProfile_unitTest

#print DesertOctavian.V201.preservingProfile_fieldUnit

#print DesertOctavian.V201.preservingProfile_rawUnitTest

#print DesertOctavian.V201.frameRaw

#print DesertOctavian.V201.frameRaw_integerFrame

#print DesertOctavian.V201.frameRaw_eq_latticeVec

#print DesertOctavian.V201.frameRaw_shellFrame

#print DesertOctavian.V201.rawMultiplierFast

#print DesertOctavian.V201.transverseFrame

#print DesertOctavian.V201.scalarFrame

#print DesertOctavian.V201.scalarFrame_iff

#print DesertOctavian.V201.transverseCount

#print DesertOctavian.V201.scalarCount

#print DesertOctavian.V201.frame_indicator_count

#print DesertOctavian.V201.countWhere

#print DesertOctavian.V201.countWhere_eq

#print DesertOctavian.V201.frameEval

#print DesertOctavian.V201.frameEval_eq

#print DesertOctavian.V201.transverseCount_eval

#print DesertOctavian.V201.scalarCount_eval

#print DesertOctavian.V201.outer_transverse

#print DesertOctavian.V201.normalizedOuter_transverse

#print DesertOctavian.V201.preservingProfile_of_transverse

#print DesertOctavian.V201.preservingCount

#print DesertOctavian.V201.preservingCount_cast

#print DesertOctavian.V201.transverseCount_le_preservingCount

#print DesertOctavian.V201.preservingCount_le_scalarCount

#print DesertOctavian.V201.c_id_le_count_bound

#print DesertOctavian.V201.transverseCount_two

#print DesertOctavian.V201.scalarCount_three

#print DesertOctavian.V201.actual_c_id_le_neg_five_div_168

#print DesertOctavian.V201.actual_c_id_neg

#print DesertOctavian.V201.instDecidableUnitTest

#print DesertOctavian.V201.instDecidableRawUnitTestOfDecidableEq

#print DesertOctavian.V201.instDecidableTransverseFrame

#print DesertOctavian.V201.instDecidableScalarFrame

#check DesertOctavian.V171.frameAdmissible_iff_exists
#print axioms DesertOctavian.V171.frameAdmissible_iff_exists

#check DesertOctavian.V171.integerFrame_frameInverse
#print axioms DesertOctavian.V171.integerFrame_frameInverse

#check DesertOctavian.V171.frameInverse_integerFrame
#print axioms DesertOctavian.V171.frameInverse_integerFrame

#check DesertOctavian.integerFrame_mod_two
#print axioms DesertOctavian.integerFrame_mod_two

#check DesertOctavian.integerFrame_sum_sq
#print axioms DesertOctavian.integerFrame_sum_sq

#check DesertOctavian.latticeVec_mem_shell_iff
#print axioms DesertOctavian.latticeVec_mem_shell_iff

#check DesertOctavian.mem_shell
#print axioms DesertOctavian.mem_shell

#check DesertOctavian.physicalVec_norm_pos
#print axioms DesertOctavian.physicalVec_norm_pos

#check DesertOctavian.V162.preservingProfile_iff_pb
#print axioms DesertOctavian.V162.preservingProfile_iff_pb

#check DesertOctavian.V162.preservingProfile_iff_rational_pb
#print axioms DesertOctavian.V162.preservingProfile_iff_rational_pb

#check DesertOctavian.V162.physicalQ_norm_pos
#print axioms DesertOctavian.V162.physicalQ_norm_pos

#check DesertOctavian.V162.castQ_physicalQ
#print axioms DesertOctavian.V162.castQ_physicalQ

#check DesertOctavian.V150.rational_linear_profile_representation
#print axioms DesertOctavian.V150.rational_linear_profile_representation

#check DesertOctavian.V151.normalizedOuterLinear_norm
#print axioms DesertOctavian.V151.normalizedOuterLinear_norm

#check DesertOctavian.V151.normalizedOuterLinear_castQ
#print axioms DesertOctavian.V151.normalizedOuterLinear_castQ

#check DesertOctavian.V151.normalizedOuterLinear_apply
#print axioms DesertOctavian.V151.normalizedOuterLinear_apply

#check DesertOctavian.V154.fieldUnit_iff_modulus
#print axioms DesertOctavian.V154.fieldUnit_iff_modulus

#check DesertOctavian.unitI_intertwines
#print axioms DesertOctavian.unitI_intertwines

#check DesertOctavian.star_octConj_right
#print axioms DesertOctavian.star_octConj_right

#check DesertOctavian.unitI_fieldNorm
#print axioms DesertOctavian.unitI_fieldNorm

#check DesertOctavian.fieldNormPoly_neg
#print axioms DesertOctavian.fieldNormPoly_neg

#check DesertOctavian.V149.real_profile_modulus_match
#print axioms DesertOctavian.V149.real_profile_modulus_match

#check DesertOctavian.V150.rational_matched_place_representation
#print axioms DesertOctavian.V150.rational_matched_place_representation

#check DesertOctavian.V162.outerMap_physical
#print axioms DesertOctavian.V162.outerMap_physical

#check DesertOctavian.V162.linearProfile_iff_sphere
#print axioms DesertOctavian.V162.linearProfile_iff_sphere

#print DesertOctavian.ShellIndex
#print axioms DesertOctavian.ShellIndex

#print DesertOctavian.shell
#print axioms DesertOctavian.shell

#print DesertOctavian.latticeVec
#print axioms DesertOctavian.latticeVec

#print DesertOctavian.latticeN
#print axioms DesertOctavian.latticeN

#print DesertOctavian.integerFrame
#print axioms DesertOctavian.integerFrame

#print DesertOctavian.frameAxisCoeff
#print axioms DesertOctavian.frameAxisCoeff

#print DesertOctavian.V171.FrameAdmissible
#print axioms DesertOctavian.V171.FrameAdmissible

#print DesertOctavian.V171.frameInverse
#print axioms DesertOctavian.V171.frameInverse

#print DesertOctavian.V171.FrameShell
#print axioms DesertOctavian.V171.FrameShell

#print DesertOctavian.V171.shellFrameEquiv
#print axioms DesertOctavian.V171.shellFrameEquiv

#print DesertOctavian.V171.coefficientShellEquiv
#print axioms DesertOctavian.V171.coefficientShellEquiv

#print DesertOctavian.V171.coefficientFrameEquiv
#print axioms DesertOctavian.V171.coefficientFrameEquiv

#print DesertOctavian.V159.c_id
#print axioms DesertOctavian.V159.c_id

#print DesertOctavian.V159.preservingProfile
#print axioms DesertOctavian.V159.preservingProfile

#print DesertOctavian.V158.shellCard
#print axioms DesertOctavian.V158.shellCard

#print DesertOctavian.V158.outerMap
#print axioms DesertOctavian.V158.outerMap

#print DesertOctavian.V158.shellMap
#print axioms DesertOctavian.V158.shellMap

#print DesertOctavian.physicalVec
#print axioms DesertOctavian.physicalVec

#print DesertOctavian.V162.physicalQ
#print axioms DesertOctavian.V162.physicalQ

#print DesertOctavian.V151.normalizedOuterLinear
#print axioms DesertOctavian.V151.normalizedOuterLinear

#print DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.outer

#print DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.FieldUnit

#print DesertOctavian.V150.fieldOneQ
#print axioms DesertOctavian.V150.fieldOneQ

#print DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.fieldNormPoly

#print DesertOctavian.unitI
#print axioms DesertOctavian.unitI

#print DesertOctavian.unitJ
#print axioms DesertOctavian.unitJ

run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`ShellEnumeration, `FiniteProfile, `FrameTests, `CountEvaluation, `BaselineBounds, `BaselineComparison, `TransverseCertificate, `ScalarCertificate, `OriginalBaseline] then
        Lean.logInfo m!"V201_REVIEW_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V201_REVIEW_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"
