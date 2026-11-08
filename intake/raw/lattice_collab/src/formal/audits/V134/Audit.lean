import Collision
import Detection

-- Every authored public declaration.
#print axioms DesertOctavian.V134.h
#print axioms DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V134.circle
#print axioms DesertOctavian.V134.leftFactor
#print axioms DesertOctavian.V134.rightFactor
#print axioms DesertOctavian.V134.imbalance
#print axioms DesertOctavian.V134.circle_outer_decomposition
#print axioms DesertOctavian.V134.balanced_circle_outer
#print axioms DesertOctavian.V134.normSq_quaternion
#print axioms DesertOctavian.V134.normSq_leftFactor
#print axioms DesertOctavian.V134.normSq_rightFactor
#print axioms DesertOctavian.V134.factor_orthogonal
#print axioms DesertOctavian.V134.octConj_combination
#print axioms DesertOctavian.V134.circle_norm
#print axioms DesertOctavian.V134.outer_norm
#print axioms DesertOctavian.V134.circleLinear
#print axioms DesertOctavian.V134.normalizedOuter
#print axioms DesertOctavian.V134.normalizedOuter_apply
#print axioms DesertOctavian.V134.normalizedOuter_norm
#print axioms DesertOctavian.V134.balanced_positive
#print axioms DesertOctavian.V134.balanced_gram_positive
#print axioms DesertOctavian.V134.normalizedOuter_balanced
#print axioms DesertOctavian.V134.normalized_representation_iff
#print axioms DesertOctavian.V134.represented_input_iff_plane
#print axioms DesertOctavian.V134.normalized_representation_output
#print axioms DesertOctavian.V134.represented_pair_iff
#print axioms DesertOctavian.V134.represented_output_norm
#print axioms DesertOctavian.V134.circle_cm2
#print axioms DesertOctavian.V134.circle_cm3
#print axioms DesertOctavian.V134.circle_cm6
#print axioms DesertOctavian.V134.circle_fieldNormPoly
#print axioms DesertOctavian.V134.h_twice
#print axioms DesertOctavian.V134.outer_smul
#print axioms DesertOctavian.V134.outer_square
#print axioms DesertOctavian.V134.normalizedActualOuter
#print axioms DesertOctavian.V134.normalized_twist_composition
#print axioms DesertOctavian.V134.normalized_twist_profile
#print axioms DesertOctavian.V134.represented_plane_profile
#print axioms DesertOctavian.V134.anti
#print axioms DesertOctavian.V134.radialImbalance
#print axioms DesertOctavian.V134.Balanced
#print axioms DesertOctavian.V134.ScalarAnti
#print axioms DesertOctavian.V134.anti_zero_of_balanced
#print axioms DesertOctavian.V134.scalarAnti_of_balanced
#print axioms DesertOctavian.V134.balanced_of_scalarAnti
#print axioms DesertOctavian.V134.scalarAnti_iff_balanced

-- Every private finite calculation and assembly helper.
-- Lean's #print axioms uses this same collector. Numeric name components
-- require Name.num; reject any missing constant before collecting axioms.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.Shared 0) `DesertOctavian.V134.decomposition_0,
    Lean.Name.append (Lean.Name.num `_private.Shared 0) `DesertOctavian.V134.decomposition_1,
    Lean.Name.append (Lean.Name.num `_private.Shared 0) `DesertOctavian.V134.decomposition_2,
    Lean.Name.append (Lean.Name.num `_private.Shared 0) `DesertOctavian.V134.decomposition_3,
    Lean.Name.append (Lean.Name.num `_private.Shared 0) `DesertOctavian.V134.decomposition_4,
    Lean.Name.append (Lean.Name.num `_private.Shared 0) `DesertOctavian.V134.decomposition_5,
    Lean.Name.append (Lean.Name.num `_private.Shared 0) `DesertOctavian.V134.decomposition_6,
    Lean.Name.append (Lean.Name.num `_private.Shared 0) `DesertOctavian.V134.decomposition_7,
    Lean.Name.append (Lean.Name.num `_private.BalancedPlane 0) `DesertOctavian.V134.star_unit,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_00,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_22,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_02,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_03,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_06,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_07,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_12,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_13,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_16,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_17,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_balanced_0,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_balanced_1,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_balanced_2,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_balanced_3,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_balanced_4,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_balanced_5,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_balanced_6,
    Lean.Name.append (Lean.Name.num `_private.Detection 0) `DesertOctavian.V134.anti_balanced_7]
  for constName in names do
    unless (← Lean.getEnv).contains constName do
      throwError "Missing private audit declaration: {constName}"
    let axioms ← Lean.collectAxioms constName
    if axioms.isEmpty then
      Lean.logInfo m!"'{constName}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{constName}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Actual-object upstream suppliers and original multiplication bridges.
#print axioms DesertOctavian.star
#print axioms DesertOctavian.star_int_eq
#print axioms DesertOctavian.star_intCast
#print axioms DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.fieldNormPoly_neg
#print axioms DesertOctavian.cm2
#print axioms DesertOctavian.cm3
#print axioms DesertOctavian.cm6
#print axioms DesertOctavian.fieldMul
#print axioms DesertOctavian.fieldMul_int_eq
#print axioms DesertOctavian.fieldMul_intCast
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.normSq_int_eq
#print axioms DesertOctavian.normSq_intCast
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.octConj_involutive
#print axioms DesertOctavian.star_octConj_left
#print axioms DesertOctavian.star_octConj_right
#print axioms DesertOctavian.star_add_right
#print axioms DesertOctavian.star_smul_right
#print axioms DesertOctavian.star_smul_left
#print axioms DesertOctavian.normSq_star
#print axioms DesertOctavian.normSq_smul
#print axioms DesertOctavian.normSq_octConj
#print axioms DesertOctavian.normSq_nonneg
#print axioms DesertOctavian.normSq_eq_zero_iff
#print axioms DesertOctavian.normSq_pos
#print axioms DesertOctavian.V133.weightedInner
#print axioms DesertOctavian.V133.gram2
#print axioms DesertOctavian.V133.gram3
#print axioms DesertOctavian.V133.factorization_iff_plane
#print axioms DesertOctavian.V133.factorization_iff_gram3
#print axioms DesertOctavian.V133.defectEnergy_eq_gram3
#print axioms DesertOctavian.V133.defect_zero_iff_gram3
#print axioms DesertOctavian.V133.projection_residual_norm
#print axioms DesertOctavian.V133.defectEnergy_projection_residual
