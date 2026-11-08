import CollisionExtraction

-- Every authored public declaration.
#print axioms DesertOctavian.V151.outerLinear
#print axioms DesertOctavian.V151.outerLinear_apply
#print axioms DesertOctavian.V151.normalizedOuterLinear
#print axioms DesertOctavian.V151.normalizedPairLinear
#print axioms DesertOctavian.V151.collisionLinear
#print axioms DesertOctavian.V151.normalizedOuterLinear_apply
#print axioms DesertOctavian.V151.normalizedPairLinear_apply
#print axioms DesertOctavian.V151.collisionLinear_apply
#print axioms DesertOctavian.V151.normalizedOuterLinear_norm
#print axioms DesertOctavian.V151.normalizedPairLinear_norm
#print axioms DesertOctavian.V151.normalizedOuterLinear_square
#print axioms DesertOctavian.V151.normalizedOuterLinear_inverse_left
#print axioms DesertOctavian.V151.normalizedOuterLinear_inverse_right
#print axioms DesertOctavian.V151.normalizedOuterLinear_eq_actual
#print axioms DesertOctavian.V151.collisionLinear_isometry
#print axioms DesertOctavian.V151.octConj_castQ
#print axioms DesertOctavian.V151.castQ_h
#print axioms DesertOctavian.V151.castQ_smul
#print axioms DesertOctavian.V151.outerLinear_castQ
#print axioms DesertOctavian.V151.normalizedOuterLinear_castQ
#print axioms DesertOctavian.V151.normalizedPairLinear_castQ
#print axioms DesertOctavian.V151.collisionLinear_castQ
#print axioms DesertOctavian.V151.collisionLinear_rational
#print axioms DesertOctavian.V151.castQ_ne_zero
#print axioms DesertOctavian.V151.collisionLinear_castQ_isometry
#print axioms DesertOctavian.V151.scaled_pair_symmetric_part
#print axioms DesertOctavian.V151.scaled_pair_scalarSymmetric
#print axioms DesertOctavian.V151.admissionOperator
#print axioms DesertOctavian.V151.admissionOperator_negative
#print axioms DesertOctavian.V151.castQ_injective
#print axioms DesertOctavian.V151.admissionOperator_castQ
#print axioms DesertOctavian.V151.collision_cancel_outer
#print axioms DesertOctavian.V151.admission_eq_pair
#print axioms DesertOctavian.V151.actual_collision_representation
#print axioms DesertOctavian.V151.actual_collision_admission
#print axioms DesertOctavian.V151.actual_collision_rational_admission

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
]
  for constName in names do
    unless (← Lean.getEnv).contains constName do
      throwError "Missing private audit declaration: {constName}"
    let axioms ← Lean.collectAxioms constName
    if axioms.isEmpty then
      Lean.logInfo m!"'{constName}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{constName}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

-- Named original-object and arithmetic suppliers.
#print axioms DesertOctavian.star
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.castQ
#print axioms DesertOctavian.normSq_star
#print axioms DesertOctavian.normSq_smul
#print axioms DesertOctavian.star_ratCast
#print axioms DesertOctavian.normSq_ratCast
#print axioms DesertOctavian.V133.weightedInner
#print axioms DesertOctavian.V133.pairOperator
#print axioms DesertOctavian.V133.pairOperator_symmetric_part
#print axioms DesertOctavian.V133.weightedInner_smul_left
#print axioms DesertOctavian.V133.weightedInner_smul_right
#print axioms DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.outer_norm
#print axioms DesertOctavian.V134.outer_square
#print axioms DesertOctavian.V134.normalizedActualOuter
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V146.galoisMap
#print axioms DesertOctavian.V150.rational_linear_profile_representation
