import ProfileSigns

-- Every authored public declaration.
#print axioms DesertOctavian.V149.rationalMatrixReal
#print axioms DesertOctavian.V149.rationalMatrixReal_apply
#print axioms DesertOctavian.V149.rationalMatrixReal_castQ
#print axioms DesertOctavian.V149.rationalMatrixReal_rational
#print axioms DesertOctavian.V149.physical_isometry_injective
#print axioms DesertOctavian.V149.physicalIsometryEquiv
#print axioms DesertOctavian.V149.physicalIsometryEquiv_apply
#print axioms DesertOctavian.V149.fieldNormPoly_of_linked_signs
#print axioms DesertOctavian.V149.Place
#print axioms DesertOctavian.V149.placeA
#print axioms DesertOctavian.V149.placeB
#print axioms DesertOctavian.V149.placeModulus
#print axioms DesertOctavian.V149.placeA_sq
#print axioms DesertOctavian.V149.placeB_sq
#print axioms DesertOctavian.V149.placeReal
#print axioms DesertOctavian.V149.placeImag
#print axioms DesertOctavian.V149.placeKernel
#print axioms DesertOctavian.V149.mem_placeKernel_iff
#print axioms DesertOctavian.V149.fieldNorm_zero_iff_place
#print axioms DesertOctavian.V149.submodule_finite_cover
#print axioms DesertOctavian.V149.placeKernel_antichain
#print axioms DesertOctavian.V149.four_moduli_sum
#print axioms DesertOctavian.V149.placeModulus_le_four_norm
#print axioms DesertOctavian.V149.placeLift
#print axioms DesertOctavian.V149.placeReal_lift
#print axioms DesertOctavian.V149.placeImag_lift
#print axioms DesertOctavian.V149.normSq_placeLift
#print axioms DesertOctavian.V149.placeModulus_sub_kernel
#print axioms DesertOctavian.V149.placeModulus_le_kernel_distance
#print axioms DesertOctavian.V149.exists_placeKernel_minimum
#print axioms DesertOctavian.V149.pullback_placeKernel_le
#print axioms DesertOctavian.V149.profile_placeKernel_match
#print axioms DesertOctavian.V149.placeModulus_eq_of_kernel_match
#print axioms DesertOctavian.V149.real_profile_place_match
#print axioms DesertOctavian.V149.real_profile_modulus_match
#print axioms DesertOctavian.V149.nonsquare_two
#print axioms DesertOctavian.V149.nonsquare_three
#print axioms DesertOctavian.V149.nonsquare_six
#print axioms DesertOctavian.V149.rational_square_ratio_zero
#print axioms DesertOctavian.V149.rational_irrational_relation
#print axioms DesertOctavian.V149.radical_relation_zero
#print axioms DesertOctavian.V149.cm2_castQ
#print axioms DesertOctavian.V149.cm3_castQ
#print axioms DesertOctavian.V149.cm6_castQ
#print axioms DesertOctavian.V149.rational_modulus_coefficients
#print axioms DesertOctavian.V149.denseRange_castQ
#print axioms DesertOctavian.V149.continuous_cm2
#print axioms DesertOctavian.V149.continuous_cm3
#print axioms DesertOctavian.V149.continuous_cm6
#print axioms DesertOctavian.V149.modulus_match_linked_signs
#print axioms DesertOctavian.V149.rational_isometry_profile_iff
#print axioms DesertOctavian.V149.rational_linear_profile_iff
#print axioms DesertOctavian.V149.continuous_normSq
#print axioms DesertOctavian.V149.rationalMatrixReal_isometry
#print axioms DesertOctavian.V149.rational_matrix_profile_iff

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
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.cm2
#print axioms DesertOctavian.cm3
#print axioms DesertOctavian.cm6
#print axioms DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.castQ
#print axioms DesertOctavian.embeddingModulus
#print axioms DesertOctavian.normSq_eq_zero_iff
#print axioms DesertOctavian.normSq_ratCast
#print axioms DesertOctavian.embeddingModulus_coordinates
#print axioms DesertOctavian.embeddingModulus_nonneg
#print axioms DesertOctavian.embeddingModulus_eq_zero_iff
#print axioms DesertOctavian.fieldNormPoly_factorization
#print axioms DesertOctavian.fieldNormPoly_eq_zero_iff
