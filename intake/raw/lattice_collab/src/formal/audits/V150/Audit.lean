import SemilinearProfile

-- Every authored public declaration.
#print axioms DesertOctavian.V150.placeReal_fieldMul
#print axioms DesertOctavian.V150.placeImag_fieldMul
#print axioms DesertOctavian.V150.placeReal_fieldConj
#print axioms DesertOctavian.V150.placeImag_fieldConj
#print axioms DesertOctavian.V150.placeReal_one
#print axioms DesertOctavian.V150.placeImag_one
#print axioms DesertOctavian.V150.castQ_one
#print axioms DesertOctavian.V150.fieldConj_castQ
#print axioms DesertOctavian.V150.rational_place_injective
#print axioms DesertOctavian.V150.fieldUnit_of_place_norm
#print axioms DesertOctavian.V150.fieldUnit_iff_plus_modulus
#print axioms DesertOctavian.V150.placeReal_galoisMap
#print axioms DesertOctavian.V150.placeImag_galoisMap
#print axioms DesertOctavian.V150.galoisMap_castQ
#print axioms DesertOctavian.V150.continuous_fieldGalois
#print axioms DesertOctavian.V150.fieldGalois_castQ
#print axioms DesertOctavian.V150.realAxis
#print axioms DesertOctavian.V150.imagAxis
#print axioms DesertOctavian.V150.placeReal_realAxis
#print axioms DesertOctavian.V150.placeImag_realAxis
#print axioms DesertOctavian.V150.placeReal_imagAxis
#print axioms DesertOctavian.V150.placeImag_imagAxis
#print axioms DesertOctavian.V150.placeModulus_eq_parts
#print axioms DesertOctavian.V150.orthonormal_columns_orientation
#print axioms DesertOctavian.V150.matched_place_parts
#print axioms DesertOctavian.V150.matched_place_orientation
#print axioms DesertOctavian.V150.fieldOneQ
#print axioms DesertOctavian.V150.castQ_fieldOne
#print axioms DesertOctavian.V150.rational_matched_place_representation
#print axioms DesertOctavian.V150.rational_linear_profile_representation
#print axioms DesertOctavian.V150.rational_matrix_profile_representation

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
#print axioms DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.castQ
#print axioms DesertOctavian.fieldMul
#print axioms DesertOctavian.fieldConj
#print axioms DesertOctavian.fieldMul_ratCast
#print axioms DesertOctavian.embeddingModulus
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V146.galoisSign
#print axioms DesertOctavian.V146.galoisMap
#print axioms DesertOctavian.V149.placeReal
#print axioms DesertOctavian.V149.placeImag
#print axioms DesertOctavian.V149.placeModulus
#print axioms DesertOctavian.V149.radical_relation_zero
#print axioms DesertOctavian.V149.denseRange_castQ
#print axioms DesertOctavian.V149.real_profile_modulus_match
#print axioms DesertOctavian.V149.physicalIsometryEquiv
#print axioms DesertOctavian.V149.rationalMatrixReal
#print axioms DesertOctavian.V149.rationalMatrixReal_castQ
#print axioms DesertOctavian.V149.rationalMatrixReal_rational
#print axioms DesertOctavian.V149.rationalMatrixReal_isometry
