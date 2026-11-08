import FactorAdmission

-- Every authored public declaration.
#print axioms DesertOctavian.V157.no_rational_two_three
#print axioms DesertOctavian.V157.no_rational_two_six
#print axioms DesertOctavian.V157.pure_fieldUnit_scalar_ne_zero
#print axioms DesertOctavian.V157.slice_rational_generic_support
#print axioms DesertOctavian.V157.sliceAlpha
#print axioms DesertOctavian.V157.sliceDelta
#print axioms DesertOctavian.V157.sliceBeta
#print axioms DesertOctavian.V157.sliceGamma
#print axioms DesertOctavian.V157.sliceN
#print axioms DesertOctavian.V157.sliceF
#print axioms DesertOctavian.V157.sliceP
#print axioms DesertOctavian.V157.sliceF_zero
#print axioms DesertOctavian.V157.sliceP_zero
#print axioms DesertOctavian.V157.sliceF_norm
#print axioms DesertOctavian.V157.sliceDelta_norm
#print axioms DesertOctavian.V157.slice_kernel
#print axioms DesertOctavian.V157.slice_product
#print axioms DesertOctavian.V157.sliceP_forced
#print axioms DesertOctavian.V157.slice_raw_norm
#print axioms DesertOctavian.V157.sliceP_norm
#print axioms DesertOctavian.V157.slice_mixed_inner
#print axioms DesertOctavian.V157.slice_gram
#print axioms DesertOctavian.V157.slice_gap
#print axioms DesertOctavian.V157.sliceDelta_pos
#print axioms DesertOctavian.V157.sliceN_pos
#print axioms DesertOctavian.V157.slice_gram_pos
#print axioms DesertOctavian.V157.slice_unit_constraints
#print axioms DesertOctavian.V157.slice_normalized_product
#print axioms DesertOctavian.V157.actual_slice_ordered_product
#print axioms DesertOctavian.V157.actual_slice_equal_norm_witness
#print axioms DesertOctavian.V157.actual_slice_pairs_iff
#print axioms DesertOctavian.V157.actual_slice_operator_norm
#print axioms DesertOctavian.V157.actual_slice_pair_norm
#print axioms DesertOctavian.V157.actual_slice_not_scalar

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.RationalConic 0) `DesertOctavian.V157.integer_conic_divisibility,
    Lean.Name.append (Lean.Name.num `_private.RationalConic 0) `DesertOctavian.V157.integer_conic_denominator_zero,
    Lean.Name.append (Lean.Name.num `_private.RationalConic 0) `DesertOctavian.V157.no_rational_conic,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.slice_kernel_row_0,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.slice_kernel_row_1,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.slice_kernel_row_2,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.slice_kernel_row_3,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.slice_kernel_row_4,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.slice_kernel_row_5,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.slice_kernel_row_6,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.slice_kernel_row_7,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.rawIdentity_smul,
    Lean.Name.append (Lean.Name.num `_private.SliceFactors 0) `DesertOctavian.V157.pure_field_norm,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.castQ_norm,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.castQ_inner,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.castQ_add,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.sliceN_castQ,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.sliceF_castQ,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.sliceP_castQ,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.sliceOuter_castQ,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.pureSupport_castQ,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.gram2_castQ,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.admitted_norm_pos,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.admitted_gram_pos,
    Lean.Name.append (Lean.Name.num `_private.FactorAdmission 0) `DesertOctavian.V157.rational_plane_iff]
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
#print axioms DesertOctavian.fieldMul
#print axioms DesertOctavian.fieldConj
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.normSq_smul
#print axioms DesertOctavian.normSq_star
#print axioms DesertOctavian.V133.weightedInner
#print axioms DesertOctavian.V133.gram2
#print axioms DesertOctavian.V133.factorization_iff_plane
#print axioms DesertOctavian.V133.factorization_of_gram2_zero
#print axioms DesertOctavian.V144.scaled_product_pair_iff
#print axioms DesertOctavian.V144.scaled_product_norm
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V151.admissionOperator
#print axioms DesertOctavian.V152.rawIdentityOperator
#print axioms DesertOctavian.V152.admissionOperator_identity
#print axioms DesertOctavian.V155.PureSupport
#print axioms DesertOctavian.V155.pure_normSq
#print axioms DesertOctavian.V155.pure_fieldUnit_iff
#print axioms DesertOctavian.V156.SliceOuter
#print axioms DesertOctavian.V156.SliceKernel
#print axioms DesertOctavian.V156.actual_slice_scalar_iff
#print axioms DesertOctavian.V156.slice_fieldUnit_iff
#print axioms DesertOctavian.castQ
#print axioms DesertOctavian.normSq_ratCast
#print axioms DesertOctavian.normSq_pos
#print axioms DesertOctavian.normSq_octConj
#print axioms DesertOctavian.star_octConj_left
#print axioms DesertOctavian.star_smul_left
#print axioms DesertOctavian.V151.castQ_injective
#print axioms DesertOctavian.V151.castQ_smul
#print axioms DesertOctavian.V151.castQ_ne_zero
#print axioms DesertOctavian.V151.octConj_castQ
#print axioms DesertOctavian.V151.admissionOperator_castQ
#print axioms DesertOctavian.V134.outer_smul
#print axioms DesertOctavian.V134.outer_norm
#print axioms DesertOctavian.V133.weightedInner_add_right
#print axioms DesertOctavian.V133.weightedInner_self
#print axioms DesertOctavian.V156.actual_slice_fieldUnit_iff
#print axioms DesertOctavian.V156.slice_normSq
