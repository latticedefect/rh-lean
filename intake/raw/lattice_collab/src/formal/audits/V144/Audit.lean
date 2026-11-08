import CircularBoundaryPairs

-- Every authored public declaration.
#print axioms DesertOctavian.V144.identityBoundaryS
#print axioms DesertOctavian.V144.identityBoundaryT
#print axioms DesertOctavian.V144.boundaryS_field_product
#print axioms DesertOctavian.V144.boundaryT_field_product
#print axioms DesertOctavian.V144.s_zero_constraints_iff
#print axioms DesertOctavian.V144.t_zero_constraints_iff
#print axioms DesertOctavian.V144.identity_s_zero_kernel_iff
#print axioms DesertOctavian.V144.identity_t_zero_kernel_iff
#print axioms DesertOctavian.V144.boundaryS_unit_iff
#print axioms DesertOctavian.V144.boundaryT_unit_iff
#print axioms DesertOctavian.V144.boundaryS_unit_labels
#print axioms DesertOctavian.V144.boundaryT_unit_labels
#print axioms DesertOctavian.V144.identity_s_zero_kernel_iff_real
#print axioms DesertOctavian.V144.identity_t_zero_kernel_iff_real
#print axioms DesertOctavian.V144.identity_s_zero_admissible_iff
#print axioms DesertOctavian.V144.identity_t_zero_admissible_iff
#print axioms DesertOctavian.V144.boundaryPS
#print axioms DesertOctavian.V144.boundaryPT
#print axioms DesertOctavian.V144.boundaryAS
#print axioms DesertOctavian.V144.boundaryAT
#print axioms DesertOctavian.V144.boundaryS_raw
#print axioms DesertOctavian.V144.boundaryS_raw_balanced
#print axioms DesertOctavian.V144.boundaryPS_norm
#print axioms DesertOctavian.V144.boundaryS_orthogonal
#print axioms DesertOctavian.V144.boundaryS_output
#print axioms DesertOctavian.V144.boundaryT_raw
#print axioms DesertOctavian.V144.boundaryT_raw_balanced
#print axioms DesertOctavian.V144.boundaryPT_norm
#print axioms DesertOctavian.V144.boundaryT_orthogonal
#print axioms DesertOctavian.V144.boundaryT_output
#print axioms DesertOctavian.V144.boundaryS_operator
#print axioms DesertOctavian.V144.boundaryS_norm_product
#print axioms DesertOctavian.V144.boundaryS_isometry_factor
#print axioms DesertOctavian.V144.boundaryS_gram
#print axioms DesertOctavian.V144.boundaryT_operator
#print axioms DesertOctavian.V144.boundaryT_norm_product
#print axioms DesertOctavian.V144.boundaryT_isometry_factor
#print axioms DesertOctavian.V144.boundaryT_gram
#print axioms DesertOctavian.V144.scaledProduct
#print axioms DesertOctavian.V144.scaled_product_pair_iff
#print axioms DesertOctavian.V144.scaled_product_norm
#print axioms DesertOctavian.V144.boundaryS_actual_labels
#print axioms DesertOctavian.V144.boundaryS_pair_iff
#print axioms DesertOctavian.V144.boundaryS_operator_norm
#print axioms DesertOctavian.V144.boundaryS_pair_norm
#print axioms DesertOctavian.V144.boundaryS_actual_pairs
#print axioms DesertOctavian.V144.boundaryT_actual_labels
#print axioms DesertOctavian.V144.boundaryT_pair_iff
#print axioms DesertOctavian.V144.boundaryT_operator_norm
#print axioms DesertOctavian.V144.boundaryT_pair_norm
#print axioms DesertOctavian.V144.boundaryT_actual_pairs
#print axioms DesertOctavian.V144.boundaryS_not_scalar
#print axioms DesertOctavian.V144.boundaryT_not_scalar

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryKernel 0) `DesertOctavian.V144.pair_zero,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryKernel 0) `DesertOctavian.V144.cross_labels_iff,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawS_0,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawS_1,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawS_2,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawS_3,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawS_4,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawS_5,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawS_6,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawS_7,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputS_0,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputS_1,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputS_2,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputS_3,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputS_4,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputS_5,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputS_6,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputS_7,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawT_0,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawT_1,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawT_2,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawT_3,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawT_4,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawT_5,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawT_6,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.rawT_7,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputT_0,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputT_1,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputT_2,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputT_3,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputT_4,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputT_5,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputT_6,
    Lean.Name.append (Lean.Name.num `_private.CircularBoundaryOperators 0) `DesertOctavian.V144.outputT_7]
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
#print axioms DesertOctavian.star_int_eq
#print axioms DesertOctavian.fieldMul
#print axioms DesertOctavian.fieldMul_int_eq
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.normSq_int_eq
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.fieldConj
#print axioms DesertOctavian.normSq_star
#print axioms DesertOctavian.normSq_octConj
#print axioms DesertOctavian.V133.gram2
#print axioms DesertOctavian.V133.factorization_iff_plane
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V134.h
#print axioms DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.rightFactor
#print axioms DesertOctavian.V134.normSq_rightFactor
#print axioms DesertOctavian.V134.normalized_representation_iff
#print axioms DesertOctavian.V134.normalized_representation_output
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V139.matrix_rank_one_iff
#print axioms DesertOctavian.V143.rawIdentityOperator
#print axioms DesertOctavian.V143.identityOperator
#print axioms DesertOctavian.V143.identityConstraints
#print axioms DesertOctavian.V143.identity_scalar_iff_constraints
#print axioms DesertOctavian.V143.identity_kernel_skew
