import BoundaryReturn

-- Every authored public declaration.
#print axioms DesertOctavian.V139.boundarySlice
#print axioms DesertOctavian.V139.boundary_slice_lattice_iff
#print axioms DesertOctavian.V139.boundary_slice_norm
#print axioms DesertOctavian.V139.rational_primitive_pair
#print axioms DesertOctavian.V139.primitiveP
#print axioms DesertOctavian.V139.primitiveQ
#print axioms DesertOctavian.V139.pNorm
#print axioms DesertOctavian.V139.qNorm
#print axioms DesertOctavian.V139.primitiveP_norm
#print axioms DesertOctavian.V139.primitiveQ_norm
#print axioms DesertOctavian.V139.primitiveP_lattice_iff
#print axioms DesertOctavian.V139.primitiveQ_lattice_iff
#print axioms DesertOctavian.V139.primitive_plane_lattice_iff
#print axioms DesertOctavian.V139.primitive_labels_scale_sign
#print axioms DesertOctavian.V139.pNorm_positive
#print axioms DesertOctavian.V139.qNorm_positive
#print axioms DesertOctavian.V139.rational_p_normalization
#print axioms DesertOctavian.V139.rational_q_normalization
#print axioms DesertOctavian.V139.planeP
#print axioms DesertOctavian.V139.planeQ
#print axioms DesertOctavian.V139.planeIn
#print axioms DesertOctavian.V139.planeP_norm
#print axioms DesertOctavian.V139.planeQ_norm
#print axioms DesertOctavian.V139.plane_orthogonal
#print axioms DesertOctavian.V139.planeP_conj
#print axioms DesertOctavian.V139.planeQ_conj
#print axioms DesertOctavian.V139.planeIn_norm
#print axioms DesertOctavian.V139.planeOut
#print axioms DesertOctavian.V139.planeMultiplier
#print axioms DesertOctavian.V139.plane_forced_output
#print axioms DesertOctavian.V139.boundary_operator_factor
#print axioms DesertOctavian.V139.planeMultiplier_unit_iff
#print axioms DesertOctavian.V139.plane_unit_norm_product
#print axioms DesertOctavian.V139.planeOut_norm
#print axioms DesertOctavian.V139.planeOperator
#print axioms DesertOctavian.V139.planeOperator_apply
#print axioms DesertOctavian.V139.plane_gram_positive
#print axioms DesertOctavian.V139.plane_represented_input_iff
#print axioms DesertOctavian.V139.plane_represented_pair_iff
#print axioms DesertOctavian.V139.boundary_represented_pair_iff
#print axioms DesertOctavian.V139.boundary_inverse_composition
#print axioms DesertOctavian.V139.boundary_plane_source_relation
#print axioms DesertOctavian.V139.matrix_rank_one_iff
#print axioms DesertOctavian.V139.boundary_labels_iff
#print axioms DesertOctavian.V139.boundary_unit_factorization
#print axioms DesertOctavian.V139.actual_boundary_factorization
#print axioms DesertOctavian.V139.plane_factors_nonzero
#print axioms DesertOctavian.V139.plane_rescaling
#print axioms DesertOctavian.V139.actual_boundary_represented_pairs
#print axioms DesertOctavian.V139.planeRatCast
#print axioms DesertOctavian.V139.planeRatCast_injective
#print axioms DesertOctavian.V139.planeRatCast_in
#print axioms DesertOctavian.V139.planeRatCast_out
#print axioms DesertOctavian.V139.rational_plane_coefficients
#print axioms DesertOctavian.V139.rational_represented_pair_iff
#print axioms DesertOctavian.V139.integer_reduced_denominator_iff
#print axioms DesertOctavian.V139.reduced_swap_mesh_iff
#print axioms DesertOctavian.V139.signed_swap_on_mesh
#print axioms DesertOctavian.V139.signed_mesh_labels_unique
#print axioms DesertOctavian.V139.reduced_norm_lcm
#print axioms DesertOctavian.V139.mesh_norm_eq_lcm
#print axioms DesertOctavian.V139.integer_pair_sq_ge_one
#print axioms DesertOctavian.V139.mesh_norm_lower_bound
#print axioms DesertOctavian.V139.mesh_norm_minimum_attained
#print axioms DesertOctavian.V139.reduced_swap_norm_lower_bound
#print axioms DesertOctavian.V139.reduced_swap_norm_minimum
#print axioms DesertOctavian.V139.primitiveIn
#print axioms DesertOctavian.V139.primitiveSwap
#print axioms DesertOctavian.V139.primitiveIn_norm
#print axioms DesertOctavian.V139.primitiveIn_lattice_iff
#print axioms DesertOctavian.V139.primitive_represented_pair_iff
#print axioms DesertOctavian.V139.primitiveSwap_norm
#print axioms DesertOctavian.V139.primitive_swap_mesh
#print axioms DesertOctavian.V139.primitive_swap_on_mesh
#print axioms DesertOctavian.V139.primitive_lattice_return_iff
#print axioms DesertOctavian.V139.primitive_mesh_norm
#print axioms DesertOctavian.V139.primitive_mesh_output_norm
#print axioms DesertOctavian.V139.primitive_return_minimum
#print axioms DesertOctavian.V139.planeRatCast_quaternion
#print axioms DesertOctavian.V139.planeRatCast_multiplier
#print axioms DesertOctavian.V139.rational_reduced_balance
#print axioms DesertOctavian.V139.actual_boundary_primitive_normalization
#print axioms DesertOctavian.V139.IsReturnMinimum
#print axioms DesertOctavian.V139.return_minimum_unique
#print axioms DesertOctavian.V139.actual_boundary_return_law

-- Every private finite calculation and assembly helper.
-- Lean's #print axioms uses this same collector. Numeric name components
-- require Name.num; reject any missing constant before collecting axioms.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_outer,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_raw_factor_0,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_raw_factor_1,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_raw_factor_2,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_raw_factor_3,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_raw_factor_4,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_raw_factor_5,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_raw_factor_6,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_raw_factor_7,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.boundary_raw_factor,
    Lean.Name.append (Lean.Name.num `_private.BoundaryPlane 0) `DesertOctavian.V139.field_twist_smul]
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
#print axioms DesertOctavian.fieldMul
#print axioms DesertOctavian.fieldMul_int_eq
#print axioms DesertOctavian.fieldConj
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.normSq_int_eq
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.latticeVec
#print axioms Generations.octB
#print axioms DesertOctavian.V133.weightedInner
#print axioms DesertOctavian.V133.gram2
#print axioms DesertOctavian.V133.factorization_iff_plane
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.normalizedActualOuter
#print axioms DesertOctavian.V134.normalized_representation_iff
#print axioms DesertOctavian.V134.normalized_representation_output
#print axioms DesertOctavian.V135.InOriginalLattice
#print axioms DesertOctavian.V135.IsInteger
#print axioms DesertOctavian.V135.integer_of_coprime_products
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V138.normalizedConjugateOperator
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.s_zero_kernel_iff
#print axioms DesertOctavian.V138.boundaryS_field_unit_iff
