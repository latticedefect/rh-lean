import KernelAdmission

-- Every authored public declaration.
#print axioms DesertOctavian.V138.balanced_norm
#print axioms DesertOctavian.V138.rational_quaternion_norm_cast
#print axioms DesertOctavian.V138.rational_balanced_norm_match_iff
#print axioms DesertOctavian.V138.rational_balanced_similarity_match_iff
#print axioms DesertOctavian.V138.rational_balanced_physical_norm_match_iff
#print axioms DesertOctavian.V138.no_rational_balanced_norm_match
#print axioms DesertOctavian.V138.no_rational_balanced_similarity_match
#print axioms DesertOctavian.V138.no_norm_preserving_balanced_reduction
#print axioms DesertOctavian.V138.five_not_rational_square
#print axioms DesertOctavian.V138.norm20_original_lattice
#print axioms DesertOctavian.V138.norm20_balanced
#print axioms DesertOctavian.V138.norm20_rational_norm
#print axioms DesertOctavian.V138.norm20_physical_norm
#print axioms DesertOctavian.V138.norm20_no_balanced_norm_match
#print axioms DesertOctavian.V138.norm20_no_balanced_similarity_match
#print axioms DesertOctavian.V138.norm20_no_balanced_physical_norm_match
#print axioms DesertOctavian.V138.conic_point_to_binary_norm
#print axioms DesertOctavian.V138.binary_norm_to_conic_point
#print axioms DesertOctavian.V138.rational_conic_admission_iff
#print axioms DesertOctavian.V138.conic_binary_coordinate_roundtrip
#print axioms DesertOctavian.V138.binary_conic_coordinate_roundtrip
#print axioms DesertOctavian.V138.seventeen_admission_not_square
#print axioms DesertOctavian.V138.fullMultiplier
#print axioms DesertOctavian.V138.fullIn
#print axioms DesertOctavian.V138.fullOut
#print axioms DesertOctavian.V138.full_field_product
#print axioms DesertOctavian.V138.full_outer_decomposition
#print axioms DesertOctavian.V138.full_balanced_outer
#print axioms DesertOctavian.V138.full_twist_normSq
#print axioms DesertOctavian.V138.full_twist_cm2
#print axioms DesertOctavian.V138.full_twist_cm3
#print axioms DesertOctavian.V138.full_twist_cm6
#print axioms DesertOctavian.V138.full_twist_profile
#print axioms DesertOctavian.V138.fullTwistLinear
#print axioms DesertOctavian.V138.fullOperator
#print axioms DesertOctavian.V138.fullOperator_apply
#print axioms DesertOctavian.V138.full_inverse_composition
#print axioms DesertOctavian.V138.fullOperator_norm
#print axioms DesertOctavian.V138.full_balanced_U_pos
#print axioms DesertOctavian.V138.fullOperator_balanced
#print axioms DesertOctavian.V138.full_gram_positive
#print axioms DesertOctavian.V138.full_input_plane
#print axioms DesertOctavian.V138.full_represented_input_iff
#print axioms DesertOctavian.V138.full_factor_swap
#print axioms DesertOctavian.V138.full_forced_output
#print axioms DesertOctavian.V138.full_input_norm
#print axioms DesertOctavian.V138.full_output_norm
#print axioms DesertOctavian.V138.full_swap_operator
#print axioms DesertOctavian.V138.full_represented_pair_iff
#print axioms DesertOctavian.V138.full_swap_composition
#print axioms DesertOctavian.V138.full_swap_profile
#print axioms DesertOctavian.V138.full_unit_iff
#print axioms DesertOctavian.V138.rational_full_unit_admission_iff
#print axioms DesertOctavian.V138.full_pair_lattice_iff
#print axioms DesertOctavian.V138.full68_outer_lattice
#print axioms DesertOctavian.V138.full68_pair_lattice
#print axioms DesertOctavian.V138.full68_actual_pair
#print axioms DesertOctavian.V138.full68_no_rational_reduction
#print axioms DesertOctavian.V138.rawConjugateOperator
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V138.kernelF
#print axioms DesertOctavian.V138.kernelConstraints
#print axioms DesertOctavian.V138.rawConjugateOperator_balanced
#print axioms DesertOctavian.V138.raw_scalar_iff_constraints
#print axioms DesertOctavian.V138.raw_kernel_skew
#print axioms DesertOctavian.V138.normalizedConjugateOperator
#print axioms DesertOctavian.V138.actual_scalar_iff_constraints
#print axioms DesertOctavian.V138.actual_kernel_skew
#print axioms DesertOctavian.V138.actual_scalar_operator_zero
#print axioms DesertOctavian.V138.boundaryS
#print axioms DesertOctavian.V138.boundaryT
#print axioms DesertOctavian.V138.boundaryS_field_product
#print axioms DesertOctavian.V138.boundaryT_field_product
#print axioms DesertOctavian.V138.generic_kernel_iff
#print axioms DesertOctavian.V138.s_zero_kernel_iff
#print axioms DesertOctavian.V138.t_zero_kernel_iff
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.full_field_unit_iff
#print axioms DesertOctavian.V138.boundaryS_field_unit_iff
#print axioms DesertOctavian.V138.boundaryT_field_unit_iff
#print axioms DesertOctavian.V138.balanced_coordinate_strata
#print axioms DesertOctavian.V138.actual_kernel_strata_iff
#print axioms DesertOctavian.V138.field_unit_not_scalar_operator
#print axioms DesertOctavian.V138.real_actual_kernel_strata_iff
#print axioms DesertOctavian.V138.rational_actual_unit_admission_iff

-- Every private finite calculation and assembly helper.
-- Lean's #print axioms uses this same collector. Numeric name components
-- require Name.num; reject any missing constant before collecting axioms.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_decomposition_0,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_decomposition_1,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_decomposition_2,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_decomposition_3,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_decomposition_4,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_decomposition_5,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_decomposition_6,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_decomposition_7,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_swap_0,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_swap_1,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_swap_2,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_swap_3,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_swap_4,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_swap_5,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_swap_6,
    Lean.Name.append (Lean.Name.num `_private.FullOperator 0) `DesertOctavian.V138.full_swap_7,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.kernelOuter,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.kernelWeight,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.kernelBasis,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.kernelMatrix,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.kernelSym,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.fin8_sum,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.kernelCore,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.outer_balance_0,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.outer_balance_1,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.outer_balance_2,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.outer_balance_3,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.outer_balance_4,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.outer_balance_5,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.outer_balance_6,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.outer_balance_7,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.outer_balanced,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_matrix_0,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_matrix_1,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_matrix_2,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_matrix_3,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_matrix_4,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_matrix_5,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_matrix_6,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_matrix_7,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.matrix_sym_0,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.matrix_sym_1,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.matrix_sym_2,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.matrix_sym_3,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.matrix_sym_4,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.matrix_sym_5,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.matrix_sym_6,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.matrix_sym_7,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.matrix_sym,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.inner_sum,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_symmetric_formula,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_basis,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.kernelSym_zero,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.core_scalar_iff,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.weightedInner_smul_left,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.scalar_smul_iff,
    Lean.Name.append (Lean.Name.num `_private.FullKernel 0) `DesertOctavian.V138.raw_outer_unit,
    Lean.Name.append (Lean.Name.num `_private.BoundaryKernel 0) `DesertOctavian.V138.pair_parallel,
    Lean.Name.append (Lean.Name.num `_private.BoundaryKernel 0) `DesertOctavian.V138.pair_orthogonal,
    Lean.Name.append (Lean.Name.num `_private.BoundaryKernel 0) `DesertOctavian.V138.pair_zero]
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
#print axioms DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.latticeVec
#print axioms Generations.octB
#print axioms DesertOctavian.V133.weightedInner
#print axioms DesertOctavian.V133.gram2
#print axioms DesertOctavian.V133.factorization_iff_plane
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.normalizedActualOuter
#print axioms DesertOctavian.V134.outer_square
#print axioms DesertOctavian.V134.normalized_representation_iff
#print axioms DesertOctavian.V134.normalized_representation_output
#print axioms DesertOctavian.V135.InOriginalLattice
#print axioms DesertOctavian.V135.quaternion_lattice_iff
#print axioms DesertOctavian.V137.slice_lattice_iff
#print axioms DesertOctavian.V137.ckLeft
#print axioms DesertOctavian.V137.ckRight
#print axioms DesertOctavian.V137.ck_left_norm
#print axioms DesertOctavian.V137.ck_right_norm
#print axioms DesertOctavian.V137.ck_orthogonal
#print axioms Rat.isSquare_natCast_iff
#print axioms Prime.not_isSquare
