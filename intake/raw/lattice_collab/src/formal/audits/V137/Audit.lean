import ReturnLaw

-- Every authored public declaration.
#print axioms DesertOctavian.V137.slice
#print axioms DesertOctavian.V137.ckIn
#print axioms DesertOctavian.V137.ckOut
#print axioms DesertOctavian.V137.slice_lattice_iff
#print axioms DesertOctavian.V137.ckMultiplier
#print axioms DesertOctavian.V137.ckLeft
#print axioms DesertOctavian.V137.ckRight
#print axioms DesertOctavian.V137.ck_outer_decomposition
#print axioms DesertOctavian.V137.ck_balanced_outer
#print axioms DesertOctavian.V137.ck_left_norm
#print axioms DesertOctavian.V137.ck_right_norm
#print axioms DesertOctavian.V137.ck_orthogonal
#print axioms DesertOctavian.V137.ck_input_norm
#print axioms DesertOctavian.V137.ck_output_norm
#print axioms DesertOctavian.V137.ck_twist_normSq
#print axioms DesertOctavian.V137.ck_twist_cm2
#print axioms DesertOctavian.V137.ck_twist_cm3
#print axioms DesertOctavian.V137.ck_twist_cm6
#print axioms DesertOctavian.V137.ck_twist_profile
#print axioms DesertOctavian.V137.ckTwistLinear
#print axioms DesertOctavian.V137.ckOperator
#print axioms DesertOctavian.V137.ckOperator_apply
#print axioms DesertOctavian.V137.ckOperator_balanced
#print axioms DesertOctavian.V137.ck_inverse_composition
#print axioms DesertOctavian.V137.ckOperator_norm
#print axioms DesertOctavian.V137.ck_balanced_u_ne_zero
#print axioms DesertOctavian.V137.ck_gram_positive
#print axioms DesertOctavian.V137.ck_input_plane
#print axioms DesertOctavian.V137.ck_represented_input_iff
#print axioms DesertOctavian.V137.ck_factor_swap
#print axioms DesertOctavian.V137.ck_forced_output
#print axioms DesertOctavian.V137.ck_swap_operator
#print axioms DesertOctavian.V137.ck_represented_pair_iff
#print axioms DesertOctavian.V137.ck_swap_composition
#print axioms DesertOctavian.V137.ck_swap_profile
#print axioms DesertOctavian.V137.integer_add
#print axioms DesertOctavian.V137.integer_sub
#print axioms DesertOctavian.V137.integer_add_iff_right
#print axioms DesertOctavian.V137.square_mod_two
#print axioms DesertOctavian.V137.primitive_balance_odd
#print axioms DesertOctavian.V137.primitive_balance_coprime
#print axioms DesertOctavian.V137.conicDelta
#print axioms DesertOctavian.V137.conicMesh
#print axioms DesertOctavian.V137.primitive_ck_pair_lattice_iff
#print axioms DesertOctavian.V137.square_mod_four
#print axioms DesertOctavian.V137.primitive_conic_odd
#print axioms DesertOctavian.V137.conic_delta_one_or_three
#print axioms DesertOctavian.V137.square_mod_three_zero
#print axioms DesertOctavian.V137.conic_denominator_three
#print axioms DesertOctavian.V137.primitive_balance_not_three
#print axioms DesertOctavian.V137.primitive_conic_not_three
#print axioms DesertOctavian.V137.conic_delta_three_iff
#print axioms DesertOctavian.V137.opposite_conic_delta_product
#print axioms DesertOctavian.V137.gcd_conic_three
#print axioms DesertOctavian.V137.primitive_conic_mesh_eq
#print axioms DesertOctavian.V137.opposite_conic_mesh_ratio
#print axioms DesertOctavian.V137.conicMesh_pos
#print axioms DesertOctavian.V137.rational_conic_unit
#print axioms DesertOctavian.V137.primitive_ck_outer_ne_zero
#print axioms DesertOctavian.V137.primitive_ck_represented_lattice_iff
#print axioms DesertOctavian.V137.ck_mesh_input_norm
#print axioms DesertOctavian.V137.ck_mesh_output_norm
#print axioms DesertOctavian.V137.ckMinimumNorm
#print axioms DesertOctavian.V137.ckMinimumNorm_pos
#print axioms DesertOctavian.V137.ck_mesh_input_ne_zero_iff
#print axioms DesertOctavian.V137.ck_return_norm_lower_bound
#print axioms DesertOctavian.V137.ck_attained_least_return_norm
#print axioms DesertOctavian.V137.opposite_ck_minimum_ratio

-- Every private finite calculation and assembly helper.
-- Lean's #print axioms uses this same collector. Numeric name components
-- require Name.num; reject any missing constant before collecting axioms.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_decomposition_0,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_decomposition_1,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_decomposition_2,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_decomposition_3,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_decomposition_4,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_decomposition_5,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_decomposition_6,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_decomposition_7,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_swap_0,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_swap_1,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_swap_2,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_swap_3,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_swap_4,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_swap_5,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_swap_6,
    Lean.Name.append (Lean.Name.num `_private.Operator 0) `DesertOctavian.V137.ck_swap_7,
    Lean.Name.append (Lean.Name.num `_private.ReturnLaw 0) `DesertOctavian.V137.integer_pair_sq_one]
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
#print axioms DesertOctavian.V133.gram2
#print axioms DesertOctavian.V133.factorization_iff_plane
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.normalizedActualOuter
#print axioms DesertOctavian.V134.outer_square
#print axioms DesertOctavian.V134.normalized_representation_iff
#print axioms DesertOctavian.V134.normalized_representation_output
#print axioms DesertOctavian.V135.InOriginalLattice
#print axioms DesertOctavian.V135.IsInteger
#print axioms DesertOctavian.V135.integer_of_coprime_products
#print axioms DesertOctavian.V135.integer_denominator_iff
#print axioms DesertOctavian.V135.returnMesh
#print axioms DesertOctavian.V136.integer_gcd_iff
#print axioms Int.gcd_eq_gcd_ab
#print axioms Int.gcd_dvd_left
#print axioms Int.gcd_dvd_right
#print axioms Int.gcd_mul_right
#print axioms Int.dvd_gcd_iff
#print axioms Int.isCoprime_iff_gcd_eq_one
