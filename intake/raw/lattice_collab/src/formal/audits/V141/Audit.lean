import GenericReturn

-- Every authored public declaration.
#print axioms DesertOctavian.V141.rational_primitive_four
#print axioms DesertOctavian.V141.bezout_four_integrality_iff
#print axioms DesertOctavian.V141.rational_four_integrality_iff
#print axioms DesertOctavian.V141.rational_four_normalization
#print axioms DesertOctavian.V141.generic_pair_integer_tests
#print axioms DesertOctavian.V141.generic_square_lattice_iff
#print axioms DesertOctavian.V141.generic_square_mesh_iff
#print axioms DesertOctavian.V141.generic_content_identity
#print axioms DesertOctavian.V141.generic_content_even
#print axioms DesertOctavian.V141.rational_generic_data
#print axioms DesertOctavian.V141.genericMeshInput
#print axioms DesertOctavian.V141.genericMeshOutput
#print axioms DesertOctavian.V141.generic_lattice_return_iff
#print axioms DesertOctavian.V141.generic_mesh_norms
#print axioms DesertOctavian.V141.generic_return_minimum
#print axioms DesertOctavian.V141.generic_mesh_labels_unique
#print axioms DesertOctavian.V141.genericRatCast
#print axioms DesertOctavian.V141.generic_cast_quaternion
#print axioms DesertOctavian.V141.generic_cast_multiplier
#print axioms DesertOctavian.V141.generic_actual_multiplier
#print axioms DesertOctavian.V141.generic_actual_return_law
#print axioms DesertOctavian.V141.generic34_minimum
#print axioms DesertOctavian.V141.generic17_minimum

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.GenericLattice 0) `DesertOctavian.V141.gi_add,
    Lean.Name.append (Lean.Name.num `_private.GenericLattice 0) `DesertOctavian.V141.gi_sub]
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
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.latticeVec
#print axioms Generations.octB
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V135.InOriginalLattice
#print axioms DesertOctavian.V135.IsInteger
#print axioms DesertOctavian.V135.integer_mul
#print axioms DesertOctavian.V137.square_mod_four
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V138.normalizedConjugateOperator
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.actual_scalar_iff_constraints
#print axioms DesertOctavian.V138.generic_kernel_iff
#print axioms DesertOctavian.V138.fullMultiplier
#print axioms DesertOctavian.V138.full_unit_iff
#print axioms DesertOctavian.V138.fullOperator
#print axioms DesertOctavian.V138.fullIn
#print axioms DesertOctavian.V138.fullOut
#print axioms DesertOctavian.V138.full_pair_lattice_iff
#print axioms DesertOctavian.V138.full_represented_pair_iff
#print axioms DesertOctavian.V138.full_input_norm
#print axioms DesertOctavian.V138.full_output_norm
#print axioms DesertOctavian.V138.full_balanced_U_pos
#print axioms DesertOctavian.V139.rational_primitive_pair
#print axioms DesertOctavian.V139.integer_pair_sq_ge_one
#print axioms DesertOctavian.V139.IsReturnMinimum
#print axioms DesertOctavian.V139.return_minimum_unique
#print axioms Int.isCoprime_iff_gcd_eq_one
