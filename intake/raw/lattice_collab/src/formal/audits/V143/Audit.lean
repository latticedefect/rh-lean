import CircularReturn

-- Every authored public declaration.
#print axioms DesertOctavian.V143.rawIdentityOperator
#print axioms DesertOctavian.V143.identityF
#print axioms DesertOctavian.V143.identityConstraints
#print axioms DesertOctavian.V143.rawIdentityOperator_balanced
#print axioms DesertOctavian.V143.raw_identity_scalar_iff_constraints
#print axioms DesertOctavian.V143.raw_identity_kernel_skew
#print axioms DesertOctavian.V143.identityOperator
#print axioms DesertOctavian.V143.identity_scalar_iff_constraints
#print axioms DesertOctavian.V143.identity_kernel_skew
#print axioms DesertOctavian.V143.identity_constraints_iff_circle
#print axioms DesertOctavian.V143.identity_scalar_iff_circle_field
#print axioms DesertOctavian.V143.fieldUnit_circle_iff
#print axioms DesertOctavian.V143.identity_scalar_iff_circle
#print axioms DesertOctavian.V143.identity_admissible_iff
#print axioms DesertOctavian.V143.identity_circle_apply
#print axioms DesertOctavian.V143.circular_core_with_imbalance
#print axioms DesertOctavian.V143.circular_core_transport
#print axioms DesertOctavian.V143.negative_clock_field_product
#print axioms DesertOctavian.V143.circularTauOperator
#print axioms DesertOctavian.V143.circularTau_transport
#print axioms DesertOctavian.V143.circularTau_inverse_transport
#print axioms DesertOctavian.V143.fieldUnit_negative_clock_iff
#print axioms DesertOctavian.V143.circularTau_admissible_iff
#print axioms DesertOctavian.V143.identity_pair_iff
#print axioms DesertOctavian.V143.identity_integer_circle
#print axioms DesertOctavian.V143.identity_pair_norm
#print axioms DesertOctavian.V143.identity_lattice_mesh_iff
#print axioms DesertOctavian.V143.identity_mesh_norm
#print axioms DesertOctavian.V143.circularTau_lattice_return_transport
#print axioms DesertOctavian.V143.circularTau_minimum_transport

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.kernelOuter,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.kernelWeight,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.kernelBasis,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.kernelMatrix,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.kernelSym,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.fin8_sum,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.kernelCore,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.outer_balance_0,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.outer_balance_1,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.outer_balance_2,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.outer_balance_3,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.outer_balance_4,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.outer_balance_5,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.outer_balance_6,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.outer_balance_7,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.outer_balanced,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_matrix_0,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_matrix_1,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_matrix_2,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_matrix_3,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_matrix_4,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_matrix_5,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_matrix_6,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_matrix_7,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.matrix_sym_0,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.matrix_sym_1,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.matrix_sym_2,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.matrix_sym_3,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.matrix_sym_4,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.matrix_sym_5,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.matrix_sym_6,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.matrix_sym_7,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.matrix_sym,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.inner_sum,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_symmetric_formula,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_basis,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.kernelSym_zero,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.core_scalar_iff,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.weightedInner_smul_left,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.scalar_smul_iff,
    Lean.Name.append (Lean.Name.num `_private.CircularKernel 0) `DesertOctavian.V143.pair_zero,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.conjugate_add,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.conjugate_smul,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.conjugate_tau,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.conjugate_clock,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.negative_clock_move,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.conjugate_neg,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.field_mul_neg_both_0,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.field_mul_neg_both_1,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.field_mul_neg_both_2,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.field_mul_neg_both_3,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.field_mul_neg_both_4,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.field_mul_neg_both_5,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.field_mul_neg_both_6,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.field_mul_neg_both_7,
    Lean.Name.append (Lean.Name.num `_private.CircularTransport 0) `DesertOctavian.V143.field_mul_neg_both,
    Lean.Name.append (Lean.Name.num `_private.CircularReturn 0) `DesertOctavian.V143.outer_ne_of_s]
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
#print axioms DesertOctavian.V134.h
#print axioms DesertOctavian.V134.normalizedOuter
#print axioms DesertOctavian.V134.normalized_representation_output
#print axioms DesertOctavian.V135.InOriginalLattice
#print axioms DesertOctavian.V135.quaternion_lattice_iff
#print axioms DesertOctavian.V135.represented_iff_inFactor
#print axioms DesertOctavian.V135.forced_output_swap
#print axioms DesertOctavian.V135.swap_operator
#print axioms DesertOctavian.V135.swap_norm
#print axioms DesertOctavian.V136.full_pair_mesh_iff
#print axioms DesertOctavian.V136.balanced_content_ne_zero
#print axioms DesertOctavian.V136.full_mesh_norm
#print axioms DesertOctavian.V136.returnContent
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V139.IsReturnMinimum
#print axioms DesertOctavian.V142.tau_core_transport_with_imbalance
#print axioms DesertOctavian.V142.galoisOuter_normSq
#print axioms DesertOctavian.V142.galoisOuter_lattice_iff
#print axioms DesertOctavian.V142.clockField
#print axioms DesertOctavian.V142.tauH
