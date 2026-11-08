import NegativeAdmission

-- Every authored public declaration.
#print axioms DesertOctavian.V146.galoisSign
#print axioms DesertOctavian.V146.galoisMap
#print axioms DesertOctavian.V146.alphaCoordinates
#print axioms DesertOctavian.V146.rawNegativeOperator
#print axioms DesertOctavian.V146.alphaOperator
#print axioms DesertOctavian.V146.negativeConstraints
#print axioms DesertOctavian.V146.negativeOperator
#print axioms DesertOctavian.V146.alphaInverse
#print axioms DesertOctavian.V146.ScalarFieldProduct
#print axioms DesertOctavian.V146.alpha_coordinates
#print axioms DesertOctavian.V146.alpha_field_product
#print axioms DesertOctavian.V146.alpha_inverse_numerator
#print axioms DesertOctavian.V146.alpha_inverse_numerator_left
#print axioms DesertOctavian.V146.negativeInterior
#print axioms DesertOctavian.V146.negativeW
#print axioms DesertOctavian.V146.negativeB4
#print axioms DesertOctavian.V146.negativeB5
#print axioms DesertOctavian.V146.negativeInterior_product
#print axioms DesertOctavian.V146.negativeW_product
#print axioms DesertOctavian.V146.negativeB4_product
#print axioms DesertOctavian.V146.negativeB5_product
#print axioms DesertOctavian.V146.alphaInverse_alphaCoordinates
#print axioms DesertOctavian.V146.alphaCoordinates_alphaInverse
#print axioms DesertOctavian.V146.fieldUnit_iff_alpha
#print axioms DesertOctavian.V146.scalarFieldProduct_inverse_iff
#print axioms DesertOctavian.V146.negativeInterior_unit_iff
#print axioms DesertOctavian.V146.negativeInterior_admission_iff
#print axioms DesertOctavian.V146.alpha_scalar_formula
#print axioms DesertOctavian.V146.alpha_scalar_iff_constraints
#print axioms DesertOctavian.V146.rawNegativeOperator_balanced
#print axioms DesertOctavian.V146.raw_negative_scalar_iff_constraints
#print axioms DesertOctavian.V146.negative_scalar_iff_constraints
#print axioms DesertOctavian.V146.negative_scalar_formula
#print axioms DesertOctavian.V146.negative_interior_constraints_iff
#print axioms DesertOctavian.V146.negativeInterior_constraints
#print axioms DesertOctavian.V146.negative_positive_zero_iff
#print axioms DesertOctavian.V146.negative_W_constraints_iff
#print axioms DesertOctavian.V146.negative_B4_constraints_iff
#print axioms DesertOctavian.V146.negative_B5_constraints_iff
#print axioms DesertOctavian.V146.negativeW_unit_iff
#print axioms DesertOctavian.V146.negativeB4_unit_iff
#print axioms DesertOctavian.V146.negativeB5_unit_iff
#print axioms DesertOctavian.V146.negativeW_witness
#print axioms DesertOctavian.V146.negative_interior_units_iff
#print axioms DesertOctavian.V146.negative_W_units_iff
#print axioms DesertOctavian.V146.negative_B4_units_iff
#print axioms DesertOctavian.V146.negative_B5_units_iff
#print axioms DesertOctavian.V146.negative_positive_alpha_admission_iff
#print axioms DesertOctavian.V146.negative_negative_alpha_admission_iff
#print axioms DesertOctavian.V146.rational_balanced_U_ne_zero
#print axioms DesertOctavian.V146.negative_actual_unit_iff_alpha
#print axioms DesertOctavian.V146.negative_admission_iff_alpha
#print axioms DesertOctavian.V146.negative_admission_iff
#print axioms DesertOctavian.V146.negative_conic_rescaling_iff
#print axioms DesertOctavian.V146.negative_rational_admission_iff
#print axioms DesertOctavian.V146.negative_interior_actual_units_iff
#print axioms DesertOctavian.V146.negative_W_actual_units_iff
#print axioms DesertOctavian.V146.negative_B4_actual_units_iff
#print axioms DesertOctavian.V146.negative_B5_actual_units_iff

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.alpha_product_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.alpha_product_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.alpha_product_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.alpha_product_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.alpha_product_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.alpha_product_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.alpha_product_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.alpha_product_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.alphaCoordinates_smul,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.negativeB5_product_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeUnit 0) `DesertOctavian.V146.negativeB5_product_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.kernelWeight,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.kernelBasis,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alphaMatrix,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alphaDefect,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alphaSym,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.fin8_sum,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alphaCore,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_core_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_core_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_core_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_core_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_core_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_core_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_core_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_core_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alphaOperator_eq_core,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_false_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_false_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_false_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_false_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_false_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_false_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_false_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_false_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_true_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_true_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_true_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_true_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_true_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_true_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_true_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_false_true_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_false_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_false_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_false_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_false_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_false_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_false_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_false_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_false_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_true_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_true_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_true_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_true_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_true_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_true_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_true_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym_true_true_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.matrix_sym,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.inner_sum,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.core_symmetric_formula,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.core_basis,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.defect_zero_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.defect_zero_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.defect_zero_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.defect_zero_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.defect_zero,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_necessary_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_necessary_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_necessary_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeKernel 0) `DesertOctavian.V146.alpha_necessary_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.negativeOuter,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.outer_balance_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.outer_balance_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.outer_balance_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.outer_balance_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.outer_balance_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.outer_balance_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.outer_balance_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.outer_balance_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.outer_balanced,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_0_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_0_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_0_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_0_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_1_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_1_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_1_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_1_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_2_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_2_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_2_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_2_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_3_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_3_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_3_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_3_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_4_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_4_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_4_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_4_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_5_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_5_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_5_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_5_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_6_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_6_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_6_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_6_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_7_false_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_7_false_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_7_true_false,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_7_true_true,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.alpha_bridge_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.weightedInner_smul_left,
    Lean.Name.append (Lean.Name.num `_private.NegativeBridge 0) `DesertOctavian.V146.scalar_smul_iff,
    Lean.Name.append (Lean.Name.num `_private.NegativeAdmission 0) `DesertOctavian.V146.scalarFieldProduct_ne_zero,
    Lean.Name.append (Lean.Name.num `_private.NegativeAdmission 0) `DesertOctavian.V146.boundary_active_ne_zero]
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
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.fieldMul
#print axioms DesertOctavian.fieldConj
#print axioms DesertOctavian.V134.h
#print axioms DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V134.normSq_quaternion
#print axioms DesertOctavian.V133.weightedInner
#print axioms DesertOctavian.V133.weightedInner_comm
#print axioms DesertOctavian.V133.weightedInner_smul_right
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.ScalarSymmetric
