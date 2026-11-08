import DefectKernel

-- Every authored public declaration.
#print axioms DesertOctavian.V133.weightedInner
#print axioms DesertOctavian.V133.weightedInner_self
#print axioms DesertOctavian.V133.weightedInner_comm
#print axioms DesertOctavian.V133.weightedInner_add_right
#print axioms DesertOctavian.V133.weightedInner_smul_right
#print axioms DesertOctavian.V133.normSq_add
#print axioms DesertOctavian.V133.weightedInner_star
#print axioms DesertOctavian.V133.paired_star
#print axioms DesertOctavian.V133.pairOperator
#print axioms DesertOctavian.V133.pairOperator_apply
#print axioms DesertOctavian.V133.pairOperator_sum
#print axioms DesertOctavian.V133.pairOperator_comp_reverse
#print axioms DesertOctavian.V133.pairOperator_quadratic
#print axioms DesertOctavian.V133.pairOperator_adjoint
#print axioms DesertOctavian.V133.pairOperator_symmetric_part
#print axioms DesertOctavian.V133.represented_symmetric_part
#print axioms DesertOctavian.V133.coordinateBasis
#print axioms DesertOctavian.V133.coordinateBasis_eq
#print axioms DesertOctavian.V133.weightedBasisSum
#print axioms DesertOctavian.V133.inverseWeightSix
#print axioms DesertOctavian.V133.weightedBasisSum_eq_sum
#print axioms DesertOctavian.V133.coordinate_expansion
#print axioms DesertOctavian.V133.star_add_left
#print axioms DesertOctavian.V133.trace_four_pair
#print axioms DesertOctavian.V133.gram3
#print axioms DesertOctavian.V133.continuationDefect
#print axioms DesertOctavian.V133.defectLinear
#print axioms DesertOctavian.V133.defectEnergy
#print axioms DesertOctavian.V133.normSq_sub
#print axioms DesertOctavian.V133.weightedInner_star_both
#print axioms DesertOctavian.V133.inner_pair_first
#print axioms DesertOctavian.V133.inner_pair_second
#print axioms DesertOctavian.V133.inner_pair_self_twice
#print axioms DesertOctavian.V133.weightedBasisSum_sub
#print axioms DesertOctavian.V133.weightedBasisSum_mul
#print axioms DesertOctavian.V133.weightedBasisSum_normSq
#print axioms DesertOctavian.V133.defectEnergy_eq_gram3
#print axioms DesertOctavian.V133.weightedBasisSum_normSq_eq_zero_iff
#print axioms DesertOctavian.V133.defectEnergy_eq_zero_iff
#print axioms DesertOctavian.V133.defect_zero_iff_gram3
#print axioms DesertOctavian.V133.factorization_iff_gram3
#print axioms DesertOctavian.V133.gram2
#print axioms DesertOctavian.V133.weightedInner_smul_left
#print axioms DesertOctavian.V133.weightedInner_sub_left
#print axioms DesertOctavian.V133.normSq_three_combination
#print axioms DesertOctavian.V133.projection_residual_norm
#print axioms DesertOctavian.V133.gram3_linear_combination
#print axioms DesertOctavian.V133.factorization_iff_plane
#print axioms DesertOctavian.V133.defectEnergy_projection_residual
#print axioms DesertOctavian.V133.two_vector_residual_norm
#print axioms DesertOctavian.V133.gram2_nonneg
#print axioms DesertOctavian.V133.factorization_of_gram2_zero

-- Every private finite calculation and assembly helper.
-- Lean's #print axioms uses this same collector. Numeric name components
-- require Name.num; reject any missing constant before collecting axioms.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.traceFourLinear,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.traceFormulaLinear,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.basisProductIndex,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.basisProductPairing,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_0_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_0_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_0_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_0_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_0_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_0_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_0_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_0_7,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_1_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_1_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_1_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_1_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_1_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_1_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_1_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_1_7,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_2_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_2_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_2_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_2_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_2_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_2_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_2_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_2_7,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_3_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_3_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_3_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_3_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_3_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_3_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_3_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_3_7,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_4_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_4_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_4_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_4_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_4_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_4_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_4_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_4_7,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_5_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_5_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_5_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_5_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_5_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_5_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_5_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_5_7,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_6_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_6_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_6_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_6_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_6_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_6_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_6_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_6_7,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_7_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_7_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_7_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_7_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_7_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_7_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_7_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_7_7,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product_7,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.weightedInner_basis_product,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.trace_four_pair_basis_0,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.trace_four_pair_basis_1,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.trace_four_pair_basis_2,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.trace_four_pair_basis_3,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.trace_four_pair_basis_4,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.trace_four_pair_basis_5,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.trace_four_pair_basis_6,
    Lean.Name.append (Lean.Name.num `_private.Defect 0) `DesertOctavian.V133.trace_four_pair_basis_7,
    Lean.Name.append (Lean.Name.num `_private.DefectEnergy 0) `DesertOctavian.V133.star_basis_zero,
    Lean.Name.append (Lean.Name.num `_private.DefectEnergy 0) `DesertOctavian.V133.weightedInner_zero_conj]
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
#print axioms DesertOctavian.star_intCast
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.normSq_int_eq
#print axioms DesertOctavian.normSq_intCast
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.octConj_involutive
#print axioms DesertOctavian.star_octConj_left
#print axioms DesertOctavian.star_octConj_right
#print axioms DesertOctavian.star_add_right
#print axioms DesertOctavian.star_smul_right
#print axioms DesertOctavian.star_smul_left
#print axioms DesertOctavian.normSq_star
#print axioms DesertOctavian.normSq_smul
#print axioms DesertOctavian.normSq_nonneg
#print axioms DesertOctavian.normSq_eq_zero_iff
#print axioms DesertOctavian.normSq_pos
