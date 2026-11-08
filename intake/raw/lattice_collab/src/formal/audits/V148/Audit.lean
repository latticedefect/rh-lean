import NegativeComplete
import NegativeRankPairs
import NegativeAxisPairs

-- Every authored public declaration.
#print axioms DesertOctavian.V148.rankOuter
#print axioms DesertOctavian.V148.rankP
#print axioms DesertOctavian.V148.rankR
#print axioms DesertOctavian.V148.rankAlpha
#print axioms DesertOctavian.V148.rankAlpha_operator
#print axioms DesertOctavian.V148.rankP_norm
#print axioms DesertOctavian.V148.rankR_norm
#print axioms DesertOctavian.V148.rank_inner
#print axioms DesertOctavian.V148.negativeW_rank_labels
#print axioms DesertOctavian.V148.negativeB4_rank_labels
#print axioms DesertOctavian.V148.rankAlpha_field_product
#print axioms DesertOctavian.V148.negative_rank_actual_labels
#print axioms DesertOctavian.V148.negative_rank_operator
#print axioms DesertOctavian.V148.negative_rank_equal_factors
#print axioms DesertOctavian.V148.negative_rank_rational_factors
#print axioms DesertOctavian.V148.rankIn
#print axioms DesertOctavian.V148.rankIn_norm
#print axioms DesertOctavian.V148.rank_gram
#print axioms DesertOctavian.V148.rank_output
#print axioms DesertOctavian.V148.rankOut
#print axioms DesertOctavian.V148.rank_isometry_factor
#print axioms DesertOctavian.V148.rank_gram_positive
#print axioms DesertOctavian.V148.rank_pair_norm_formula
#print axioms DesertOctavian.V148.rankIn_positive
#print axioms DesertOctavian.V148.negative_rank_operator_norm
#print axioms DesertOctavian.V148.negative_rank_pair_iff
#print axioms DesertOctavian.V148.negative_rank_explicit_pair_iff
#print axioms DesertOctavian.V148.negative_rank_pair_norm
#print axioms DesertOctavian.V148.negative_rank_actual_pairs
#print axioms DesertOctavian.V148.two_not_rational_square
#print axioms DesertOctavian.V148.B5_rational_one_axis
#print axioms DesertOctavian.V148.axisAlpha
#print axioms DesertOctavian.V148.axisWeight
#print axioms DesertOctavian.V148.axisNorm
#print axioms DesertOctavian.V148.axisI
#print axioms DesertOctavian.V148.axisE
#print axioms DesertOctavian.V148.axisP
#print axioms DesertOctavian.V148.axisNorm_ne_zero
#print axioms DesertOctavian.V148.axisI_norm
#print axioms DesertOctavian.V148.axisP_norm
#print axioms DesertOctavian.V148.axis_alpha_operator
#print axioms DesertOctavian.V148.axis_actual_operator
#print axioms DesertOctavian.V148.B5_rational_actual_labels
#print axioms DesertOctavian.V148.negative_B5_rational_factor_exists
#print axioms DesertOctavian.V148.axis_scalar_actual_operator
#print axioms DesertOctavian.V148.axis_scalar_sign
#print axioms DesertOctavian.V148.axis_gram
#print axioms DesertOctavian.V148.axis_gram_pos
#print axioms DesertOctavian.V148.axis_input_plane_iff
#print axioms DesertOctavian.V148.axis_actual_pair_iff
#print axioms DesertOctavian.V148.axis_actual_operator_norm
#print axioms DesertOctavian.V148.axis_actual_pair_norm
#print axioms DesertOctavian.V148.axis_scalar_actual_pair_iff
#print axioms DesertOctavian.V148.axis_scalar_full8
#print axioms DesertOctavian.V148.negative_balanced_rational_factors
#print axioms DesertOctavian.V148.negative_balanced_rational_factors_nonzero

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_false_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_false_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_false_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_false_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_false_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_false_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_false_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_false_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_true_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_true_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_true_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_true_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_true_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_true_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_true_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_false_true_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_false_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_false_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_false_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_false_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_false_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_false_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_false_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_false_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_true_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_true_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_true_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_true_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_true_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_true_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_true_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankOne 0) `DesertOctavian.V148.rankAlpha_operator_true_true_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_false_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_false_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_false_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_false_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_false_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_false_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_false_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_false_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_true_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_true_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_true_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_true_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_true_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_true_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_true_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeRankPairs 0) `DesertOctavian.V148.rank_output_true_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_0_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_0_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_0_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_0_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_0_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_0_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_0_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_0_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_1_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_1_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_1_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_1_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_1_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_1_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_1_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_1_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_2_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_2_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_2_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_2_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_2_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_2_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_2_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_2_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_3_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_3_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_3_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_3_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_3_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_3_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_3_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_false_3_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_0_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_0_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_0_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_0_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_0_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_0_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_0_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_0_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_1_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_1_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_1_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_1_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_1_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_1_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_1_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_1_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_2_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_2_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_2_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_2_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_2_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_2_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_2_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_2_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_3_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_3_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_3_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_3_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_3_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_3_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_3_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxis 0) `DesertOctavian.V148.axis_alpha_true_3_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxisPairs 0) `DesertOctavian.V148.axisSlope,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxisPairs 0) `DesertOctavian.V148.axisSlope_ne_zero,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxisPairs 0) `DesertOctavian.V148.axis_conjP,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxisPairs 0) `DesertOctavian.V148.plane_change,
    Lean.Name.append (Lean.Name.num `_private.NegativeAxisPairs 0) `DesertOctavian.V148.scalar_pair_iff]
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
#print axioms DesertOctavian.V134.quaternion
#print axioms DesertOctavian.V134.normalized_representation_iff
#print axioms DesertOctavian.V134.normalized_representation_output
#print axioms DesertOctavian.V133.gram2
#print axioms DesertOctavian.V133.factorization_iff_plane
#print axioms DesertOctavian.V133.factorization_of_gram2_zero
#print axioms DesertOctavian.V144.scaled_product_pair_iff
#print axioms DesertOctavian.V144.scaled_product_norm
#print axioms DesertOctavian.V146.negativeOperator
#print axioms DesertOctavian.V146.rawNegativeOperator_balanced
#print axioms DesertOctavian.V146.negative_interior_actual_units_iff
#print axioms DesertOctavian.V146.negative_positive_zero_iff
#print axioms DesertOctavian.V146.negative_rational_admission_iff
#print axioms DesertOctavian.V146.negative_W_actual_units_iff
#print axioms DesertOctavian.V146.negative_B4_actual_units_iff
#print axioms DesertOctavian.V146.negative_B5_actual_units_iff
#print axioms DesertOctavian.V139.matrix_rank_one_iff
#print axioms DesertOctavian.V147.negative_actual_factorization
#print axioms DesertOctavian.V147.negative_interior_kappa
