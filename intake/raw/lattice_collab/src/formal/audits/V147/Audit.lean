import NegativePairs

-- Every authored public declaration.
#print axioms DesertOctavian.V147.conicWeight
#print axioms DesertOctavian.V147.conicAlpha
#print axioms DesertOctavian.V147.negativeI
#print axioms DesertOctavian.V147.negativeJ
#print axioms DesertOctavian.V147.conicAlpha_operator
#print axioms DesertOctavian.V147.negativeI_norm
#print axioms DesertOctavian.V147.negativeJ_norm
#print axioms DesertOctavian.V147.negative_factors_equal_norm
#print axioms DesertOctavian.V147.negative_operator_factors
#print axioms DesertOctavian.V147.negative_actual_conic_labels
#print axioms DesertOctavian.V147.negative_conic_actual_unit
#print axioms DesertOctavian.V147.negative_actual_conic_iff
#print axioms DesertOctavian.V147.negative_interior_kappa
#print axioms DesertOctavian.V147.negative_actual_factorization
#print axioms DesertOctavian.V147.negative_rational_factorization
#print axioms DesertOctavian.V147.negative_gram
#print axioms DesertOctavian.V147.negative_gram_positive
#print axioms DesertOctavian.V147.negative_factor_isometry
#print axioms DesertOctavian.V147.negative_operator_norm
#print axioms DesertOctavian.V147.negative_pair_iff
#print axioms DesertOctavian.V147.negative_pair_norm
#print axioms DesertOctavian.V147.negative_actual_pairs
#print axioms DesertOctavian.V147.negative_actual_pairs_all_signs

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_false_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_false_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_false_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_false_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_false_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_false_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_false_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_false_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_true_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_true_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_true_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_true_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_true_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_true_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_true_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_false_true_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_false_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_false_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_false_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_false_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_false_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_false_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_false_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_false_7,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_true_0,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_true_1,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_true_2,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_true_3,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_true_4,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_true_5,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_true_6,
    Lean.Name.append (Lean.Name.num `_private.NegativeFactors 0) `DesertOctavian.V147.conicAlpha_operator_true_true_7]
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
