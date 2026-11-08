import ZeroAdmission

-- Every authored public declaration.
#print axioms DesertOctavian.V154.ZeroPaired
#print axioms DesertOctavian.V154.raw_zero_trace
#print axioms DesertOctavian.V154.raw_zero_sym
#print axioms DesertOctavian.V154.raw_zero_symmetric_formula
#print axioms DesertOctavian.V154.raw_zero_necessity
#print axioms DesertOctavian.V154.raw_zero_scalar_iff
#print axioms DesertOctavian.V154.determinantP
#print axioms DesertOctavian.V154.determinantQ
#print axioms DesertOctavian.V154.determinantR
#print axioms DesertOctavian.V154.determinant_norm_identity
#print axioms DesertOctavian.V154.ZeroProducts
#print axioms DesertOctavian.V154.ZeroCrossProducts
#print axioms DesertOctavian.V154.products_paired
#print axioms DesertOctavian.V154.paired_products
#print axioms DesertOctavian.V154.paired_cross
#print axioms DesertOctavian.V154.paired_iff_products
#print axioms DesertOctavian.V154.products_cross
#print axioms DesertOctavian.V154.fieldUnit_iff_modulus
#print axioms DesertOctavian.V154.actual_identity_scalar_iff_raw
#print axioms DesertOctavian.V154.zero_cross_moduli
#print axioms DesertOctavian.V154.actual_zero_scalar_iff
#print axioms DesertOctavian.V154.zero_fieldUnit_iff
#print axioms DesertOctavian.V154.actual_zero_fieldUnit_iff
#print axioms DesertOctavian.V154.actual_zero_symmetric_formula
#print axioms DesertOctavian.V154.sector35Outer
#print axioms DesertOctavian.V154.sector35Unit
#print axioms DesertOctavian.V154.sector17Outer
#print axioms DesertOctavian.V154.sector17Unit
#print axioms DesertOctavian.V154.sector35_geometry
#print axioms DesertOctavian.V154.sector17_geometry
#print axioms DesertOctavian.V154.sector35_products
#print axioms DesertOctavian.V154.sector17_products
#print axioms DesertOctavian.V154.sector35_admission
#print axioms DesertOctavian.V154.sector17_admission
#print axioms DesertOctavian.V154.sector35_beyond_generic
#print axioms DesertOctavian.V154.sector17_beyond_generic

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_row_0,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_row_1,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_row_2,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_row_3,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_row_4,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_row_5,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_row_6,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_row_7,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g1,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g2,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g3,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g4,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g5,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g6,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g7,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g8,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g9,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g10,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g11,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_extract_g12,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_diagonal_pair_06,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_diagonal_pair_17,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_diagonal_pair_24,
    Lean.Name.append (Lean.Name.num `_private.ZeroCoordinate 0) `DesertOctavian.V154.zero_diagonal_pair_35,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_1,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_2,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_3,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_4,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_5,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_6,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_7,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_8,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_9,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_10,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_11,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_12,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_13,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_14,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_15,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_16,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_17,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_18,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_19,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_20,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_21,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_22,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_23,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.product_certificate_24,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_1,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_2,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_3,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_4,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_5,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_6,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_7,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_8,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_9,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_10,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_11,
    Lean.Name.append (Lean.Name.num `_private.ZeroDecoupling 0) `DesertOctavian.V154.cross_certificate_12,
    Lean.Name.append (Lean.Name.num `_private.ZeroAdmission 0) `DesertOctavian.V154.scalar_smul_iff,
    Lean.Name.append (Lean.Name.num `_private.ZeroAdmission 0) `DesertOctavian.V154.sector35_values,
    Lean.Name.append (Lean.Name.num `_private.ZeroAdmission 0) `DesertOctavian.V154.sector17_values]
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
#print axioms DesertOctavian.fieldMul
#print axioms DesertOctavian.fieldConj
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.octConj_involutive
#print axioms DesertOctavian.star_smul_left
#print axioms DesertOctavian.star_smul_right
#print axioms DesertOctavian.V133.weightedInner
#print axioms DesertOctavian.V133.coordinateBasis
#print axioms DesertOctavian.V133.weightedInner_star
#print axioms DesertOctavian.V133.weightedInner_smul_left
#print axioms DesertOctavian.V133.weightedInner_smul_right
#print axioms DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.radialImbalance
#print axioms DesertOctavian.V134.Balanced
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V146.galoisMap
#print axioms DesertOctavian.V151.admissionOperator
#print axioms DesertOctavian.V152.rawIdentityOperator
#print axioms DesertOctavian.V152.rawIdentitySym
#print axioms DesertOctavian.V152.rawIdentityConstraint
#print axioms DesertOctavian.V152.identity_constraint_certificate
#print axioms DesertOctavian.V152.rawIdentitySym_inner
#print axioms DesertOctavian.V152.raw_constraints_of_scalar
#print axioms DesertOctavian.V152.admissionOperator_identity
#print axioms DesertOctavian.fieldModulus_coordinates
#print axioms DesertOctavian.cm2
#print axioms DesertOctavian.cm3
#print axioms DesertOctavian.cm6
