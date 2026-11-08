import SliceAdmission

-- Every authored public declaration.
#print axioms DesertOctavian.V156.SliceOuter
#print axioms DesertOctavian.V156.SliceKernel
#print axioms DesertOctavian.V156.slice_normSq
#print axioms DesertOctavian.V156.raw_slice_sym
#print axioms DesertOctavian.V156.raw_slice_symmetric_formula
#print axioms DesertOctavian.V156.raw_slice_necessity
#print axioms DesertOctavian.V156.raw_slice_scalar_iff
#print axioms DesertOctavian.V156.KnownLocusKernel
#print axioms DesertOctavian.V156.actual_slice_scalar_iff
#print axioms DesertOctavian.V156.slice_fieldUnit_iff
#print axioms DesertOctavian.V156.actual_slice_fieldUnit_iff
#print axioms DesertOctavian.V156.actual_slice_symmetric_formula
#print axioms DesertOctavian.V156.actual_slice_scalar_value
#print axioms DesertOctavian.V156.actual_known_locus_scalar_iff
#print axioms DesertOctavian.V156.known_locus_fieldUnit_iff
#print axioms DesertOctavian.V156.actual_known_locus_fieldUnit_iff
#print axioms DesertOctavian.V156.actual_known_locus_symmetric_formula
#print axioms DesertOctavian.V156.actual_known_locus_scalar_value

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_extract_g1,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_extract_g2,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_extract_g3,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_extract_g4,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_extract_g5,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_extract_g6,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_extract_g7,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_sym_row_0,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_sym_row_1,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_sym_row_2,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_sym_row_3,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_sym_row_4,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_sym_row_5,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_sym_row_6,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_sym_row_7,
    Lean.Name.append (Lean.Name.num `_private.SliceKernel 0) `DesertOctavian.V156.slice_pair_vanish]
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
#print axioms DesertOctavian.fieldModulus_coordinates
#print axioms DesertOctavian.cm2
#print axioms DesertOctavian.cm3
#print axioms DesertOctavian.cm6
#print axioms DesertOctavian.V133.weightedInner
#print axioms DesertOctavian.V133.coordinateBasis
#print axioms DesertOctavian.V133.weightedInner_smul_left
#print axioms DesertOctavian.V133.weightedInner_smul_right
#print axioms DesertOctavian.V134.outer
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V146.galoisMap
#print axioms DesertOctavian.V151.admissionOperator
#print axioms DesertOctavian.V152.rawIdentityOperator
#print axioms DesertOctavian.V152.rawIdentitySym
#print axioms DesertOctavian.V152.rawIdentityConstraint
#print axioms DesertOctavian.V152.rawIdentitySym_inner
#print axioms DesertOctavian.V152.raw_constraints_of_scalar
#print axioms DesertOctavian.V152.admissionOperator_identity
#print axioms DesertOctavian.V152.Extra6Support
#print axioms DesertOctavian.V152.support_iff_hyperplane_or_slice
#print axioms DesertOctavian.V154.actual_identity_scalar_iff_raw
#print axioms DesertOctavian.V155.PureSupport
#print axioms DesertOctavian.V155.pure_normSq
#print axioms DesertOctavian.V155.pure_fieldUnit_iff
#print axioms DesertOctavian.V155.HyperplaneKernel
#print axioms DesertOctavian.V155.HyperplaneUnitEquations
#print axioms DesertOctavian.V155.actual_hyperplane_scalar_iff
#print axioms DesertOctavian.V155.hyperplane_fieldUnit_iff
#print axioms DesertOctavian.V155.actual_hyperplane_symmetric_formula
