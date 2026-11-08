import HyperplaneIdentity

-- Every authored public declaration.
#print axioms DesertOctavian.V155.PureSupport
#print axioms DesertOctavian.V155.pure_outer
#print axioms DesertOctavian.V155.raw_pure_operator
#print axioms DesertOctavian.V155.pure_normSq
#print axioms DesertOctavian.V155.pure_cross_moduli
#print axioms DesertOctavian.V155.pure_symmetric_formula
#print axioms DesertOctavian.V155.actual_pure_operator
#print axioms DesertOctavian.V155.actual_pure_symmetric_formula
#print axioms DesertOctavian.V155.pure_scalar_iff
#print axioms DesertOctavian.V155.actual_pure_scalar_iff
#print axioms DesertOctavian.V155.pure_fieldUnit_iff
#print axioms DesertOctavian.V155.HyperplaneKernel
#print axioms DesertOctavian.V155.HyperplaneUnitEquations
#print axioms DesertOctavian.V155.actual_hyperplane_scalar_iff
#print axioms DesertOctavian.V155.hyperplane_cross
#print axioms DesertOctavian.V155.hyperplane_moduli
#print axioms DesertOctavian.V155.hyperplane_fieldUnit_iff
#print axioms DesertOctavian.V155.actual_hyperplane_fieldUnit_iff
#print axioms DesertOctavian.V155.actual_hyperplane_symmetric_formula
#print axioms DesertOctavian.V155.actual_hyperplane_scalar_value

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_outer_row_0,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_outer_row_1,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_outer_row_2,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_outer_row_3,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_outer_row_4,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_outer_row_5,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_outer_row_6,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_outer_row_7,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.field_smul_right_0,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.field_smul_right_1,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.field_smul_right_2,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.field_smul_right_3,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.field_smul_right_4,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.field_smul_right_5,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.field_smul_right_6,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.field_smul_right_7,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.field_smul_right,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_entry_00,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_entry_22,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_entry_01,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_entry_06,
    Lean.Name.append (Lean.Name.num `_private.PureOuter 0) `DesertOctavian.V155.pure_entry_07]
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
#print axioms DesertOctavian.V153.BoundaryConstraints
#print axioms DesertOctavian.V153.actual_boundary_scalar_iff
#print axioms DesertOctavian.V153.actual_boundary_symmetric_formula
#print axioms DesertOctavian.V154.ZeroProducts
#print axioms DesertOctavian.V154.products_cross
#print axioms DesertOctavian.V154.fieldUnit_iff_modulus
#print axioms DesertOctavian.V154.actual_zero_scalar_iff
#print axioms DesertOctavian.V154.actual_zero_symmetric_formula
