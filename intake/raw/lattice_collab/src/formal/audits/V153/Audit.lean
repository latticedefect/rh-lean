import BoundaryAdmission

-- Every authored public declaration.
#print axioms DesertOctavian.V153.BoundaryConstraints
#print axioms DesertOctavian.V153.raw_boundary_sym
#print axioms DesertOctavian.V153.raw_boundary_symmetric_formula
#print axioms DesertOctavian.V153.raw_boundary_necessity
#print axioms DesertOctavian.V153.raw_boundary_scalar_iff
#print axioms DesertOctavian.V153.boundaryMultiplier
#print axioms DesertOctavian.V153.boundaryMultiplier_field_product
#print axioms DesertOctavian.V153.boundaryMultiplier_eq_of_support
#print axioms DesertOctavian.V153.boundaryMultiplier_fieldUnit_iff
#print axioms DesertOctavian.V153.boundary_fieldUnit_iff_of_support
#print axioms DesertOctavian.V153.actual_boundary_scalar_iff
#print axioms DesertOctavian.V153.actual_boundary_symmetric_formula
#print axioms DesertOctavian.V153.actual_boundary_fieldUnit_iff
#print axioms DesertOctavian.V153.boundaryWitnessOuter
#print axioms DesertOctavian.V153.boundaryWitnessUnit
#print axioms DesertOctavian.V153.boundaryWitness_geometry
#print axioms DesertOctavian.V153.boundaryWitness_constraints
#print axioms DesertOctavian.V153.boundaryWitness_admission
#print axioms DesertOctavian.V153.boundaryWitness_beyond_generic
#print axioms DesertOctavian.V153.boundaryWitness_symmetric_scalar

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_entry_06,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_entry_17,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_entry_24,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_entry_35,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_04,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_mixed1,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_44,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_03,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_alpha2,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_05,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_55,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_01,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_alpha3,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_mixed3,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_02,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.reduced_77,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.boundary_sym_0,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.boundary_sym_1,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.boundary_sym_2,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.boundary_sym_3,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.boundary_sym_4,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.boundary_sym_5,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.boundary_sym_6,
    Lean.Name.append (Lean.Name.num `_private.BoundaryIdentity 0) `DesertOctavian.V153.boundary_sym_7,
    Lean.Name.append (Lean.Name.num `_private.BoundaryAdmission 0) `DesertOctavian.V153.scalar_smul_iff,
    Lean.Name.append (Lean.Name.num `_private.BoundaryAdmission 0) `DesertOctavian.V153.boundaryWitness_values]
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
