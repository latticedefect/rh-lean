import OuterWitness

-- Every authored public declaration.
#print axioms DesertOctavian.V152.imaginary6
#print axioms DesertOctavian.V152.anti6
#print axioms DesertOctavian.V152.Extra6Support
#print axioms DesertOctavian.V152.ScalarAnti6
#print axioms DesertOctavian.V152.anti6_of_support
#print axioms DesertOctavian.V152.scalarAnti6_of_support
#print axioms DesertOctavian.V152.weightedInner_outer
#print axioms DesertOctavian.V152.weightedInner_field
#print axioms DesertOctavian.V152.support_of_scalarAnti6
#print axioms DesertOctavian.V152.scalarAnti6_iff_support
#print axioms DesertOctavian.V152.support_iff_hyperplane_or_slice
#print axioms DesertOctavian.V152.scalarAnti6_iff_outer_locus
#print axioms DesertOctavian.V152.identityMultiplier
#print axioms DesertOctavian.V152.transverseSum
#print axioms DesertOctavian.V152.rawIdentityOperator
#print axioms DesertOctavian.V152.rawIdentitySym
#print axioms DesertOctavian.V152.rawIdentityConstraint
#print axioms DesertOctavian.V152.identity_constraint_certificate
#print axioms DesertOctavian.V152.rawIdentitySym_inner
#print axioms DesertOctavian.V152.rawIdentitySym_multiplier
#print axioms DesertOctavian.V152.raw_identity_symmetric_formula
#print axioms DesertOctavian.V152.raw_constraints_of_scalar
#print axioms DesertOctavian.V152.raw_identity_kernel_necessity
#print axioms DesertOctavian.V152.raw_identity_scalar_iff
#print axioms DesertOctavian.V152.identityMultiplier_fieldUnit_iff
#print axioms DesertOctavian.V152.admissionOperator_identity
#print axioms DesertOctavian.V152.actual_identity_symmetric_formula
#print axioms DesertOctavian.V152.actual_identity_scalar_iff
#print axioms DesertOctavian.V152.actual_identity_fieldUnit_iff
#print axioms DesertOctavian.V152.witnessOuter
#print axioms DesertOctavian.V152.witnessUnit
#print axioms DesertOctavian.V152.witness_norm
#print axioms DesertOctavian.V152.witness_hypotheses
#print axioms DesertOctavian.V152.witness_outside_balanced
#print axioms DesertOctavian.V152.witness_admission
#print axioms DesertOctavian.V152.witness_symmetric_scalar

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_00,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_10,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_30,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_50,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_70,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_11,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_supported_0,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_supported_1,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_supported_2,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_supported_3,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_supported_4,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_supported_5,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_supported_6,
    Lean.Name.append (Lean.Name.num `_private.ExtraSix 0) `DesertOctavian.V152.anti6_supported_7,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_02,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_13,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_03,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_12,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_01,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_23,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_07,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_06,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_17,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_04,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.constraint_44,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.inner_neg_left,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.inner_neg_right,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.multiplier_action,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.multiplier_conj,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.inner_ext_right,
    Lean.Name.append (Lean.Name.num `_private.OuterKernel 0) `DesertOctavian.V152.identity_scalar_smul_iff,
    Lean.Name.append (Lean.Name.num `_private.OuterWitness 0) `DesertOctavian.V152.witness_values]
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
