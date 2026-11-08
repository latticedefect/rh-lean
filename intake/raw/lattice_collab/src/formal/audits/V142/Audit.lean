import GaloisReturn

-- Every authored public declaration.
#print axioms DesertOctavian.V142.tauH
#print axioms DesertOctavian.V142.clockField
#print axioms DesertOctavian.V142.clockField_coordinates
#print axioms DesertOctavian.V142.clockField_inv
#print axioms DesertOctavian.V142.clockField_inverse
#print axioms DesertOctavian.V142.clockField_bijective
#print axioms DesertOctavian.V142.clockField_field_product
#print axioms DesertOctavian.V142.tau_core_transport_with_imbalance
#print axioms DesertOctavian.V142.tau_core_transport
#print axioms DesertOctavian.V142.galoisOuter_balanced
#print axioms DesertOctavian.V142.galoisOuter_normSq
#print axioms DesertOctavian.V142.tauOperator
#print axioms DesertOctavian.V142.tauOperator_transport
#print axioms DesertOctavian.V142.tauOperator_inverse_transport
#print axioms DesertOctavian.V142.fieldUnit_clockField_iff
#print axioms DesertOctavian.V142.galoisOuter_lattice_iff
#print axioms DesertOctavian.V142.clockField_ratCast
#print axioms DesertOctavian.V142.tau_lattice_return_transport
#print axioms DesertOctavian.V142.tau_return_minimum_transport
#print axioms DesertOctavian.V142.tau_generic_actual_return_law

-- Every authored private declaration, using its exact kernel name.
run_cmd do
  let names : List Lean.Name := [
    Lean.Name.append (Lean.Name.num `_private.GaloisTransport 0) `DesertOctavian.V142.clockField_move,
    Lean.Name.append (Lean.Name.num `_private.GaloisTransport 0) `DesertOctavian.V142.core_transport_0,
    Lean.Name.append (Lean.Name.num `_private.GaloisTransport 0) `DesertOctavian.V142.core_transport_1,
    Lean.Name.append (Lean.Name.num `_private.GaloisTransport 0) `DesertOctavian.V142.core_transport_2,
    Lean.Name.append (Lean.Name.num `_private.GaloisTransport 0) `DesertOctavian.V142.core_transport_3,
    Lean.Name.append (Lean.Name.num `_private.GaloisTransport 0) `DesertOctavian.V142.core_transport_4,
    Lean.Name.append (Lean.Name.num `_private.GaloisTransport 0) `DesertOctavian.V142.core_transport_5,
    Lean.Name.append (Lean.Name.num `_private.GaloisTransport 0) `DesertOctavian.V142.core_transport_6,
    Lean.Name.append (Lean.Name.num `_private.GaloisTransport 0) `DesertOctavian.V142.core_transport_7]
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
#print axioms DesertOctavian.V135.InOriginalLattice
#print axioms DesertOctavian.V135.quaternion_lattice_iff
#print axioms DesertOctavian.V138.ScalarSymmetric
#print axioms DesertOctavian.V138.FieldUnit
#print axioms DesertOctavian.V138.normalizedConjugateOperator
#print axioms DesertOctavian.V138.fullMultiplier
#print axioms DesertOctavian.V139.IsReturnMinimum
#print axioms DesertOctavian.V141.genericRatCast
#print axioms DesertOctavian.V141.generic_cast_quaternion
#print axioms DesertOctavian.V141.genericMeshInput
#print axioms DesertOctavian.V141.genericMeshOutput
#print axioms DesertOctavian.V141.generic_actual_return_law
