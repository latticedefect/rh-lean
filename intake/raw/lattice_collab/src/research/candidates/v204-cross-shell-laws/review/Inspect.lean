import CrossShellWitness

set_option pp.proofs false
attribute [local irreducible] DesertOctavian.shell

#print DesertOctavian.V204.familyX
#print DesertOctavian.V204.familyY
#print DesertOctavian.V204.familyNorm
#print DesertOctavian.V204.ratioFiveMultiplier
#print DesertOctavian.V204.flipSqrtTwo
#print DesertOctavian.V204.ratioFiveMultiplier_norm
#print DesertOctavian.V204.ratioFiveMultiplier_cm_zero
#print DesertOctavian.V204.family_semilinear_transport
#print DesertOctavian.V204.familyX_norm
#print DesertOctavian.V204.familyY_norm
#print DesertOctavian.V204.familyNorm_pos
#print DesertOctavian.V204.family_norm_transport
#print DesertOctavian.V204.family_cm2_transport
#print DesertOctavian.V204.family_cm3_transport
#print DesertOctavian.V204.family_cm6_transport
#print DesertOctavian.V204.family_fieldNorm_transport
#print DesertOctavian.V204.family_profile_equal
#print DesertOctavian.V204.familySphereX
#print DesertOctavian.V204.familySphereY
#print DesertOctavian.V204.family_sphere_profile_equal
#print DesertOctavian.V204.family_sphere_clock_equal
#print DesertOctavian.V204.familyX_fieldNorm
#print DesertOctavian.V204.star_coordinateOne
#print DesertOctavian.V204.family_profile_at_one_lt
#print DesertOctavian.V204.familyXCoefficients
#print DesertOctavian.V204.familyYCoefficients
#print DesertOctavian.V204.familyXStored
#print DesertOctavian.V204.familyYStored
#print DesertOctavian.V204.familyX_lattice
#print DesertOctavian.V204.familyY_lattice
#print DesertOctavian.V204.familyX_physical
#print DesertOctavian.V204.familyY_physical
#print DesertOctavian.V204.familyX_stored_norm
#print DesertOctavian.V204.familyY_stored_norm
#print DesertOctavian.V204.witness18_mem
#print DesertOctavian.V204.witness90_mem
#print DesertOctavian.V204.witness18
#print DesertOctavian.V204.witness90
#print DesertOctavian.V204.witness18_physical
#print DesertOctavian.V204.witness90_physical
#print DesertOctavian.V204.witness_sphere_profile_equal
#print DesertOctavian.V204.witness_sphere_clock_equal
#print DesertOctavian.V204.witness18_profile_at_one
#print DesertOctavian.V204.witness90_profile_at_one
#print DesertOctavian.V204.witness18_profile_nonidentity
#print DesertOctavian.V204.witness90_profile_nonidentity
#print DesertOctavian.V204.ratio_five_outside_squareclasses
#print DesertOctavian.V204.witness_norm_ratio
#print DesertOctavian.V204.witness_norm_ratio_outside_squareclasses
#print DesertOctavian.normSq_star
#print DesertOctavian.fieldNormPoly_leftRotate
#print DesertOctavian.unweigh_clockRotation
#print DesertOctavian.unweigh_weigh
#print DesertOctavian.latticeVec_apply
#print DesertOctavian.mem_shell
#print DesertOctavian.physicalVec_norm_shell
#print DesertOctavian.castZ_norm_pos
#print DesertOctavian.physicalVec_clockRotation
#print DesertOctavian.unweigh_shellRotation
#print DesertOctavian.V158.shellMap_physical
#print DesertOctavian.sphereFieldNorm_sphereOne
#print DesertOctavian.normSq_int_eq
#print DesertOctavian.star_int_eq
#print DesertOctavian.fieldMul_int_eq
#print DesertOctavian.VecR
#print DesertOctavian.VecZ
#print DesertOctavian.normSq
#print DesertOctavian.star
#print DesertOctavian.fieldMul
#print DesertOctavian.cm2
#print DesertOctavian.cm3
#print DesertOctavian.cm6
#print DesertOctavian.fieldNormPoly
#print DesertOctavian.leftRotate
#print DesertOctavian.latticeVec
#print DesertOctavian.IsOctavian
#print DesertOctavian.shell
#print DesertOctavian.coordinateBox
#print DesertOctavian.physicalVec
#print DesertOctavian.castZ
#print DesertOctavian.ShellIndex
#print DesertOctavian.shellRotation
#print DesertOctavian.V158.shellMap
#print DesertOctavian.clockRotation
#print DesertOctavian.clockLinearEquiv
#print DesertOctavian.leftRotateEquiv
#print DesertOctavian.ClockSphere
#print DesertOctavian.ClockEuclidean
#print DesertOctavian.weigh
#print DesertOctavian.unweigh
#print DesertOctavian.clockWeight
#print DesertOctavian.coordinateOne
#print DesertOctavian.sphereOne
#print DesertOctavian.sphereRotation
#print DesertOctavian.sphereFieldNorm
#print DesertOctavian.sphereClock
#print DesertOctavian.phaseClock
#print Generations.octB
#print Generations.normZ

run_cmd do
  let env ← Lean.getEnv
  let names := env.header.moduleNames
  let mut owned : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if names[index.toNat]! ∈ #[`CrossShellFamily, `CrossShellWitness] then
        Lean.logInfo m!"V204_REVIEW_MODULE {name} {names[index.toNat]!}"
        owned := owned.push name
  for name in owned.qsort Lean.Name.lt do
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

#print axioms DesertOctavian.normSq_star
#print axioms DesertOctavian.fieldNormPoly_leftRotate
#print axioms DesertOctavian.unweigh_clockRotation
#print axioms DesertOctavian.unweigh_weigh
#print axioms DesertOctavian.latticeVec_apply
#print axioms DesertOctavian.mem_shell
#print axioms DesertOctavian.physicalVec_norm_shell
#print axioms DesertOctavian.castZ_norm_pos
#print axioms DesertOctavian.physicalVec_clockRotation
#print axioms DesertOctavian.unweigh_shellRotation
#print axioms DesertOctavian.V158.shellMap_physical
#print axioms DesertOctavian.sphereFieldNorm_sphereOne
#print axioms DesertOctavian.normSq_int_eq
#print axioms DesertOctavian.star_int_eq
#print axioms DesertOctavian.fieldMul_int_eq
#print axioms DesertOctavian.VecR
#print axioms DesertOctavian.VecZ
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.star
#print axioms DesertOctavian.fieldMul
#print axioms DesertOctavian.cm2
#print axioms DesertOctavian.cm3
#print axioms DesertOctavian.cm6
#print axioms DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.leftRotate
#print axioms DesertOctavian.latticeVec
#print axioms DesertOctavian.IsOctavian
#print axioms DesertOctavian.shell
#print axioms DesertOctavian.coordinateBox
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.castZ
#print axioms DesertOctavian.ShellIndex
#print axioms DesertOctavian.shellRotation
#print axioms DesertOctavian.V158.shellMap
#print axioms DesertOctavian.clockRotation
#print axioms DesertOctavian.clockLinearEquiv
#print axioms DesertOctavian.leftRotateEquiv
#print axioms DesertOctavian.ClockSphere
#print axioms DesertOctavian.ClockEuclidean
#print axioms DesertOctavian.weigh
#print axioms DesertOctavian.unweigh
#print axioms DesertOctavian.clockWeight
#print axioms DesertOctavian.coordinateOne
#print axioms DesertOctavian.sphereOne
#print axioms DesertOctavian.sphereRotation
#print axioms DesertOctavian.sphereFieldNorm
#print axioms DesertOctavian.sphereClock
#print axioms DesertOctavian.phaseClock
#print axioms Generations.octB
#print axioms Generations.normZ
