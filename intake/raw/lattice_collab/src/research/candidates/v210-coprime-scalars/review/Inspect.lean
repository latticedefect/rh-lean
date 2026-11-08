import PositiveShell

set_option pp.proofs false

#print DesertOctavian.V210.rational_scalar
#print DesertOctavian.V210.physical_lattice_proportional_coefficients
#print DesertOctavian.V210.coprime_square_obstruction
#print DesertOctavian.V210.actual_not_proportional
#print DesertOctavian.V210.rational_positive_fiber_iff
#print DesertOctavian.V210.actual_positive_coprime_iff_samePlane
#print DesertOctavian.V210.inPlane_knownPlane
#print DesertOctavian.V210.prime_dvd_power_of_five_le
#print DesertOctavian.V210.actual_all_signs_primitive_coprime_obstruction
#print DesertOctavian.V210.actual_profile_primitive_coprime_obstruction
#print DesertOctavian.latticeVec_apply
#print DesertOctavian.mem_shell
#print DesertOctavian.physicalVec_norm
#print DesertOctavian.physicalVec_norm_shell
#print DesertOctavian.physicalVec_norm_pos
#print DesertOctavian.normSq_smul
#print DesertOctavian.physicalVec_clockRotation
#print DesertOctavian.unweigh_shellRotation
#print DesertOctavian.V158.shellMap_physical
#print DesertOctavian.sphereProfile_eq_iff_euclidean
#print DesertOctavian.unweigh_clockRotation
#print DesertOctavian.unweigh_weigh
#print DesertOctavian.V205.actual_shell_profile_all_inputs
#print DesertOctavian.V205.actual_shell_profile_sign_support
#print DesertOctavian.V205.cross_norm_profile_iff_supported
#print DesertOctavian.V205.cross_norm_profile_iff
#print DesertOctavian.V205.castQ_physicalQ
#print DesertOctavian.V205.linkedTransport_support
#print DesertOctavian.V208.actual_nontrivial_primitive_coprime_obstruction
#print DesertOctavian.V208.actual_mmp_primitive_coprime_obstruction
#print DesertOctavian.V207.actual_pmm_primitive_coprime_obstruction
#print DesertOctavian.V206.actual_mpm_primitive_coprime_obstruction
#print DesertOctavian.V206.primePower_block_zero
#print DesertOctavian.V209.positive_features
#print DesertOctavian.V209.feature_fiber
#print DesertOctavian.V209.samePlane_positive_transport
#print DesertOctavian.V209.proportional_positive_transport
#print DesertOctavian.V209.actual_all_positive_fiber_iff
#print Int.dvd_of_dvd_mul_right_of_gcd_one
#print Int.natCast_dvd
#print Nat.Prime.dvd_of_dvd_pow
#print DesertOctavian.VecR
#print DesertOctavian.VecQ
#print DesertOctavian.VecZ
#print DesertOctavian.castZ
#print DesertOctavian.castQ
#print DesertOctavian.physicalVec
#print DesertOctavian.latticeVec
#print DesertOctavian.shell
#print DesertOctavian.ShellIndex
#print DesertOctavian.normSq
#print DesertOctavian.star
#print DesertOctavian.cm2
#print DesertOctavian.cm3
#print DesertOctavian.cm6
#print DesertOctavian.ClockSphere
#print DesertOctavian.sphereFieldNorm
#print DesertOctavian.shellRotation
#print DesertOctavian.sphereRotationProfile
#print DesertOctavian.euclideanFieldProfile
#print DesertOctavian.fieldNormPoly
#print DesertOctavian.leftRotate
#print DesertOctavian.V158.shellMap
#print DesertOctavian.V205.physicalQ
#print DesertOctavian.V205.linkedTransport
#print DesertOctavian.V205.signSupport
#print DesertOctavian.V206.knownPlane
#print DesertOctavian.V206.inA
#print DesertOctavian.V206.inB
#print DesertOctavian.V209.plane
#print DesertOctavian.V209.inPlane
#print DesertOctavian.V209.samePlane
#print Generations.octB
#print Generations.normZ

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`ScalarBridge, `CoprimeScalar, `PositiveShell] then
        Lean.logInfo m!"V210_REVIEW_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V210_REVIEW_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

#print axioms DesertOctavian.latticeVec_apply
#print axioms DesertOctavian.mem_shell
#print axioms DesertOctavian.physicalVec_norm
#print axioms DesertOctavian.physicalVec_norm_shell
#print axioms DesertOctavian.physicalVec_norm_pos
#print axioms DesertOctavian.normSq_smul
#print axioms DesertOctavian.physicalVec_clockRotation
#print axioms DesertOctavian.unweigh_shellRotation
#print axioms DesertOctavian.V158.shellMap_physical
#print axioms DesertOctavian.sphereProfile_eq_iff_euclidean
#print axioms DesertOctavian.unweigh_clockRotation
#print axioms DesertOctavian.unweigh_weigh
#print axioms DesertOctavian.V205.actual_shell_profile_all_inputs
#print axioms DesertOctavian.V205.actual_shell_profile_sign_support
#print axioms DesertOctavian.V205.cross_norm_profile_iff_supported
#print axioms DesertOctavian.V205.cross_norm_profile_iff
#print axioms DesertOctavian.V205.castQ_physicalQ
#print axioms DesertOctavian.V205.linkedTransport_support
#print axioms DesertOctavian.V208.actual_nontrivial_primitive_coprime_obstruction
#print axioms DesertOctavian.V208.actual_mmp_primitive_coprime_obstruction
#print axioms DesertOctavian.V207.actual_pmm_primitive_coprime_obstruction
#print axioms DesertOctavian.V206.actual_mpm_primitive_coprime_obstruction
#print axioms DesertOctavian.V206.primePower_block_zero
#print axioms DesertOctavian.V209.positive_features
#print axioms DesertOctavian.V209.feature_fiber
#print axioms DesertOctavian.V209.samePlane_positive_transport
#print axioms DesertOctavian.V209.proportional_positive_transport
#print axioms DesertOctavian.V209.actual_all_positive_fiber_iff
#print axioms Int.dvd_of_dvd_mul_right_of_gcd_one
#print axioms Int.natCast_dvd
#print axioms Nat.Prime.dvd_of_dvd_pow
#print axioms DesertOctavian.VecR
#print axioms DesertOctavian.VecQ
#print axioms DesertOctavian.VecZ
#print axioms DesertOctavian.castZ
#print axioms DesertOctavian.castQ
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.latticeVec
#print axioms DesertOctavian.shell
#print axioms DesertOctavian.ShellIndex
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.star
#print axioms DesertOctavian.cm2
#print axioms DesertOctavian.cm3
#print axioms DesertOctavian.cm6
#print axioms DesertOctavian.ClockSphere
#print axioms DesertOctavian.sphereFieldNorm
#print axioms DesertOctavian.shellRotation
#print axioms DesertOctavian.sphereRotationProfile
#print axioms DesertOctavian.euclideanFieldProfile
#print axioms DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.leftRotate
#print axioms DesertOctavian.V158.shellMap
#print axioms DesertOctavian.V205.physicalQ
#print axioms DesertOctavian.V205.linkedTransport
#print axioms DesertOctavian.V205.signSupport
#print axioms DesertOctavian.V206.knownPlane
#print axioms DesertOctavian.V206.inA
#print axioms DesertOctavian.V206.inB
#print axioms DesertOctavian.V209.plane
#print axioms DesertOctavian.V209.inPlane
#print axioms DesertOctavian.V209.samePlane
#print axioms Generations.octB
#print axioms Generations.normZ

#print DesertOctavian.IsOctavian
#print DesertOctavian.coordinateBox
#print axioms DesertOctavian.IsOctavian
#print axioms DesertOctavian.coordinateBox
