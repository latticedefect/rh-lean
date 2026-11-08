import CoprimeObstruction

set_option pp.proofs false
attribute [local irreducible] DesertOctavian.shell

#print DesertOctavian.V206.blockZero
#print DesertOctavian.V206.crossDiv
#print DesertOctavian.V206.primePower_dvd_of_dvd_mul
#print DesertOctavian.V206.eq_zero_of_norm_dvd_of_sq_le
#print DesertOctavian.V206.primePower_block_zero
#print DesertOctavian.V206.dvd_of_coprime_scaled_eq
#print DesertOctavian.V206.prime_dvd_of_dvd_two_mul
#print DesertOctavian.V206.inA
#print DesertOctavian.V206.inB
#print DesertOctavian.V206.diagA
#print DesertOctavian.V206.diagB
#print DesertOctavian.V206.mpm_support
#print DesertOctavian.V206.norm_diagA
#print DesertOctavian.V206.norm_diagB
#print DesertOctavian.V206.entry_cm3_0_2
#print DesertOctavian.V206.entry_cm3_0_2_inA
#print DesertOctavian.V206.entry_cm3_0_2_inB
#print DesertOctavian.V206.mpm_not_AB
#print DesertOctavian.V206.mpm_not_BA
#print DesertOctavian.V206.mpm_raw_crossA
#print DesertOctavian.V206.mpm_cross_diagA
#print DesertOctavian.V206.mpm_raw_crossB
#print DesertOctavian.V206.mpm_cross_diagB
#print DesertOctavian.V206.latticeDiagA
#print DesertOctavian.V206.latticeBH
#print DesertOctavian.V206.latticeDiagB
#print DesertOctavian.V206.recoverA
#print DesertOctavian.V206.recoverB
#print DesertOctavian.V206.latticeDiagA_physical
#print DesertOctavian.V206.latticeDiagB_physical
#print DesertOctavian.V206.two_coefficients_A
#print DesertOctavian.V206.two_coefficients_B
#print DesertOctavian.V206.recoverA_dvd
#print DesertOctavian.V206.recoverB_dvd
#print DesertOctavian.V206.latticeDiagA_prime_unit
#print DesertOctavian.V206.latticeDiagB_prime_unit
#print DesertOctavian.V206.knownPlane
#print DesertOctavian.V206.crossDiv_of_real_scaled_products
#print DesertOctavian.V206.latticeDiagA_sq_le
#print DesertOctavian.V206.latticeDiagB_sq_le
#print DesertOctavian.V206.knownPlane_of_A_block
#print DesertOctavian.V206.knownPlane_of_B_block
#print DesertOctavian.V206.mpm_coprime_A
#print DesertOctavian.V206.mpm_coprime_B
#print DesertOctavian.V206.actual_mpm_primitive_coprime_obstruction
#print DesertOctavian.V205.linkedTransport_support
#print DesertOctavian.V205.transport_cut_mpm
#print DesertOctavian.V205.transport_cut_mpm_left
#print DesertOctavian.V205.supportCut_of_products
#print DesertOctavian.V205.entry_transport
#print DesertOctavian.V205.entry_cm2_0_2
#print DesertOctavian.V205.entry_cm2_0_7
#print DesertOctavian.V205.entry_cm2_0_5
#print DesertOctavian.V205.entry_cm2_0_4
#print DesertOctavian.V205.entry_cm2_0_6
#print DesertOctavian.V205.entry_cm6_0_2
#print DesertOctavian.V205.star_coord_0
#print DesertOctavian.V205.star_coord_2
#print DesertOctavian.V205.product_mpm_0_1
#print DesertOctavian.V205.product_mpm_0_2
#print DesertOctavian.V205.product_mpm_0_4
#print DesertOctavian.V205.product_mpm_0_5
#print DesertOctavian.V205.product_mpm_3_1
#print DesertOctavian.V205.product_mpm_3_2
#print DesertOctavian.V205.product_mpm_3_4
#print DesertOctavian.V205.product_mpm_3_5
#print DesertOctavian.V205.product_mpm_6_1
#print DesertOctavian.V205.product_mpm_6_2
#print DesertOctavian.V205.product_mpm_6_4
#print DesertOctavian.V205.product_mpm_6_5
#print DesertOctavian.V205.product_mpm_7_1
#print DesertOctavian.V205.product_mpm_7_2
#print DesertOctavian.V205.product_mpm_7_4
#print DesertOctavian.V205.product_mpm_7_5
#print DesertOctavian.latticeVec_apply
#print DesertOctavian.mem_shell
#print DesertOctavian.physicalVec_norm_shell
#print DesertOctavian.physicalVec_norm_pos
#print DesertOctavian.physicalVec_norm
#print DesertOctavian.normSq_nonneg
#print DesertOctavian.star_add_right
#print DesertOctavian.star_int_eq
#print DesertOctavian.normSq_int_eq
#print Int.dvd_of_dvd_mul_right_of_gcd_one
#print Nat.Prime.coprime_pow_of_not_dvd
#print Int.natCast_dvd
#print Nat.coprime_primes
#print DesertOctavian.VecR
#print DesertOctavian.VecZ
#print DesertOctavian.normSq
#print DesertOctavian.star
#print DesertOctavian.cm2
#print DesertOctavian.cm3
#print DesertOctavian.cm6
#print DesertOctavian.castZ
#print DesertOctavian.physicalVec
#print DesertOctavian.latticeVec
#print DesertOctavian.IsOctavian
#print DesertOctavian.shell
#print DesertOctavian.coordinateBox
#print DesertOctavian.ShellIndex
#print Generations.octB
#print Generations.normZ
#print DesertOctavian.V205.coord
#print DesertOctavian.V205.cmEntry
#print DesertOctavian.V205.supportCut
#print DesertOctavian.V205.signSupport
#print DesertOctavian.V205.linkedTransport

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`PrimePowerBlock, `MPMCoordinates, `MPMLattice, `CoprimeObstruction] then
        Lean.logInfo m!"V206_REVIEW_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V206_REVIEW_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

#print axioms DesertOctavian.V205.linkedTransport_support
#print axioms DesertOctavian.V205.transport_cut_mpm
#print axioms DesertOctavian.V205.transport_cut_mpm_left
#print axioms DesertOctavian.V205.supportCut_of_products
#print axioms DesertOctavian.V205.entry_transport
#print axioms DesertOctavian.V205.entry_cm2_0_2
#print axioms DesertOctavian.V205.entry_cm2_0_7
#print axioms DesertOctavian.V205.entry_cm2_0_5
#print axioms DesertOctavian.V205.entry_cm2_0_4
#print axioms DesertOctavian.V205.entry_cm2_0_6
#print axioms DesertOctavian.V205.entry_cm6_0_2
#print axioms DesertOctavian.V205.star_coord_0
#print axioms DesertOctavian.V205.star_coord_2
#print axioms DesertOctavian.V205.product_mpm_0_1
#print axioms DesertOctavian.V205.product_mpm_0_2
#print axioms DesertOctavian.V205.product_mpm_0_4
#print axioms DesertOctavian.V205.product_mpm_0_5
#print axioms DesertOctavian.V205.product_mpm_3_1
#print axioms DesertOctavian.V205.product_mpm_3_2
#print axioms DesertOctavian.V205.product_mpm_3_4
#print axioms DesertOctavian.V205.product_mpm_3_5
#print axioms DesertOctavian.V205.product_mpm_6_1
#print axioms DesertOctavian.V205.product_mpm_6_2
#print axioms DesertOctavian.V205.product_mpm_6_4
#print axioms DesertOctavian.V205.product_mpm_6_5
#print axioms DesertOctavian.V205.product_mpm_7_1
#print axioms DesertOctavian.V205.product_mpm_7_2
#print axioms DesertOctavian.V205.product_mpm_7_4
#print axioms DesertOctavian.V205.product_mpm_7_5
#print axioms DesertOctavian.latticeVec_apply
#print axioms DesertOctavian.mem_shell
#print axioms DesertOctavian.physicalVec_norm_shell
#print axioms DesertOctavian.physicalVec_norm_pos
#print axioms DesertOctavian.physicalVec_norm
#print axioms DesertOctavian.normSq_nonneg
#print axioms DesertOctavian.star_add_right
#print axioms DesertOctavian.star_int_eq
#print axioms DesertOctavian.normSq_int_eq
#print axioms Int.dvd_of_dvd_mul_right_of_gcd_one
#print axioms Nat.Prime.coprime_pow_of_not_dvd
#print axioms Int.natCast_dvd
#print axioms Nat.coprime_primes
#print axioms DesertOctavian.VecR
#print axioms DesertOctavian.VecZ
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.star
#print axioms DesertOctavian.cm2
#print axioms DesertOctavian.cm3
#print axioms DesertOctavian.cm6
#print axioms DesertOctavian.castZ
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.latticeVec
#print axioms DesertOctavian.IsOctavian
#print axioms DesertOctavian.shell
#print axioms DesertOctavian.coordinateBox
#print axioms DesertOctavian.ShellIndex
#print axioms Generations.octB
#print axioms Generations.normZ
#print axioms DesertOctavian.V205.coord
#print axioms DesertOctavian.V205.cmEntry
#print axioms DesertOctavian.V205.supportCut
#print axioms DesertOctavian.V205.signSupport
#print axioms DesertOctavian.V205.linkedTransport
