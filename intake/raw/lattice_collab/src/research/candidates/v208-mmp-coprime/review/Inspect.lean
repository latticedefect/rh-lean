import MMPCoprime

set_option pp.proofs false
attribute [local irreducible] DesertOctavian.shell

#print DesertOctavian.V208.inA
#print DesertOctavian.V208.inB
#print DesertOctavian.V208.splitA
#print DesertOctavian.V208.splitB
#print DesertOctavian.V208.mmp_support
#print DesertOctavian.V208.norm_splitA
#print DesertOctavian.V208.norm_splitB
#print DesertOctavian.V208.entry_cm6_0_3
#print DesertOctavian.V208.entry_cm6_0_3_inA
#print DesertOctavian.V208.entry_cm6_0_3_inB
#print DesertOctavian.V208.mmp_not_AB
#print DesertOctavian.V208.mmp_not_BA
#print DesertOctavian.V208.mmp_raw_crossA
#print DesertOctavian.V208.mmp_cross_splitA
#print DesertOctavian.V208.mmp_raw_crossB
#print DesertOctavian.V208.mmp_cross_splitB
#print DesertOctavian.V208.latticeSplitA
#print DesertOctavian.V208.latticeSplitB
#print DesertOctavian.V208.recoverA
#print DesertOctavian.V208.recoverB
#print DesertOctavian.V208.latticeSplitA_physical
#print DesertOctavian.V208.latticeSplitB_physical
#print DesertOctavian.V208.two_coefficients_A
#print DesertOctavian.V208.six_coefficients_B
#print DesertOctavian.V208.recoverA_dvd
#print DesertOctavian.V208.recoverB_dvd
#print DesertOctavian.V208.prime_dvd_of_dvd_six_mul
#print DesertOctavian.V208.latticeSplitA_prime_unit
#print DesertOctavian.V208.latticeSplitB_prime_unit
#print DesertOctavian.V208.latticeSplitA_sq_le
#print DesertOctavian.V208.latticeSplitB_sq_le
#print DesertOctavian.V208.knownPlane_of_A_block
#print DesertOctavian.V208.knownPlane_of_B_block
#print DesertOctavian.V208.mmp_coprime_A
#print DesertOctavian.V208.mmp_coprime_B
#print DesertOctavian.V208.actual_mmp_primitive_coprime_obstruction
#print DesertOctavian.V208.actual_nontrivial_primitive_coprime_obstruction
#print DesertOctavian.V205.entry_transport
#print DesertOctavian.V205.supportCut_of_products
#print DesertOctavian.V205.star_coord_0
#print DesertOctavian.V205.star_coord_1
#print DesertOctavian.V205.star_coord_2
#print DesertOctavian.V205.star_coord_3
#print DesertOctavian.V205.star_coord_4
#print DesertOctavian.V205.star_coord_5
#print DesertOctavian.V205.star_coord_6
#print DesertOctavian.V205.star_coord_7
#print DesertOctavian.V205.entry_cm2_0_0
#print DesertOctavian.V205.entry_cm2_0_2
#print DesertOctavian.V205.entry_cm2_0_3
#print DesertOctavian.V205.entry_cm2_0_4
#print DesertOctavian.V205.entry_cm2_0_5
#print DesertOctavian.V205.entry_cm2_0_6
#print DesertOctavian.V205.entry_cm2_0_7
#print DesertOctavian.V205.entry_cm2_2_2
#print DesertOctavian.V205.entry_cm2_2_4
#print DesertOctavian.V205.entry_cm2_2_5
#print DesertOctavian.V205.entry_cm2_2_6
#print DesertOctavian.V205.entry_cm2_2_7
#print DesertOctavian.V205.entry_cm2_4_4
#print DesertOctavian.V205.entry_cm2_4_6
#print DesertOctavian.V205.entry_cm2_4_7
#print DesertOctavian.V205.entry_cm2_6_6
#print DesertOctavian.V205.entry_cm3_0_0
#print DesertOctavian.V205.entry_cm3_0_1
#print DesertOctavian.V205.entry_cm3_0_3
#print DesertOctavian.V205.entry_cm3_0_4
#print DesertOctavian.V205.entry_cm3_0_5
#print DesertOctavian.V205.entry_cm3_0_6
#print DesertOctavian.V205.entry_cm3_0_7
#print DesertOctavian.V205.entry_cm3_1_1
#print DesertOctavian.V205.entry_cm3_1_4
#print DesertOctavian.V205.entry_cm3_1_5
#print DesertOctavian.V205.entry_cm3_1_6
#print DesertOctavian.V205.entry_cm3_1_7
#print DesertOctavian.V205.entry_cm3_4_4
#print DesertOctavian.V205.entry_cm3_4_5
#print DesertOctavian.V205.entry_cm3_4_7
#print DesertOctavian.V205.entry_cm3_5_5
#print DesertOctavian.V205.entry_cm6_0_0
#print DesertOctavian.V205.entry_cm6_0_1
#print DesertOctavian.V205.entry_cm6_0_2
#print DesertOctavian.V205.entry_cm6_0_4
#print DesertOctavian.V205.entry_cm6_0_5
#print DesertOctavian.V205.entry_cm6_0_6
#print DesertOctavian.V205.entry_cm6_0_7
#print DesertOctavian.V205.entry_cm6_1_1
#print DesertOctavian.V205.entry_cm6_1_4
#print DesertOctavian.V205.entry_cm6_1_5
#print DesertOctavian.V205.entry_cm6_1_6
#print DesertOctavian.V205.entry_cm6_1_7
#print DesertOctavian.V205.entry_cm6_4_4
#print DesertOctavian.V205.entry_cm6_4_5
#print DesertOctavian.V205.entry_cm6_4_6
#print DesertOctavian.V205.entry_cm6_5_5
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
#print DesertOctavian.V205.product_pmm_0_1
#print DesertOctavian.V205.product_pmm_0_3
#print DesertOctavian.V205.product_pmm_0_5
#print DesertOctavian.V205.product_pmm_0_6
#print DesertOctavian.V205.product_pmm_2_1
#print DesertOctavian.V205.product_pmm_2_3
#print DesertOctavian.V205.product_pmm_2_5
#print DesertOctavian.V205.product_pmm_2_6
#print DesertOctavian.V205.product_pmm_4_1
#print DesertOctavian.V205.product_pmm_4_3
#print DesertOctavian.V205.product_pmm_4_5
#print DesertOctavian.V205.product_pmm_4_6
#print DesertOctavian.V205.product_pmm_7_1
#print DesertOctavian.V205.product_pmm_7_3
#print DesertOctavian.V205.product_pmm_7_5
#print DesertOctavian.V205.product_pmm_7_6
#print DesertOctavian.V205.product_mmp_0_2
#print DesertOctavian.V205.product_mmp_0_3
#print DesertOctavian.V205.product_mmp_0_4
#print DesertOctavian.V205.product_mmp_0_6
#print DesertOctavian.V205.product_mmp_1_2
#print DesertOctavian.V205.product_mmp_1_3
#print DesertOctavian.V205.product_mmp_1_4
#print DesertOctavian.V205.product_mmp_1_6
#print DesertOctavian.V205.product_mmp_5_2
#print DesertOctavian.V205.product_mmp_5_3
#print DesertOctavian.V205.product_mmp_5_4
#print DesertOctavian.V205.product_mmp_5_6
#print DesertOctavian.V205.product_mmp_7_2
#print DesertOctavian.V205.product_mmp_7_3
#print DesertOctavian.V205.product_mmp_7_4
#print DesertOctavian.V205.product_mmp_7_6
#print DesertOctavian.V205.transport_cut_mpm_left
#print DesertOctavian.V205.transport_cut_mpm
#print DesertOctavian.V205.transport_cut_pmm_left
#print DesertOctavian.V205.transport_cut_pmm
#print DesertOctavian.V205.transport_cut_mmp_left
#print DesertOctavian.V205.transport_cut_mmp
#print DesertOctavian.V206.primePower_dvd_of_dvd_mul
#print DesertOctavian.V206.eq_zero_of_norm_dvd_of_sq_le
#print DesertOctavian.V206.primePower_block_zero
#print DesertOctavian.V206.dvd_of_coprime_scaled_eq
#print DesertOctavian.V206.prime_dvd_of_dvd_two_mul
#print DesertOctavian.V206.crossDiv_of_real_scaled_products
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
#print DesertOctavian.V205.linkedTransport_support
#print DesertOctavian.V206.actual_mpm_primitive_coprime_obstruction
#print DesertOctavian.V207.actual_pmm_primitive_coprime_obstruction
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
#print DesertOctavian.V206.knownPlane
#print DesertOctavian.V206.inA
#print DesertOctavian.V206.inB
#print DesertOctavian.V206.blockZero
#print DesertOctavian.V206.crossDiv

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`MMPCoordinates, `MMPLattice, `MMPCoprime] then
        Lean.logInfo m!"V208_REVIEW_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V208_REVIEW_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"


#print axioms DesertOctavian.V205.entry_transport
#print axioms DesertOctavian.V205.supportCut_of_products
#print axioms DesertOctavian.V205.star_coord_0
#print axioms DesertOctavian.V205.star_coord_1
#print axioms DesertOctavian.V205.star_coord_2
#print axioms DesertOctavian.V205.star_coord_3
#print axioms DesertOctavian.V205.star_coord_4
#print axioms DesertOctavian.V205.star_coord_5
#print axioms DesertOctavian.V205.star_coord_6
#print axioms DesertOctavian.V205.star_coord_7
#print axioms DesertOctavian.V205.entry_cm2_0_0
#print axioms DesertOctavian.V205.entry_cm2_0_2
#print axioms DesertOctavian.V205.entry_cm2_0_3
#print axioms DesertOctavian.V205.entry_cm2_0_4
#print axioms DesertOctavian.V205.entry_cm2_0_5
#print axioms DesertOctavian.V205.entry_cm2_0_6
#print axioms DesertOctavian.V205.entry_cm2_0_7
#print axioms DesertOctavian.V205.entry_cm2_2_2
#print axioms DesertOctavian.V205.entry_cm2_2_4
#print axioms DesertOctavian.V205.entry_cm2_2_5
#print axioms DesertOctavian.V205.entry_cm2_2_6
#print axioms DesertOctavian.V205.entry_cm2_2_7
#print axioms DesertOctavian.V205.entry_cm2_4_4
#print axioms DesertOctavian.V205.entry_cm2_4_6
#print axioms DesertOctavian.V205.entry_cm2_4_7
#print axioms DesertOctavian.V205.entry_cm2_6_6
#print axioms DesertOctavian.V205.entry_cm3_0_0
#print axioms DesertOctavian.V205.entry_cm3_0_1
#print axioms DesertOctavian.V205.entry_cm3_0_3
#print axioms DesertOctavian.V205.entry_cm3_0_4
#print axioms DesertOctavian.V205.entry_cm3_0_5
#print axioms DesertOctavian.V205.entry_cm3_0_6
#print axioms DesertOctavian.V205.entry_cm3_0_7
#print axioms DesertOctavian.V205.entry_cm3_1_1
#print axioms DesertOctavian.V205.entry_cm3_1_4
#print axioms DesertOctavian.V205.entry_cm3_1_5
#print axioms DesertOctavian.V205.entry_cm3_1_6
#print axioms DesertOctavian.V205.entry_cm3_1_7
#print axioms DesertOctavian.V205.entry_cm3_4_4
#print axioms DesertOctavian.V205.entry_cm3_4_5
#print axioms DesertOctavian.V205.entry_cm3_4_7
#print axioms DesertOctavian.V205.entry_cm3_5_5
#print axioms DesertOctavian.V205.entry_cm6_0_0
#print axioms DesertOctavian.V205.entry_cm6_0_1
#print axioms DesertOctavian.V205.entry_cm6_0_2
#print axioms DesertOctavian.V205.entry_cm6_0_4
#print axioms DesertOctavian.V205.entry_cm6_0_5
#print axioms DesertOctavian.V205.entry_cm6_0_6
#print axioms DesertOctavian.V205.entry_cm6_0_7
#print axioms DesertOctavian.V205.entry_cm6_1_1
#print axioms DesertOctavian.V205.entry_cm6_1_4
#print axioms DesertOctavian.V205.entry_cm6_1_5
#print axioms DesertOctavian.V205.entry_cm6_1_6
#print axioms DesertOctavian.V205.entry_cm6_1_7
#print axioms DesertOctavian.V205.entry_cm6_4_4
#print axioms DesertOctavian.V205.entry_cm6_4_5
#print axioms DesertOctavian.V205.entry_cm6_4_6
#print axioms DesertOctavian.V205.entry_cm6_5_5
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
#print axioms DesertOctavian.V205.product_pmm_0_1
#print axioms DesertOctavian.V205.product_pmm_0_3
#print axioms DesertOctavian.V205.product_pmm_0_5
#print axioms DesertOctavian.V205.product_pmm_0_6
#print axioms DesertOctavian.V205.product_pmm_2_1
#print axioms DesertOctavian.V205.product_pmm_2_3
#print axioms DesertOctavian.V205.product_pmm_2_5
#print axioms DesertOctavian.V205.product_pmm_2_6
#print axioms DesertOctavian.V205.product_pmm_4_1
#print axioms DesertOctavian.V205.product_pmm_4_3
#print axioms DesertOctavian.V205.product_pmm_4_5
#print axioms DesertOctavian.V205.product_pmm_4_6
#print axioms DesertOctavian.V205.product_pmm_7_1
#print axioms DesertOctavian.V205.product_pmm_7_3
#print axioms DesertOctavian.V205.product_pmm_7_5
#print axioms DesertOctavian.V205.product_pmm_7_6
#print axioms DesertOctavian.V205.product_mmp_0_2
#print axioms DesertOctavian.V205.product_mmp_0_3
#print axioms DesertOctavian.V205.product_mmp_0_4
#print axioms DesertOctavian.V205.product_mmp_0_6
#print axioms DesertOctavian.V205.product_mmp_1_2
#print axioms DesertOctavian.V205.product_mmp_1_3
#print axioms DesertOctavian.V205.product_mmp_1_4
#print axioms DesertOctavian.V205.product_mmp_1_6
#print axioms DesertOctavian.V205.product_mmp_5_2
#print axioms DesertOctavian.V205.product_mmp_5_3
#print axioms DesertOctavian.V205.product_mmp_5_4
#print axioms DesertOctavian.V205.product_mmp_5_6
#print axioms DesertOctavian.V205.product_mmp_7_2
#print axioms DesertOctavian.V205.product_mmp_7_3
#print axioms DesertOctavian.V205.product_mmp_7_4
#print axioms DesertOctavian.V205.product_mmp_7_6
#print axioms DesertOctavian.V205.transport_cut_mpm_left
#print axioms DesertOctavian.V205.transport_cut_mpm
#print axioms DesertOctavian.V205.transport_cut_pmm_left
#print axioms DesertOctavian.V205.transport_cut_pmm
#print axioms DesertOctavian.V205.transport_cut_mmp_left
#print axioms DesertOctavian.V205.transport_cut_mmp
#print axioms DesertOctavian.V206.primePower_dvd_of_dvd_mul
#print axioms DesertOctavian.V206.eq_zero_of_norm_dvd_of_sq_le
#print axioms DesertOctavian.V206.primePower_block_zero
#print axioms DesertOctavian.V206.dvd_of_coprime_scaled_eq
#print axioms DesertOctavian.V206.prime_dvd_of_dvd_two_mul
#print axioms DesertOctavian.V206.crossDiv_of_real_scaled_products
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
#print axioms DesertOctavian.V205.linkedTransport_support
#print axioms DesertOctavian.V206.actual_mpm_primitive_coprime_obstruction
#print axioms DesertOctavian.V207.actual_pmm_primitive_coprime_obstruction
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
#print axioms DesertOctavian.V206.knownPlane
#print axioms DesertOctavian.V206.inA
#print axioms DesertOctavian.V206.inB
#print axioms DesertOctavian.V206.blockZero
#print axioms DesertOctavian.V206.crossDiv
