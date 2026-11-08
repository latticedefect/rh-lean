import CrossShellSupport

set_option pp.proofs false
attribute [local irreducible] DesertOctavian.shell

#print DesertOctavian.V205.embeddingModulus_smul
#print DesertOctavian.V205.embeddingModulus_leftRotate
#print DesertOctavian.V205.cross_norm_modulus_match
#print DesertOctavian.V205.rational_scaled_modulus_coefficients
#print DesertOctavian.V205.cross_norm_modulus_linked_signs
#print DesertOctavian.V205.cross_norm_profile_of_signs
#print DesertOctavian.V205.cross_norm_profile_iff
#print DesertOctavian.V205.coord
#print DesertOctavian.V205.cmEntry
#print DesertOctavian.V205.entry_transport
#print DesertOctavian.V205.supportCut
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
#print DesertOctavian.V205.signSupport
#print DesertOctavian.V205.linkedTransport
#print DesertOctavian.V205.linkedTransport_support
#print DesertOctavian.V205.cross_norm_profile_iff_supported
#print DesertOctavian.V205.physicalQ
#print DesertOctavian.V205.castQ_physicalQ
#print DesertOctavian.V205.actual_shell_profile_all_inputs
#print DesertOctavian.V205.actual_shell_profile_sign_support
#print DesertOctavian.leftRotate_norm
#print DesertOctavian.leftRotate_inverse
#print DesertOctavian.leftRotate_inverse_right
#print DesertOctavian.normSq_octConj
#print DesertOctavian.embeddingModulus_coordinates
#print DesertOctavian.star_ratCast
#print DesertOctavian.normSq_ratCast
#print DesertOctavian.cm2_smul
#print DesertOctavian.cm3_smul
#print DesertOctavian.cm6_smul
#print DesertOctavian.normSq_star
#print DesertOctavian.star_int_eq
#print DesertOctavian.normSq_int_eq
#print DesertOctavian.sphereProfile_eq_iff_euclidean
#print DesertOctavian.homogeneous_eight_eq_of_sphere_eq
#print DesertOctavian.euclideanFieldProfile_smul
#print DesertOctavian.physicalVec_clockRotation
#print DesertOctavian.physicalVec_norm_shell
#print DesertOctavian.physicalVec_norm_pos
#print DesertOctavian.unweigh_clockRotation
#print DesertOctavian.unweigh_weigh
#print DesertOctavian.mem_shell
#print DesertOctavian.V158.shellMap_physical
#print DesertOctavian.V149.real_profile_modulus_match
#print DesertOctavian.V149.real_profile_place_match
#print DesertOctavian.V149.profile_placeKernel_match
#print DesertOctavian.V149.pullback_placeKernel_le
#print DesertOctavian.V149.placeModulus_eq_of_kernel_match
#print DesertOctavian.V149.fieldNorm_zero_iff_place
#print DesertOctavian.V149.submodule_finite_cover
#print DesertOctavian.V149.placeKernel_antichain
#print DesertOctavian.V149.exists_placeKernel_minimum
#print DesertOctavian.V149.placeModulus_le_kernel_distance
#print DesertOctavian.V149.radical_relation_zero
#print DesertOctavian.V149.fieldNormPoly_of_linked_signs
#print DesertOctavian.V149.denseRange_castQ
#print DesertOctavian.V149.continuous_cm2
#print DesertOctavian.V149.continuous_cm3
#print DesertOctavian.V149.continuous_cm6
#print DesertOctavian.V149.cm2_castQ
#print DesertOctavian.V149.cm3_castQ
#print DesertOctavian.V149.cm6_castQ
#print DesertOctavian.VecR
#print DesertOctavian.VecQ
#print DesertOctavian.VecZ
#print DesertOctavian.normSq
#print DesertOctavian.star
#print DesertOctavian.cm2
#print DesertOctavian.cm3
#print DesertOctavian.cm6
#print DesertOctavian.fieldNormPoly
#print DesertOctavian.embeddingModulus
#print DesertOctavian.castQ
#print DesertOctavian.castZ
#print DesertOctavian.leftLinear
#print DesertOctavian.leftRotate
#print DesertOctavian.leftRotateEquiv
#print DesertOctavian.octConj
#print DesertOctavian.physicalVec
#print DesertOctavian.latticeVec
#print DesertOctavian.IsOctavian
#print DesertOctavian.shell
#print DesertOctavian.coordinateBox
#print DesertOctavian.ShellIndex
#print DesertOctavian.shellRotation
#print DesertOctavian.V158.shellMap
#print DesertOctavian.clockRotation
#print DesertOctavian.clockLinearEquiv
#print DesertOctavian.ClockSphere
#print DesertOctavian.ClockEuclidean
#print DesertOctavian.weigh
#print DesertOctavian.unweigh
#print DesertOctavian.clockWeight
#print DesertOctavian.sphereRotation
#print DesertOctavian.sphereFieldNorm
#print DesertOctavian.sphereRotationProfile
#print DesertOctavian.euclideanFieldProfile
#print DesertOctavian.V149.Place
#print DesertOctavian.V149.placeA
#print DesertOctavian.V149.placeB
#print DesertOctavian.V149.placeModulus
#print DesertOctavian.V149.placeReal
#print DesertOctavian.V149.placeImag
#print DesertOctavian.V149.placeKernel
#print Generations.octB
#print Generations.normZ
#print Generations.starZ

run_cmd do
  let env ← Lean.getEnv
  let names := env.header.moduleNames
  let mut owned : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if names[index.toNat]! ∈ #[`CrossNormSigns, `SignSupport, `CrossShellSupport] then
        Lean.logInfo m!"V205_REVIEW_MODULE {name} {names[index.toNat]!}"
        owned := owned.push name
  for name in owned.qsort Lean.Name.lt do
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

#print axioms DesertOctavian.leftRotate_norm
#print axioms DesertOctavian.leftRotate_inverse
#print axioms DesertOctavian.leftRotate_inverse_right
#print axioms DesertOctavian.normSq_octConj
#print axioms DesertOctavian.embeddingModulus_coordinates
#print axioms DesertOctavian.star_ratCast
#print axioms DesertOctavian.normSq_ratCast
#print axioms DesertOctavian.cm2_smul
#print axioms DesertOctavian.cm3_smul
#print axioms DesertOctavian.cm6_smul
#print axioms DesertOctavian.normSq_star
#print axioms DesertOctavian.star_int_eq
#print axioms DesertOctavian.normSq_int_eq
#print axioms DesertOctavian.sphereProfile_eq_iff_euclidean
#print axioms DesertOctavian.homogeneous_eight_eq_of_sphere_eq
#print axioms DesertOctavian.euclideanFieldProfile_smul
#print axioms DesertOctavian.physicalVec_clockRotation
#print axioms DesertOctavian.physicalVec_norm_shell
#print axioms DesertOctavian.physicalVec_norm_pos
#print axioms DesertOctavian.unweigh_clockRotation
#print axioms DesertOctavian.unweigh_weigh
#print axioms DesertOctavian.mem_shell
#print axioms DesertOctavian.V158.shellMap_physical
#print axioms DesertOctavian.V149.real_profile_modulus_match
#print axioms DesertOctavian.V149.real_profile_place_match
#print axioms DesertOctavian.V149.profile_placeKernel_match
#print axioms DesertOctavian.V149.pullback_placeKernel_le
#print axioms DesertOctavian.V149.placeModulus_eq_of_kernel_match
#print axioms DesertOctavian.V149.fieldNorm_zero_iff_place
#print axioms DesertOctavian.V149.submodule_finite_cover
#print axioms DesertOctavian.V149.placeKernel_antichain
#print axioms DesertOctavian.V149.exists_placeKernel_minimum
#print axioms DesertOctavian.V149.placeModulus_le_kernel_distance
#print axioms DesertOctavian.V149.radical_relation_zero
#print axioms DesertOctavian.V149.fieldNormPoly_of_linked_signs
#print axioms DesertOctavian.V149.denseRange_castQ
#print axioms DesertOctavian.V149.continuous_cm2
#print axioms DesertOctavian.V149.continuous_cm3
#print axioms DesertOctavian.V149.continuous_cm6
#print axioms DesertOctavian.V149.cm2_castQ
#print axioms DesertOctavian.V149.cm3_castQ
#print axioms DesertOctavian.V149.cm6_castQ
#print axioms DesertOctavian.VecR
#print axioms DesertOctavian.VecQ
#print axioms DesertOctavian.VecZ
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.star
#print axioms DesertOctavian.cm2
#print axioms DesertOctavian.cm3
#print axioms DesertOctavian.cm6
#print axioms DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.embeddingModulus
#print axioms DesertOctavian.castQ
#print axioms DesertOctavian.castZ
#print axioms DesertOctavian.leftLinear
#print axioms DesertOctavian.leftRotate
#print axioms DesertOctavian.leftRotateEquiv
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.latticeVec
#print axioms DesertOctavian.IsOctavian
#print axioms DesertOctavian.shell
#print axioms DesertOctavian.coordinateBox
#print axioms DesertOctavian.ShellIndex
#print axioms DesertOctavian.shellRotation
#print axioms DesertOctavian.V158.shellMap
#print axioms DesertOctavian.clockRotation
#print axioms DesertOctavian.clockLinearEquiv
#print axioms DesertOctavian.ClockSphere
#print axioms DesertOctavian.ClockEuclidean
#print axioms DesertOctavian.weigh
#print axioms DesertOctavian.unweigh
#print axioms DesertOctavian.clockWeight
#print axioms DesertOctavian.sphereRotation
#print axioms DesertOctavian.sphereFieldNorm
#print axioms DesertOctavian.sphereRotationProfile
#print axioms DesertOctavian.euclideanFieldProfile
#print axioms DesertOctavian.V149.Place
#print axioms DesertOctavian.V149.placeA
#print axioms DesertOctavian.V149.placeB
#print axioms DesertOctavian.V149.placeModulus
#print axioms DesertOctavian.V149.placeReal
#print axioms DesertOctavian.V149.placeImag
#print axioms DesertOctavian.V149.placeKernel
#print axioms Generations.octB
#print axioms Generations.normZ
#print axioms Generations.starZ
