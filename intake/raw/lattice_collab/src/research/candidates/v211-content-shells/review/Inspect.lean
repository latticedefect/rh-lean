import ContentShell

set_option pp.proofs false

#print DesertOctavian.V211.PPrimitive
#print DesertOctavian.V211.ContentExponent
#print DesertOctavian.V211.ContentIndex
#print DesertOctavian.V211.latticeVec_zsmul
#print DesertOctavian.V211.physical_lattice_zsmul
#print DesertOctavian.V211.latticeN_zsmul
#print DesertOctavian.V211.actual_shellMap_of_pos_proportional
#print DesertOctavian.V211.content_exists
#print DesertOctavian.V211.content_unique
#print DesertOctavian.V211.coefficientShellFintype
#print DesertOctavian.V211.contentIndexFintype
#print DesertOctavian.V211.contentExponent_bound
#print DesertOctavian.V211.assembleCoefficient
#print DesertOctavian.V211.assembleCoefficient_norm
#print DesertOctavian.V211.assemble
#print DesertOctavian.V211.assemble_val
#print DesertOctavian.V211.assemble_bijective
#print DesertOctavian.V211.contentShellEquiv
#print DesertOctavian.V211.contentShellEquiv_apply
#print DesertOctavian.V211.residualShell
#print DesertOctavian.V211.assemble_physical
#print DesertOctavian.V211.primePower_one_le
#print DesertOctavian.V211.content_shellMap
#print DesertOctavian.V211.content_profile
#print DesertOctavian.V211.content_card
#print DesertOctavian.V211.content_sum
#print DesertOctavian.V211.content_pair_sum
#print DesertOctavian.V211.signedHistoryCoefficient_content
#print DesertOctavian.latticeVec_apply
#print DesertOctavian.latticeN_eval
#print DesertOctavian.normSq_smul
#print DesertOctavian.V171.latticeVec_injective
#print DesertOctavian.latticeVec_mem_shell_iff
#print DesertOctavian.mem_shell
#print DesertOctavian.physicalVec_norm
#print DesertOctavian.physicalVec_norm_shell
#print DesertOctavian.physicalVec_norm_pos
#print DesertOctavian.physicalVec_clockRotation
#print DesertOctavian.unweigh_shellRotation
#print DesertOctavian.V158.shellMap_physical
#print DesertOctavian.leftRotate_pos_smul
#print DesertOctavian.unweigh_clockRotation
#print DesertOctavian.coordinateEquiv_symm_apply
#print DesertOctavian.unweigh_weigh
#print DesertOctavian.V158.signedHistoryCoefficient_source
#print Nat.pow_dvd_pow_iff_le_right
#print mul_left_cancel₀
#print dvd_pow_self
#print Fintype.ofEquiv
#print Fintype.card_congr
#print Fintype.card_sigma
#print Equiv.sum_comp
#print Equiv.ofBijective
#print DesertOctavian.VecZ
#print DesertOctavian.VecR
#print DesertOctavian.castZ
#print Generations.octB
#print Generations.normZ
#print DesertOctavian.latticeVec
#print DesertOctavian.latticeN
#print DesertOctavian.physicalVec
#print DesertOctavian.IsOctavian
#print DesertOctavian.coordinateBox
#print DesertOctavian.shell
#print DesertOctavian.ShellIndex
#print DesertOctavian.V171.CoefficientShell
#print DesertOctavian.V171.coefficientShellEquiv
#print DesertOctavian.normSq
#print DesertOctavian.star
#print DesertOctavian.leftRotate
#print DesertOctavian.ClockEuclidean
#print DesertOctavian.ClockSphere
#print DesertOctavian.clockWeight
#print DesertOctavian.unweigh
#print DesertOctavian.coordinateEquiv
#print DesertOctavian.clockRotation
#print DesertOctavian.shellRotation
#print DesertOctavian.sphereRotation
#print DesertOctavian.sphereFieldNorm
#print DesertOctavian.fieldNormPoly
#print DesertOctavian.V158.shellMap
#print DesertOctavian.V158.JointHistory
#print DesertOctavian.V158.historySign
#print DesertOctavian.V158.originalMap
#print DesertOctavian.V158.insertedMap
#print DesertOctavian.V158.returnMap
#print DesertOctavian.V158.fullProfileMatch
#print DesertOctavian.V158.shellCard
#print DesertOctavian.V158.fullHistoryCount
#print DesertOctavian.V158.signedHistoryNumerator
#print DesertOctavian.V158.signedHistoryCoefficient
#print DesertOctavian.collisionNormalization
#print DesertOctavian.clockCollision
#print DesertOctavian.clockProfile

-- Every constant defined by this unit, including generated/private names.
run_cmd do
  let env ← Lean.getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if moduleNames[idx.toNat]! ∈ #[`ContentDefs, `ContentScale, `ContentDescent, `ContentShell] then
        Lean.logInfo m!"V211_REVIEW_MODULE {name} {moduleNames[idx.toNat]!}"
        names := names.push name
  for name in names.qsort Lean.Name.lt do
    Lean.logInfo m!"V211_REVIEW_DECL {name}"
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

#print axioms DesertOctavian.latticeVec_apply
#print axioms DesertOctavian.latticeN_eval
#print axioms DesertOctavian.normSq_smul
#print axioms DesertOctavian.V171.latticeVec_injective
#print axioms DesertOctavian.latticeVec_mem_shell_iff
#print axioms DesertOctavian.mem_shell
#print axioms DesertOctavian.physicalVec_norm
#print axioms DesertOctavian.physicalVec_norm_shell
#print axioms DesertOctavian.physicalVec_norm_pos
#print axioms DesertOctavian.physicalVec_clockRotation
#print axioms DesertOctavian.unweigh_shellRotation
#print axioms DesertOctavian.V158.shellMap_physical
#print axioms DesertOctavian.leftRotate_pos_smul
#print axioms DesertOctavian.unweigh_clockRotation
#print axioms DesertOctavian.coordinateEquiv_symm_apply
#print axioms DesertOctavian.unweigh_weigh
#print axioms DesertOctavian.V158.signedHistoryCoefficient_source
#print axioms Nat.pow_dvd_pow_iff_le_right
#print axioms mul_left_cancel₀
#print axioms dvd_pow_self
#print axioms Fintype.ofEquiv
#print axioms Fintype.card_congr
#print axioms Fintype.card_sigma
#print axioms Equiv.sum_comp
#print axioms Equiv.ofBijective
#print axioms DesertOctavian.VecZ
#print axioms DesertOctavian.VecR
#print axioms DesertOctavian.castZ
#print axioms Generations.octB
#print axioms Generations.normZ
#print axioms DesertOctavian.latticeVec
#print axioms DesertOctavian.latticeN
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.IsOctavian
#print axioms DesertOctavian.coordinateBox
#print axioms DesertOctavian.shell
#print axioms DesertOctavian.ShellIndex
#print axioms DesertOctavian.V171.CoefficientShell
#print axioms DesertOctavian.V171.coefficientShellEquiv
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.star
#print axioms DesertOctavian.leftRotate
#print axioms DesertOctavian.ClockEuclidean
#print axioms DesertOctavian.ClockSphere
#print axioms DesertOctavian.clockWeight
#print axioms DesertOctavian.unweigh
#print axioms DesertOctavian.coordinateEquiv
#print axioms DesertOctavian.clockRotation
#print axioms DesertOctavian.shellRotation
#print axioms DesertOctavian.sphereRotation
#print axioms DesertOctavian.sphereFieldNorm
#print axioms DesertOctavian.fieldNormPoly
#print axioms DesertOctavian.V158.shellMap
#print axioms DesertOctavian.V158.JointHistory
#print axioms DesertOctavian.V158.historySign
#print axioms DesertOctavian.V158.originalMap
#print axioms DesertOctavian.V158.insertedMap
#print axioms DesertOctavian.V158.returnMap
#print axioms DesertOctavian.V158.fullProfileMatch
#print axioms DesertOctavian.V158.shellCard
#print axioms DesertOctavian.V158.fullHistoryCount
#print axioms DesertOctavian.V158.signedHistoryNumerator
#print axioms DesertOctavian.V158.signedHistoryCoefficient
#print axioms DesertOctavian.collisionNormalization
#print axioms DesertOctavian.clockCollision
#print axioms DesertOctavian.clockProfile
