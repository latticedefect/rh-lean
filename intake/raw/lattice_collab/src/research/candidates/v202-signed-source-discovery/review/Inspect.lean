import PrimeSquareOperator

-- Compiled public types and original definitions, with default proof limits.
set_option pp.proofs false
attribute [local irreducible] DesertOctavian.shell

#print DesertOctavian.V202.witnessA

#print DesertOctavian.V202.witnessB

#print DesertOctavian.V202.witnessA_physical

#print DesertOctavian.V202.witnessB_physical

#print DesertOctavian.V202.witnessRaw

#print DesertOctavian.V202.witnessRaw_norm

#print DesertOctavian.V202.witnessY

#print DesertOctavian.V202.witnessY_unweigh

#print DesertOctavian.V202.frameSelector

#print DesertOctavian.V202.frameSelector_eq

#print DesertOctavian.V202.norm_two_pair_physical

#print DesertOctavian.V202.witness_pair_physical

#print DesertOctavian.V202.witness_pair_selector

#print DesertOctavian.V202.frameSelector_norm_four

#print DesertOctavian.V202.integerFrame_first_physical

#print DesertOctavian.V202.norm_four_frame_first_bounds

#print DesertOctavian.V202.norm_four_selector_integer

#print DesertOctavian.V202.separator

#print DesertOctavian.V202.selectorPolynomial

#print DesertOctavian.V202.separatorPolynomial

#print DesertOctavian.V202.selectorPolynomial_eval

#print DesertOctavian.V202.separatorPolynomial_eval

#print DesertOctavian.V202.selectorPolynomial_totalDegree

#print DesertOctavian.V202.separatorPolynomial_totalDegree

#print DesertOctavian.V202.separator_nonneg

#print DesertOctavian.V202.separator_continuous

#print DesertOctavian.V202.sphereSeparator

#print DesertOctavian.V202.sphereSeparator_continuous

#print DesertOctavian.V202.separator_single_zero

#print DesertOctavian.V202.separator_pair_pos

#print DesertOctavian.V202.wordSum

#print DesertOctavian.V202.weightedSingleSum

#print DesertOctavian.V202.wordAverage

#print DesertOctavian.V202.wordSum_separator_pos

#print DesertOctavian.V202.weightedSingleSum_separator_zero

#print DesertOctavian.V202.wordAverage_separator_pos

#print DesertOctavian.V202.wordSum_separator_ne

#print DesertOctavian.V202.wordAverage_separator_ne

#print DesertOctavian.V202.no_weighted_single_polynomial_representation

#print DesertOctavian.V202.no_weighted_single_polynomial_average_representation

#print DesertOctavian.mem_shell

#print DesertOctavian.latticeVec_mem_shell_iff

#print DesertOctavian.physicalVec_norm

#print DesertOctavian.physicalVec_norm_shell

#print DesertOctavian.physicalVec_clockRotation

#print DesertOctavian.weigh_normSq

#print DesertOctavian.unweigh_weigh

#print DesertOctavian.unweigh_shellRotation

#print DesertOctavian.V158.shellMap_physical

#print DesertOctavian.V158.returnMap_apply

#print DesertOctavian.integerFrame_sum_sq

#print DesertOctavian.integerFrame_reconstruction

#print DesertOctavian.latticeVec_frameAxisCoeff

#print DesertOctavian.latticeN_frameAxisCoeff

#print DesertOctavian.history12_mem_shell

#print DesertOctavian.historyVec_physical

#print DesertOctavian.shell_nonempty

#print DesertOctavian.shellIndex_nonempty

#print DesertOctavian.star_smul_right

#print DesertOctavian.clockWeight_pos

#print DesertOctavian.leftRotate_norm

#print DesertOctavian.ShellIndex

#print DesertOctavian.shell

#print DesertOctavian.IsOctavian

#print DesertOctavian.latticeVec

#print DesertOctavian.latticeN

#print DesertOctavian.integerFrame

#print DesertOctavian.frameAxis12

#print DesertOctavian.frameAxisCoeff

#print DesertOctavian.history12

#print DesertOctavian.historyVec

#print DesertOctavian.historyNorm

#print DesertOctavian.historyCoefficients

#print DesertOctavian.physicalVec

#print DesertOctavian.leftRotate

#print DesertOctavian.star

#print DesertOctavian.normSq

#print DesertOctavian.octConj

#print DesertOctavian.ClockSphere

#print DesertOctavian.ClockEuclidean

#print DesertOctavian.clockWeight

#print DesertOctavian.weigh

#print DesertOctavian.unweigh

#print DesertOctavian.shellRotation

#print DesertOctavian.sphereRotation

#print DesertOctavian.clockRotation

#print DesertOctavian.V158.shellMap

#print DesertOctavian.V158.returnMap

-- Independently inventory every defining-module constant, including generated names.
run_cmd do
  let env ← Lean.getEnv
  let names := env.header.moduleNames
  let mut owned : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if names[index.toNat]! ∈ #[`PrimeSquareWitness, `PrimeSquareSeparator, `PrimeSquareOperator] then
        Lean.logInfo m!"V202_REVIEW_MODULE {name} {names[index.toNat]!}"
        owned := owned.push name
  for name in owned.qsort Lean.Name.lt do
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

#print axioms DesertOctavian.mem_shell
#print axioms DesertOctavian.latticeVec_mem_shell_iff
#print axioms DesertOctavian.physicalVec_norm
#print axioms DesertOctavian.physicalVec_norm_shell
#print axioms DesertOctavian.physicalVec_clockRotation
#print axioms DesertOctavian.weigh_normSq
#print axioms DesertOctavian.unweigh_weigh
#print axioms DesertOctavian.unweigh_shellRotation
#print axioms DesertOctavian.V158.shellMap_physical
#print axioms DesertOctavian.V158.returnMap_apply
#print axioms DesertOctavian.integerFrame_sum_sq
#print axioms DesertOctavian.integerFrame_reconstruction
#print axioms DesertOctavian.latticeVec_frameAxisCoeff
#print axioms DesertOctavian.latticeN_frameAxisCoeff
#print axioms DesertOctavian.history12_mem_shell
#print axioms DesertOctavian.historyVec_physical
#print axioms DesertOctavian.shell_nonempty
#print axioms DesertOctavian.shellIndex_nonempty
#print axioms DesertOctavian.star_smul_right
#print axioms DesertOctavian.clockWeight_pos
#print axioms DesertOctavian.leftRotate_norm
#print axioms DesertOctavian.ShellIndex
#print axioms DesertOctavian.shell
#print axioms DesertOctavian.IsOctavian
#print axioms DesertOctavian.latticeVec
#print axioms DesertOctavian.latticeN
#print axioms DesertOctavian.integerFrame
#print axioms DesertOctavian.frameAxis12
#print axioms DesertOctavian.frameAxisCoeff
#print axioms DesertOctavian.history12
#print axioms DesertOctavian.historyVec
#print axioms DesertOctavian.historyNorm
#print axioms DesertOctavian.historyCoefficients
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.leftRotate
#print axioms DesertOctavian.star
#print axioms DesertOctavian.normSq
#print axioms DesertOctavian.octConj
#print axioms DesertOctavian.ClockSphere
#print axioms DesertOctavian.ClockEuclidean
#print axioms DesertOctavian.clockWeight
#print axioms DesertOctavian.weigh
#print axioms DesertOctavian.unweigh
#print axioms DesertOctavian.shellRotation
#print axioms DesertOctavian.sphereRotation
#print axioms DesertOctavian.clockRotation
#print axioms DesertOctavian.V158.shellMap
#print axioms DesertOctavian.V158.returnMap
