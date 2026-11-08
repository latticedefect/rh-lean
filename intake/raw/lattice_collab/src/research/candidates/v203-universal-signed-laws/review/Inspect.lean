import PhaseLock

set_option pp.proofs false
attribute [local irreducible] DesertOctavian.shell

#print DesertOctavian.V203.uncarriedShell
#print DesertOctavian.V203.uncarriedShell_eq
#print DesertOctavian.V203.baseline_abs_lower
#print DesertOctavian.V203.relative_error_norm
#print DesertOctavian.V203.actual_uncarriedShell_relative_bound
#print DesertOctavian.V203.actual_uncarriedShell_uniform_relative_polylog
#print DesertOctavian.V203.uncarriedShell_gap_of_half_relative
#print DesertOctavian.V203.actual_uncarriedShell_uniform_polylog_gap
#print DesertOctavian.V176.mixedShell_eq
#print DesertOctavian.V176.signedHistoryCoefficient_complex_source
#print DesertOctavian.V176.correlation_eq_one
#print DesertOctavian.V158.signedHistoryCoefficient_source
#print DesertOctavian.V159.signedHistoryCoefficient_eq_baseline_add_residual
#print DesertOctavian.V174.abs_signedHistoryCoefficient_sub_baseline_le_inv
#print DesertOctavian.V170.abs_e_n_le_quadratic_div
#print DesertOctavian.V174.denominator_cubic_lower
#print DesertOctavian.V199.carrier_norm
#print DesertOctavian.V199.actual_offProfile_cutoff_bound
#print DesertOctavian.V199.offProfile_norm_le_ratio
#print DesertOctavian.V199.offProfile_norm_le_quartic
#print DesertOctavian.V178.offProfile_eq_outerAverage
#print DesertOctavian.V198.actual_outerCorrelation_uniform_decay
#print DesertOctavian.V197.actual_composite_uniform_escape_cost
#print DesertOctavian.V191.actual_outerCorrelation_bound_by_escapeCost
#print DesertOctavian.V199.polylog_window_small_of_bound
#print DesertOctavian.V199.polylog_power_envelope
#print DesertOctavian.V201.actual_c_id_le_neg_five_div_168
#print DesertOctavian.V201.actual_c_id_neg
#print DesertOctavian.V201.c_id_le_count_bound
#print DesertOctavian.V201.scalarCount_three
#print DesertOctavian.V201.transverseCount_two
#print DesertOctavian.V201.shellCard_two
#print DesertOctavian.V201.shellCard_three
#print DesertOctavian.V158.shellMap_physical
#print DesertOctavian.V158.returnMap_apply
#print DesertOctavian.mem_shell
#print DesertOctavian.physicalVec_norm_shell
#print DesertOctavian.V176.normalization
#print DesertOctavian.V176.carrier
#print DesertOctavian.V176.mixedShell
#print DesertOctavian.V176.offProfile
#print DesertOctavian.V176.correlation
#print DesertOctavian.V176.correlationIntegrand
#print DesertOctavian.V158.signedHistoryCoefficient
#print DesertOctavian.V158.signedHistoryNumerator
#print DesertOctavian.V158.fullHistoryCount
#print DesertOctavian.V158.shellCard
#print DesertOctavian.V158.JointHistory
#print DesertOctavian.V158.historySign
#print DesertOctavian.V158.shellMap
#print DesertOctavian.V158.returnMap
#print DesertOctavian.V158.originalMap
#print DesertOctavian.V158.insertedMap
#print DesertOctavian.V158.outerMap
#print DesertOctavian.V158.fullProfileMatch
#print DesertOctavian.V158.outerProfileMatch
#print DesertOctavian.V159.c_id
#print DesertOctavian.V159.preservingProfile
#print DesertOctavian.V159.e_n
#print DesertOctavian.collisionNormalization
#print DesertOctavian.ShellIndex
#print DesertOctavian.shell
#print DesertOctavian.physicalVec
#print DesertOctavian.ClockSphere
#print DesertOctavian.sphereMeasure
#print DesertOctavian.sphereClock
#print DesertOctavian.sphereFieldNorm
#print DesertOctavian.phaseClock
#print DesertOctavian.V176.mixedGate
#print DesertTransfer.gateWeight

run_cmd do
  let env ← Lean.getEnv
  let names := env.header.moduleNames
  let mut owned : Array Lean.Name := #[]
  for (name, _) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if names[index.toNat]! ∈ #[`ShellRatio, `PhaseLock] then
        Lean.logInfo m!"V203_REVIEW_MODULE {name} {names[index.toNat]!}"
        owned := owned.push name
  for name in owned.qsort Lean.Name.lt do
    let axioms ← Lean.collectAxioms name
    if axioms.isEmpty then
      Lean.logInfo m!"'{name}' does not depend on any axioms"
    else
      Lean.logInfo m!"'{name}' depends on axioms: {axioms.qsort Lean.Name.lt |>.toList}"

#print axioms DesertOctavian.V176.mixedShell_eq
#print axioms DesertOctavian.V176.signedHistoryCoefficient_complex_source
#print axioms DesertOctavian.V176.correlation_eq_one
#print axioms DesertOctavian.V158.signedHistoryCoefficient_source
#print axioms DesertOctavian.V159.signedHistoryCoefficient_eq_baseline_add_residual
#print axioms DesertOctavian.V174.abs_signedHistoryCoefficient_sub_baseline_le_inv
#print axioms DesertOctavian.V170.abs_e_n_le_quadratic_div
#print axioms DesertOctavian.V174.denominator_cubic_lower
#print axioms DesertOctavian.V199.carrier_norm
#print axioms DesertOctavian.V199.actual_offProfile_cutoff_bound
#print axioms DesertOctavian.V199.offProfile_norm_le_ratio
#print axioms DesertOctavian.V199.offProfile_norm_le_quartic
#print axioms DesertOctavian.V178.offProfile_eq_outerAverage
#print axioms DesertOctavian.V198.actual_outerCorrelation_uniform_decay
#print axioms DesertOctavian.V197.actual_composite_uniform_escape_cost
#print axioms DesertOctavian.V191.actual_outerCorrelation_bound_by_escapeCost
#print axioms DesertOctavian.V199.polylog_window_small_of_bound
#print axioms DesertOctavian.V199.polylog_power_envelope
#print axioms DesertOctavian.V201.actual_c_id_le_neg_five_div_168
#print axioms DesertOctavian.V201.actual_c_id_neg
#print axioms DesertOctavian.V201.c_id_le_count_bound
#print axioms DesertOctavian.V201.scalarCount_three
#print axioms DesertOctavian.V201.transverseCount_two
#print axioms DesertOctavian.V201.shellCard_two
#print axioms DesertOctavian.V201.shellCard_three
#print axioms DesertOctavian.V158.shellMap_physical
#print axioms DesertOctavian.V158.returnMap_apply
#print axioms DesertOctavian.mem_shell
#print axioms DesertOctavian.physicalVec_norm_shell
#print axioms DesertOctavian.V176.normalization
#print axioms DesertOctavian.V176.carrier
#print axioms DesertOctavian.V176.mixedShell
#print axioms DesertOctavian.V176.offProfile
#print axioms DesertOctavian.V176.correlation
#print axioms DesertOctavian.V176.correlationIntegrand
#print axioms DesertOctavian.V158.signedHistoryCoefficient
#print axioms DesertOctavian.V158.signedHistoryNumerator
#print axioms DesertOctavian.V158.fullHistoryCount
#print axioms DesertOctavian.V158.shellCard
#print axioms DesertOctavian.V158.JointHistory
#print axioms DesertOctavian.V158.historySign
#print axioms DesertOctavian.V158.shellMap
#print axioms DesertOctavian.V158.returnMap
#print axioms DesertOctavian.V158.originalMap
#print axioms DesertOctavian.V158.insertedMap
#print axioms DesertOctavian.V158.outerMap
#print axioms DesertOctavian.V158.fullProfileMatch
#print axioms DesertOctavian.V158.outerProfileMatch
#print axioms DesertOctavian.V159.c_id
#print axioms DesertOctavian.V159.preservingProfile
#print axioms DesertOctavian.V159.e_n
#print axioms DesertOctavian.collisionNormalization
#print axioms DesertOctavian.ShellIndex
#print axioms DesertOctavian.shell
#print axioms DesertOctavian.physicalVec
#print axioms DesertOctavian.ClockSphere
#print axioms DesertOctavian.sphereMeasure
#print axioms DesertOctavian.sphereClock
#print axioms DesertOctavian.sphereFieldNorm
#print axioms DesertOctavian.phaseClock
#print axioms DesertOctavian.V176.mixedGate
#print axioms DesertTransfer.gateWeight
