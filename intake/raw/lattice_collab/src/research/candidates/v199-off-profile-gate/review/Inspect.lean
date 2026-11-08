import OffProfileGateDecay

-- Independent exact compiled statements and original objects, at default limits.
#check DesertOctavian.V199.outerOffProfileAverage_norm_le
#print axioms DesertOctavian.V199.outerOffProfileAverage_norm_le

#check DesertOctavian.V199.offProfile_norm_le_ratio
#print axioms DesertOctavian.V199.offProfile_norm_le_ratio

#check DesertOctavian.V199.offProfile_norm_le_quartic
#print axioms DesertOctavian.V199.offProfile_norm_le_quartic

#check DesertOctavian.V199.carrier_norm
#print axioms DesertOctavian.V199.carrier_norm

#check DesertOctavian.V199.actual_offProfile_cutoff_bound
#print axioms DesertOctavian.V199.actual_offProfile_cutoff_bound

#check DesertOctavian.V199.offProfileGate_abs_le_sum
#print axioms DesertOctavian.V199.offProfileGate_abs_le_sum

#check DesertOctavian.V199.actual_offProfileGate_uniform_bound
#print axioms DesertOctavian.V199.actual_offProfileGate_uniform_bound

#check DesertOctavian.V199.polylog_power_envelope
#print axioms DesertOctavian.V199.polylog_power_envelope

#check DesertOctavian.V199.polylog_window_small_of_bound
#print axioms DesertOctavian.V199.polylog_window_small_of_bound

#check DesertOctavian.V199.actual_offProfileGate_uniform_polylog_decay
#print axioms DesertOctavian.V199.actual_offProfileGate_uniform_polylog_decay

#check DesertOctavian.V178.offProfile_eq_outerAverage
#print axioms DesertOctavian.V178.offProfile_eq_outerAverage

#check DesertOctavian.V178.offProfileTerm_pos
#print axioms DesertOctavian.V178.offProfileTerm_pos

#check DesertOctavian.V178.offProfileTerm_neg
#print axioms DesertOctavian.V178.offProfileTerm_neg

#check DesertOctavian.V178.offProfileHistorySum_eq
#print axioms DesertOctavian.V178.offProfileHistorySum_eq

#check DesertOctavian.V198.actual_outerCorrelation_uniform_decay
#print axioms DesertOctavian.V198.actual_outerCorrelation_uniform_decay

#check DesertOctavian.shell_card_quartic_bound
#print axioms DesertOctavian.shell_card_quartic_bound

#check DesertOctavian.collisionNormalization_two_le
#print axioms DesertOctavian.collisionNormalization_two_le

#check DesertOctavian.collisionNormalization_pos
#print axioms DesertOctavian.collisionNormalization_pos

#check DesertOctavian.V158.shellCard_pos
#print axioms DesertOctavian.V158.shellCard_pos

#check DesertOctavian.V175.gateWeight_div_le
#print axioms DesertOctavian.V175.gateWeight_div_le

#check DesertOctavian.V175.sum_mangoldtMajorant_le
#print axioms DesertOctavian.V175.sum_mangoldtMajorant_le

#check DesertOctavian.V175.summable_mangoldtMajorant
#print axioms DesertOctavian.V175.summable_mangoldtMajorant

#check DesertOctavian.V175.mangoldtMajorant_nonneg
#print axioms DesertOctavian.V175.mangoldtMajorant_nonneg

#check DesertTransfer.gateWeight_nonneg
#print axioms DesertTransfer.gateWeight_nonneg

#check DesertOctavian.V176.offProfileValue_eq
#print axioms DesertOctavian.V176.offProfileValue_eq

#check DesertTransfer.polylog_envelope_tends_zero
#print axioms DesertTransfer.polylog_envelope_tends_zero

#check Real.rpow_natCast_mul
#print axioms Real.rpow_natCast_mul

#check Real.rpow_add
#print axioms Real.rpow_add

#check Real.rpow_mul
#print axioms Real.rpow_mul

#check Real.div_rpow
#print axioms Real.div_rpow

#check Real.rpow_le_rpow
#print axioms Real.rpow_le_rpow

#check Real.mul_rpow
#print axioms Real.mul_rpow

#print DesertOctavian.V176.offProfileGate
#print axioms DesertOctavian.V176.offProfileGate

#print DesertOctavian.V176.offProfileValue
#print axioms DesertOctavian.V176.offProfileValue

#print DesertOctavian.V176.offProfile
#print axioms DesertOctavian.V176.offProfile

#print DesertOctavian.V176.normalization
#print axioms DesertOctavian.V176.normalization

#print DesertOctavian.V176.carrier
#print axioms DesertOctavian.V176.carrier

#print DesertOctavian.V178.outerOffProfileAverage
#print axioms DesertOctavian.V178.outerOffProfileAverage

#print DesertOctavian.V178.outerOffProfileSum
#print axioms DesertOctavian.V178.outerOffProfileSum

#print DesertOctavian.V158.shellCard
#print axioms DesertOctavian.V158.shellCard

#print DesertOctavian.V158.fullProfileMatch
#print axioms DesertOctavian.V158.fullProfileMatch

#print DesertOctavian.V158.outerProfileMatch
#print axioms DesertOctavian.V158.outerProfileMatch

#print DesertOctavian.V158.JointHistory
#print axioms DesertOctavian.V158.JointHistory

#print DesertOctavian.V158.historySign
#print axioms DesertOctavian.V158.historySign

#print DesertOctavian.ShellIndex
#print axioms DesertOctavian.ShellIndex

#print DesertOctavian.collisionNormalization
#print axioms DesertOctavian.collisionNormalization

#print DesertTransfer.gateWeight
#print axioms DesertTransfer.gateWeight

#print DesertOctavian.V175.mangoldtMajorant
#print axioms DesertOctavian.V175.mangoldtMajorant

#print DesertOctavian.V177.outerCorrelation
#print axioms DesertOctavian.V177.outerCorrelation

#print DesertOctavian.V177.outerIntegrand
#print axioms DesertOctavian.V177.outerIntegrand

run_cmd do
  let env ← Lean.getEnv
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! ∈ #[`GateBounds, `PolylogWindow, `OffProfileGateDecay] then
        Lean.logInfo m!"V199_REVIEW_MODULE {name}"
