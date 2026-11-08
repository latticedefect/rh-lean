import CorrelationDecay

-- Independent exact compiled statements and definitions; default proof limits.
#check DesertOctavian.V198.correlation_cutoff_balance
#print axioms DesertOctavian.V198.correlation_cutoff_balance

#check DesertOctavian.V198.actual_outerCorrelation_uniform_decay_nonzero
#print axioms DesertOctavian.V198.actual_outerCorrelation_uniform_decay_nonzero

#check DesertOctavian.V198.actual_outerCorrelation_uniform_decay
#print axioms DesertOctavian.V198.actual_outerCorrelation_uniform_decay

#check DesertOctavian.V191.actual_outerCorrelation_bound_by_escapeCost
#print axioms DesertOctavian.V191.actual_outerCorrelation_bound_by_escapeCost

#check DesertOctavian.V197.actual_composite_uniform_escape_cost
#print axioms DesertOctavian.V197.actual_composite_uniform_escape_cost

#check DesertOctavian.V177.outerIntegrand_integrable
#print axioms DesertOctavian.V177.outerIntegrand_integrable

#check DesertOctavian.V179.outerIntegrand_eq_phase
#print axioms DesertOctavian.V179.outerIntegrand_eq_phase

#check DesertOctavian.V179.compositePhase_eq_physical
#print axioms DesertOctavian.V179.compositePhase_eq_physical

#check DesertOctavian.V162.collisionMap_physical
#print axioms DesertOctavian.V162.collisionMap_physical

#check DesertOctavian.V151.normalizedOuterLinear_apply
#print axioms DesertOctavian.V151.normalizedOuterLinear_apply

#check DesertOctavian.V151.normalizedPairLinear_apply
#print axioms DesertOctavian.V151.normalizedPairLinear_apply

#check DesertOctavian.V151.collisionLinear_apply
#print axioms DesertOctavian.V151.collisionLinear_apply

#check DesertOctavian.instIsProbabilityMeasureElemClockEuclideanClockSphereSphereMeasure
#print axioms DesertOctavian.instIsProbabilityMeasureElemClockEuclideanClockSphereSphereMeasure

#check Real.rpow_pos_of_pos
#print axioms Real.rpow_pos_of_pos

#check Real.rpow_inv_natCast_pow
#print axioms Real.rpow_inv_natCast_pow

#check Real.pow_rpow_inv_natCast
#print axioms Real.pow_rpow_inv_natCast

#check Real.mul_rpow
#print axioms Real.mul_rpow

#check div_le_div_of_nonneg_right
#print axioms div_le_div_of_nonneg_right

#check abs_pos
#print axioms abs_pos

#print DesertOctavian.V177.outerCorrelation
#print axioms DesertOctavian.V177.outerCorrelation

#print DesertOctavian.V177.outerIntegrand
#print axioms DesertOctavian.V177.outerIntegrand

#print DesertOctavian.V158.outerProfileMatch
#print axioms DesertOctavian.V158.outerProfileMatch

#print DesertOctavian.ShellIndex
#print axioms DesertOctavian.ShellIndex

#print DesertOctavian.physicalVec
#print axioms DesertOctavian.physicalVec

#print DesertOctavian.V158.returnMap
#print axioms DesertOctavian.V158.returnMap

#print DesertOctavian.V158.outerMap
#print axioms DesertOctavian.V158.outerMap

#print DesertOctavian.V151.collisionLinear
#print axioms DesertOctavian.V151.collisionLinear

#print DesertOctavian.V151.normalizedPairLinear
#print axioms DesertOctavian.V151.normalizedPairLinear

#print DesertOctavian.V151.normalizedOuterLinear
#print axioms DesertOctavian.V151.normalizedOuterLinear

#print DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.outer

#print DesertOctavian.ClockSphere
#print axioms DesertOctavian.ClockSphere

#print DesertOctavian.sphereRawMeasure
#print axioms DesertOctavian.sphereRawMeasure

#print DesertOctavian.sphereMeasure
#print axioms DesertOctavian.sphereMeasure

#print DesertOctavian.sphereFieldNorm
#print axioms DesertOctavian.sphereFieldNorm

#print DesertOctavian.sphereClock
#print axioms DesertOctavian.sphereClock

#print DesertOctavian.phaseClock
#print axioms DesertOctavian.phaseClock

#print DesertOctavian.V191.compositeEscapeCost
#print axioms DesertOctavian.V191.compositeEscapeCost

run_cmd do
  let env ← Lean.getEnv
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `CorrelationDecay then
        Lean.logInfo m!"V198_REVIEW_MODULE {name}"
