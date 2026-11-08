import ScalarQuotientBounds

open Function

-- Independent exact types; no proof limit overrides and no new mathematical claim.
#check DesertOctavian.V192.phaseScalarQuotient_zero
#print axioms DesertOctavian.V192.phaseScalarQuotient_zero
#check DesertOctavian.V192.phaseScalarQuotient_abs_le_one
#print axioms DesertOctavian.V192.phaseScalarQuotient_abs_le_one
#check DesertOctavian.V192.phaseScalarCutoff_deriv
#print axioms DesertOctavian.V192.phaseScalarCutoff_deriv
#check DesertOctavian.V192.phaseScalarCutoff_deriv_bounded
#print axioms DesertOctavian.V192.phaseScalarCutoff_deriv_bounded
#check DesertOctavian.V192.phaseScalarQuotient_deriv_identity
#print axioms DesertOctavian.V192.phaseScalarQuotient_deriv_identity
#check DesertOctavian.V192.phaseScalarQuotient_weighted_deriv_bounded
#print axioms DesertOctavian.V192.phaseScalarQuotient_weighted_deriv_bounded
#check DesertOctavian.V192.phaseScalarQuotient_uniform_bounds
#print axioms DesertOctavian.V192.phaseScalarQuotient_uniform_bounds
#check DesertOctavian.V192.phaseScalarQuotient_uniform_bounds_nonneg
#print axioms DesertOctavian.V192.phaseScalarQuotient_uniform_bounds_nonneg

#check DesertOctavian.phaseScalarCutoff_zero
#print axioms DesertOctavian.phaseScalarCutoff_zero
#check DesertOctavian.phaseScalarCutoff_one
#print axioms DesertOctavian.phaseScalarCutoff_one
#check DesertOctavian.phaseScalarCutoff_mem_Icc
#print axioms DesertOctavian.phaseScalarCutoff_mem_Icc
#check DesertOctavian.phaseScalarQuotient_contDiff
#print axioms DesertOctavian.phaseScalarQuotient_contDiff
#check DesertOctavian.phaseScalarQuotient_mul
#print axioms DesertOctavian.phaseScalarQuotient_mul
#check ContDiffBump.contDiff
#print axioms ContDiffBump.contDiff
#check ContDiffBump.hasCompactSupport
#print axioms ContDiffBump.hasCompactSupport
#check HasCompactSupport.deriv
#print axioms HasCompactSupport.deriv
#check ContDiff.continuous_deriv
#print axioms ContDiff.continuous_deriv
#check HasCompactSupport.exists_bound_of_continuous
#print axioms HasCompactSupport.exists_bound_of_continuous

#print DesertOctavian.phaseUnitBump
#print axioms DesertOctavian.phaseUnitBump
#print DesertOctavian.phaseScalarCutoff
#print axioms DesertOctavian.phaseScalarCutoff
#print DesertOctavian.phaseScalarQuotient
#print axioms DesertOctavian.phaseScalarQuotient

-- Defining-module selection includes private/generated constants in every namespace.
run_cmd do
  let env ← Lean.getEnv
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `ScalarQuotientBounds then
        Lean.logInfo m!"V192_REVIEW_MODULE {name}"
