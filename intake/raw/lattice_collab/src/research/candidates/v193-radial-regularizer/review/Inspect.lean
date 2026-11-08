import RadialRegularizer

-- Bounded independent inspection; no new mathematical declaration or limit override.
#print DesertOctavian.V193.phaseRadialRegularizer
#print axioms DesertOctavian.V193.phaseRadialRegularizer
#check DesertOctavian.V193.phaseRadialRegularizer_contDiff
#print axioms DesertOctavian.V193.phaseRadialRegularizer_contDiff
#check DesertOctavian.V193.phaseRadialRegularizer_norm_le
#print axioms DesertOctavian.V193.phaseRadialRegularizer_norm_le
#check DesertOctavian.V193.phaseRadialRegularizer_fderiv_apply
#print axioms DesertOctavian.V193.phaseRadialRegularizer_fderiv_apply
#check DesertOctavian.V193.phaseRadialRegularizer_fderiv_norm_le
#print axioms DesertOctavian.V193.phaseRadialRegularizer_fderiv_norm_le
#check DesertOctavian.V193.phaseRadialRegularizer_uniform_derivative_bound
#print axioms DesertOctavian.V193.phaseRadialRegularizer_uniform_derivative_bound
#check DesertOctavian.V193.phaseRadialRegularizer.eq_1
#print axioms DesertOctavian.V193.phaseRadialRegularizer.eq_1

#check DesertOctavian.phaseScalarQuotient_contDiff
#print axioms DesertOctavian.phaseScalarQuotient_contDiff

#check DesertOctavian.V192.phaseScalarQuotient_abs_le_one
#print axioms DesertOctavian.V192.phaseScalarQuotient_abs_le_one

#check DesertOctavian.V192.phaseScalarQuotient_weighted_deriv_bounded
#print axioms DesertOctavian.V192.phaseScalarQuotient_weighted_deriv_bounded

#check contDiff_norm_sq
#print axioms contDiff_norm_sq

#check hasStrictFDerivAt_norm_sq
#print axioms hasStrictFDerivAt_norm_sq

#check HasFDerivAt.mul_const
#print axioms HasFDerivAt.mul_const

#check HasDerivAt.comp_hasFDerivAt
#print axioms HasDerivAt.comp_hasFDerivAt

#check HasFDerivAt.smul
#print axioms HasFDerivAt.smul

#check abs_real_inner_le_norm
#print axioms abs_real_inner_le_norm

#check ContinuousLinearMap.opNorm_le_bound
#print axioms ContinuousLinearMap.opNorm_le_bound

#print DesertOctavian.ClockEuclidean
#print axioms DesertOctavian.ClockEuclidean

#print DesertOctavian.phaseUnitBump
#print axioms DesertOctavian.phaseUnitBump

#print DesertOctavian.phaseScalarCutoff
#print axioms DesertOctavian.phaseScalarCutoff

#print DesertOctavian.phaseScalarQuotient
#print axioms DesertOctavian.phaseScalarQuotient

-- Select by defining module, without namespace or visibility filtering.
run_cmd do
  let env ← Lean.getEnv
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `RadialRegularizer then
        Lean.logInfo m!"V193_REVIEW_MODULE {name}"
