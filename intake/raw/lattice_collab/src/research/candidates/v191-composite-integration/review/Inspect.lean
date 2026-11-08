import CompositeIntegration

-- Independent endpoint, direct supplier and normalization inspection.
#check DesertOctavian.V191.localizedCompositeOscillation_integrable
#print axioms DesertOctavian.V191.localizedCompositeOscillation_integrable
#check DesertOctavian.V191.compositeEscape_weighted_integrable
#print axioms DesertOctavian.V191.compositeEscape_weighted_integrable
#check DesertOctavian.V191.compositeEscape_integral_identity
#print axioms DesertOctavian.V191.compositeEscape_integral_identity
#check DesertOctavian.V191.localizedCompositeCorrelation_integration_identity
#print axioms DesertOctavian.V191.localizedCompositeCorrelation_integration_identity
#check DesertOctavian.V191.compositeEscapeCost
#print axioms DesertOctavian.V191.compositeEscapeCost
#check DesertOctavian.V191.compositeEscapeDivergence_abs_integrable
#print axioms DesertOctavian.V191.compositeEscapeDivergence_abs_integrable
#check DesertOctavian.V191.compositeEscapeCost_nonneg
#print axioms DesertOctavian.V191.compositeEscapeCost_nonneg
#check DesertOctavian.V191.localizedCompositeCorrelation_norm_mul_height
#print axioms DesertOctavian.V191.localizedCompositeCorrelation_norm_mul_height
#check DesertOctavian.V191.outerCorrelation_bound_by_escapeCost
#print axioms DesertOctavian.V191.outerCorrelation_bound_by_escapeCost
#check DesertOctavian.V191.actual_outerCorrelation_bound_by_escapeCost
#print axioms DesertOctavian.V191.actual_outerCorrelation_bound_by_escapeCost
#check DesertOctavian.V187.localizedCompositeCorrelation.congr_simp
#print axioms DesertOctavian.V187.localizedCompositeCorrelation.congr_simp
#check DesertOctavian.integral_tangentDeriv_eq_zero
#print axioms DesertOctavian.integral_tangentDeriv_eq_zero
#check DesertOctavian.continuous_tangentDeriv
#print axioms DesertOctavian.continuous_tangentDeriv
#check DesertOctavian.V189.compositeEscapeOscillation_contDiff
#print axioms DesertOctavian.V189.compositeEscapeOscillation_contDiff
#check DesertOctavian.V190.compositeEscape_divergence_identity
#print axioms DesertOctavian.V190.compositeEscape_divergence_identity
#check DesertOctavian.V190.compositeEscapeDivergence_continuous
#print axioms DesertOctavian.V190.compositeEscapeDivergence_continuous
#check DesertOctavian.V187.localizedCompositeOscillation_contDiff
#print axioms DesertOctavian.V187.localizedCompositeOscillation_contDiff
#check DesertOctavian.V187.localizedCompositeCorrelation_eq_ambient_integral
#print axioms DesertOctavian.V187.localizedCompositeCorrelation_eq_ambient_integral
#check DesertOctavian.V187.outerCorrelation_localization_error
#print axioms DesertOctavian.V187.outerCorrelation_localization_error
#check DesertOctavian.V187.outerCorrelation_localization_error_uniform
#print axioms DesertOctavian.V187.outerCorrelation_localization_error_uniform
#check DesertOctavian.V179.compositePhase_eq_physical
#print axioms DesertOctavian.V179.compositePhase_eq_physical
#check DesertOctavian.V162.collisionMap_physical
#print axioms DesertOctavian.V162.collisionMap_physical
#check DesertOctavian.V151.normalizedOuterLinear_apply
#print axioms DesertOctavian.V151.normalizedOuterLinear_apply
#check DesertOctavian.V151.normalizedPairLinear_apply
#print axioms DesertOctavian.V151.normalizedPairLinear_apply
#print DesertOctavian.physicalVec
#print axioms DesertOctavian.physicalVec
#print DesertOctavian.V134.outer
#print axioms DesertOctavian.V134.outer
#print DesertOctavian.V179.compositePhase
#print axioms DesertOctavian.V179.compositePhase
#print DesertOctavian.V177.outerCorrelation
#print axioms DesertOctavian.V177.outerCorrelation
#print DesertOctavian.sphereMeasure
#print axioms DesertOctavian.sphereMeasure

run_cmd do
  let env ← Lean.getEnv
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `CompositeIntegration then
        Lean.logInfo m!"V191_REVIEW_MODULE {name}"
