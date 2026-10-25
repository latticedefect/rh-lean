import RHClose.TolerantGlobalTransfer
import RHClose.MovingBrandtVariance
import RHClose.BrandtCuspWaveCovariance

/-!
Verification only: reuse the existing strict finite gap, with its actual
norm and hypotheses visible. No new gap estimate or RH premise is introduced.
-/

example : (1 / 8 : ℝ) < 3 - 2 * Real.sqrt 2 :=
  lt_of_lt_of_le (by norm_num : (1 / 8 : ℝ) < 1 / 6)
    RHClose.TolerantGlobalTransfer.one_sixth_le_raw_two_gap

#check RHClose.TolerantGlobalTransfer.one_sixth_eichlerNormSq_le_two_laplacian
#check RHClose.MovingBrandtVariance.eighth_cuspNormSq_le_goodPrimeDirichlet
#check RHClose.BrandtCuspWaveCovariance.cuspPacketWave_covariance_eq_trace
#check RHClose.TolerantGlobalTransfer.TolerantBrandtWindowTransfer.norm_retention
#check RHClose.TolerantGlobalTransfer.TolerantBrandtWindowTransfer.energy_budget

#print axioms RHClose.TolerantGlobalTransfer.one_sixth_le_raw_two_gap
#print axioms RHClose.TolerantGlobalTransfer.one_sixth_eichlerNormSq_le_two_laplacian
#print axioms RHClose.MovingBrandtVariance.eighth_cuspNormSq_le_goodPrimeDirichlet
#print axioms RHClose.BrandtCuspWaveCovariance.cuspPacketWave_covariance_eq_trace
