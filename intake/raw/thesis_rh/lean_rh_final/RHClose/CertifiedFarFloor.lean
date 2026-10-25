import RHClose.CertifiedTermK45
import RHClose.CertifiedGammaValue
import RHClose.CertifiedLogPi
import RHClose.ArchKernel45
import RiemannHypothesis.DigammaQuarter
import RiemannHypothesis.BandKernel

/-!
# Brick 4 (μ): the far floor `μ = farFloor(2.99, 45)` to ten digits

`μ = archKernel 45 − 2 combMass(2.99)` (`StabilityBand.farFloor`), `archKernel 45 = archKernel 0 + ∑ₙ termK n 45`
(`LevyEnergy.archKernel_series`), `archKernel 0 = −γ − π/2 − 3 log 2 − log π` (`DigammaQuarter.archKernel_zero_closed`),
`2 combMass(2.99) = √2 log 2` (`ArchKernel45.two_combMass_299_eq`). With the certified `γ`, `log π`, `log 2`, `π`,
`∑ termK n 45` and `√2`: `0.9885067018 ≤ μ ≤ 0.9885067021` (`farFloor_bounds`).
-/

namespace RHClose.CertifiedFarFloor

open Real RiemannHypothesis RHClose.CertifiedLog

theorem sqrt_two_bounds :
    (141421356237309504 / 10 ^ 17 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (141421356237309505 / 10 ^ 17 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The far floor to ten digits, kernel-checked.** -/
theorem farFloor_bounds :
    (9885067018 / 10 ^ 10 : ℝ) ≤ StabilityBand.farFloor (299 / 100) 45 ∧
      StabilityBand.farFloor (299 / 100) 45 ≤ (9885067021 / 10 ^ 10 : ℝ) := by
  unfold StabilityBand.farFloor
  rw [RHClose.ArchKernel45.two_combMass_299_eq, LevyEnergy.archKernel_series,
    archKernel_zero_closed]
  obtain ⟨g1, g2⟩ := RHClose.CertifiedGammaValue.gamma_bounds
  obtain ⟨p1, p2⟩ := RHClose.CertifiedLogPi.log_pi_bounds
  obtain ⟨t1, t2⟩ := RHClose.CertifiedTermK45.termK45_tsum_bounds
  obtain ⟨s1, s2⟩ := sqrt_two_bounds
  obtain ⟨l1, l2⟩ := log_two_mem
  have pi1 := Real.pi_gt_d20
  have pi2 := Real.pi_lt_d20
  simp only [artanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at l1 l2
  norm_num at l1 l2 pi1 pi2
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right s2.le hl2.le, mul_le_mul_of_nonneg_left l2 hs2.le]
  · nlinarith [mul_le_mul_of_nonneg_right s1.le hl2.le, mul_le_mul_of_nonneg_left l1 hs2.le]

end RHClose.CertifiedFarFloor

#print axioms RHClose.CertifiedFarFloor.sqrt_two_bounds
#print axioms RHClose.CertifiedFarFloor.farFloor_bounds
