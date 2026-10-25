import RHClose.HouseholderHorizonLift
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The Ward majorant cannot prove vanishing on a packet whose shell covariance
has a positive limit: its polynomially weighted coefficient mass already
dominates that covariance. This is a limitation of that majorant, not of the
actual signed arithmetic contraction. Reduction: Mathlib's finite inequality
`Finset.sum_sq_le_sq_sum_of_nonneg` (searched under squared sums/Cauchy),
and the existing exact Householder mass-norm identity.
-/
namespace RHClose.September26MovingPrimeTrace

open RHClose.HouseholderHorizonLift
open RHClose.BrandtAllPrimePowerV
open scoped BigOperators

noncomputable section

/-- At a valid prime-power label, the V mass is below the fourth power
appearing after squaring the Ward coefficient weight. -/
theorem vMass_le_fourth_power {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) :
    vMass (q, a) ≤ ((q : ℝ) ^ a) ^ 4 := by
  have hn : (2 : ℝ) ≤ (q : ℝ) ^ a := by
    have hqpow : q ≤ q ^ a := by
      simpa only [pow_one] using Nat.pow_le_pow_right hq.pos ha
    exact_mod_cast (hq.two_le.trans hqpow)
  have hlo : (q : ℝ) ^ (a - 1) ≤ (q : ℝ) ^ a := by
    exact_mod_cast Nat.pow_le_pow_right hq.pos (Nat.sub_le a 1)
  have hn0 : 0 ≤ (q : ℝ) ^ a := by positivity
  have hsq : (q : ℝ) ^ a * 2 ≤ ((q : ℝ) ^ a) ^ 2 := by
    nlinarith
  have hsq1 : 1 ≤ ((q : ℝ) ^ a) ^ 2 := by nlinarith
  have hfour : ((q : ℝ) ^ a) ^ 2 ≤ ((q : ℝ) ^ a) ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg ((q : ℝ) ^ a)) (sub_nonneg.mpr hsq1)]
  dsimp [vMass]
  linarith

/-- The weighted coefficient mass in the Ward estimate dominates the exact
mass norm of ANY supported packet; cancellation of its photon does not
make that absolute-value budget small. -/
theorem massNorm_le_ward_coefficient_mass_sq
    {ι : Type*} [Fintype ι]
    (label : ι → ℕ × ℕ) (c : ι → ℝ)
    (hprime : ∀ i, (label i).1.Prime)
    (hpos : ∀ i, 1 ≤ (label i).2) :
    (∑ i, vMass (label i) * c i ^ 2) ≤
      (∑ i, |c i| * ((label i).1 ^ (label i).2 : ℝ) ^ 2) ^ 2 := by
  calc
    _ ≤ ∑ i, (|c i| * ((label i).1 ^ (label i).2 : ℝ) ^ 2) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := vMass_le_fourth_power (hprime i) (hpos i)
      rw [Prod.mk.eta] at h
      have e : (|c i| * ((label i).1 ^ (label i).2 : ℝ) ^ 2) ^ 2 =
          (((label i).1 : ℝ) ^ (label i).2) ^ 4 * c i ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg
      (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))

/-- For the SAME sampled Householder coefficient, the Ward budget is at
least `(2C+1)` times its finite shell covariance. Hence it cannot vanish
along any sequence where that covariance has a strictly positive limit. -/
theorem shell_covariance_le_ward_budget
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℕ) (label : ι → ℕ × ℕ) (w : ι → ℝ) (f : ℝ → ℝ)
    (hprime : ∀ i, (label i).1.Prime)
    (hpos : ∀ i, 1 ≤ (label i).2)
    (hw : ∀ i, 0 ≤ w i) (C : ℝ) (hC : 0 ≤ C) :
    let g := shellEvaluation P label f
    let c := householderVCoefficient w (fun i => vMass (label i)) g
    (2 * C + 1) * (totalMass w * ∑ i, w i * (g i - weightedMean w g) ^ 2) ≤
      (4 * C + 2) *
        (∑ i, |c i| * ((label i).1 ^ (label i).2 : ℝ) ^ 2) ^ 2 := by
  dsimp only
  have hm : ∀ i, 0 < vMass (label i) := by
    intro i
    exact vMassNorm_pos (hprime i) (hpos i)
  have hmass := householderVCoefficient_massNorm_eq_half_covariance
    w (fun i => vMass (label i)) (shellEvaluation P label f)
    (Finset.sum_nonneg fun i _ => hw i) hw hm
  have hbound := massNorm_le_ward_coefficient_mass_sq label
    (householderVCoefficient w (fun i => vMass (label i))
      (shellEvaluation P label f)) hprime hpos
  rw [hmass] at hbound
  have hscale := mul_le_mul_of_nonneg_left hbound (by linarith : 0 ≤ 4 * C + 2)
  nlinarith [hscale]

end
end RHClose.September26MovingPrimeTrace

#print axioms RHClose.September26MovingPrimeTrace.vMass_le_fourth_power
#print axioms RHClose.September26MovingPrimeTrace.massNorm_le_ward_coefficient_mass_sq
#print axioms RHClose.September26MovingPrimeTrace.shell_covariance_le_ward_budget
