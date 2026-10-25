import RHClose.CertifiedLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Brick 4a: `log π` to fifteen digits

Mathlib brackets `π` within `10⁻²⁰` (`Real.pi_gt_d20`, `Real.pi_lt_d20`). For a rational `p < 4`,
`log p = 2 log 2 − log(4/p)`, and `log(4/p)` has the fast artanh series at `x = (4 − p)/(4 + p) ≈ 0.12`
(`CertifiedLog.log_ge_artanh`, `log_le_artanh`). Monotonicity of `log` gives
`1.144729885849400 ≤ log π ≤ 1.144729885849401` (`log_pi_bounds`).
-/

namespace RHClose.CertifiedLogPi

open Real RHClose.CertifiedLog

theorem log_eq_two_log_two_sub (p : ℝ) (hp : 0 < p) :
    Real.log p = 2 * Real.log 2 - Real.log (4 / p) := by
  rw [Real.log_div (by norm_num) hp.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

/-- **`log π` to fifteen digits, kernel-checked.** -/
theorem log_pi_bounds :
    (1144729885849400 / 10 ^ 15 : ℝ) ≤ Real.log π ∧ Real.log π ≤ (1144729885849401 / 10 ^ 15 : ℝ) := by
  have hp1 : (314159265358979323846 / 10 ^ 20 : ℝ) < π := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hp2 : π < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hlo : Real.log (314159265358979323846 / 10 ^ 20 : ℝ) < Real.log π :=
    Real.log_lt_log (by norm_num) hp1
  have hhi : Real.log π < Real.log (314159265358979323847 / 10 ^ 20 : ℝ) :=
    Real.log_lt_log Real.pi_pos hp2
  rw [log_eq_two_log_two_sub (314159265358979323846 / 10 ^ 20 : ℝ) (by norm_num)] at hlo
  rw [log_eq_two_log_two_sub (314159265358979323847 / 10 ^ 20 : ℝ) (by norm_num)] at hhi
  obtain ⟨l2a, l2b⟩ := log_two_mem
  have hA := log_le_artanh (r := 4 / (314159265358979323846 / 10 ^ 20 : ℝ)) (by norm_num) 10
  have hB := log_ge_artanh (r := 4 / (314159265358979323847 / 10 ^ 20 : ℝ)) (by norm_num) 10
  simp only [artanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at l2a l2b hA hB
  norm_num at l2a l2b hA hB hlo hhi
  constructor <;> linarith

end RHClose.CertifiedLogPi

#print axioms RHClose.CertifiedLogPi.log_pi_bounds
