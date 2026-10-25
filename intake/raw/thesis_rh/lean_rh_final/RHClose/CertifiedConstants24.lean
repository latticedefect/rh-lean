import RHClose.CertifiedLog
import RiemannHypothesis.WindowL2

/-!
# Brick 4d: `log 2` and `a = halfWidth(2.99)` to 24 digits

The node values need `a = log(2.99)/2` and `log 2` only through Lipschitz terms, at `~10⁻¹⁸`. From `CertifiedLog`'s
two-sided artanh bounds: `log 2` with 24 terms at `x = 1/3` (width `1.9·10⁻²⁵`), `log(400/299)` with 14 terms at
`x = 101/699` (width `3.0·10⁻²⁶`), and `log(2.99) = 2 log 2 − log(400/299)` (`CertifiedLog.log_299_eq`):
`log 2 ∈ [693147180559945309417231, …233]/10²⁴` (`log_two_bounds`),
`halfWidth(2.99) ∈ [547636693701297529412127, …130]/10²⁴` (`halfWidth_299_bounds`).
-/

namespace RHClose.CertifiedConstants24

open RHClose.CertifiedLog

theorem log_two_bounds :
    (693147180559945309417231 / 10 ^ 24 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180559945309417233 / 10 ^ 24 : ℝ) := by
  have h1 := log_ge_artanh (r := 2) (by norm_num) 24
  have h2 := log_le_artanh (r := 2) (by norm_num) 24
  simp only [artanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

theorem log_400_299_bounds :
    (291020973717295560010206 / 10 ^ 24 : ℝ) ≤ Real.log (400 / 299) ∧
      Real.log (400 / 299) ≤ (291020973717295560010207 / 10 ^ 24 : ℝ) := by
  have h1 := log_ge_artanh (r := 400 / 299) (by norm_num) 14
  have h2 := log_le_artanh (r := 400 / 299) (by norm_num) 14
  simp only [artanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

theorem halfWidth_299_bounds :
    (547636693701297529412127 / 10 ^ 24 : ℝ) ≤ RiemannHypothesis.WindowL2.halfWidth (299 / 100) ∧
      RiemannHypothesis.WindowL2.halfWidth (299 / 100) ≤ (547636693701297529412130 / 10 ^ 24 : ℝ) := by
  unfold RiemannHypothesis.WindowL2.halfWidth
  rw [log_299_eq]
  obtain ⟨a1, a2⟩ := log_two_bounds
  obtain ⟨b1, b2⟩ := log_400_299_bounds
  constructor <;> linarith

end RHClose.CertifiedConstants24

#print axioms RHClose.CertifiedConstants24.log_two_bounds
#print axioms RHClose.CertifiedConstants24.halfWidth_299_bounds
