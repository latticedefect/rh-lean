import RHClose.CertifiedGamma

/-!
# Brick 4a: a numeric enclosure of Euler's constant

From `CertifiedGamma.tLow_le_gamma_le_sUp` at `n = 100`, the exact value of `H₁₀₀`, and
`log 100 = 6 log 2 + log(25/16)` (artanh bounds of `CertifiedLog`): `0.5772156648 ≤ γ ≤ 0.5772156650`.
-/

namespace RHClose.CertifiedGammaValue

open Real RHClose.CertifiedLog RHClose.CertifiedGamma

theorem harmonic_100 : (harmonic 100 : ℝ) = (14466636279520351160221518043104131447711 / 2788815009188499086581352357412492142272 : ℝ) := by
  have : harmonic 100 = (14466636279520351160221518043104131447711 / 2788815009188499086581352357412492142272 : ℚ) := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [this]; push_cast; ring

theorem log_100 : Real.log 100 = 6 * Real.log 2 + Real.log (25 / 16) := by
  rw [show (100 : ℝ) = 2 ^ 6 * (25 / 16) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

theorem log_25_16_mem :
    artanhSum (9 / 41) 12 ≤ Real.log (25 / 16) ∧
      Real.log (25 / 16) ≤ artanhSum (9 / 41) 12 + 2 / 25 * (9 / 41) ^ 25 / (1 - (9 / 41) ^ 2) := by
  have h1 := log_ge_artanh (r := 25 / 16) (by norm_num) 12
  have h2 := log_le_artanh (r := 25 / 16) (by norm_num) 12
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- **Euler's constant to ten digits, kernel-checked.** -/
theorem gamma_bounds :
    (5772156648 / 10 ^ 10 : ℝ) ≤ eulerMascheroniConstant ∧
      eulerMascheroniConstant ≤ (577215665 / 10 ^ 9 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tLow_le_gamma_le_sUp 99
  have hlo' : tLow 100 ≤ eulerMascheroniConstant := hlo
  have hhi' : eulerMascheroniConstant ≤ sUp 100 := hhi
  obtain ⟨l2a, l2b⟩ := log_two_mem
  obtain ⟨l25a, l25b⟩ := log_25_16_mem
  simp only [artanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at l2a l2b l25a l25b
  norm_num at l2a l2b l25a l25b
  unfold tLow sUp at hlo'
  unfold sUp at hhi'
  simp only [Nat.cast_ofNat] at hlo' hhi'
  rw [harmonic_100, log_100] at hlo' hhi'
  norm_num at hlo' hhi'
  constructor <;> linarith

end RHClose.CertifiedGammaValue

#print axioms RHClose.CertifiedGammaValue.harmonic_100
#print axioms RHClose.CertifiedGammaValue.gamma_bounds
