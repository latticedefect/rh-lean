import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
The golden block's photon gap is `4 - φ`, not `3 - 2√2`.

On a golden two-plane the `T₂` characteristic polynomial is `x² + x - 1`, so
its eigenvalues are `φ⁻¹` and `-φ`. The photon eigenvalue is `3`, so the gap
`3 - x` takes the values `3 - φ⁻¹ = 4 - φ` and `3 + φ`, and the smaller is
`4 - φ = 2.3819...`.

That is nineteen times the Pólya coefficient `1/8`, whereas the generic
Ramanujan gap `3 - 2√2 = 0.1716...` clears it only by 37%. The photon degree
also splits golden: `φ² + φ⁻² = 3`, which is exactly why receipt 321's window
`q² - 3q + 1 < 0` has roots `φ²` and `φ⁻²` and selects `q = 2`.

These are exact identities about `φ`. Nothing here is a gap for the Brandt
module as a whole -- it is the restriction to a golden block.
-/

namespace RHClose.Verification.GoldenBlockGap

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem one_le_phi : 1 ≤ phi := by
  unfold phi
  have h := sqrt_five_sq
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith [h, hnn]

theorem phi_pos : 0 < phi := lt_of_lt_of_le one_pos one_le_phi

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h := sqrt_five_sq
  field_simp
  nlinarith [h]

/-- **The photon degree splits golden:** `φ² + φ⁻² = 3`. -/
theorem phi_sq_add_inv_sq : phi ^ 2 + (phi ^ 2)⁻¹ = 3 := by
  have hpos : 0 < phi := by
    unfold phi
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have hsq := phi_sq
  have hne : phi ^ 2 ≠ 0 := by positivity
  field_simp
  nlinarith [hsq, hpos]

/-- The golden eigenvalues are the roots of `x² + x - 1`. -/
theorem golden_root_inv : (phi⁻¹) ^ 2 + phi⁻¹ - 1 = 0 := by
  have hpos : 0 < phi := by
    unfold phi
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have hsq := phi_sq
  field_simp
  nlinarith [hsq, hpos]

theorem golden_root_neg : (-phi) ^ 2 + (-phi) - 1 = 0 := by
  have hsq := phi_sq
  nlinarith [hsq]

/-- **The golden block's photon gap.** Every root of `x² + x - 1` has
`3 - x ≥ 4 - φ`. -/
theorem golden_gap_ge {x : ℝ} (hx : x ^ 2 + x - 1 = 0) : 4 - phi ≤ 3 - x := by
  have hsq := phi_sq
  have hroots : x = phi⁻¹ ∨ x = -phi := by
    have hpos : 0 < phi := by
      unfold phi
      have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      linarith
    have hfac : (x - phi⁻¹) * (x + phi) = 0 := by
      have hinv : phi⁻¹ = phi - 1 := by field_simp; nlinarith [hsq]
      rw [hinv]; nlinarith [hx, hsq]
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  have hinv : phi⁻¹ = phi - 1 := by
    have hpos : 0 < phi := by
      unfold phi
      have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      linarith
    field_simp; nlinarith [hsq]
  rcases hroots with rfl | rfl
  · rw [hinv]; linarith
  · linarith [one_le_phi]

/-- **The golden gap clears the Pólya coefficient by a factor of nineteen.** -/
theorem eighth_lt_golden_gap : (1 / 8 : ℝ) < 4 - phi := by
  unfold phi
  have h5 : Real.sqrt 5 < 2.24 := by
    have := sqrt_five_sq
    nlinarith [Real.sqrt_nonneg 5, this]
  linarith

end RHClose.Verification.GoldenBlockGap

#print axioms RHClose.Verification.GoldenBlockGap.phi_sq_add_inv_sq
#print axioms RHClose.Verification.GoldenBlockGap.golden_gap_ge
#print axioms RHClose.Verification.GoldenBlockGap.eighth_lt_golden_gap
