import RHClose.ConjugateEndpointWave

/-!
The Wick sector bound: the difference-log norm dominates the sum-log pairing.

`ConjugateEndpointWave.conjugation_sector_squares` proves

    normSq z + (z*z).re = 2 (Re z)^2,      normSq z - (z*z).re = 2 (Im z)^2,

both right sides squares. Hence `|(z*z).re| <= normSq z`, with equality only
when `z` is purely real or purely imaginary.

Read on the wave: `completePhaseWave_square_re_sumLog` shows `(W*W).re` carries
SUM-log phases `cos(γ(log m + log n))`, while the ordinary norm carries
DIFFERENCE-log phases `cos(γ(log m - log n))`. The difference-log form is
positive semidefinite (`TwistGramNonneg`); the sum-log form is indefinite.
This file proves the PSD one dominates the indefinite one, termwise and in
sum, which is the Krein signature as an inequality.

By `conjugateEndpointTime_pairing` the combined involution's pairing is
`-epsilon * (W*W).re`, so the same bound controls it, with `epsilon` the
endpoint eigenvalue sign. No RH consequence is claimed.
-/

namespace RHClose.Verification.WickSectorBound

open Complex Finset
open RHClose.ConjugateEndpointWave

/-- **The sector bound.** The signed square never exceeds the norm. -/
theorem abs_re_sq_le_normSq (z : ℂ) : |(z * z).re| ≤ Complex.normSq z := by
  obtain ⟨hplus, hminus⟩ := conjugation_sector_squares z
  have h1 : 0 ≤ Complex.normSq z + (z * z).re := by
    rw [hplus]; positivity
  have h2 : 0 ≤ Complex.normSq z - (z * z).re := by
    rw [hminus]; positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Equality forces the wave to sit in one sector: purely real or purely
imaginary at that cell. -/
theorem normSq_sub_abs_re_sq_eq_two_min_sq (z : ℂ) :
    Complex.normSq z - |(z * z).re| =
      2 * min (z.re ^ 2) (z.im ^ 2) := by
  obtain ⟨hplus, hminus⟩ := conjugation_sector_squares z
  rcases abs_cases ((z * z).re) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    have : min (z.re ^ 2) (z.im ^ 2) = z.im ^ 2 := by
      apply min_eq_right; nlinarith [hplus, hminus, sq_nonneg z.re, sq_nonneg z.im]
    rw [this]; linarith
  · rw [h]
    have : min (z.re ^ 2) (z.im ^ 2) = z.re ^ 2 := by
      apply min_eq_left; nlinarith [hplus, hminus, sq_nonneg z.re, sq_nonneg z.im]
    rw [this]; linarith

/-- **Summed over cells**: the difference-log total dominates the sum-log
total in absolute value. -/
theorem abs_sum_re_sq_le_sum_normSq {n : ℕ} (W : Fin n → ℂ) :
    |∑ i, (W i * W i).re| ≤ ∑ i, Complex.normSq (W i) :=
  le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum fun i _ => abs_re_sq_le_normSq (W i))

/-- **The involution pairing is controlled by the norm.** Writing the pairing
through `conjugateEndpointTime_pairing`, its absolute value is at most the
norm total whenever the endpoint sign has modulus one. -/
theorem abs_pairing_le_sum_normSq {n : ℕ} (W : Fin n → ℂ)
    {epsilon : ℝ} (heps : |epsilon| ≤ 1) :
    |∑ i, (-epsilon) * (W i * W i).re| ≤ ∑ i, Complex.normSq (W i) := by
  have hstep : |∑ i, (-epsilon) * (W i * W i).re| =
      |epsilon| * |∑ i, (W i * W i).re| := by
    rw [← Finset.mul_sum, abs_mul, abs_neg]
  rw [hstep]
  have hnn : 0 ≤ ∑ i, Complex.normSq (W i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  calc |epsilon| * |∑ i, (W i * W i).re|
      ≤ 1 * |∑ i, (W i * W i).re| := by
        exact mul_le_mul_of_nonneg_right heps (abs_nonneg _)
    _ = |∑ i, (W i * W i).re| := one_mul _
    _ ≤ ∑ i, Complex.normSq (W i) := abs_sum_re_sq_le_sum_normSq W

end RHClose.Verification.WickSectorBound

#print axioms RHClose.Verification.WickSectorBound.abs_re_sq_le_normSq
#print axioms RHClose.Verification.WickSectorBound.normSq_sub_abs_re_sq_eq_two_min_sq
#print axioms RHClose.Verification.WickSectorBound.abs_sum_re_sq_le_sum_normSq
#print axioms RHClose.Verification.WickSectorBound.abs_pairing_le_sum_normSq
