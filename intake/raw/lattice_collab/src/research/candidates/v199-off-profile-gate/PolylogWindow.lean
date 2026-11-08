import OriginalDeterministicTransfer

namespace DesertOctavian.V199

open Filter
open scoped Topology

/-- Explicit envelope conversion for the original finite-X decay exponents. -/
theorem polylog_power_envelope (C a X t : ℝ) (hC : 0 ≤ C)
    (hX : 2 ≤ X) (ht : 2 ≤ t) (hwindow : X ≤ (Real.log t) ^ a) :
    C * X ^ 5 * (X ^ 16 / |t|) ^ (1 / 7681 : ℝ) ≤
      C * ((Real.log t) ^ (a * (5 + 16 / 7681)) / t ^ (1 / 7681 : ℝ)) := by
  have hXp : 0 < X := by linarith
  have htp : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hpower : X ^ 5 * (X ^ 16) ^ (1 / 7681 : ℝ) =
      X ^ (5 + 16 / 7681 : ℝ) := by
    calc
      X ^ 5 * (X ^ 16) ^ (1 / 7681 : ℝ) =
          X ^ (5 : ℝ) * X ^ ((16 : ℝ) * (1 / 7681 : ℝ)) := by
        have h16 := (Real.rpow_natCast_mul hXp.le 16 (1 / 7681 : ℝ)).symm
        norm_num at h16 ⊢
        exact Or.inl h16
      _ = X ^ (5 + 16 / 7681 : ℝ) := by
        rw [← Real.rpow_add hXp]
        congr 1
        ring
  rw [abs_of_pos htp, Real.div_rpow (pow_nonneg hXp.le 16) htp.le]
  calc
    C * X ^ 5 * ((X ^ 16) ^ (1 / 7681 : ℝ) / t ^ (1 / 7681 : ℝ)) =
        C * ((X ^ 5 * (X ^ 16) ^ (1 / 7681 : ℝ)) / t ^ (1 / 7681 : ℝ)) := by
      ring
    _ = C * (X ^ (5 + 16 / 7681 : ℝ) / t ^ (1 / 7681 : ℝ)) := by rw [hpower]
    _ ≤ C * (((Real.log t) ^ a) ^ (5 + 16 / 7681 : ℝ) / t ^ (1 / 7681 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hXp.le hwindow (by norm_num))
          (Real.rpow_nonneg htp.le _)) hC
    _ = C * ((Real.log t) ^ (a * (5 + 16 / 7681)) / t ^ (1 / 7681 : ℝ)) := by
      rw [← Real.rpow_mul hlog.le]

/-- A uniform finite-X bound gives uniform smallness throughout every positive
polylogarithmic cutoff window. The actual gate instantiation is separate. -/
theorem polylog_window_small_of_bound (F : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ, 1 ≤ |t| →
      |F X t| ≤ C * X ^ 5 * (X ^ 16 / |t|) ^ (1 / 7681 : ℝ)) :
    ∀ a : ℝ, 0 < a → ∀ η : ℝ, 0 < η → ∃ T : ℝ, 1 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ X : ℝ, 2 ≤ X →
        X ≤ (Real.log t) ^ a → |F X t| ≤ η := by
  intro a _ha η hη
  have hsmall : ∀ᶠ t : ℝ in atTop,
      C * ((Real.log t) ^ (a * (5 + 16 / 7681)) / t ^ (1 / 7681 : ℝ)) < η :=
    (DesertTransfer.polylog_envelope_tends_zero C (a * (5 + 16 / 7681))
      (1 / 7681) (by norm_num)).eventually (gt_mem_nhds hη)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hsmall
  refine ⟨max 2 T, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), ?_⟩
  intro t ht X hX hwindow
  have ht2 : 2 ≤ t := (le_max_left 2 T).trans ht
  have ht1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith : 0 < t)]; linarith
  calc
    |F X t| ≤ C * X ^ 5 * (X ^ 16 / |t|) ^ (1 / 7681 : ℝ) := hbound X hX t ht1
    _ ≤ C * ((Real.log t) ^ (a * (5 + 16 / 7681)) / t ^ (1 / 7681 : ℝ)) :=
      polylog_power_envelope C a X t hC hX ht2 hwindow
    _ ≤ η := (hT t ((le_max_right 2 T).trans ht)).le

end DesertOctavian.V199
