import ResidualDecay
import GateBounds
import OriginalBaseline

/-! Corollaries of the accepted V174/V199/V201 estimates for the literal
complete signed source. These do not control its original carrier-weighted gate. -/
noncomputable section
namespace DesertOctavian.V203

/-- Remove only the actual unit carrier from the full original mixed shell.
Every history, ordered return pair, physical scale and normalization remains. -/
def uncarriedShell (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : ℂ :=
  (V176.carrier n t)⁻¹ * V176.mixedShell n hn t

/-- The existing exact source decomposition after removing the unit carrier. -/
theorem uncarriedShell_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    uncarriedShell n hn t =
      (V158.signedHistoryCoefficient n hn : ℂ) + V176.offProfile n hn t := by
  have hc : V176.carrier n t ≠ 0 := by
    intro h
    have := V199.carrier_norm n t
    rw [h, norm_zero] at this
    norm_num at this
  rw [uncarriedShell, V176.mixedShell_eq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The proved orientation gives a uniform lower bound on the true denominator. -/
theorem baseline_abs_lower : (5 / 168 : ℝ) ≤ |V159.c_id| := by
  rw [abs_of_neg V201.actual_c_id_neg]
  linarith [V201.actual_c_id_le_neg_five_div_168]

/-- Relative error is measured in the complex norm, including the imaginary part. -/
theorem relative_error_norm (z : ℂ) :
    ‖z / (V159.c_id : ℂ) - 1‖ = ‖z - (V159.c_id : ℂ)‖ / |V159.c_id| := by
  have hc : (V159.c_id : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_lt V201.actual_c_id_neg)
  rw [div_sub_one hc, norm_div, Complex.norm_real, Real.norm_eq_abs]

/-- Exact all-index/all-absolute-height ratio bound, deduced from the existing
coefficient residual, complementary-source decay and negative baseline. -/
theorem actual_uncarriedShell_relative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (t : ℝ), 1 ≤ |t| →
        ‖uncarriedShell n (by omega) t / (V159.c_id : ℂ) - 1‖ ≤
          (168 / 5 : ℝ) * (C / (n : ℝ) +
            K * (n : ℝ)^4 * ((n : ℝ)^16 / |t|)^(1 / 7681 : ℝ)) := by
  obtain ⟨C, hC, hcoefficient⟩ := V174.abs_signedHistoryCoefficient_sub_baseline_le_inv
  obtain ⟨K, hK, hoff⟩ := V199.actual_offProfile_cutoff_bound
  refine ⟨C, hC, K, hK, ?_⟩
  intro n hn t ht
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have herror : ‖uncarriedShell n hn1 t - (V159.c_id : ℂ)‖ ≤
      C / (n : ℝ) + K * (n : ℝ)^4 * ((n : ℝ)^16 / |t|)^(1 / 7681 : ℝ) := by
    rw [uncarriedShell_eq]
    calc
      _ = ‖((V158.signedHistoryCoefficient n hn1 - V159.c_id : ℝ) : ℂ) +
          V176.offProfile n hn1 t‖ := by congr 1; push_cast; ring
      _ ≤ ‖((V158.signedHistoryCoefficient n hn1 - V159.c_id : ℝ) : ℂ)‖ +
          ‖V176.offProfile n hn1 t‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hcoefficient n hn1)
        (hoff n hnR n hn1 le_rfl t ht)
  rw [relative_error_norm]
  have habs : 0 < |V159.c_id| := lt_of_lt_of_le (by norm_num) baseline_abs_lower
  calc
    _ ≤ (C / (n : ℝ) + K * (n : ℝ)^4 *
        ((n : ℝ)^16 / |t|)^(1 / 7681 : ℝ)) / |V159.c_id| :=
      div_le_div_of_nonneg_right herror habs.le
    _ ≤ (C / (n : ℝ) + K * (n : ℝ)^4 *
        ((n : ℝ)^16 / |t|)^(1 / 7681 : ℝ)) / (5 / 168 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) baseline_abs_lower
    _ = _ := by ring

end DesertOctavian.V203
