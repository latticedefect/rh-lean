import CubicShell
import ActualResidual

namespace DesertOctavian.V174

/-- One fixed constant controls the actual residual and the literal signed
coefficient's departure from its symbolic baseline, on every positive shell. -/
theorem signedResidual_inverse_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      |V159.e_n n hn| ≤ C / (n : ℝ) ∧
      |V158.signedHistoryCoefficient n hn - V159.c_id| ≤ C / (n : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := V170.abs_e_n_le_quadratic_div
  refine ⟨3 * K / 4, by positivity, ?_⟩
  intro n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hDpos : 0 < V158.shellCard n * collisionNormalization n :=
    mul_pos (V158.shellCard_pos n) (collisionNormalization_pos hn)
  have hD := denominator_cubic_lower n hn
  have hmul := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 3 * K / 4)
  have hquot : K * (n : ℝ) ^ 2 /
        (V158.shellCard n * collisionNormalization n) ≤ (3 * K / 4) / (n : ℝ) := by
    apply (div_le_iff₀ hDpos).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hnpos).mpr
    nlinarith only [hmul]
  have he := (hbound n hn).trans hquot
  refine ⟨he, ?_⟩
  rw [V159.signedHistoryCoefficient_eq_baseline_add_residual, add_sub_cancel_left]
  exact he

theorem abs_e_n_le_inv :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      |V159.e_n n hn| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, hb⟩ := signedResidual_inverse_bound
  exact ⟨C, hC, fun n hn => (hb n hn).1⟩

theorem abs_signedHistoryCoefficient_sub_baseline_le_inv :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      |V158.signedHistoryCoefficient n hn - V159.c_id| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, hb⟩ := signedResidual_inverse_bound
  exact ⟨C, hC, fun n hn => (hb n hn).2⟩

end DesertOctavian.V174
