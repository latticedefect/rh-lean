import FiniteAggregate

/-! Bounds on the existing complete signed source. Both complementary
populations remain separate before dividing by the exact original denominator.
No denominator growth or signed-reader estimate is assumed. -/
noncomputable section
namespace DesertOctavian.V170

/-- The complete shell-three contribution minus the complete shell-two
contribution, with their original outer-shell normalizations. -/
def residualNumerator (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  complementaryAverage n hn 3 (by omega) -
    complementaryAverage n hn 2 (by omega)

/-- Literal equality with the previously defined residual; neither factor in
its return-shell denominator is changed. -/
theorem e_n_eq_div (n : ℕ) (hn : 1 ≤ n) :
    V159.e_n n hn = residualNumerator n hn /
      (V158.shellCard n * collisionNormalization n) := by
  change (V158.shellCard n * collisionNormalization n)⁻¹ * residualNumerator n hn =
    residualNumerator n hn / (V158.shellCard n * collisionNormalization n)
  rw [div_eq_mul_inv]
  exact mul_comm _ _

/-- Separate constants bound the negative and positive populations. They are
chosen before the return shell, and no cancellation is required. -/
theorem residualNumerator_signed_bounds :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      -(C₂ * (n : ℝ) ^ 2) ≤ residualNumerator n hn ∧
      residualNumerator n hn ≤ C₃ * (n : ℝ) ^ 2 := by
  obtain ⟨C₂, h₂, hbound₂⟩ := complementaryAverage_le_quadratic 2 (by omega)
  obtain ⟨C₃, h₃, hbound₃⟩ := complementaryAverage_le_quadratic 3 (by omega)
  refine ⟨C₂, C₃, h₂, h₃, ?_⟩
  intro n hn
  have hnonneg₂ := complementaryAverage_nonneg n hn 2 (by omega)
  have hnonneg₃ := complementaryAverage_nonneg n hn 3 (by omega)
  have hupper₂ := hbound₂ n hn
  have hupper₃ := hbound₃ n hn
  dsimp only [residualNumerator]
  constructor <;> linarith

/-- Universal asymmetric bounds for the actual signed residual, retaining
the exact shell cardinality times collision normalization. -/
theorem e_n_signed_bounds :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      -(C₂ * (n : ℝ) ^ 2) / (V158.shellCard n * collisionNormalization n) ≤
        V159.e_n n hn ∧
      V159.e_n n hn ≤
        C₃ * (n : ℝ) ^ 2 / (V158.shellCard n * collisionNormalization n) := by
  obtain ⟨C₂, C₃, h₂, h₃, hb⟩ := residualNumerator_signed_bounds
  refine ⟨C₂, C₃, h₂, h₃, ?_⟩
  intro n hn
  have hD : 0 ≤ V158.shellCard n * collisionNormalization n :=
    le_of_lt (mul_pos (V158.shellCard_pos n) (collisionNormalization_pos hn))
  rw [e_n_eq_div]
  exact ⟨div_le_div_of_nonneg_right (hb n hn).1 hD,
    div_le_div_of_nonneg_right (hb n hn).2 hD⟩

/-- One constant, independent of every positive return shell, bounds the
absolute value of the actual residual with its complete denominator. -/
theorem abs_e_n_le_quadratic_div :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      |V159.e_n n hn| ≤
        K * (n : ℝ) ^ 2 / (V158.shellCard n * collisionNormalization n) := by
  obtain ⟨C₂, C₃, h₂, h₃, hb⟩ := e_n_signed_bounds
  refine ⟨max C₂ C₃, le_trans h₂ (le_max_left _ _), ?_⟩
  intro n hn
  have hD : 0 ≤ V158.shellCard n * collisionNormalization n :=
    le_of_lt (mul_pos (V158.shellCard_pos n) (collisionNormalization_pos hn))
  have h₂max := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C₂ C₃) (sq_nonneg (n : ℝ))) hD
  have h₃max := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right C₂ C₃) (sq_nonneg (n : ℝ))) hD
  apply abs_le.mpr
  constructor
  · have hlo := (hb n hn).1
    rw [neg_div] at hlo
    linarith
  · exact le_trans (hb n hn).2 h₃max

/-- The same bound measures the complete signed-history coefficient's
deviation from its symbolic preserving-profile baseline. -/
theorem abs_signedHistoryCoefficient_sub_baseline_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      |V158.signedHistoryCoefficient n hn - V159.c_id| ≤
        K * (n : ℝ) ^ 2 / (V158.shellCard n * collisionNormalization n) := by
  obtain ⟨K, hK, hb⟩ := abs_e_n_le_quadratic_div
  refine ⟨K, hK, ?_⟩
  intro n hn
  rw [V159.signedHistoryCoefficient_eq_baseline_add_residual, add_sub_cancel_left]
  exact hb n hn

end DesertOctavian.V170
