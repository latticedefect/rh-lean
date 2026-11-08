import ResidualDecay
import ActualGate

namespace DesertOctavian.V175
open scoped BigOperators

/-- Zero is outside every gate support; positive indices keep the actual coefficient. -/
noncomputable def coefficient (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then V158.signedHistoryCoefficient n hn else 0

noncomputable def residual (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then V159.e_n n hn else 0

theorem coefficient_eq (n : ℕ) (hn : 1 ≤ n) :
    coefficient n = V158.signedHistoryCoefficient n hn := by
  simp only [coefficient, dif_pos hn]

theorem residual_eq (n : ℕ) (hn : 1 ≤ n) :
    residual n = V159.e_n n hn := by
  simp only [residual, dif_pos hn]

/-- The complete signed coefficient read at the original weights and cutoff. -/
noncomputable def coefficientGate (X t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    DesertTransfer.gateWeight X n * coefficient n * Real.cos (t * Real.log n)

/-- The literal complementary arithmetic correction at the same height. -/
noncomputable def residualGate (X t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    DesertTransfer.gateWeight X n * residual n * Real.cos (t * Real.log n)

/-- Exact decomposition, without a value or sign assumption on the baseline. -/
theorem coefficientGate_eq (X t : ℝ) :
    coefficientGate X t = V159.c_id * originalMangoldtGate X t + residualGate X t := by
  unfold coefficientGate originalMangoldtGate residualGate
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [coefficient_eq n hn1, residual_eq n hn1,
    V159.signedHistoryCoefficient_eq_baseline_add_residual]
  ring

end DesertOctavian.V175
