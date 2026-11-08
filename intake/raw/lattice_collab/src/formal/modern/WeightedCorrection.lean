import CoefficientGate
import MangoldtMajorant

namespace DesertOctavian.V175
open scoped BigOperators

/-- The original taper loses no sign: after dividing by n it is bounded by
exactly the summable inverse-three-halves majorant. -/
theorem gateWeight_div_le (X : ℝ) (n : ℕ) (hX : 2 ≤ X)
    (hn : 1 ≤ n) :
    DesertTransfer.gateWeight X n / (n : ℝ) ≤ mangoldtMajorant n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hXpos : 1 < X := by linarith
  have ht : 1 - Real.log (n : ℝ) / Real.log X ≤ 1 := by
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hd := div_nonneg hlogn (Real.log_pos hXpos).le
    linarith
  have hA : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnpos.le _)
  have hw : DesertTransfer.gateWeight X n ≤
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    unfold DesertTransfer.gateWeight
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hA
  have hp : (n : ℝ) ^ (-(1 : ℝ) / 2) / (n : ℝ) =
      (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    calc
      _ = (n : ℝ) ^ (-(1 : ℝ) / 2) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (-(1 : ℝ) / 2 - 1) := (Real.rpow_sub hnpos _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hw hnpos.le
    _ = mangoldtMajorant n := by rw [mul_div_assoc, hp]; rfl

/-- A termwise consequence of the exact original weights; the residual premise
is supplied by V174 in the unconditional theorem below. -/
theorem residual_term_le (C X t : ℝ) (n : ℕ) (hC : 0 ≤ C) (hX : 2 ≤ X)
    (hn : n ∈ Finset.Icc 2 ⌊X⌋₊) (he : |residual n| ≤ C / (n : ℝ)) :
    |DesertTransfer.gateWeight X n * residual n * Real.cos (t * Real.log n)| ≤
      C * mangoldtMajorant n := by
  obtain ⟨hmin, hmax⟩ := Finset.mem_Icc.mp hn
  have hn1 : 1 ≤ n := by omega
  have hnX : (n : ℝ) ≤ X :=
    (show (n : ℝ) ≤ ⌊X⌋₊ by exact_mod_cast hmax).trans (Nat.floor_le (by linarith))
  have hw := DesertTransfer.gateWeight_nonneg X n (by linarith) hn1 hnX
  rw [abs_mul, abs_mul, abs_of_nonneg hw]
  calc
    _ ≤ (DesertTransfer.gateWeight X n * (C / (n : ℝ))) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left he hw) (Real.abs_cos_le_one _)
        (abs_nonneg _) (mul_nonneg hw (div_nonneg hC (by positivity)))
    _ = C * (DesertTransfer.gateWeight X n / (n : ℝ)) := by ring
    _ ≤ C * mangoldtMajorant n := mul_le_mul_of_nonneg_left
      (gateWeight_div_le X n hX hn1) hC

/-- A single constant controls the literal correction for every cutoff X≥2 and
EVERY real height t, with all prime powers and the original floor/taper retained. -/
theorem residualGate_uniform_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ, |residualGate X t| ≤ M := by
  obtain ⟨C, hC, he⟩ := V174.abs_e_n_le_inv
  refine ⟨C * ∑' n : ℕ, mangoldtMajorant n,
    mul_nonneg hC (tsum_nonneg mangoldtMajorant_nonneg), ?_⟩
  intro X hX t
  unfold residualGate
  calc
    _ ≤ ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        |DesertTransfer.gateWeight X n * residual n * Real.cos (t * Real.log n)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, C * mangoldtMajorant n := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      apply residual_term_le C X t n hC hX hn
      rw [residual_eq n hn1]
      exact he n hn1
    _ = C * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, mangoldtMajorant n := by rw [Finset.mul_sum]
    _ ≤ C * ∑' n : ℕ, mangoldtMajorant n := mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum (Finset.Icc 2 ⌊X⌋₊)
        (fun n _ => mangoldtMajorant_nonneg n) summable_mangoldtMajorant) hC

/-- This concerns the coefficient gate only; no mixed-reader identity is assumed. -/
theorem coefficientGate_uniform_comparison :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ,
      |coefficientGate X t - V159.c_id * originalMangoldtGate X t| ≤ M := by
  obtain ⟨M, hM, hb⟩ := residualGate_uniform_bound
  refine ⟨M, hM, ?_⟩
  intro X hX t
  rw [coefficientGate_eq, add_sub_cancel_left]
  exact hb X hX t

end DesertOctavian.V175
