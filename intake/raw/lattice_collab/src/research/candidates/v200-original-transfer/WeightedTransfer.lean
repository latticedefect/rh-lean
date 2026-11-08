import ActualGate
import OscillatoryPairs
import WeightedCorrection

/-! Conditional aggregation for the literal original H-G discrepancy. The
original-pair decay premise is discharged in the final V200 transfer theorem. -/
noncomputable section
namespace DesertOctavian.V200
open scoped BigOperators

/-- One actual pair-decay constant controls all original weighted cutoffs.
The complete shell, every prime power, floor and taper are retained, as is
the factor one half from the exact collision-normalized discrepancy bound. -/
theorem original_transfer_bound_of_pair_decay (C : ℝ) (hC : 0 < C)
    (hpair : ∀ (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n),
      ¬ clockCollision i.1 j.1 → ∀ t : ℝ, 1 ≤ |t| →
      ‖pairOverlap n hn t i j‖ ≤ C * ((n : ℝ)^16 / |t|)^(1 / 7681 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ, 1 ≤ |t| →
      |actualReturnGate X t - originalMangoldtGate X t| ≤
        K * X^5 * (X^16 / |t|)^(1 / 7681 : ℝ) := by
  let A : ℝ := (25 : ℝ)^8 * C
  have hA : 0 < A := by dsimp [A]; positivity
  let M : ℝ := ∑' n : ℕ, V175.mangoldtMajorant n
  have hM : 0 ≤ M := tsum_nonneg V175.mangoldtMajorant_nonneg
  refine ⟨A * (M + 1) / 2, by positivity, ?_⟩
  intro X hX t ht
  let R : ℝ := (X^16 / |t|)^(1 / 7681 : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hX0 : 0 ≤ X := by linarith
  have hterm : ∀ n ∈ Finset.Icc 2 ⌊X⌋₊,
      DesertTransfer.gateWeight X n *
          |actualShellAmplitude n t - collisionNormalization n| ≤
        (A * X^5 * R) * V175.mangoldtMajorant n := by
    intro n hn
    obtain ⟨hn2, hnmax⟩ := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnX : (n : ℝ) ≤ X :=
      (show (n : ℝ) ≤ ⌊X⌋₊ by exact_mod_cast hnmax).trans
        (Nat.floor_le (by linarith))
    have hw := DesertTransfer.gateWeight_nonneg X n (by linarith) hn1 hnX
    have hW : 0 ≤ DesertTransfer.gateWeight X n / (n : ℝ) := div_nonneg hw hn0.le
    have hb : ∀ i j : ShellIndex n, ¬ clockCollision i.1 j.1 →
        ‖pairOverlap n hn1 t i j‖ ≤ C * R := by
      intro i j hij
      calc
        _ ≤ C * ((n : ℝ)^16 / |t|)^(1 / 7681 : ℝ) := hpair n hn1 i j hij t ht
        _ ≤ C * R := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hn0.le hnX 16) (abs_nonneg t)
    have ha : |actualShellAmplitude n t - collisionNormalization n| ≤
        A * (n : ℝ)^4 * R := by
      rw [actualShellAmplitude_eq n hn1]
      calc
        _ ≤ 25^8 * (n : ℝ)^4 * (C * R) :=
          shellAmplitude_error_quartic_of_pair_bound n hn1 t (C * R)
            (mul_nonneg hC.le hR) hb
        _ = _ := by dsimp [A]; ring
    calc
      _ ≤ DesertTransfer.gateWeight X n * (A * (n : ℝ)^4 * R) :=
        mul_le_mul_of_nonneg_left ha hw
      _ = (A * (n : ℝ)^5 * R) * (DesertTransfer.gateWeight X n / (n : ℝ)) := by
        field_simp
      _ ≤ (A * X^5 * R) * (DesertTransfer.gateWeight X n / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hW
        apply mul_le_mul_of_nonneg_right _ hR
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le hnX 5) hA.le
      _ ≤ (A * X^5 * R) * V175.mangoldtMajorant n :=
        mul_le_mul_of_nonneg_left (V175.gateWeight_div_le X n hX hn1) (by positivity)
  calc
    _ ≤ (∑ n ∈ Finset.Icc 2 ⌊X⌋₊, DesertTransfer.gateWeight X n *
        |actualShellAmplitude n t - collisionNormalization n|) / 2 :=
      actualReturnGate_discrepancy X t hX
    _ ≤ (∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        (A * X^5 * R) * V175.mangoldtMajorant n) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by norm_num)
    _ = ((A * X^5 * R) * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, V175.mangoldtMajorant n) / 2 := by
      rw [Finset.mul_sum]
    _ ≤ ((A * X^5 * R) * M) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (V175.sum_mangoldtMajorant_le _) (by positivity)
    _ ≤ ((A * X^5 * R) * (M + 1)) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by dsimp [R]; ring

end DesertOctavian.V200
