import CorrelationDecay
import OuterAverages
import MixedGate
import ShellGrowth

/-! Bounds on the original complementary gate. Ordered return pairs are never
averaged; cancellation removes only the outer cardinality and ONE return card. -/
noncomputable section
namespace DesertOctavian.V199
open scoped BigOperators
open Classical

/-- A bound per actual nonmatching triple gives the square return multiplicity.
The outer index alone is averaged; its profile predicate is still triplewise. -/
theorem outerOffProfileAverage_norm_le (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (t B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ (b : ShellIndex m) (i j : ShellIndex n),
      ¬ V158.outerProfileMatch n hn m hm b i j →
      ‖V177.outerCorrelation n hn m hm b i j t‖ ≤ B) :
    ‖V178.outerOffProfileAverage n hn m hm t‖ ≤ V158.shellCard n ^ 2 * B := by
  have hsum : ‖V178.outerOffProfileSum n hn m hm t‖ ≤
      V158.shellCard m * (V158.shellCard n ^ 2 * B) := by
    unfold V178.outerOffProfileSum
    calc
      _ ≤ ∑ b : ShellIndex m, ∑ i : ShellIndex n, ∑ j : ShellIndex n,
          ‖if V158.outerProfileMatch n hn m hm b i j then (0 : ℂ)
            else V177.outerCorrelation n hn m hm b i j t‖ := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro b _
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        exact norm_sum_le _ _
      _ ≤ ∑ _b : ShellIndex m, ∑ _i : ShellIndex n, ∑ _j : ShellIndex n, B := by
        apply Finset.sum_le_sum
        intro b _
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · simpa using hB
        · exact hb b i j h
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, V158.shellCard]
        ring
  have hmpos := V158.shellCard_pos m
  rw [V178.outerOffProfileAverage, norm_mul, norm_div, norm_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmpos]
  calc
    _ ≤ (1 / V158.shellCard m) *
        (V158.shellCard m * (V158.shellCard n ^ 2 * B)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

/-- The literal normalization leaves shellCard(n)/collisionNormalization(n).
This displays the return multiplicity before using the coarse denominator bound. -/
theorem offProfile_norm_le_ratio (n : ℕ) (hn : 1 ≤ n) (t B : ℝ)
    (hB : 0 ≤ B)
    (hb : ∀ (m : ℕ) (hm : 1 ≤ m), m ≤ 3 →
      ∀ (b : ShellIndex m) (i j : ShellIndex n),
      ¬ V158.outerProfileMatch n hn m hm b i j →
      ‖V177.outerCorrelation n hn m hm b i j t‖ ≤ B) :
    ‖V176.offProfile n hn t‖ ≤
      V158.shellCard n / collisionNormalization n * (2 * B) := by
  have hr := V158.shellCard_pos n
  have hL := collisionNormalization_pos hn
  rw [V178.offProfile_eq_outerAverage, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hr hL)]
  calc
    _ ≤ (V158.shellCard n * collisionNormalization n)⁻¹ *
        (‖V178.outerOffProfileAverage n hn 3 (by omega) t‖ +
         ‖V178.outerOffProfileAverage n hn 2 (by omega) t‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (V158.shellCard n * collisionNormalization n)⁻¹ *
        (V158.shellCard n ^ 2 * B + V158.shellCard n ^ 2 * B) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        (outerOffProfileAverage_norm_le n hn 3 (by omega) t B hB (hb 3 (by omega) (by omega)))
        (outerOffProfileAverage_norm_le n hn 2 (by omega) t B hB (hb 2 (by omega) (by omega)))
    _ = _ := by field_simp; ring

/-- Complete actual shells supply a quartic factor, with the original denominator. -/
theorem offProfile_norm_le_quartic (n : ℕ) (hn : 1 ≤ n) (t B : ℝ)
    (hB : 0 ≤ B)
    (hb : ∀ (m : ℕ) (hm : 1 ≤ m), m ≤ 3 →
      ∀ (b : ShellIndex m) (i j : ShellIndex n),
      ¬ V158.outerProfileMatch n hn m hm b i j →
      ‖V177.outerCorrelation n hn m hm b i j t‖ ≤ B) :
    ‖V176.offProfile n hn t‖ ≤ 2 * (25 : ℝ)^8 * (n : ℝ)^4 * B := by
  have hr := V158.shellCard_pos n
  have hL : 1 ≤ collisionNormalization n := (by norm_num : (1 : ℝ) ≤ 2).trans
    (collisionNormalization_two_le hn)
  have hg : V158.shellCard n ≤ (25 : ℝ)^8 * (n : ℝ)^4 := by
    have h := shell_card_quartic_bound hn
    simpa [V158.shellCard, ShellIndex] using (show ((shell n).card : ℝ) ≤
      (25 : ℝ)^8 * (n : ℝ)^4 by exact_mod_cast h)
  calc
    _ ≤ V158.shellCard n / collisionNormalization n * (2 * B) :=
      offProfile_norm_le_ratio n hn t B hB hb
    _ ≤ V158.shellCard n * (2 * B) :=
      mul_le_mul_of_nonneg_right (div_le_self hr.le hL) (by positivity)
    _ ≤ ((25 : ℝ)^8 * (n : ℝ)^4) * (2 * B) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by ring

/-- The actual carrier has unit norm, at every original natural frequency. -/
theorem carrier_norm (n : ℕ) (t : ℝ) : ‖V176.carrier n t‖ = 1 := by
  rw [V176.carrier, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]

/-- Fixed outer shells are absorbed uniformly; return-shell and cutoff powers
are still visible. This is a bound on the original complementary shell. -/
theorem actual_offProfile_cutoff_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 2 ≤ X → ∀ (n : ℕ) (hn : 1 ≤ n),
      (n : ℝ) ≤ X → ∀ t : ℝ, 1 ≤ |t| →
      ‖V176.offProfile n hn t‖ ≤
        K * (n : ℝ)^4 * (X^16 / |t|)^(1 / 7681 : ℝ) := by
  obtain ⟨C, hC, hc⟩ := V198.actual_outerCorrelation_uniform_decay
  let A : ℝ := C * ((3 : ℝ)^16)^(1 / 7681 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * (25 : ℝ)^8 * A, by positivity, ?_⟩
  intro X hX n hn hnX t ht
  let R : ℝ := (X^16 / |t|)^(1 / 7681 : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hX0 : 0 ≤ X := by linarith
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hb : ∀ (m : ℕ) (hm : 1 ≤ m), m ≤ 3 →
      ∀ (b : ShellIndex m) (i j : ShellIndex n),
      ¬ V158.outerProfileMatch n hn m hm b i j →
      ‖V177.outerCorrelation n hn m hm b i j t‖ ≤ A * R := by
    intro m hm hm3 b i j hmatch
    have hmR : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
    have hscale : ((m : ℝ)^16 * (n : ℝ)^16) / |t| ≤
        ((3 : ℝ)^16 * X^16) / |t| := by
      apply div_le_div_of_nonneg_right _ ht0
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg m) hmR 16)
        (pow_le_pow_left₀ (Nat.cast_nonneg n) hnX 16) (by positivity) (by positivity)
    calc
      _ ≤ C * (((m : ℝ)^16 * (n : ℝ)^16) / |t|)^(1 / 7681 : ℝ) :=
        hc n hn m hm b i j hmatch t ht
      _ ≤ C * (((3 : ℝ)^16 * X^16) / |t|)^(1 / 7681 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact Real.rpow_le_rpow (by positivity) hscale (by norm_num)
      _ = A * R := by
        rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
        dsimp [A, R]
        ring
  calc
    _ ≤ 2 * (25 : ℝ)^8 * (n : ℝ)^4 * (A * R) :=
      offProfile_norm_le_quartic n hn t (A * R) (mul_nonneg hA.le hR) hb
    _ = _ := by dsimp [R]; ring

/-- The literal finite support and original positive weights reduce the gate
norm to its weighted shell norm, including its actual unit carrier. -/
theorem offProfileGate_abs_le_sum (X t : ℝ) (hX : 2 ≤ X) :
    |V176.offProfileGate X t| ≤
      ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        DesertTransfer.gateWeight X n * ‖V176.offProfileValue n t‖ := by
  unfold V176.offProfileGate
  calc
    _ ≤ ‖∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        (DesertTransfer.gateWeight X n : ℂ) * V176.carrier n t *
          V176.offProfileValue n t‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        ‖(DesertTransfer.gateWeight X n : ℂ) * V176.carrier n t *
          V176.offProfileValue n t‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hn2, hnmax⟩ := Finset.mem_Icc.mp hn
      have hn1 : 1 ≤ n := by omega
      have hnX : (n : ℝ) ≤ X :=
        (show (n : ℝ) ≤ ⌊X⌋₊ by exact_mod_cast hnmax).trans
          (Nat.floor_le (by linarith))
      have hw := DesertTransfer.gateWeight_nonneg X n (by linarith) hn1 hnX
      rw [norm_mul, norm_mul, carrier_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hw]

/-- One positive constant precedes every cutoff and height. The n^4 return
factor and one n restoring gateWeight/n give X^5, while the original Mangoldt
majorant controls the complete finite sum, retaining every prime power. -/
theorem actual_offProfileGate_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ, 1 ≤ |t| →
      |V176.offProfileGate X t| ≤
        C * X^5 * (X^16 / |t|)^(1 / 7681 : ℝ) := by
  obtain ⟨K, hK, hb⟩ := actual_offProfile_cutoff_bound
  let M : ℝ := ∑' n : ℕ, V175.mangoldtMajorant n
  have hM : 0 ≤ M := tsum_nonneg V175.mangoldtMajorant_nonneg
  refine ⟨K * (M + 1), mul_pos hK (by linarith), ?_⟩
  intro X hX t ht
  let R : ℝ := (X^16 / |t|)^(1 / 7681 : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hX0 : 0 ≤ X := by linarith
  have hterm : ∀ n ∈ Finset.Icc 2 ⌊X⌋₊,
      DesertTransfer.gateWeight X n * ‖V176.offProfileValue n t‖ ≤
        (K * X^5 * R) * V175.mangoldtMajorant n := by
    intro n hn
    obtain ⟨hn2, hnmax⟩ := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnX : (n : ℝ) ≤ X :=
      (show (n : ℝ) ≤ ⌊X⌋₊ by exact_mod_cast hnmax).trans
        (Nat.floor_le (by linarith))
    have hw := DesertTransfer.gateWeight_nonneg X n (by linarith) hn1 hnX
    have hW : 0 ≤ DesertTransfer.gateWeight X n / (n : ℝ) := div_nonneg hw hn0.le
    rw [V176.offProfileValue_eq n hn1]
    calc
      _ ≤ DesertTransfer.gateWeight X n * (K * (n : ℝ)^4 * R) :=
        mul_le_mul_of_nonneg_left (hb X hX n hn1 hnX t ht) hw
      _ = (K * (n : ℝ)^5 * R) * (DesertTransfer.gateWeight X n / (n : ℝ)) := by
        field_simp
      _ ≤ (K * X^5 * R) * (DesertTransfer.gateWeight X n / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hW
        apply mul_le_mul_of_nonneg_right _ hR
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le hnX 5) hK.le
      _ ≤ (K * X^5 * R) * V175.mangoldtMajorant n :=
        mul_le_mul_of_nonneg_left (V175.gateWeight_div_le X n hX hn1) (by positivity)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        DesertTransfer.gateWeight X n * ‖V176.offProfileValue n t‖ :=
      offProfileGate_abs_le_sum X t hX
    _ ≤ ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, (K * X^5 * R) * V175.mangoldtMajorant n :=
      Finset.sum_le_sum hterm
    _ = (K * X^5 * R) * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, V175.mangoldtMajorant n := by
      rw [Finset.mul_sum]
    _ ≤ (K * X^5 * R) * M :=
      mul_le_mul_of_nonneg_left (V175.sum_mangoldtMajorant_le _) (by positivity)
    _ ≤ (K * X^5 * R) * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by dsimp [R]; ring

end DesertOctavian.V199
