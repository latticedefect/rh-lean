import UnequalSplitVariation
import UnequalSplitDilations
import UnequalSplitActualKernel

/-! V303 finite square-root estimate, followed by full-unit reassembly.
Development source only. Integration is added after the source contracts compile. -/

noncomputable section

open Finset

namespace DesertTargetAudit.UnequalSplit

theorem reciprocal_sqrt_step (n : ℕ) :
    1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
  have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hpos).mpr
  have hnext := Real.sq_sqrt (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
  have hprev := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
  norm_num only [Nat.cast_add, Nat.cast_one] at *
  nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]

theorem sum_reciprocal_sqrt_range_le (L : ℕ) :
    (∑ n ∈ range L, 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (L : ℝ) := by
  have htel : (∑ n ∈ range L,
      (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ))) = Real.sqrt (L : ℝ) := by
    simpa only [Nat.Ico_zero_eq_range, Nat.cast_zero, Real.sqrt_zero, sub_zero] using
      Finset.sum_Ico_sub (fun n : ℕ => Real.sqrt (n : ℝ)) (Nat.zero_le L)
  calc
    _ ≤ ∑ n ∈ range L,
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) :=
      Finset.sum_le_sum (fun n _ => reciprocal_sqrt_step n)
    _ = _ := by rw [← Finset.mul_sum, htel]

theorem sum_reciprocal_sqrt_Ico_le (L : ℕ) :
    (∑ m ∈ Ico 1 L, 1 / Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt (L : ℝ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h := sum_reciprocal_sqrt_range_le (L - 1)
  have hmono : 2 * Real.sqrt ((L - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (L : ℝ) :=
    mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le L 1))) (by norm_num)
  simpa only [Nat.add_comm] using h.trans hmono

theorem sqrt_dilationLength_le {L m : ℕ} (hm : 0 < m) :
    Real.sqrt (dilationLength L m : ℝ) ≤ Real.sqrt (L : ℝ) / Real.sqrt (m : ℝ) := by
  have hpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  apply (le_div_iff₀ hpos).mpr
  have hmul : dilationLength L m * m ≤ L :=
    (Nat.div_mul_le_self (L - 1) m).trans (Nat.sub_le L 1)
  rw [← Real.sqrt_mul (Nat.cast_nonneg (dilationLength L m))]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hmul)

theorem sum_sqrt_dilationLength_le (L : ℕ) :
    (∑ m ∈ Ico 1 L, Real.sqrt (dilationLength L m : ℝ)) ≤ 2 * (L : ℝ) := by
  calc
    _ ≤ Real.sqrt (L : ℝ) * ∑ m ∈ Ico 1 L, 1 / Real.sqrt (m : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      have h := sqrt_dilationLength_le (L := L) (show 0 < m from (mem_Ico.mp hm).1)
      simpa only [mul_one_div] using h
    _ ≤ Real.sqrt (L : ℝ) * (2 * Real.sqrt (L : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_sqrt_Ico_le L) (Real.sqrt_nonneg _)
    _ = 2 * (L : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))]

theorem reassembly_totalVariation_nonneg (L : ℕ) (k : ℕ → ℝ) : 0 ≤ totalVariation L k :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem mobiusLift_repBounded_twentyfour (L : ℕ) (k : ℕ → ℝ)
    (hL : 4 ≤ L) (hsupp : ∀ n, n = 0 ∨ L ≤ n → k n = 0)
    (hk1 : k 1 = 0) (hsum : ∑ n ∈ Ico 1 L, k n = 0) :
    RepBounded L (24 * (L : ℝ) * totalVariation L k) (mobiusLift L k) := by
  have hV := reassembly_totalVariation_nonneg L k
  have hpieces : ∀ m ∈ Ico 1 L,
      RepBounded L (12 * totalVariation L k * Real.sqrt (dilationLength L m : ℝ))
        (fun n => V295.muAF m * centeredDilation L k m n) := by
    intro m hm
    have hN : 1 ≤ dilationLength L m := one_le_dilationLength hm
    have hNL : dilationLength L m ≤ L :=
      (Nat.div_le_self (L - 1) m).trans (Nat.sub_le L 1)
    have hq := zero_sum_repBounded_totalVariation (centeredDilation L k m) hN
      (centeredDilation_support L k m hL hm hsupp)
      (centeredDilation_sum_zero L k m hL hm)
    have hqL : RepBounded L
        (12 * totalVariation L k * Real.sqrt (dilationLength L m : ℝ))
        (centeredDilation L k m) := by
      apply (RepBounded.mono_L hNL hq).mono_bound
      calc
        _ ≤ 4 * Real.sqrt (dilationLength L m : ℝ) * (3 * totalVariation L k) :=
          mul_le_mul_of_nonneg_left
            (centeredDilation_variation_le L k m hL hm hsupp hsum) (by positivity)
        _ = _ := by ring
    apply (RepBounded.smul (V295.muAF m) hqL).mono_bound
    calc
      _ ≤ 1 * (12 * totalVariation L k * Real.sqrt (dilationLength L m : ℝ)) :=
        mul_le_mul_of_nonneg_right (V295.muAF_abs_le_one m) (by positivity)
      _ = _ := one_mul _
  have hrep := RepBounded.finset_sum (Ico 1 L)
    (fun m => 12 * totalVariation L k * Real.sqrt (dilationLength L m : ℝ))
    (fun m n => V295.muAF m * centeredDilation L k m n) hpieces
  have hcost : (∑ m ∈ Ico 1 L,
      12 * totalVariation L k * Real.sqrt (dilationLength L m : ℝ)) ≤
      24 * (L : ℝ) * totalVariation L k := by
    calc
      _ = 12 * totalVariation L k *
          ∑ m ∈ Ico 1 L, Real.sqrt (dilationLength L m : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 12 * totalVariation L k * (2 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_dilationLength_le L) (by positivity)
      _ = _ := by ring
  exact (hrep.mono_bound hcost).congr
    (fun n => (mobiusLift_eq_centered L k hL hsupp hk1 n).symm)

theorem universal_unequal_split_representation_bound
    (L : ℕ) (hL : 4 ≤ L) (_heven : Even L) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0)
    (hk1 : k 1 = 0)
    (hsum : ∑ n ∈ Finset.Ico 1 L, k n = 0) :
    ∃ c : ℕ × ℕ → ℝ,
      (∀ p ∉ splitPairs L, c p = 0) ∧
      (∀ d : ℕ, 0 < d →
        ∑ p ∈ splitPairs L, c p * splitRow p.1 p.2 d = k d) ∧
      (∑ p ∈ splitPairs L, rho p.1 p.2 * |c p| ≤
        12 * (2 + 4 / Real.log 2) * (L : ℝ) * totalVariation L k) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : (24 : ℝ) ≤ 12 * (2 + 4 / Real.log 2) := by
    have hd : (0 : ℝ) ≤ 4 / Real.log 2 := div_nonneg (by norm_num) hlog.le
    nlinarith
  apply universal_of_repBounded L _ k hsupp
  apply (mobiusLift_repBounded_twentyfour L k hL hsupp hk1 hsum).mono_bound
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg L)) (reassembly_totalVariation_nonneg L k)

theorem actual_unequal_split_representation_variation_bound
    (x w : ℕ) (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ∃ c : ℕ × ℕ → ℝ,
      (∀ p ∉ splitPairs (w * x), c p = 0) ∧
      (∀ d : ℕ, 0 < d →
        ∑ p ∈ splitPairs (w * x), c p * splitRow p.1 p.2 d = ktildeZeroExt x w d) ∧
      (∑ p ∈ splitPairs (w * x), rho p.1 p.2 * |c p| ≤
        12 * (2 + 4 / Real.log 2) * (w : ℝ) *
          (3 * V298.J0 + 2 * V298.M0) * Real.sqrt (x : ℝ)) := by
  have hx0 : 0 < x := by omega
  have hx1 : 1 < x := by omega
  have hL : 4 ≤ w * x := by rcases hw with rfl | rfl <;> omega
  have heven : Even (w * x) := by
    rcases hw with rfl | rfl
    · exact ⟨x, by omega⟩
    · exact ⟨2 * x, by omega⟩
  obtain ⟨c, hc0, hceq, hcB⟩ := universal_unequal_split_representation_bound
    (w * x) hL heven (ktildeZeroExt x w) (ktildeZeroExt_support hx0)
    (ktildeZeroExt_one hx1) (ktildeZeroExt_sum_zero hx0)
  refine ⟨c, hc0, hceq, hcB.trans ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hx0)
  have hdiv : (x : ℝ) / Real.sqrt (x : ℝ) = Real.sqrt (x : ℝ) := by
    apply (div_eq_iff hsqrt.ne').mpr
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg x : (0 : ℝ) ≤ (x : ℝ))]
  calc
    _ ≤ 12 * (2 + 4 / Real.log 2) * ((w * x : ℕ) : ℝ) *
        ((3 * V298.J0 + 2 * V298.M0) / Real.sqrt (x : ℝ)) :=
      mul_le_mul_of_nonneg_left (ktildeZeroExt_variation_le hx hw) (by positivity)
    _ = 12 * (2 + 4 / Real.log 2) * (w : ℝ) *
        (3 * V298.J0 + 2 * V298.M0) * ((x : ℝ) / Real.sqrt (x : ℝ)) := by
      push_cast
      ring
    _ = _ := by rw [hdiv]

end DesertTargetAudit.UnequalSplit
