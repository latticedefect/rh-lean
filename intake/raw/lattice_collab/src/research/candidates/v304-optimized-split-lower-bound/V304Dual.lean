import V304Definitions

/-! Complete finite-column duality. The upper column is retained in the
triangular inverse comparison; no individual prefix row is truncated at L. -/

noncomputable section
open Finset
namespace DesertTargetAudit.V304
open UnequalSplit

private theorem splitPairs_bounds {L : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ splitPairs L) : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ L := by
  simp only [splitPairs, mem_filter, mem_product, mem_Icc] at hp
  omega

/-- Uniqueness for the complete finite multiple-sum transform, including L. -/
private theorem multiple_sum_injective (L : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ n, L < n → f n = 0) (hg : ∀ n, L < n → g n = 0)
    (heq : ∀ d, 0 < d →
      (∑ m ∈ Icc 1 L, f (m * d)) = ∑ m ∈ Icc 1 L, g (m * d)) :
    ∀ n, 0 < n → f n = g n := by
  suffices h : ∀ q n : ℕ, L - n = q → 0 < n → f n = g n by
    intro n hn
    exact h (L - n) n rfl hn
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro n hnq hn
    by_cases hnL : L < n
    · rw [hf n hnL, hg n hnL]
    have hnle : n ≤ L := le_of_not_gt hnL
    have h1 : 1 ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum : (∑ m ∈ Icc 1 L, (f (m * n) - g (m * n))) = 0 := by
      rw [sum_sub_distrib, heq n hn, sub_self]
    have hsingle : (∑ m ∈ Icc 1 L, (f (m * n) - g (m * n))) =
        f n - g n := by
      rw [sum_eq_single 1]
      · simp
      · intro m hm hm1
        by_cases hmnL : L < m * n
        · rw [hf (m * n) hmnL, hg (m * n) hmnL, sub_self]
        have hm2 : 2 ≤ m := by have := (mem_Icc.mp hm).1; omega
        have hmn : n < m * n := by
          have h := Nat.mul_le_mul_right n hm2
          omega
        have hsmall : L - m * n < q := by omega
        rw [ih (L - m * n) hsmall (m * n) rfl (by omega), sub_self]
      · exact fun hnot => (hnot h1).elim
    rw [hsingle] at hsum
    exact sub_eq_zero.mp hsum

theorem columnRep_mobiusLift (L : ℕ) (c : ℕ × ℕ → ℝ) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0)
    (hrep : ColumnRep L c k) (n : ℕ) :
    mobiusLift L k n = ∑ p ∈ splitPairs L, c p * prefixRow p.1 p.2 n := by
  by_cases hn : n = 0
  · subst n
    rw [mobiusLift_zero L k hsupp]
    symm
    apply sum_eq_zero
    intro p _
    simp [prefixRow, prefixInd]
  apply multiple_sum_injective L (mobiusLift L k)
      (fun n => ∑ p ∈ splitPairs L, c p * prefixRow p.1 p.2 n)
      (fun n hn => mobiusLift_of_le L k hsupp (le_of_lt hn)) ?_ ?_ n
      (Nat.pos_of_ne_zero hn)
  · intro n hn
    apply sum_eq_zero
    intro p hp
    rw [prefixRow_of_lt (by have := (splitPairs_bounds hp).2.2; omega), mul_zero]
  · intro d hd
    rw [mobiusLift_inversion L k hsupp d hd]
    symm
    calc
      (∑ m ∈ Icc 1 L, ∑ p ∈ splitPairs L, c p * prefixRow p.1 p.2 (m * d))
          = ∑ p ∈ splitPairs L, ∑ m ∈ Icc 1 L,
              c p * prefixRow p.1 p.2 (m * d) := sum_comm
      _ = ∑ p ∈ splitPairs L, c p * splitRow p.1 p.2 d := by
        apply sum_congr rfl
        intro p hp
        rw [← mul_sum, prefixRow_dictionary L p.1 p.2 d hp hd]
      _ = k d := hrep d hd

private theorem sum_increment (f : ℕ → ℝ) (L : ℕ) :
    (∑ n ∈ Icc 1 L, (f n - f (n - 1))) = f L - f 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

private theorem sum_prefix_increment (F : ℝ → ℝ) (hF : F 0 = 0)
    (L j : ℕ) (hj : j ≤ L) :
    (∑ n ∈ Icc 1 L, prefixInd j n * (F n - F (n - 1 : ℕ))) = F j := by
  have hsub : Icc 1 j ⊆ Icc 1 L := Icc_subset_Icc_right hj
  calc
    (∑ n ∈ Icc 1 L, prefixInd j n * (F n - F (n - 1 : ℕ)))
        = ∑ n ∈ Icc 1 j, prefixInd j n * (F n - F (n - 1 : ℕ)) := by
      symm
      apply sum_subset hsub
      intro n hn hnot
      have hcond : ¬ (1 ≤ n ∧ n ≤ j) := fun h => hnot (mem_Icc.mpr h)
      simp only [prefixInd, if_neg hcond, zero_mul]
    _ = ∑ n ∈ Icc 1 j, (F n - F (n - 1 : ℕ)) := by
      apply sum_congr rfl
      intro n hn
      simp only [prefixInd, if_pos (mem_Icc.mp hn), one_mul]
    _ = F j := by rw [sum_increment (fun n : ℕ => F n), Nat.cast_zero, hF, sub_zero]

theorem dualValue_eq_columns (L : ℕ) (c : ℕ × ℕ → ℝ) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0)
    (hrep : ColumnRep L c k) (F : ℝ → ℝ) (hF : F 0 = 0) :
    dualValue L k F = ∑ p ∈ splitPairs L,
      c p * (F (p.1 + p.2 : ℕ) - F p.1 - F p.2) := by
  unfold dualValue
  simp_rw [columnRep_mobiusLift L c k hsupp hrep, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hb := splitPairs_bounds hp
  calc
    (∑ n ∈ Icc 1 L, (c p * prefixRow p.1 p.2 n) *
        (F n - F (n - 1 : ℕ)))
        = c p * ∑ n ∈ Icc 1 L,
            prefixRow p.1 p.2 n * (F n - F (n - 1 : ℕ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring
    _ = c p * (F (p.1 + p.2 : ℕ) - F p.1 - F p.2) := by
      simp only [prefixRow, sub_mul, sum_sub_distrib]
      rw [sum_prefix_increment F hF L (p.1 + p.2) hb.2.2,
        sum_prefix_increment F hF L p.1 (by omega),
        sum_prefix_increment F hF L p.2 (by omega)]

theorem dualValue_le_cost (L : ℕ) (c : ℕ × ℕ → ℝ) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0)
    (hrep : ColumnRep L c k) (F : ℝ → ℝ) (hF : F 0 = 0)
    (hadm : DualAdmissible F) :
    |dualValue L k F| ≤ ∑ p ∈ splitPairs L, rho p.1 p.2 * |c p| := by
  rw [dualValue_eq_columns L c k hsupp hrep F hF]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  have hb := splitPairs_bounds hp
  rw [abs_mul, mul_comm (rho p.1 p.2)]
  exact mul_le_mul_of_nonneg_left (hadm p.1 p.2 hb.1 hb.2.1) (abs_nonneg _)

private theorem summation_by_parts (f g : ℕ → ℝ) (L : ℕ) :
    (∑ n ∈ Icc 1 L, g n * (f n - f (n - 1))) =
      (∑ n ∈ Icc 1 L, (g n - g (n + 1)) * f n) +
      g (L + 1) * f L - g 1 * f 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

theorem dualValue_eq_jump (L : ℕ) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0)
    (F : ℝ → ℝ) (hF : F 0 = 0) :
    dualValue L k F = ∑ g ∈ Icc 1 L,
      (mobiusLift L k g - mobiusLift L k (g + 1)) * F g := by
  unfold dualValue
  rw [summation_by_parts (fun n : ℕ => F n) (mobiusLift L k) L,
    mobiusLift_of_le L k hsupp (show L ≤ L + 1 by omega),
    Nat.cast_zero, hF]
  ring

theorem dualAdmissible_of_bounds (F : ℝ → ℝ) (hF : F 0 = 0)
    (hlip : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |F s - F t| ≤ |s - t| / 4)
    (henv : ∀ t : ℝ, 0 ≤ t → |F t| ≤ Real.sqrt t / 4) :
    DualAdmissible F := by
  intro a b ha hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hab0 : (0 : ℝ) ≤ a + b := add_nonneg ha0 hb0
  have haF : |F a| ≤ (a : ℝ) / 4 := by
    simpa [hF, abs_of_nonneg ha0] using hlip a 0 ha0 (le_refl 0)
  have hbF : |F b| ≤ (b : ℝ) / 4 := by
    simpa [hF, abs_of_nonneg hb0] using hlip b 0 hb0 (le_refl 0)
  have hstepa : |F ((a : ℝ) + b) - F a| ≤ (b : ℝ) / 4 := by
    simpa [abs_of_nonneg hb0] using hlip ((a : ℝ) + b) a hab0 ha0
  have hstepb : |F ((a : ℝ) + b) - F b| ≤ (a : ℝ) / 4 := by
    simpa [abs_of_nonneg ha0] using hlip ((a : ℝ) + b) b hab0 hb0
  have hleft : |F ((a : ℝ) + b) - F a - F b| ≤ (a : ℝ) := by
    have htriangle := abs_sub (F ((a : ℝ) + b) - F b) (F a)
    have heq : F ((a : ℝ) + b) - F b - F a =
        F ((a : ℝ) + b) - F a - F b := by ring
    rw [heq] at htriangle
    linarith
  have hright : |F ((a : ℝ) + b) - F a - F b| ≤ (b : ℝ) := by
    have htriangle := abs_sub (F ((a : ℝ) + b) - F a) (F b)
    linarith
  have hsqrt : |F ((a : ℝ) + b) - F a - F b| ≤ Real.sqrt ((a : ℝ) + b) := by
    have htriangle₁ := abs_sub (F ((a : ℝ) + b) - F a) (F b)
    have htriangle₂ := abs_sub (F ((a : ℝ) + b)) (F a)
    have hsumF := henv ((a : ℝ) + b) hab0
    have haF' := henv a ha0
    have hbF' := henv b hb0
    have hasqrt : Real.sqrt (a : ℝ) ≤ Real.sqrt ((a : ℝ) + b) :=
      Real.sqrt_le_sqrt (by linarith)
    have hbsqrt : Real.sqrt (b : ℝ) ≤ Real.sqrt ((a : ℝ) + b) :=
      Real.sqrt_le_sqrt (by linarith)
    have hnonneg := Real.sqrt_nonneg ((a : ℝ) + b)
    linarith
  unfold rho
  rw [Nat.cast_add, Nat.cast_min]
  exact le_min hsqrt (le_min hleft hright)

end DesertTargetAudit.V304
