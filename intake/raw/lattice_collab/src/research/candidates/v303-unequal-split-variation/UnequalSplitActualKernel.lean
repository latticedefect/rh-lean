import UnequalSplitDefinitions

/-! M1 actual-kernel interface. Source candidate, pending compilation and review.
The total variation includes the two jumps of the literal zero extension. -/

noncomputable section

open Finset

namespace DesertTargetAudit.UnequalSplit

theorem mem_blk_nat (x w n : ℕ) :
    n ∈ V282.blk (x : ℝ) (w : ℝ) ↔ x ≤ n ∧ n < w * x := by
  rw [V282.mem_blk]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem blk_nat_eq_Ico (x w : ℕ) :
    V282.blk (x : ℝ) (w : ℝ) = Ico x (w * x) := by
  ext n
  rw [mem_blk_nat, mem_Ico]

theorem ktildeZeroExt_eq_of_mem {x w n : ℕ} (hn : n ∈ Ico x (w * x)) :
    ktildeZeroExt x w n = V298.ktilde (x : ℝ) (w : ℝ) n := by
  have hm : n ∈ V282.blk (x : ℝ) (w : ℝ) := by
    rw [blk_nat_eq_Ico]
    exact hn
  simp only [ktildeZeroExt, if_pos hm]

theorem ktildeZeroExt_eq_zero_of_lt {x w n : ℕ} (hn : n < x) :
    ktildeZeroExt x w n = 0 := by
  have hm : n ∉ V282.blk (x : ℝ) (w : ℝ) := by
    rw [mem_blk_nat]
    omega
  simp only [ktildeZeroExt, if_neg hm]

theorem ktildeZeroExt_eq_zero_of_ge {x w n : ℕ} (hn : w * x ≤ n) :
    ktildeZeroExt x w n = 0 := by
  have hm : n ∉ V282.blk (x : ℝ) (w : ℝ) := by
    rw [mem_blk_nat]
    omega
  simp only [ktildeZeroExt, if_neg hm]

theorem ktildeZeroExt_zero {x w : ℕ} (hx : 0 < x) :
    ktildeZeroExt x w 0 = 0 := ktildeZeroExt_eq_zero_of_lt hx

theorem ktildeZeroExt_support {x w : ℕ} (hx : 0 < x) :
    ∀ n : ℕ, n = 0 ∨ w * x ≤ n → ktildeZeroExt x w n = 0 := by
  intro n hn
  rcases hn with rfl | hn
  · exact ktildeZeroExt_zero hx
  · exact ktildeZeroExt_eq_zero_of_ge hn

theorem ktildeZeroExt_one {x w : ℕ} (hx : 1 < x) :
    ktildeZeroExt x w 1 = 0 := ktildeZeroExt_eq_zero_of_lt hx

theorem ktildeZeroExt_sum_zero {x w : ℕ} (hx : 0 < x) :
    ∑ n ∈ Ico 1 (w * x), ktildeZeroExt x w n = 0 := by
  calc
    _ = ∑ n ∈ Ico x (w * x), ktildeZeroExt x w n := by
      symm
      apply Finset.sum_subset
      · intro n hn
        have hh := mem_Ico.mp hn
        exact mem_Ico.mpr ⟨by omega, hh.2⟩
      · intro n hn hnot
        apply ktildeZeroExt_eq_zero_of_lt
        simp only [mem_Ico] at hn hnot
        omega
    _ = ∑ n ∈ V282.blk (x : ℝ) (w : ℝ), V298.ktilde (x : ℝ) (w : ℝ) n := by
      rw [blk_nat_eq_Ico]
      exact Finset.sum_congr rfl (fun n hn => ktildeZeroExt_eq_of_mem hn)
    _ = 0 := V298.ktilde_sum_zero (w : ℝ) (by exact_mod_cast hx)

/-- An exact decomposition retaining both jumps at the ends of the support. -/
theorem totalVariation_eq_boundary_jumps {l L : ℕ} (hl : 0 < l) (hlL : l < L)
    (k : ℕ → ℝ) (hleft : ∀ n < l, k n = 0) (hright : k L = 0) :
    totalVariation L k = |k l| +
      (∑ n ∈ Ico l (L - 1), |k (n + 1) - k n|) + |k (L - 1)| := by
  let f : ℕ → ℝ := fun n => |k (n + 1) - k n|
  have hl1 : 1 ≤ l := hl
  have hL1 : 1 ≤ L := by omega
  have hinitial : ∑ n ∈ range (l - 1), f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hh := mem_range.mp hn
    dsimp [f]
    rw [hleft (n + 1) (by omega), hleft n (by omega)]
    simp
  have hentry : f (l - 1) = |k l| := by
    dsimp [f]
    rw [Nat.sub_add_cancel hl1, hleft (l - 1) (by omega), sub_zero]
  have hexit : f (L - 1) = |k (L - 1)| := by
    dsimp [f]
    rw [Nat.sub_add_cancel hL1, hright, zero_sub, abs_neg]
  have hprefix : ∑ n ∈ range l, f n = |k l| := by
    calc
      _ = (∑ n ∈ range (l - 1), f n) + f (l - 1) := by
        simpa only [Nat.sub_add_cancel hl1] using Finset.sum_range_succ f (l - 1)
      _ = _ := by rw [hinitial, hentry, zero_add]
  have htail : ∑ n ∈ Ico l L, f n =
      (∑ n ∈ Ico l (L - 1), f n) + f (L - 1) := by
    simpa only [Nat.sub_add_cancel hL1] using
      Finset.sum_Ico_succ_top (show l ≤ L - 1 by omega) f
  calc
    totalVariation L k = (∑ n ∈ range l, f n) + ∑ n ∈ Ico l L, f n :=
      (Finset.sum_range_add_sum_Ico f hlL.le).symm
    _ = _ := by rw [hprefix, htail, hexit]; dsimp [f]; ring

/-- Exact zero-extension variation, before applying any estimates. -/
theorem ktildeZeroExt_variation_eq {x w : ℕ} (hx : 0 < x) (hw : 2 ≤ w) :
    totalVariation (w * x) (ktildeZeroExt x w) =
      |V298.ktilde (x : ℝ) (w : ℝ) x| +
      (∑ n ∈ Ico x (w * x - 1),
        |V298.ktilde (x : ℝ) (w : ℝ) (n + 1) - V298.ktilde (x : ℝ) (w : ℝ) n|) +
      |V298.ktilde (x : ℝ) (w : ℝ) (w * x - 1)| := by
  have hxL : x < w * x := by
    have hh := Nat.mul_le_mul_right x hw
    omega
  rw [totalVariation_eq_boundary_jumps hx hxL (ktildeZeroExt x w)
    (fun n hn => ktildeZeroExt_eq_zero_of_lt hn)
    (ktildeZeroExt_eq_zero_of_ge le_rfl)]
  rw [ktildeZeroExt_eq_of_mem (n := x) (mem_Ico.mpr ⟨le_rfl, hxL⟩),
    ktildeZeroExt_eq_of_mem (n := w * x - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hh := mem_Ico.mp hn
  rw [ktildeZeroExt_eq_of_mem (n := n + 1) (mem_Ico.mpr ⟨by omega, by omega⟩),
    ktildeZeroExt_eq_of_mem (n := n) (mem_Ico.mpr ⟨hh.1, by omega⟩)]

theorem ktildeZeroExt_variation_le {x w : ℕ} (hx : 256 ≤ x)
    (hw : w = 2 ∨ w = 4) :
    totalVariation (w * x) (ktildeZeroExt x w) ≤
      (3 * V298.J0 + 2 * V298.M0) / Real.sqrt (x : ℝ) := by
  have hx0 : 0 < x := by omega
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hxL : x < w * x := by
    have hh := Nat.mul_le_mul_right x hw2
    omega
  have hxr : (256 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hwr : (w : ℝ) = 2 ∨ (w : ℝ) = 4 := by
    rcases hw with rfl | rfl <;> norm_num
  have hmem : ∀ m ∈ Icc x (w * x - 1), 1 * m ∈ V282.blk (x : ℝ) (w : ℝ) := by
    intro m hm
    have hh := mem_Icc.mp hm
    rw [one_mul, mem_blk_nat]
    exact ⟨hh.1, by omega⟩
  have hinterior := V298.ktilde_variation_le hxr hwr (by norm_num : 0 < (1 : ℕ))
    (show x ≤ w * x - 1 by omega) hmem
  simp only [one_mul] at hinterior
  have hentry := V298.ktilde_abs_le hxr hwr
    ((mem_blk_nat x w x).mpr ⟨le_rfl, hxL⟩)
  have hexit := V298.ktilde_abs_le hxr hwr
    ((mem_blk_nat x w (w * x - 1)).mpr ⟨by omega, by omega⟩)
  rw [ktildeZeroExt_variation_eq hx0 hw2]
  calc
    _ ≤ V298.M0 / Real.sqrt (x : ℝ) +
        3 * V298.J0 / Real.sqrt (x : ℝ) + V298.M0 / Real.sqrt (x : ℝ) :=
      add_le_add (add_le_add hentry hinterior) hexit
    _ = _ := by ring

end DesertTargetAudit.UnequalSplit
