import UnequalSplitDefinitions

/- V303 M1: all-column prefix dictionary and Mobius-lift inversion.
   Uses the shared definitions API unchanged. Uncompiled source draft. -/

noncomputable section

open Finset

namespace DesertTargetAudit.UnequalSplit

/-- Optional helper: a prefix row vanishes beyond its longest prefix. -/
theorem prefixRow_of_lt {a b n : ℕ} (h : a + b < n) : prefixRow a b n = 0 := by
  have h1 : ¬ (1 ≤ n ∧ n ≤ a + b) := by
    intro h'
    obtain ⟨_, h''⟩ := h'
    omega
  have h2 : ¬ (1 ≤ n ∧ n ≤ a) := by
    intro h'
    obtain ⟨_, h''⟩ := h'
    omega
  have h3 : ¬ (1 ≤ n ∧ n ≤ b) := by
    intro h'
    obtain ⟨_, h''⟩ := h'
    omega
  unfold prefixRow prefixInd
  rw [if_neg h1, if_neg h2, if_neg h3]
  norm_num

/-- Optional helper: the Mobius lift vanishes at zero for a kernel vanishing at zero. -/
theorem mobiusLift_zero (L : ℕ) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0) : mobiusLift L k 0 = 0 := by
  unfold mobiusLift
  apply Finset.sum_eq_zero
  intro m _
  rw [Nat.mul_zero, hsupp 0 (Or.inl rfl), mul_zero]

/-- Optional helper: the Mobius lift vanishes from the support cut on. -/
theorem mobiusLift_of_le (L : ℕ) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0) {n : ℕ} (hn : L ≤ n) :
    mobiusLift L k n = 0 := by
  unfold mobiusLift
  apply Finset.sum_eq_zero
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
  have hle : 1 * n ≤ m * n := Nat.mul_le_mul hm1 (le_refl n)
  rw [Nat.one_mul] at hle
  rw [hsupp (m * n) (Or.inr (le_trans hn hle)), mul_zero]

theorem sum_prefixInd_mul (L j d : ℕ) (hj : j ≤ L) (hd : 0 < d) :
    ∑ n ∈ Icc 1 L, prefixInd j (n * d) = ((j / d : ℕ) : ℝ) := by
  have hsub : Icc 1 (j / d) ⊆ Icc 1 L := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn1, le_trans hn2 (le_trans (Nat.div_le_self j d) hj)⟩
  have hzero : ∀ n ∈ Icc 1 L, n ∉ Icc 1 (j / d) → prefixInd j (n * d) = 0 := by
    intro n hnL hnot
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnL).1
    have hgt : ¬ n ≤ j / d := fun h => hnot (Finset.mem_Icc.mpr ⟨hn1, h⟩)
    have hc : ¬ (1 ≤ n * d ∧ n * d ≤ j) := fun h =>
      hgt ((Nat.le_div_iff_mul_le hd).mpr h.2)
    unfold prefixInd
    rw [if_neg hc]
  have hone : ∀ n ∈ Icc 1 (j / d), prefixInd j (n * d) = 1 := by
    intro n hn
    obtain ⟨hn1, hnj⟩ := Finset.mem_Icc.mp hn
    have hmul : n * d ≤ j := (Nat.le_div_iff_mul_le hd).mp hnj
    have hpos : 0 < n * d := Nat.mul_pos (by omega) hd
    have hc : 1 ≤ n * d ∧ n * d ≤ j := ⟨hpos, hmul⟩
    unfold prefixInd
    rw [if_pos hc]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_congr rfl hone]
  simp

theorem prefixRow_dictionary (L a b d : ℕ) (hab : (a, b) ∈ splitPairs L) (hd : 0 < d) :
    ∑ n ∈ Icc 1 L, prefixRow a b (n * d) = splitRow a b d := by
  unfold splitPairs at hab
  have hle : a + b ≤ L := (Finset.mem_filter.mp hab).2
  have ha : a ≤ L := le_trans (Nat.le_add_right a b) hle
  have hb : b ≤ L := le_trans (Nat.le_add_left b a) hle
  unfold prefixRow splitRow
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_prefixInd_mul L (a + b) d hle hd,
    sum_prefixInd_mul L a d ha hd,
    sum_prefixInd_mul L b d hb hd]

theorem mobiusLift_inversion (L : ℕ) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0) (d : ℕ) (hd : 0 < d) :
    ∑ n ∈ Icc 1 L, mobiusLift L k (n * d) = k d := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    rw [Finset.Icc_eq_empty (show ¬ (1 : ℕ) ≤ 0 by norm_num), Finset.sum_empty]
    exact (hsupp d (Or.inr (Nat.zero_le d))).symm
  have hd1 : 1 ≤ d := hd
  have hg : ∀ t : ℕ, L ≤ t → k (t * d) = 0 := by
    intro t ht
    have h1 : t * 1 ≤ t * d := Nat.mul_le_mul (le_refl t) hd1
    rw [Nat.mul_one] at h1
    exact hsupp (t * d) (Or.inr (le_trans ht h1))
  have hL1 : 1 ∈ Icc 1 L := Finset.mem_Icc.mpr ⟨le_refl 1, hL⟩
  unfold mobiusLift
  calc ∑ n ∈ Icc 1 L, ∑ m ∈ Ico 1 L, V295.muAF m * k (m * (n * d))
      = ∑ m ∈ Ico 1 L, ∑ n ∈ Icc 1 L, V295.muAF m * k (m * (n * d)) :=
        Finset.sum_comm
    _ = ∑ m ∈ Ico 1 L, ∑ n ∈ Icc 1 L, V295.muAF m * k ((m * n) * d) := by
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro n _
        rw [Nat.mul_assoc]
    -- extend the outer range: the `m = L` column is beyond the support cut
    _ = ∑ m ∈ Icc 1 L, ∑ n ∈ Icc 1 L, V295.muAF m * k ((m * n) * d) := by
        apply Finset.sum_subset
        · intro m hm
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
          exact Finset.mem_Icc.mpr ⟨h1, le_of_lt h2⟩
        · intro m hm hnot
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
          have hmL : m = L := by
            by_contra hne
            exact hnot (Finset.mem_Ico.mpr ⟨h1, lt_of_le_of_ne h2 hne⟩)
          apply Finset.sum_eq_zero
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hle : m * 1 ≤ m * n := Nat.mul_le_mul (le_refl m) hn1
          rw [Nat.mul_one] at hle
          have hLle : L ≤ m * n := (le_of_eq hmL.symm).trans hle
          rw [hg (m * n) hLle, mul_zero]
    -- truncate first: discard inner terms outside the support
    _ = ∑ m ∈ Icc 1 L, ∑ t ∈ Icc 1 (L / m), V295.muAF m * k ((m * t) * d) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
        symm
        apply Finset.sum_subset
        · intro t ht
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
          exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 (Nat.div_le_self L m)⟩
        · intro t ht hnot
          have h1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hgt : ¬ t ≤ L / m := fun h => hnot (Finset.mem_Icc.mpr ⟨h1, h⟩)
          rw [Nat.le_div_iff_mul_le hm1] at hgt
          have hlt : L < t * m := not_le.mp hgt
          have hLle : L ≤ m * t := by
            rw [Nat.mul_comm]
            exact le_of_lt hlt
          rw [hg (m * t) hLle, mul_zero]
    -- hyperbolic reindexing in reverse
    _ = ∑ n ∈ Icc 1 L, ∑ m ∈ Nat.divisors n, V295.muAF m * k ((m * (n / m)) * d) :=
        (V295.sum_divisor_reindex L (fun m t => V295.muAF m * k ((m * t) * d))).symm
    _ = ∑ n ∈ Icc 1 L, k (n * d) * (V295.muAF * V295.zetaAF) n := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [V295.mul_apply_divisors, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
        have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
        have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hdvd hnpos
        have hn0 : n / m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hmpos).ne'
        rw [Nat.mul_div_cancel' hdvd, V295.zetaAF_apply hn0]
        ring
    _ = ∑ n ∈ Icc 1 L, k (n * d) * (1 : ArithmeticFunction ℝ) n := by
        rw [V295.muAF_mul_zetaAF]
    _ = k (1 * d) := by
        rw [Finset.sum_eq_single 1]
        · rw [ArithmeticFunction.one_one, mul_one]
        · intro n _ hn1
          rw [ArithmeticFunction.one_apply_ne hn1, mul_zero]
        · intro h
          exact absurd hL1 h
    _ = k d := by rw [Nat.one_mul]

theorem universal_of_repBounded (L : ℕ) (B : ℝ) (k : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n = 0 ∨ L ≤ n → k n = 0)
    (hrep : RepBounded L B (mobiusLift L k)) :
    ∃ c : ℕ × ℕ → ℝ, (∀ p ∉ splitPairs L, c p = 0) ∧
      (∀ d : ℕ, 0 < d → ∑ p ∈ splitPairs L, c p * splitRow p.1 p.2 d = k d) ∧
      ∑ p ∈ splitPairs L, rho p.1 p.2 * |c p| ≤ B := by
  unfold RepBounded at hrep
  obtain ⟨c, hc0, hceq, hcB⟩ := hrep
  refine ⟨c, hc0, ?_, hcB⟩
  intro d hd
  calc ∑ p ∈ splitPairs L, c p * splitRow p.1 p.2 d
      = ∑ p ∈ splitPairs L, ∑ n ∈ Icc 1 L, c p * prefixRow p.1 p.2 (n * d) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← Finset.mul_sum, prefixRow_dictionary L p.1 p.2 d hp hd]
    _ = ∑ n ∈ Icc 1 L, ∑ p ∈ splitPairs L, c p * prefixRow p.1 p.2 (n * d) :=
        Finset.sum_comm
    _ = ∑ n ∈ Icc 1 L, mobiusLift L k (n * d) := by
        apply Finset.sum_congr rfl
        intro n _
        exact hceq (n * d)
    _ = k d := mobiusLift_inversion L k hsupp d hd

end DesertTargetAudit.UnequalSplit
