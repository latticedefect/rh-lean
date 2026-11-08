import UnequalSplitDictionary

/- V303: dilations of a cut kernel, their support, centring and subsampled variation.
   First milestone only: support, sum-zero and dilation variation.
   Uses the shared definitions API unchanged. Uncompiled source draft. -/

noncomputable section

open Finset

namespace DesertTargetAudit.UnequalSplit

def dilationLength (L m : ℕ) : ℕ := (L - 1) / m

def dilationMass (L : ℕ) (k : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (dilationLength L m), k (m * n)

def centeredDilation (L : ℕ) (k : ℕ → ℝ) (m n : ℕ) : ℝ :=
  k (m * n) - if n = 1 then dilationMass L k m else 0

/-- Helper: natural-number predecessor bound. -/
theorem dil_le_pred_of_lt {a b : ℕ} (h : a < b) : a ≤ b - 1 := by
  omega

/-- Helper: every admissible dilation has length at least one. -/
theorem one_le_dilationLength {L m : ℕ} (hm : m ∈ Finset.Ico 1 L) :
    1 ≤ dilationLength L m := by
  have hm0 : 0 < m := (Finset.mem_Ico.mp hm).1
  have hmL : m < L := (Finset.mem_Ico.mp hm).2
  unfold dilationLength
  exact (Nat.le_div_iff_mul_le hm0).mpr (by omega)

theorem centeredDilation_support (L : ℕ) (k : ℕ → ℝ) (m : ℕ)
    (_hL : 4 ≤ L) (hm : m ∈ Finset.Ico 1 L)
    (hsupp : ∀ n, n = 0 ∨ L ≤ n → k n = 0) :
    ∀ n, n = 0 ∨ dilationLength L m < n → centeredDilation L k m n = 0 := by
  intro n hn
  have hm0 : 0 < m := (Finset.mem_Ico.mp hm).1
  unfold centeredDilation
  rcases hn with hn0 | hlt
  · subst hn0
    rw [Nat.mul_zero, hsupp 0 (Or.inl rfl), if_neg (by decide : (0 : ℕ) ≠ 1), sub_zero]
  · have hM : 1 ≤ dilationLength L m := one_le_dilationLength hm
    have hn1 : n ≠ 1 := by
      intro h
      omega
    have hLe : L ≤ m * n := by
      by_contra hcon
      have h0 : m * n < L := not_le.mp hcon
      have h1 : n * m ≤ L - 1 := by
        rw [Nat.mul_comm n m]
        exact dil_le_pred_of_lt h0
      have h2 : n ≤ (L - 1) / m := (Nat.le_div_iff_mul_le hm0).mpr h1
      have h3 : n ≤ dilationLength L m := h2
      omega
    rw [hsupp (m * n) (Or.inr hLe), if_neg hn1, sub_zero]

theorem centeredDilation_sum_zero (L : ℕ) (k : ℕ → ℝ) (m : ℕ)
    (_hL : 4 ≤ L) (hm : m ∈ Finset.Ico 1 L) :
    ∑ n ∈ Finset.Icc 1 (dilationLength L m), centeredDilation L k m n = 0 := by
  have hM : 1 ≤ dilationLength L m := one_le_dilationLength hm
  have hmem : 1 ∈ Finset.Icc 1 (dilationLength L m) :=
    Finset.mem_Icc.mpr ⟨le_refl 1, hM⟩
  unfold centeredDilation
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hmem]
  unfold dilationMass
  exact sub_self _

/-- Helper: finite telescoping along a block of consecutive steps. -/
theorem dil_telescope (k : ℕ → ℝ) (a d : ℕ) :
    k (a + d) - k a = ∑ j ∈ Finset.range d, (k (a + j + 1) - k (a + j)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    show k (a + (d + 1)) - k a = ∑ j ∈ Finset.range (d + 1), (k (a + j + 1) - k (a + j))
    have h : a + (d + 1) = a + d + 1 := by omega
    rw [h, Finset.sum_range_succ]
    linarith [ih]

/-- Helper: one coarse step is bounded by the variation over its block. -/
theorem dil_abs_step_le (k : ℕ → ℝ) (a d : ℕ) :
    |k (a + d) - k a| ≤ ∑ j ∈ Finset.range d, |k (a + j + 1) - k (a + j)| := by
  rw [dil_telescope k a d]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Helper: the first `N` dilated steps are bounded by the first `m * N` unit steps. -/
theorem dil_partial_le (k : ℕ → ℝ) (m N : ℕ) :
    ∑ n ∈ Finset.range N, |k (m * (n + 1)) - k (m * n)| ≤
      ∑ i ∈ Finset.range (m * N), |k (i + 1) - k i| := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : m * (N + 1) = m * N + m := by ring
    have hblock : |k (m * N + m) - k (m * N)| ≤
        ∑ j ∈ Finset.range m, |k (m * N + j + 1) - k (m * N + j)| :=
      dil_abs_step_le k (m * N) m
    rw [Finset.sum_range_succ, hsplit, Finset.sum_range_add]
    linarith [ih, hblock]

theorem dilation_variation_le (L : ℕ) (k : ℕ → ℝ) (m : ℕ)
    (_hL : 4 ≤ L) (hm : m ∈ Finset.Ico 1 L)
    (hsupp : ∀ n, n = 0 ∨ L ≤ n → k n = 0) :
    totalVariation (dilationLength L m + 1) (fun n => k (m * n)) ≤ totalVariation L k := by
  have hm0 : 0 < m := (Finset.mem_Ico.mp hm).1
  have hcover : L ≤ m * (dilationLength L m + 1) := by
    by_contra hcon
    have h0 : m * (dilationLength L m + 1) < L := not_le.mp hcon
    have h1 : (dilationLength L m + 1) * m ≤ L - 1 := by
      rw [Nat.mul_comm (dilationLength L m + 1) m]
      exact dil_le_pred_of_lt h0
    have h2 : dilationLength L m + 1 ≤ (L - 1) / m := (Nat.le_div_iff_mul_le hm0).mpr h1
    have h3 : dilationLength L m + 1 ≤ dilationLength L m := h2
    omega
  have hsub : Finset.range L ⊆ Finset.range (m * (dilationLength L m + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    exact lt_of_lt_of_le hi hcover
  have htail : ∀ i ∈ Finset.range (m * (dilationLength L m + 1)), i ∉ Finset.range L →
      |k (i + 1) - k i| = 0 := by
    intro i _ hi
    have hiL : L ≤ i := by
      rw [Finset.mem_range] at hi
      omega
    rw [hsupp (i + 1) (Or.inr (by omega)), hsupp i (Or.inr hiL), sub_zero, abs_zero]
  have htv : totalVariation L k =
      ∑ i ∈ Finset.range (m * (dilationLength L m + 1)), |k (i + 1) - k i| := by
    unfold totalVariation
    exact Finset.sum_subset hsub htail
  calc totalVariation (dilationLength L m + 1) (fun n => k (m * n))
      = ∑ n ∈ Finset.range (dilationLength L m + 1), |k (m * (n + 1)) - k (m * n)| := rfl
    _ ≤ ∑ i ∈ Finset.range (m * (dilationLength L m + 1)), |k (i + 1) - k i| :=
        dil_partial_le k m (dilationLength L m + 1)
    _ = totalVariation L k := htv.symm

/-! Second milestone: mass bound, centred variation and Mobius-lift reassembly. -/

/-- Helper: `Icc 1 M` reindexed as `range M` shifted by one. -/
theorem dil_Icc_eq_range (f : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, f n = ∑ n ∈ Finset.range M, f (n + 1) := by
  induction M with
  | zero =>
    rw [Finset.Icc_eq_empty (show ¬ (1 : ℕ) ≤ 0 by norm_num), Finset.sum_empty,
      Finset.sum_range_zero]
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ M + 1 by omega), ih, Finset.sum_range_succ]

/-- Helper: a sum over `range (m * N)` split into `N` consecutive blocks of length `m`. -/
theorem dil_block_sum (F : ℕ → ℝ) (m N : ℕ) :
    ∑ i ∈ Finset.range (m * N), F i =
      ∑ n ∈ Finset.range N, ∑ r ∈ Finset.range m, F (m * n + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show m * (N + 1) = m * N + m by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Helper: a shifted partial sum of nonnegative terms is bounded by the full prefix. -/
theorem dil_shift_le (g : ℕ → ℝ) (hg : ∀ t, 0 ≤ g t) (c d : ℕ) :
    ∑ j ∈ Finset.range d, g (c + j) ≤ ∑ t ∈ Finset.range (c + d), g t := by
  have h := Finset.sum_range_add g c d
  have h0 : 0 ≤ ∑ t ∈ Finset.range c, g t := Finset.sum_nonneg (fun t _ => hg t)
  linarith

/-- Helper: triangle inequality for a difference of differences. -/
theorem dil_sub_sub_abs_le (a b x y : ℝ) :
    |(a - x) - (b - y)| ≤ |a - b| + |x - y| := by
  have e : (a - x) - (b - y) = (a - b) + (y - x) := by ring
  rw [e, abs_sub_comm x y]
  exact abs_add_le _ _

/-- Helper: the unit-step variation of the spike at `1`, pointwise. -/
theorem dil_spike_step (A : ℝ) (n : ℕ) :
    |(if n + 1 = 1 then A else 0) - (if n = 1 then A else 0)| =
      (if n = 0 then |A| else 0) + (if n = 1 then |A| else 0) := by
  by_cases h0 : n = 0
  · subst h0
    simp
  · by_cases h1 : n = 1
    · subst h1
      simp
    · have h2 : ¬ (n + 1 = 1) := by omega
      rw [if_neg h2, if_neg h1, if_neg h0, if_neg h1, sub_self, abs_zero, add_zero]

theorem dilationMass_abs_le (L : ℕ) (k : ℕ → ℝ) (m : ℕ)
    (_hL : 4 ≤ L) (hm : m ∈ Finset.Ico 1 L)
    (hsupp : ∀ n, n = 0 ∨ L ≤ n → k n = 0)
    (hsum : ∑ n ∈ Finset.Ico 1 L, k n = 0) :
    |dilationMass L k m| ≤ totalVariation L k := by
  have hm0 : 0 < m := (Finset.mem_Ico.mp hm).1
  have hcover : L ≤ m * (dilationLength L m + 1) := by
    by_contra hcon
    have h0 : m * (dilationLength L m + 1) < L := not_le.mp hcon
    have h1 : (dilationLength L m + 1) * m ≤ L - 1 := by
      rw [Nat.mul_comm (dilationLength L m + 1) m]
      exact dil_le_pred_of_lt h0
    have h2 : dilationLength L m + 1 ≤ (L - 1) / m := (Nat.le_div_iff_mul_le hm0).mpr h1
    have h3 : dilationLength L m + 1 ≤ dilationLength L m := h2
    omega
  -- total variation over the covering range
  have hsub : Finset.range L ⊆ Finset.range (m * (dilationLength L m + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    exact lt_of_lt_of_le hi hcover
  have htail : ∀ i ∈ Finset.range (m * (dilationLength L m + 1)), i ∉ Finset.range L →
      |k (i + 1) - k i| = 0 := by
    intro i _ hi
    have hiL : L ≤ i := by
      rw [Finset.mem_range] at hi
      omega
    rw [hsupp (i + 1) (Or.inr (by omega)), hsupp i (Or.inr hiL), sub_zero, abs_zero]
  have htv : totalVariation L k =
      ∑ i ∈ Finset.range (m * (dilationLength L m + 1)), |k (i + 1) - k i| := by
    unfold totalVariation
    exact Finset.sum_subset hsub htail
  -- the mass as a sum over `range (M + 1)`; the extra endpoint term vanishes
  have hkM : k (m * (dilationLength L m + 1)) = 0 := hsupp _ (Or.inr hcover)
  have hA_range : dilationMass L k m =
      ∑ n ∈ Finset.range (dilationLength L m + 1), k (m * (n + 1)) := by
    have h1 : dilationMass L k m =
        ∑ n ∈ Finset.range (dilationLength L m), k (m * (n + 1)) :=
      dil_Icc_eq_range (fun n => k (m * n)) (dilationLength L m)
    rw [h1, Finset.sum_range_succ, hkM, add_zero]
  -- zero total over the covering range
  have hsub2 : Finset.Ico 1 L ⊆ Finset.range (m * (dilationLength L m + 1) + 1) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_range]
    omega
  have htail2 : ∀ i ∈ Finset.range (m * (dilationLength L m + 1) + 1), i ∉ Finset.Ico 1 L →
      k i = 0 := by
    intro i _ hi
    apply hsupp
    by_cases hi0 : i = 0
    · exact Or.inl hi0
    · right
      by_contra hlt
      exact hi (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hZ0 : ∑ i ∈ Finset.range (m * (dilationLength L m + 1) + 1), k i = 0 :=
    (Finset.sum_subset hsub2 htail2).symm.trans hsum
  have hZ1 : ∑ i ∈ Finset.range (m * (dilationLength L m + 1)), k (i + 1) = 0 := by
    rw [Finset.sum_range_succ', hsupp 0 (Or.inl rfl), add_zero] at hZ0
    exact hZ0
  have hZ : ∑ n ∈ Finset.range (dilationLength L m + 1),
      ∑ r ∈ Finset.range m, k (m * n + r + 1) = 0 :=
    (dil_block_sum (fun i => k (i + 1)) m (dilationLength L m + 1)).symm.trans hZ1
  -- block-averaging identity
  have hident : (m : ℝ) * dilationMass L k m =
      ∑ n ∈ Finset.range (dilationLength L m + 1),
        ∑ r ∈ Finset.range m, (k (m * (n + 1)) - k (m * n + r + 1)) := by
    calc (m : ℝ) * dilationMass L k m
        = (m : ℝ) * ∑ n ∈ Finset.range (dilationLength L m + 1), k (m * (n + 1)) := by
          rw [hA_range]
      _ = ∑ n ∈ Finset.range (dilationLength L m + 1), (m : ℝ) * k (m * (n + 1)) := by
          rw [Finset.mul_sum]
      _ = ∑ n ∈ Finset.range (dilationLength L m + 1), (m : ℝ) * k (m * (n + 1)) -
            ∑ n ∈ Finset.range (dilationLength L m + 1),
              ∑ r ∈ Finset.range m, k (m * n + r + 1) := by
          rw [hZ, sub_zero]
      _ = ∑ n ∈ Finset.range (dilationLength L m + 1),
            ((m : ℝ) * k (m * (n + 1)) - ∑ r ∈ Finset.range m, k (m * n + r + 1)) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ n ∈ Finset.range (dilationLength L m + 1),
            ∑ r ∈ Finset.range m, (k (m * (n + 1)) - k (m * n + r + 1)) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- each centred block term is bounded by the block variation
  have hterm : ∀ n ∈ Finset.range (dilationLength L m + 1), ∀ r ∈ Finset.range m,
      |k (m * (n + 1)) - k (m * n + r + 1)| ≤
        ∑ t ∈ Finset.range m, |k (m * n + t + 1) - k (m * n + t)| := by
    intro n _ r hr
    have hr' : r < m := Finset.mem_range.mp hr
    have hmul : m * (n + 1) = m * n + m := by ring
    have hidx : m * n + r + 1 + (m - r - 1) = m * (n + 1) := by omega
    have hstep := dil_abs_step_le k (m * n + r + 1) (m - r - 1)
    rw [hidx] at hstep
    have hshift : ∑ j ∈ Finset.range (m - r - 1),
        |k (m * n + r + 1 + j + 1) - k (m * n + r + 1 + j)| =
        ∑ j ∈ Finset.range (m - r - 1),
          |k (m * n + (r + 1 + j) + 1) - k (m * n + (r + 1 + j))| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show m * n + r + 1 + j = m * n + (r + 1 + j) by omega]
    have hsub3 : ∑ j ∈ Finset.range (m - r - 1),
        |k (m * n + (r + 1 + j) + 1) - k (m * n + (r + 1 + j))| ≤
        ∑ t ∈ Finset.range m, |k (m * n + t + 1) - k (m * n + t)| := by
      have h := dil_shift_le (fun t => |k (m * n + t + 1) - k (m * n + t)|)
        (fun t => abs_nonneg _) (r + 1) (m - r - 1)
      rw [show r + 1 + (m - r - 1) = m by omega] at h
      exact h
    exact (hstep.trans_eq hshift).trans hsub3
  have hbound : |∑ n ∈ Finset.range (dilationLength L m + 1),
        ∑ r ∈ Finset.range m, (k (m * (n + 1)) - k (m * n + r + 1))| ≤
      (m : ℝ) * ∑ n ∈ Finset.range (dilationLength L m + 1),
        ∑ t ∈ Finset.range m, |k (m * n + t + 1) - k (m * n + t)| := by
    calc _ ≤ ∑ n ∈ Finset.range (dilationLength L m + 1),
            |∑ r ∈ Finset.range m, (k (m * (n + 1)) - k (m * n + r + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (dilationLength L m + 1),
            ∑ r ∈ Finset.range m, |k (m * (n + 1)) - k (m * n + r + 1)| :=
          Finset.sum_le_sum (fun n _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ n ∈ Finset.range (dilationLength L m + 1),
            ∑ r ∈ Finset.range m,
              ∑ t ∈ Finset.range m, |k (m * n + t + 1) - k (m * n + t)| :=
          Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (fun r hr => hterm n hn r hr))
      _ = ∑ n ∈ Finset.range (dilationLength L m + 1),
            (m : ℝ) * ∑ t ∈ Finset.range m, |k (m * n + t + 1) - k (m * n + t)| := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (m : ℝ) * ∑ n ∈ Finset.range (dilationLength L m + 1),
            ∑ t ∈ Finset.range m, |k (m * n + t + 1) - k (m * n + t)| := by
          rw [Finset.mul_sum]
  have hSV : ∑ n ∈ Finset.range (dilationLength L m + 1),
      ∑ t ∈ Finset.range m, |k (m * n + t + 1) - k (m * n + t)| = totalVariation L k :=
    (dil_block_sum (fun i => |k (i + 1) - k i|) m (dilationLength L m + 1)).symm.trans htv.symm
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have key : (m : ℝ) * |dilationMass L k m| ≤ (m : ℝ) * totalVariation L k := by
    calc (m : ℝ) * |dilationMass L k m| = |(m : ℝ) * dilationMass L k m| := by
          rw [abs_mul, abs_of_nonneg hmpos.le]
      _ = |∑ n ∈ Finset.range (dilationLength L m + 1),
            ∑ r ∈ Finset.range m, (k (m * (n + 1)) - k (m * n + r + 1))| := by
          rw [hident]
      _ ≤ (m : ℝ) * ∑ n ∈ Finset.range (dilationLength L m + 1),
            ∑ t ∈ Finset.range m, |k (m * n + t + 1) - k (m * n + t)| := hbound
      _ = (m : ℝ) * totalVariation L k := by rw [hSV]
  exact le_of_mul_le_mul_left key hmpos

theorem centeredDilation_variation_le (L : ℕ) (k : ℕ → ℝ) (m : ℕ)
    (hL : 4 ≤ L) (hm : m ∈ Finset.Ico 1 L)
    (hsupp : ∀ n, n = 0 ∨ L ≤ n → k n = 0)
    (hsum : ∑ n ∈ Finset.Ico 1 L, k n = 0) :
    totalVariation (dilationLength L m + 1) (centeredDilation L k m) ≤ 3 * totalVariation L k := by
  have hM : 1 ≤ dilationLength L m := one_le_dilationLength hm
  have hA : |dilationMass L k m| ≤ totalVariation L k :=
    dilationMass_abs_le L k m hL hm hsupp hsum
  have hf : ∑ n ∈ Finset.range (dilationLength L m + 1), |k (m * (n + 1)) - k (m * n)| ≤
      totalVariation L k :=
    dilation_variation_le L k m hL hm hsupp
  have hpt : ∀ n ∈ Finset.range (dilationLength L m + 1),
      |centeredDilation L k m (n + 1) - centeredDilation L k m n| ≤
        |k (m * (n + 1)) - k (m * n)| +
          ((if n = 0 then |dilationMass L k m| else 0) +
            (if n = 1 then |dilationMass L k m| else 0)) := by
    intro n _
    have h1 := dil_sub_sub_abs_le (k (m * (n + 1))) (k (m * n))
      (if n + 1 = 1 then dilationMass L k m else 0) (if n = 1 then dilationMass L k m else 0)
    rw [dil_spike_step] at h1
    exact h1
  have h0mem : 0 ∈ Finset.range (dilationLength L m + 1) := Finset.mem_range.mpr (by omega)
  have h1mem : 1 ∈ Finset.range (dilationLength L m + 1) := Finset.mem_range.mpr (by omega)
  calc totalVariation (dilationLength L m + 1) (centeredDilation L k m)
      = ∑ n ∈ Finset.range (dilationLength L m + 1),
          |centeredDilation L k m (n + 1) - centeredDilation L k m n| := rfl
    _ ≤ ∑ n ∈ Finset.range (dilationLength L m + 1),
          (|k (m * (n + 1)) - k (m * n)| +
            ((if n = 0 then |dilationMass L k m| else 0) +
              (if n = 1 then |dilationMass L k m| else 0))) :=
        Finset.sum_le_sum hpt
    _ = ∑ n ∈ Finset.range (dilationLength L m + 1), |k (m * (n + 1)) - k (m * n)| +
          ((∑ n ∈ Finset.range (dilationLength L m + 1),
              (if n = 0 then |dilationMass L k m| else 0)) +
            ∑ n ∈ Finset.range (dilationLength L m + 1),
              (if n = 1 then |dilationMass L k m| else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = ∑ n ∈ Finset.range (dilationLength L m + 1), |k (m * (n + 1)) - k (m * n)| +
          (|dilationMass L k m| + |dilationMass L k m|) := by
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos h0mem, if_pos h1mem]
    _ ≤ totalVariation L k + (totalVariation L k + totalVariation L k) := by
        linarith
    _ = 3 * totalVariation L k := by ring

theorem mobiusLift_eq_centered (L : ℕ) (k : ℕ → ℝ)
    (hL : 4 ≤ L) (_hsupp : ∀ n, n = 0 ∨ L ≤ n → k n = 0) (hk1 : k 1 = 0) :
    ∀ n, mobiusLift L k n =
      ∑ m ∈ Finset.Ico 1 L, V295.muAF m * centeredDilation L k m n := by
  have hIco : Finset.Ico 1 L = Finset.Icc 1 (L - 1) := by
    ext i
    rw [Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  have hmem : 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have hmass : ∑ m ∈ Finset.Ico 1 L, V295.muAF m * dilationMass L k m = 0 := by
    calc ∑ m ∈ Finset.Ico 1 L, V295.muAF m * dilationMass L k m
        = ∑ m ∈ Finset.Icc 1 (L - 1),
            ∑ t ∈ Finset.Icc 1 ((L - 1) / m), V295.muAF m * k (m * t) := by
          rw [hIco]
          apply Finset.sum_congr rfl
          intro m _
          unfold dilationMass dilationLength
          rw [Finset.mul_sum]
      -- hyperbolic reindexing in reverse
      _ = ∑ r ∈ Finset.Icc 1 (L - 1), ∑ d ∈ Nat.divisors r, V295.muAF d * k (d * (r / d)) :=
          (V295.sum_divisor_reindex (L - 1) (fun m t => V295.muAF m * k (m * t))).symm
      _ = ∑ r ∈ Finset.Icc 1 (L - 1), k r * (V295.muAF * V295.zetaAF) r := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [V295.mul_apply_divisors, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          have hdvd : d ∣ r := (Nat.mem_divisors.mp hd).1
          have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hrpos
          have hq0 : r / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hrpos hdvd) hdpos).ne'
          rw [Nat.mul_div_cancel' hdvd, V295.zetaAF_apply hq0]
          ring
      _ = ∑ r ∈ Finset.Icc 1 (L - 1), k r * (1 : ArithmeticFunction ℝ) r := by
          rw [V295.muAF_mul_zetaAF]
      _ = k 1 := by
          rw [Finset.sum_eq_single 1]
          · rw [ArithmeticFunction.one_one, mul_one]
          · intro r _ hr1
            rw [ArithmeticFunction.one_apply_ne hr1, mul_zero]
          · intro h
            exact absurd hmem h
      _ = 0 := hk1
  intro n
  unfold mobiusLift
  by_cases hn : n = 1
  · have h : ∀ m ∈ Finset.Ico 1 L, V295.muAF m * centeredDilation L k m n =
        V295.muAF m * k (m * n) - V295.muAF m * dilationMass L k m := by
      intro m _
      unfold centeredDilation
      rw [if_pos hn, mul_sub]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, hmass, sub_zero]
  · have h : ∀ m ∈ Finset.Ico 1 L, V295.muAF m * centeredDilation L k m n =
        V295.muAF m * k (m * n) := by
      intro m _
      unfold centeredDilation
      rw [if_neg hn, sub_zero]
    rw [Finset.sum_congr rfl h]

end DesertTargetAudit.UnequalSplit
