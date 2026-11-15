import V313Zones

/-! Exact width-two vanishing and the width-four three-way in-block partition. -/
noncomputable section
open Finset ArithmeticFunction
open scoped BigOperators

namespace DesertTargetAudit.V313

theorem ceil_two_mul_sub_one_div_two_lt_ceil {x : ℝ} (hx : 0 < x) :
    (⌈2 * x⌉₊ - 1) / 2 < ⌈x⌉₊ := by
  have h := ceil_nat_div_eq x (k := 2) (by omega)
  have hp : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr hx
  norm_num only [Nat.cast_ofNat] at h
  omega

theorem harmonicWindow_eq_empty_of_mem_blk_two {x : ℝ} (hx : 0 < x) {d : ℕ}
    (hd : d ∈ V282.blk x 2) : harmonicWindow ⌈x⌉₊ ⌈2 * x⌉₊ d = ∅ := by
  have hdL := (Finset.mem_Ico.mp hd).1
  have hD : (⌈2 * x⌉₊ - 1) / 2 < d :=
    (ceil_two_mul_sub_one_div_two_lt_ceil hx).trans_le hdL
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hd1 : 1 ≤ d := (Nat.one_le_ceil_iff.mpr hx).trans hdL
  obtain ⟨hj2, _, hjB⟩ := (mem_harmonicWindow_iff _ _ hd1).mp hj
  have := Nat.mul_le_mul_left d hj2
  omega

theorem harmonicG_two_eq_zero_of_mem_blk {x : ℝ} (hx : 0 < x) {d : ℕ}
    (hd : d ∈ V282.blk x 2) : harmonicG x 2 d = 0 := by
  exact harmonicG_eq_zero_of_gt_half x 2
    ((ceil_two_mul_sub_one_div_two_lt_ceil hx).trans_le (Finset.mem_Ico.mp hd).1)

theorem ceil_four_mul_sub_one_div_four (x : ℝ) :
    (⌈4 * x⌉₊ - 1) / 4 = ⌈x⌉₊ - 1 := by
  have h := ceil_nat_div_eq x (k := 4) (by omega)
  norm_num only [Nat.cast_ofNat] at h
  omega

theorem ceil_four_mul_sub_one_div_two (x : ℝ) :
    (⌈4 * x⌉₊ - 1) / 2 = ⌈2 * x⌉₊ - 1 := by
  have h := ceil_nat_div_eq (2 * x) (k := 2) (by omega)
  norm_num only [Nat.cast_ofNat] at h
  rw [show 2 * (2 * x) = 4 * x by ring] at h
  omega

theorem winHi_ge_four_of_lt_ceil {x : ℝ} {d : ℕ} (hd1 : 1 ≤ d) (hd : d < ⌈x⌉₊) :
    4 ≤ winHi ⌈4 * x⌉₊ d := by
  have h := ceil_four_mul_sub_one_div_four x
  unfold winHi
  rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
  omega

theorem winLo_eq_two_of_mem_blk {x w : ℝ} (hx : 0 < x) {d : ℕ}
    (hd : d ∈ V282.blk x w) : winLo ⌈x⌉₊ d = 2 := by
  have hdL := (Finset.mem_Ico.mp hd).1
  have hd1 := (Nat.one_le_ceil_iff.mpr hx).trans hdL
  rw [winLo_eq_iff _ hd1 (by omega : 2 ≤ 2)]
  exact ⟨by omega, Or.inl rfl⟩

theorem winHi_le_three_of_mem_blk_four {x : ℝ} (hx : 0 < x) {d : ℕ}
    (hd : d ∈ V282.blk x 4) : winHi ⌈4 * x⌉₊ d ≤ 3 := by
  have hdL := (Finset.mem_Ico.mp hd).1
  have hd1 := (Nat.one_le_ceil_iff.mpr hx).trans hdL
  have h := ceil_four_mul_sub_one_div_four x
  unfold winHi
  have hlt : (⌈4 * x⌉₊ - 1) / d < 4 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d)]
    omega
  omega

theorem zone_four_two_three_eq_Icc {x : ℝ} (hx : 1 < x) :
    zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3 = Finset.Icc ⌈x⌉₊ ((⌈4 * x⌉₊ - 1) / 3) := by
  have hL : 2 ≤ ⌈x⌉₊ := by exact Nat.add_one_le_ceil_iff.mpr (by simpa using hx)
  have h4 := ceil_four_mul_sub_one_div_four x
  rw [zone_eq_Icc _ _ (by omega : 2 ≤ 2) (by omega : 2 ≤ 3)]
  congr 1
  · simp only [zoneLo]
    omega

theorem zone_four_two_two_eq_Icc {x : ℝ} (hx : 1 < x) :
    zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2 =
      Finset.Icc (max ⌈x⌉₊ ((⌈4 * x⌉₊ - 1) / 3 + 1)) (⌈2 * x⌉₊ - 1) := by
  have hL : 2 ≤ ⌈x⌉₊ := Nat.add_one_le_ceil_iff.mpr (by simpa using hx)
  have h4 := ceil_four_mul_sub_one_div_four x
  have h2 := ceil_four_mul_sub_one_div_two x
  rw [zone_eq_Icc _ _ (by omega : 2 ≤ 2) (by omega : 2 ≤ 2)]
  congr 1
  · simp only [zoneLo]
    omega

theorem harmonicG_of_mem_zone_four_two_three {x : ℝ} (_hx : 1 < x) {d : ℕ}
    (hd : d ∈ zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3) :
    harmonicG x 4 d = V298.ktilde x 4 (2 * d) + V298.ktilde x 4 (3 * d) := by
  obtain ⟨hd2, hlo, hhi⟩ := (mem_zone_iff _ _ (by omega : 2 ≤ 2) (by omega : 2 ≤ 3)).mp hd
  rw [harmonicG_eq_sum_window x 4 (by omega : 1 ≤ d), harmonicWindow, hlo, hhi]
  have hI : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hI, Finset.sum_pair (by omega : (2 : ℕ) ≠ 3)]
  simp only [Nat.mul_comm d]

theorem harmonicG_of_mem_zone_four_two_two {x : ℝ} (_hx : 1 < x) {d : ℕ}
    (hd : d ∈ zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2) : harmonicG x 4 d = V298.ktilde x 4 (2 * d) := by
  obtain ⟨hd2, hlo, hhi⟩ := (mem_zone_iff _ _ (by omega : 2 ≤ 2) (by omega : 2 ≤ 2)).mp hd
  rw [harmonicG_eq_sum_window x 4 (by omega : 1 ≤ d), harmonicWindow, hlo, hhi]
  simp [Nat.mul_comm d]

theorem zone_four_two_three_nonempty_iff {x : ℝ} (hx : 1 < x) :
    (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3).Nonempty ↔ 3 * ⌈x⌉₊ < ⌈4 * x⌉₊ := by
  rw [zone_four_two_three_eq_Icc hx, Finset.nonempty_Icc]
  have hL : 2 ≤ ⌈x⌉₊ := Nat.add_one_le_ceil_iff.mpr (by simpa using hx)
  omega

theorem zone_four_two_two_nonempty {x : ℝ} (hx : 1 < x) :
    (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2).Nonempty := by
  have hL : 2 ≤ ⌈x⌉₊ := Nat.add_one_le_ceil_iff.mpr (by simpa using hx)
  have hM : 3 ≤ ⌈2 * x⌉₊ := Nat.add_one_le_ceil_iff.mpr (by norm_num; linarith)
  have h4 := ceil_four_mul_sub_one_div_four x
  have h2 := ceil_four_mul_sub_one_div_two x
  rw [zone_four_two_two_eq_Icc hx, Finset.nonempty_Icc]
  omega

theorem zone_four_disjoint (x : ℝ) :
    Disjoint (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3) (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2) := by
  apply Finset.disjoint_left.mpr
  intro d h3 h2
  have hp3 := (Finset.mem_filter.mp h3).2.2
  have hp2 := (Finset.mem_filter.mp h2).2.2
  omega

theorem zone_four_union_eq_blk_two {x : ℝ} (hx : 1 < x) :
    zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3 ∪ zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2 = V282.blk x 2 := by
  have hL : 2 ≤ ⌈x⌉₊ := Nat.add_one_le_ceil_iff.mpr (by simpa using hx)
  have h4 := ceil_four_mul_sub_one_div_four x
  have h2 := ceil_four_mul_sub_one_div_two x
  rw [zone_four_two_three_eq_Icc hx, zone_four_two_two_eq_Icc hx]
  ext d
  simp only [mem_union, mem_Icc, V282.blk, mem_Ico]
  omega

theorem blk_four_active_inblock_iff {x : ℝ} (hx : 0 < x) {d : ℕ}
    (hd : d ∈ V282.blk x 4) :
    (harmonicWindow ⌈x⌉₊ ⌈4 * x⌉₊ d).Nonempty ↔ d ∈ V282.blk x 2 := by
  have hdL := (Finset.mem_Ico.mp hd).1
  have hd1 := (Nat.one_le_ceil_iff.mpr hx).trans hdL
  have h2 := ceil_four_mul_sub_one_div_two x
  rw [harmonicWindow, Finset.nonempty_Icc, winLo_eq_two_of_mem_blk hx hd]
  simp only [winHi, V282.blk, mem_Ico]
  rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
  omega

theorem harmonicWindow_eq_empty_of_mem_blk_upper {x : ℝ} (hx : 0 < x) {d : ℕ}
    (hd : d ∈ V282.blk (2 * x) 2) : harmonicWindow ⌈x⌉₊ ⌈4 * x⌉₊ d = ∅ := by
  have hD := (Finset.mem_Ico.mp hd).1
  have h2 := ceil_four_mul_sub_one_div_two x
  have hM : 1 ≤ ⌈2 * x⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hj2, _, hjB⟩ := (mem_harmonicWindow_iff _ _ hd1).mp hj
  have := Nat.mul_le_mul_left d hj2
  omega

theorem harmonicG_four_eq_zero_of_mem_blk_upper {x : ℝ} (hx : 0 < x) {d : ℕ}
    (hd : d ∈ V282.blk (2 * x) 2) : harmonicG x 4 d = 0 := by
  have hD := (Finset.mem_Ico.mp hd).1
  have h2 := ceil_four_mul_sub_one_div_two x
  have hM : 1 ≤ ⌈2 * x⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  exact harmonicG_eq_zero_of_gt_half x 4 (by omega)

theorem blk_four_inblock_partition {x : ℝ} (hx : 1 < x) :
    V282.blk x 4 =
      zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3 ∪ zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2 ∪ V282.blk (2 * x) 2 ∧
      Disjoint (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3) (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2) ∧
      Disjoint (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 3) (V282.blk (2 * x) 2) ∧
      Disjoint (zone ⌈x⌉₊ ⌈4 * x⌉₊ 2 2) (V282.blk (2 * x) 2) := by
  have h := zone_four_union_eq_blk_two hx
  have hdis := blk_two_disjoint_blk_two_mul x
  rw [← h, Finset.disjoint_union_left] at hdis
  exact ⟨by rw [h, ← blk_four_eq_union (by linarith)], zone_four_disjoint x, hdis⟩

end DesertTargetAudit.V313
