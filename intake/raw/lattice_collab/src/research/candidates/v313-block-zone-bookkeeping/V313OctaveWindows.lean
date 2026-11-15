import MomentTransfer
import ColumnIdentities

/-! Exact block and harmonic-window bookkeeping on the canonical V282/V298 objects. -/
noncomputable section
open Finset ArithmeticFunction
open scoped BigOperators

namespace DesertTargetAudit.V313

theorem ceil_div_natCast_eq (y : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ⌈(⌈(k : ℝ) * y⌉₊ : ℝ) / (k : ℝ)⌉₊ = ⌈y⌉₊ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  apply eq_of_forall_ge_iff
  intro n
  rw [Nat.ceil_le, div_le_iff₀ hk0, ← Nat.cast_mul, Nat.cast_le, Nat.ceil_le,
    Nat.cast_mul, Nat.ceil_le]
  constructor <;> intro h <;> nlinarith

theorem ceil_natCast_div_eq (L : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ⌈(L : ℝ) / (d : ℝ)⌉₊ = (L + d - 1) / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  apply eq_of_forall_ge_iff
  intro n
  rw [Nat.ceil_le, div_le_iff₀ hd0, ← Nat.cast_mul, Nat.cast_le,
    ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul (by omega : 0 < d)]
  simp only [Nat.mul_comm]

theorem ceil_nat_div_eq (y : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (⌈(k : ℝ) * y⌉₊ + k - 1) / k = ⌈y⌉₊ := by
  rw [← ceil_natCast_div_eq _ hk, ceil_div_natCast_eq y hk]

theorem progression_mul_eq_blk (x w : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    V298.progression ((k : ℝ) * x) w k = V282.blk x w := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold V298.progression V282.blk
  congr 1 <;> congr 1 <;> field_simp

theorem mem_blk_mul_iff (x w : ℝ) {k m : ℕ} (hk : 1 ≤ k) :
    k * m ∈ V282.blk ((k : ℝ) * x) w ↔ m ∈ V282.blk x w := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simpa [mul_div_cancel_left₀ x hk0] using
    (V307.mem_scaled_blk (y := (k : ℝ) * x) (w := w) (m := m) (by omega : 0 < k))

theorem blk_mul_filter_dvd_eq_image {x : ℝ} (w : ℝ) (_hx : 0 < x)
    {k : ℕ} (hk : 1 ≤ k) :
    (V282.blk ((k : ℝ) * x) w).filter (fun n => k ∣ n) =
      (V282.blk x w).image (fun m => k * m) := by
  ext n
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hn, m, rfl⟩
    exact ⟨m, (mem_blk_mul_iff x w hk).mp hn, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨(mem_blk_mul_iff x w hk).mpr hm, dvd_mul_right _ _⟩

theorem sum_blk_mul_filter_dvd {x : ℝ} (w : ℝ) (_hx : 0 < x)
    {k : ℕ} (hk : 1 ≤ k) (g : ℕ → ℝ) :
    ∑ n ∈ (V282.blk ((k : ℝ) * x) w).filter (fun n => k ∣ n), g n =
      ∑ m ∈ V282.blk x w, g (k * m) := by
  rw [← V298.progression_reindex (by omega : 0 < k), progression_mul_eq_blk x w hk]

theorem blk_two_disjoint_blk_two_mul (x : ℝ) :
    Disjoint (V282.blk x 2) (V282.blk (2 * x) 2) := by
  exact Finset.Ico_disjoint_Ico_consecutive _ _ _

theorem blk_four_eq_union {x : ℝ} (hx : 0 ≤ x) :
    V282.blk x 4 = V282.blk x 2 ∪ V282.blk (2 * x) 2 := by
  have h1 : ⌈x⌉₊ ≤ ⌈2 * x⌉₊ := Nat.ceil_mono (by linarith)
  have h2 : ⌈2 * x⌉₊ ≤ ⌈4 * x⌉₊ := Nat.ceil_mono (by linarith)
  simpa only [V282.blk, show 2 * (2 * x) = 4 * x by ring] using
    (Finset.Ico_union_Ico_eq_Ico h1 h2).symm

theorem blk_four_eq_disjUnion {x : ℝ} (hx : 0 < x) :
    V282.blk x 4 =
      (V282.blk x 2).disjUnion (V282.blk (2 * x) 2) (blk_two_disjoint_blk_two_mul x) := by
  rw [Finset.disjUnion_eq_union, blk_four_eq_union hx.le]

theorem sum_blk_four {x : ℝ} (hx : 0 < x) (g : ℕ → ℝ) :
    ∑ n ∈ V282.blk x 4, g n =
      (∑ n ∈ V282.blk x 2, g n) + ∑ n ∈ V282.blk (2 * x) 2, g n := by
  rw [blk_four_eq_union hx.le, Finset.sum_union (blk_two_disjoint_blk_two_mul x)]

theorem blk_two_mul_filter_even_eq_image {x : ℝ} (hx : 0 < x) :
    (V282.blk (2 * x) 2).filter (fun n => 2 ∣ n) =
      (V282.blk x 2).image (fun d => 2 * d) := by
  simpa using blk_mul_filter_dvd_eq_image 2 hx (k := 2) (by norm_num)

def winLo (L d : ℕ) : ℕ := max 2 ((L + d - 1) / d)
def winHi (B d : ℕ) : ℕ := (B - 1) / d
def harmonicWindow (L B d : ℕ) : Finset ℕ := Finset.Icc (winLo L d) (winHi B d)

theorem ceilDiv_le_iff {L d j : ℕ} (hd : 1 ≤ d) :
    (L + d - 1) / d ≤ j ↔ L ≤ d * j := by
  rw [← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul (by omega : 0 < d)]

theorem winLo_eq_max_ceil (L : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    winLo L d = max 2 ⌈(L : ℝ) / (d : ℝ)⌉₊ := by
  rw [winLo, ceil_natCast_div_eq L hd]

theorem mem_harmonicWindow_iff (L B : ℕ) {d j : ℕ} (hd : 1 ≤ d) :
    j ∈ harmonicWindow L B d ↔ 2 ≤ j ∧ L ≤ d * j ∧ d * j < B := by
  simp only [harmonicWindow, mem_Icc, winLo, winHi, max_le_iff,
    ceilDiv_le_iff hd, Nat.le_div_iff_mul_le (by omega : 0 < d), Nat.mul_comm j d]
  have hj : 2 ≤ j → 0 < d * j := fun h => Nat.mul_pos (by omega) (by omega)
  constructor <;> intro h
  · have := hj h.1.1
    omega
  · exact ⟨⟨h.1, h.2.1⟩, by omega⟩

theorem filter_Ico_harmonic_eq_Icc (L B : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (Finset.Ico 2 B).filter (fun j => d * j ∈ Finset.Ico L B) =
      Finset.Icc (max 2 ((L + d - 1) / d)) ((B - 1) / d) := by
  change _ = harmonicWindow L B d
  ext j
  rw [mem_harmonicWindow_iff L B hd]
  simp only [mem_filter, mem_Ico]
  have hj : j ≤ d * j := Nat.le_mul_of_pos_left j (by omega)
  omega

theorem filter_Ico_harmonic_eq_window (L B : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (Finset.Ico 2 B).filter (fun j => d * j ∈ Finset.Ico L B) =
      harmonicWindow L B d := filter_Ico_harmonic_eq_Icc L B hd

theorem sum_harmonic_Ico_eq_Icc_nat (L B : ℕ) {d : ℕ} (hd : 1 ≤ d) (g : ℕ → ℝ) :
    ∑ j ∈ (Finset.Ico 2 B).filter (fun j => d * j ∈ Finset.Ico L B), g (d * j) =
      ∑ j ∈ Finset.Icc (max 2 ((L + d - 1) / d)) ((B - 1) / d), g (d * j) := by
  rw [filter_Ico_harmonic_eq_Icc L B hd]

theorem sum_harmonic_Ico_eq_Icc_ceil (L B : ℕ) {d : ℕ} (hd : 1 ≤ d) (g : ℕ → ℝ) :
    ∑ j ∈ (Finset.Ico 2 B).filter (fun j => d * j ∈ Finset.Ico L B), g (d * j) =
      ∑ j ∈ Finset.Icc (max 2 ⌈(L : ℝ) / (d : ℝ)⌉₊) ((B - 1) / d), g (d * j) := by
  rw [ceil_natCast_div_eq L hd, sum_harmonic_Ico_eq_Icc_nat L B hd]

theorem sum_Ico_filter_dvd_two_mul_le (L B : ℕ) {d : ℕ} (hd : 1 ≤ d) (g : ℕ → ℝ) :
    ∑ n ∈ (Finset.Ico L B).filter (fun n => d ∣ n ∧ 2 * d ≤ n), g n =
      ∑ j ∈ harmonicWindow L B d, g (d * j) := by
  have heq : (Finset.Ico L B).filter (fun n => d ∣ n ∧ 2 * d ≤ n) =
      (harmonicWindow L B d).image (fun j => d * j) := by
    ext n
    simp only [mem_filter, mem_Ico, mem_image]
    constructor
    · rintro ⟨⟨hnL, hnB⟩, ⟨j, rfl⟩, hj⟩
      refine ⟨j, (mem_harmonicWindow_iff L B hd).mpr ⟨?_, hnL, hnB⟩, rfl⟩
      have hmul : d * 2 ≤ d * j := by simpa only [Nat.mul_comm 2 d] using hj
      exact (Nat.le_of_mul_le_mul_left hmul (by omega))
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hj2, hjL, hjB⟩ := (mem_harmonicWindow_iff L B hd).mp hj
      exact ⟨⟨hjL, hjB⟩, dvd_mul_right _ _, by simpa [Nat.mul_comm] using Nat.mul_le_mul_left d hj2⟩
  rw [heq, Finset.sum_image]
  intro i _ j _ hij
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hij

theorem sum_blk_harmonic_eq_Icc (x w : ℝ) {d : ℕ} (hd : 1 ≤ d) (g : ℕ → ℝ) :
    ∑ j ∈ (Finset.Ico 2 ⌈w * x⌉₊).filter (fun j => d * j ∈ V282.blk x w), g (d * j) =
      ∑ j ∈ Finset.Icc (max 2 ⌈(⌈x⌉₊ : ℝ) / (d : ℝ)⌉₊) ((⌈w * x⌉₊ - 1) / d), g (d * j) := by
  exact sum_harmonic_Ico_eq_Icc_ceil ⌈x⌉₊ ⌈w * x⌉₊ hd g

end DesertTargetAudit.V313
