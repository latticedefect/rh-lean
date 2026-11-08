import V304Definitions
import V304Geometry

/-! V304 tent-separation interface: under the cube bound `4096 * M ^ 3 ≤ x`, the
tents of distinct even squarefree moduli `m, k ≤ M` have disjoint supports, in the
form `radius x m + radius x k ≤ |center x m - center x k|`.
Source candidate, pending compilation and review. -/

noncomputable section

open Finset

namespace DesertTargetAudit.V304
open UnequalSplit

/-- Ordered separation: for `1 ≤ m < k` and `4096 * k ^ 3 ≤ x`, the two radii fit
inside the gap between the (integer) centers. -/
theorem disjoint_sep_ordered (x m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hx : 4096 * k ^ 3 ≤ x) :
    radius x m + radius x k ≤ (center x m : ℝ) - (center x k : ℝ) := by
  -- natural-number preliminaries
  have hm0 : 0 < m := by omega
  have hk0 : 0 < k := by omega
  have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk0
  have hx1 : 1 ≤ x := by linarith
  have hpow : m ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hmk.le 3
  have hmk3 : 4096 * m ^ 3 ≤ x := by linarith
  have hmk1 : m + 1 ≤ k := by omega
  -- real casts
  have hxa : (4096 : ℝ) * (m : ℝ) ^ 3 ≤ (x : ℝ) := by exact_mod_cast hmk3
  have ha1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hab : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk1
  have ha0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hane : (m : ℝ) ≠ 0 := ne_of_gt ha0
  have hb0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hX0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hck0 : (0 : ℝ) ≤ (center x k : ℝ) := Nat.cast_nonneg _
  -- center bounds
  have hcm : (x : ℝ) / (m : ℝ) ≤ (center x m : ℝ) + 1 := div_le_center_add_one hx1 hm0
  have hcmlt : (center x m : ℝ) < (x : ℝ) / (m : ℝ) := center_lt_div hx1 hm0
  have hckb : (center x k : ℝ) * (k : ℝ) < (x : ℝ) :=
    (lt_div_iff₀ hb0).mp (center_lt_div hx1 hk0)
  -- u = x / m
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (x : ℝ) / (m : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hcm hcmlt
  have hua : (x : ℝ) = u * (m : ℝ) := (div_eq_iff hane).mp hu.symm
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact div_nonneg hX0 ha0.le
  have hu_big : 4096 * (m : ℝ) ^ 2 ≤ u := by
    rw [hu, le_div_iff₀ ha0]
    have e : 4096 * (m : ℝ) ^ 2 * (m : ℝ) = 4096 * (m : ℝ) ^ 3 := by ring
    linarith
  -- y = sqrt u
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt u := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact Real.sqrt_nonneg u
  have hyy : y * y = u := by
    rw [hy]
    exact Real.mul_self_sqrt hu0
  have hy64 : 64 * (m : ℝ) ≤ y := by
    rw [hy]
    apply Real.le_sqrt_of_sq_le
    have e : (64 * (m : ℝ)) ^ 2 = 4096 * (m : ℝ) ^ 2 := by ring
    linarith
  have hy1 : (64 : ℝ) ≤ y := by linarith
  -- the gap u - center x k ≥ 32 y
  have hckm : (center x k : ℝ) * ((m : ℝ) + 1) ≤ (center x k : ℝ) * (k : ℝ) :=
    mul_le_mul_of_nonneg_left hab hck0
  have hyya : 64 * (m : ℝ) * y ≤ y * y := mul_le_mul_of_nonneg_right hy64 hy0
  have hyam : 0 ≤ y * ((m : ℝ) - 1) := mul_nonneg hy0 (by linarith)
  have hgap : 32 * y ≤ u - (center x k : ℝ) := by
    by_contra hneg
    push_neg at hneg
    have hneg' : (u - (center x k : ℝ) - 32 * y) * ((m : ℝ) + 1) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have e1 : (u - (center x k : ℝ) - 32 * y) * ((m : ℝ) + 1) =
        u * (m : ℝ) + u - (center x k : ℝ) * ((m : ℝ) + 1) -
          64 * (m : ℝ) * y + 32 * (y * ((m : ℝ) - 1)) := by ring
    have e2 : u = y * y := hyy.symm
    linarith
  have hck_le_u : (center x k : ℝ) ≤ u := by linarith
  -- radii bounds
  have hrm : radius x m ≤ y / 8 := by
    unfold radius
    rw [hy]
    have hs : Real.sqrt (center x m : ℝ) ≤ Real.sqrt u := Real.sqrt_le_sqrt hcmlt.le
    linarith
  have hrk : radius x k ≤ y / 8 := by
    unfold radius
    rw [hy]
    have hs : Real.sqrt (center x k : ℝ) ≤ Real.sqrt u := Real.sqrt_le_sqrt hck_le_u
    linarith
  linarith

/-- Aggregate separation hypothesis from the cube bound `4096 * M ^ 3 ≤ x`. -/
theorem aggregate_hsep_of_cube_bound (x M : ℕ) (hx : 4096 * M ^ 3 ≤ x) :
    ∀ m ∈ evenSquarefree M, ∀ k ∈ evenSquarefree M, m ≠ k →
      radius x m + radius x k ≤ |(center x m : ℝ) - (center x k : ℝ)| := by
  intro m hm k hk hne
  obtain ⟨hm2, hmM, -, -⟩ := mem_evenSquarefree.mp hm
  obtain ⟨hk2, hkM, -, -⟩ := mem_evenSquarefree.mp hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : k ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hkM 3
    have hxk : 4096 * k ^ 3 ≤ x := by linarith
    exact (disjoint_sep_ordered x m k (by omega) hlt hxk).trans (le_abs_self _)
  · have hp : m ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hmM 3
    have hxm : 4096 * m ^ 3 ≤ x := by linarith
    have h := disjoint_sep_ordered x k m (by omega) hgt hxm
    rw [abs_sub_comm, add_comm]
    exact h.trans (le_abs_self _)

end DesertTargetAudit.V304
