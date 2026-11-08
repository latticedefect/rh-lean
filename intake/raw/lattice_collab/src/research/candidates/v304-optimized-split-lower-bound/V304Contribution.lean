import V304Definitions
import V304Geometry
import V304Profile
import V304Jump
import V304Separation

/-!
Exact contribution of one arithmetic tent to the complete finite Möbius jump.
Every dilation and both endpoints are retained before endpoint isolation.
The complete smooth sum remains explicit; no lower bound is asserted here.
Source candidate only: root owns staging, compilation, and unit validation.
-/

noncomputable section
open Finset

namespace DesertTargetAudit.V304.Contribution
open UnequalSplit

private theorem center_mem_Icc {x m : ℕ}
    (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) :
    center x m ∈ Icc 1 (2 * x) := by
  have hx1 : 1 ≤ x := one_le_x_of_cube_bound hm hx
  have hc64 : 64 ≤ center x m := sixty_four_le_center hm hx
  have hclt : center x m < x := by
    calc
      center x m = 1 * center x m := by simp
      _ ≤ m * center x m := Nat.mul_le_mul_right _ (by omega : 1 ≤ m)
      _ < x := mul_center_lt hx1 (by omega)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

private theorem dilate_mem_Ico {x m : ℕ}
    (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) :
    m ∈ Ico 1 (2 * x) := by
  have hx1 : 1 ≤ x := one_le_x_of_cube_bound hm hx
  have hc64 : 64 ≤ center x m := sixty_four_le_center hm hx
  have hmlt : m < x := by
    calc
      m = m * 1 := by simp
      _ ≤ m * center x m := Nat.mul_le_mul_left m (by omega)
      _ < x := mul_center_lt hx1 (by omega)
  exact mem_Ico.mpr ⟨by omega, by omega⟩

/-- Among all positive dilates, only the lower endpoint `d = m` meets this
tent, and its exact integer index is `center x m`. -/
theorem lowerSum_mul_tent_eq {x m : ℕ}
    (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) (hsf : Squarefree m) (n : ℕ) :
    Jump.lowerSum x n * tent x m (n : ℝ) =
      if n = center x m then
        Real.sqrt (center x m : ℝ) / 32 *
          ktildeZeroExt x 2 (m * (center x m + 1))
      else 0 := by
  classical
  have hx1 : 1 ≤ x := one_le_x_of_cube_bound hm hx
  have hm0 : 0 < m := by omega
  have hsum : Jump.lowerSum x n * tent x m (n : ℝ) =
      V295.muAF m * Jump.lowerTerm x m n * tent x m (n : ℝ) := by
    unfold Jump.lowerSum
    rw [Finset.sum_mul]
    apply Finset.sum_eq_single m
    · intro d hd hdm
      by_cases ht : tent x m (n : ℝ) = 0
      · simp [ht]
      · by_cases hl : d * n < x ∧ x ≤ d * (n + 1)
        · have hd0 : 0 < d := by
            have := (mem_Ico.mp hd).1
            omega
          have hc : center x d = n :=
            ((center_eq_iff_straddle hx1 hd0).mp hl).symm
          exact False.elim (hdm (lower_eq_of_tent_ne_zero hm hx hd0 ht hc))
        · simp [Jump.lowerTerm, hl]
    · intro hnot
      exact False.elim (hnot (dilate_mem_Ico hm hx))
  rw [hsum]
  by_cases hn : n = center x m
  · subst n
    rw [if_pos rfl]
    have hcross : m * center x m < x ∧ x ≤ m * (center x m + 1) :=
      ⟨mul_center_lt hx1 hm0, le_mul_center_add_one hx1 hm0⟩
    rw [Jump.lowerTerm, if_pos hcross]
    calc
      V295.muAF m * -ktildeZeroExt x 2 (m * (center x m + 1)) *
          tent x m (center x m : ℝ) =
        (-V295.muAF m * tent x m (center x m : ℝ)) *
          ktildeZeroExt x 2 (m * (center x m + 1)) := by ring
      _ = _ := by rw [neg_mu_mul_tent_center x hsf]
  · have hcross : ¬ (m * n < x ∧ x ≤ m * (n + 1)) := by
      intro h
      exact hn ((center_eq_iff_straddle hx1 hm0).mp h)
    simp [Jump.lowerTerm, hcross, hn]

/-- All upper endpoints vanish: separation forces `d = 2*m`, whose Möbius
coefficient is zero because `m` is even. -/
theorem upperSum_mul_tent_eq_zero {x m : ℕ}
    (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) (he : Even m) (n : ℕ) :
    Jump.upperSum x n * tent x m (n : ℝ) = 0 := by
  classical
  have hx1 : 1 ≤ x := one_le_x_of_cube_bound hm hx
  unfold Jump.upperSum
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro d hd
  by_cases ht : tent x m (n : ℝ) = 0
  · simp [ht]
  · by_cases hu : d * n < 2 * x ∧ 2 * x ≤ d * (n + 1)
    · have hd0 : 0 < d := by
        have := (mem_Ico.mp hd).1
        omega
      have hc : (2 * x - 1) / d = n :=
        ((nat_straddle_iff_div (by omega : 1 ≤ 2 * x) hd0).mp hu).symm
      have heq : d = 2 * m := upper_eq_two_mul_of_tent_ne_zero hm hx hd0 ht hc
      rw [heq, mu_double_even he]
      simp
    · simp [Jump.upperTerm, hu]

/-- Exact single-tent contribution of the original complete lift. The lower
main term and the entire finite smooth error are separated without dropping
any dilation, kernel column, or integer endpoint. -/
theorem single_tent_contribution_eq {x m : ℕ}
    (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) (he : Even m) (hsf : Squarefree m) :
    (∑ n ∈ Icc 1 (2 * x),
      (mobiusLift (2 * x) (ktildeZeroExt x 2) n -
        mobiusLift (2 * x) (ktildeZeroExt x 2) (n + 1)) * tent x m (n : ℝ)) =
      Real.sqrt (center x m : ℝ) / 32 *
        ktildeZeroExt x 2 (m * (center x m + 1)) +
      ∑ n ∈ Icc 1 (2 * x), Jump.smoothSum x n * tent x m (n : ℝ) := by
  classical
  have hsplit :
      (∑ n ∈ Icc 1 (2 * x),
        (mobiusLift (2 * x) (ktildeZeroExt x 2) n -
          mobiusLift (2 * x) (ktildeZeroExt x 2) (n + 1)) * tent x m (n : ℝ)) =
      ∑ n ∈ Icc 1 (2 * x),
        ((if n = center x m then
          Real.sqrt (center x m : ℝ) / 32 *
            ktildeZeroExt x 2 (m * (center x m + 1)) else 0) +
        Jump.smoothSum x n * tent x m (n : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Jump.mobiusLift_difference_eq, add_mul, add_mul,
      lowerSum_mul_tent_eq hm hx hsf n, upperSum_mul_tent_eq_zero hm hx he n,
      add_zero]
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  calc
    (∑ n ∈ Icc 1 (2 * x), if n = center x m then
        Real.sqrt (center x m : ℝ) / 32 *
          ktildeZeroExt x 2 (m * (center x m + 1)) else 0) =
      (if center x m = center x m then
        Real.sqrt (center x m : ℝ) / 32 *
          ktildeZeroExt x 2 (m * (center x m + 1)) else 0) := by
        apply Finset.sum_eq_single (center x m)
        · intro n hn hne
          simp [hne]
        · intro hnot
          exact False.elim (hnot (center_mem_Icc hm hx))
    _ = _ := if_pos rfl

end DesertTargetAudit.V304.Contribution
