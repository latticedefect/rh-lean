import V304Profile
import V304Jump
import V304Aggregate
import V304Separation
import V304GainAlgebra
import V304Contribution

noncomputable section
open Finset
namespace DesertTargetAudit.V304
open UnequalSplit

lemma kernel_lipschitz_on_nat_block (x : ℕ) (hx : 256 ≤ x) :
    ∀ u v : ℕ, x ≤ u → u < 2 * x → x ≤ v → v < 2 * x →
      |ktildeZeroExt x 2 u - ktildeZeroExt x 2 v| ≤
        V298.J0 * |(u : ℝ) - (v : ℝ)| / ((x : ℝ) * Real.sqrt x) := by
  intro u v hu0 hu1 hv0 hv1
  have hu0R : (x : ℝ) ≤ u := by exact_mod_cast hu0
  have hu1R : (u : ℝ) < 2 * x := by exact_mod_cast hu1
  have hv0R : (x : ℝ) ≤ v := by exact_mod_cast hv0
  have hv1R : (v : ℝ) < 2 * x := by exact_mod_cast hv1
  have hu : u ∈ V282.blk (x : ℝ) 2 := (V282.mem_blk _ _ _).2 ⟨hu0R, hu1R⟩
  have hv : v ∈ V282.blk (x : ℝ) 2 := (V282.mem_blk _ _ _).2 ⟨hv0R, hv1R⟩
  rw [← smoothKernel_eq x u hu, ← smoothKernel_eq x v hv]
  exact smoothKernel_difference hx hu0R hu1R.le hv0R hv1R.le

lemma smooth_tent_error_le (x m : ℕ) (hx256 : 256 ≤ x) (hm : 2 ≤ m)
    (hx : 4096 * m ^ 3 ≤ x) :
    |∑ n ∈ Icc 1 (2*x), Jump.smoothSum x n * tent x m n| ≤
      V298.J0 * (m : ℝ) / Real.sqrt x := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsx : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 hxr
  let A : ℝ := 36 * V298.J0 * (m : ℝ)^2 / ((x : ℝ)*Real.sqrt x)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) V298.J0_nonneg) (sq_nonneg _))
      (mul_nonneg hxr.le (Real.sqrt_nonneg _))
  have hb (n : ℕ) : |Jump.smoothSum x n * tent x m n| ≤ A * |tent x m n| := by
    by_cases ht : tent x m n = 0
    · simp [ht]
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (Jump.smoothSum_abs_le x m n hx256 (by omega)
          (div_four_mul_le_of_tent_ne_zero hm hx ht)
          (kernel_lipschitz_on_nat_block x hx256)) (abs_nonneg _)
  have hmass := tent_mass_le x m (2*x) (one_le_radius hm hx)
  have hg : (center x m : ℝ) ≤ (x : ℝ) / m :=
    (center_lt_div (by omega) (by omega)).le
  have hgm : (center x m : ℝ) * m ≤ (x : ℝ) := (le_div_iff₀ hmr).mp hg
  have hco : A * (5 * (center x m : ℝ) / 256) ≤ V298.J0 * (m : ℝ) / Real.sqrt x := by
    dsimp [A]
    apply (le_div_iff₀ hsx).mpr
    apply (mul_le_mul_iff_right₀ (mul_pos hxr hsx)).mp
    field_simp
    have hJm : 0 ≤ V298.J0 * (m : ℝ) := mul_nonneg V298.J0_nonneg hmr.le
    have hp := mul_le_mul_of_nonneg_left hgm hJm
    nlinarith [mul_nonneg V298.J0_nonneg hxr.le]
  calc
    |∑ n ∈ Icc 1 (2*x), Jump.smoothSum x n * tent x m n|
        ≤ ∑ n ∈ Icc 1 (2*x), |Jump.smoothSum x n * tent x m n| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 (2*x), A * |tent x m n| := Finset.sum_le_sum (fun n _ => hb n)
    _ = A * ∑ n ∈ Icc 1 (2*x), |tent x m n| := by rw [Finset.mul_sum]
    _ ≤ A * (5 * (center x m : ℝ) / 256) := mul_le_mul_of_nonneg_left hmass hA
    _ ≤ V298.J0 * (m : ℝ) / Real.sqrt x := hco

lemma single_tent_gain (x m : ℕ) (hx256 : 256 ≤ x) (hm : 2 ≤ m)
    (hx : 4096 * m ^ 3 ≤ x) (he : Even m) (hsf : Squarefree m)
    (hscale : (m : ℝ) ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ))
    (hk : eta / (2 * Real.sqrt x) ≤ ktildeZeroExt x 2 (m*(center x m+1))) :
    eta / (256 * Real.sqrt (m : ℝ)) ≤
      ∑ n ∈ Icc 1 (2*x),
        (mobiusLift (2*x) (ktildeZeroExt x 2) n -
          mobiusLift (2*x) (ktildeZeroExt x 2) (n+1)) * tent x m n := by
  rw [Contribution.single_tent_contribution_eq hm hx he hsf]
  exact gain_from_main_error x m (center x m) _ _ (by omega) (by omega) hscale
    (div_two_mul_le_center hm hx) hk (smooth_tent_error_le x m hx256 hm hx)

end DesertTargetAudit.V304
