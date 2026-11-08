import V304Profile

noncomputable section
namespace DesertTargetAudit.V304

lemma smallScale_pos : 0 < smallScale := by
  unfold smallScale
  apply lt_min
  · norm_num
  · apply Real.rpow_pos_of_pos
    exact div_pos eta_pos (mul_pos (by norm_num) (by linarith [V298.J0_nonneg]))

lemma smallScale_le_one_div : smallScale ≤ 1 / 1024 :=
  min_le_left _ _

lemma smallScale_rpow_le :
    smallScale ^ (3 / 2 : ℝ) ≤ eta / (256 * (V298.J0 + 1)) := by
  have hA : 0 ≤ eta / (256 * (V298.J0 + 1)) :=
    (div_pos eta_pos (mul_pos (by norm_num) (by linarith [V298.J0_nonneg]))).le
  calc
    smallScale ^ (3 / 2 : ℝ) ≤
        ((eta / (256 * (V298.J0 + 1))) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow smallScale_pos.le (min_le_right _ _) (by norm_num)
    _ = eta / (256 * (V298.J0 + 1)) := by
      rw [← Real.rpow_mul hA]
      norm_num

lemma smallScale_error_budget :
    V298.J0 * smallScale ^ (3 / 2 : ℝ) ≤ eta / 256 := by
  have hJ : 0 < V298.J0 + 1 := by linarith [V298.J0_nonneg]
  have hmul := mul_le_mul_of_nonneg_left smallScale_rpow_le V298.J0_nonneg
  have hA : V298.J0 * (eta / (256 * (V298.J0 + 1))) ≤ eta / 256 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
    apply (mul_le_mul_iff_left₀ hJ).mp
    field_simp
    nlinarith [eta_pos]
  exact hmul.trans hA

lemma cube_bound_of_smallScale (x m : ℕ)
    (hm : (m : ℝ) ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ)) :
    1024 ^ 3 * m ^ 3 ≤ x := by
  have hr : 0 ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hsmall := mul_le_mul_of_nonneg_right smallScale_le_one_div hr
  have hbase : (1024 : ℝ) * m ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by linarith
  have hc := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1024 * m) hbase 3
  have heq : ((x : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    simpa using Real.rpow_inv_natCast_pow (x := (x : ℝ)) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  rw [heq, mul_pow] at hc
  exact_mod_cast hc

lemma scaleCut_le (x : ℕ) :
    (scaleCut x : ℝ) ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ) := by
  unfold scaleCut
  exact Nat.floor_le (mul_nonneg smallScale_pos.le (Real.rpow_nonneg (by positivity) _))

lemma scaleCut_cube_bound (x : ℕ) : 1024 ^ 3 * (scaleCut x) ^ 3 ≤ x :=
  cube_bound_of_smallScale x (scaleCut x) (scaleCut_le x)

lemma scaleCut_ge_half (x : ℕ)
    (hx : 2 ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ)) :
    smallScale * (x : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (scaleCut x : ℝ) := by
  have h := Nat.lt_floor_add_one (smallScale * (x : ℝ) ^ (1 / 3 : ℝ))
  change smallScale * (x : ℝ) ^ (1 / 3 : ℝ) < (scaleCut x : ℝ) + 1 at h
  linarith

lemma scaleCut_sqrt_lower (x : ℕ)
    (hx : 2 ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ)) :
    Real.sqrt (smallScale / 2) * (x : ℝ) ^ (1 / 6 : ℝ) ≤
      Real.sqrt (scaleCut x : ℝ) := by
  have h := Real.sqrt_le_sqrt (scaleCut_ge_half x hx)
  have he : smallScale * (x : ℝ) ^ (1 / 3 : ℝ) / 2 =
      (smallScale / 2) * (x : ℝ) ^ (1 / 3 : ℝ) := by ring
  rw [he, Real.sqrt_mul (div_nonneg smallScale_pos.le (by norm_num))] at h
  have hp : Real.sqrt ((x : ℝ) ^ (1 / 3 : ℝ)) = (x : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ x)]
    norm_num
  rwa [hp] at h

lemma exists_scaleCut_threshold :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      2 ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := exists_nat_ge ((2 / smallScale) ^ (3 : ℕ))
  refine ⟨X₀, ?_⟩
  intro x hx
  have hA : 0 ≤ (2 : ℝ) / smallScale := div_nonneg (by norm_num) smallScale_pos.le
  have hbase : ((2 : ℝ) / smallScale) ^ (3 : ℕ) ≤ (x : ℝ) :=
    hX₀.trans (by exact_mod_cast hx)
  have hpow := Real.rpow_le_rpow (pow_nonneg hA 3) hbase (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast_mul hA] at hpow
  norm_num at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow smallScale_pos.le
  have he : smallScale * (2 / smallScale) = (2 : ℝ) := by
    field_simp [ne_of_gt smallScale_pos]
  rwa [he] at hmul

lemma smallScale_dilate_error (x m : ℕ)
    (hm : (m : ℝ) ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ)) :
    V298.J0 * (m : ℝ) ^ (3 / 2 : ℝ) ≤ eta / 256 * Real.sqrt (x : ℝ) := by
  have hr : 0 ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ m) hm (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.mul_rpow smallScale_pos.le hr, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ x)] at hp
  have he : (1 / 3 : ℝ) * (3 / 2) = 1 / 2 := by norm_num
  rw [he, ← Real.sqrt_eq_rpow] at hp
  have hj := mul_le_mul_of_nonneg_left hp V298.J0_nonneg
  have hb := mul_le_mul_of_nonneg_right smallScale_error_budget (Real.sqrt_nonneg (x : ℝ))
  nlinarith

end DesertTargetAudit.V304
