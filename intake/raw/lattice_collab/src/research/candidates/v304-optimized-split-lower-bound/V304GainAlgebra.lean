import V304Scale

noncomputable section
namespace DesertTargetAudit.V304

lemma rpow_three_halves (y : ℝ) (hy : 0 < y) :
    y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
  calc
    y ^ (3 / 2 : ℝ) = y ^ ((1 : ℝ) + 1 / 2) := by norm_num
    _ = y ^ (1 : ℝ) * y ^ (1 / 2 : ℝ) := Real.rpow_add hy _ _
    _ = y * Real.sqrt y := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]

lemma scale_error_le (x m : ℕ) (hx : 0 < x) (hm : 0 < m)
    (hscale : (m : ℝ) ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ)) :
    V298.J0 * (m : ℝ) / Real.sqrt (x : ℝ) ≤
      eta / (256 * Real.sqrt (m : ℝ)) := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hsx : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 hxr
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmr
  have hb := smallScale_dilate_error x m hscale
  rw [rpow_three_halves (m : ℝ) hmr] at hb
  apply (div_le_div_iff₀ hsx (by positivity : 0 < 256 * Real.sqrt (m : ℝ))).mpr
  nlinarith

/-- A conservative constant avoids carrying sqrt 2 through the final sum. -/
lemma gain_from_main_error (x m g : ℕ) (k e : ℝ)
    (hx : 0 < x) (hm : 0 < m)
    (hscale : (m : ℝ) ≤ smallScale * (x : ℝ) ^ (1 / 3 : ℝ))
    (hg : (x : ℝ) / (2 * (m : ℝ)) ≤ (g : ℝ))
    (hk : eta / (2 * Real.sqrt (x : ℝ)) ≤ k)
    (he : |e| ≤ V298.J0 * (m : ℝ) / Real.sqrt (x : ℝ)) :
    eta / (256 * Real.sqrt (m : ℝ)) ≤ Real.sqrt (g : ℝ) / 32 * k + e := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hsx : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 hxr
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmr
  have hgr : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hco : (x : ℝ) / (4 * (m : ℝ)) ≤ (g : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * m)).mpr
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mp hg
    nlinarith
  have hroot := Real.sqrt_le_sqrt hco
  rw [Real.sqrt_div hxr.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hroot
  norm_num at hroot
  have ha : Real.sqrt (x : ℝ) / (2 * Real.sqrt (m : ℝ)) / 32 ≤
      Real.sqrt (g : ℝ) / 32 := by linarith
  have hkp : 0 ≤ eta / (2 * Real.sqrt (x : ℝ)) :=
    div_nonneg eta_pos.le (by positivity)
  have h1 := mul_le_mul_of_nonneg_right ha hkp
  have h2 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ Real.sqrt (g : ℝ) / 32)
  have hid : Real.sqrt (x : ℝ) / (2 * Real.sqrt (m : ℝ)) / 32 *
      (eta / (2 * Real.sqrt (x : ℝ))) = eta / (128 * Real.sqrt (m : ℝ)) := by
    field_simp [ne_of_gt hsx, ne_of_gt hsm]
    ring
  rw [hid] at h1
  have hmain := h1.trans h2
  have herr := he.trans (scale_error_le x m hx hm hscale)
  have heneg := (abs_le.mp herr).1
  have heq : eta / (128 * Real.sqrt (m : ℝ)) =
      2 * (eta / (256 * Real.sqrt (m : ℝ))) := by ring
  rw [heq] at hmain
  linarith

end DesertTargetAudit.V304
