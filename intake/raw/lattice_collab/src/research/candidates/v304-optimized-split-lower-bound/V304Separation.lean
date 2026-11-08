import V304Definitions
import V304Geometry

/-! V304 M2 separation interface: cube-scale center/radius lower bounds, integer support
enclosure, active-dilate upper bound, and exact natural-floor lower/upper endpoint isolation.
Source candidate, pending compilation and review. -/

noncomputable section

open Finset

namespace DesertTargetAudit.V304

/-! ### Cube-scale threshold bounds on `x`, `center`, and `radius` -/

theorem one_le_x_of_cube_bound {x m : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) :
    1 ≤ x := by
  have hm3 : 8 ≤ m ^ 3 := by
    calc
      8 = 2 * 2 * 2 := by norm_num
      _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm
      _ = m ^ 3 := by ring
  omega

theorem sixty_four_le_center {x m : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) :
    64 ≤ center x m := by
  have hm2 : 4 * m ≤ m ^ 3 := by
    calc
      4 * m = 2 * 2 * m := by ring
      _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul hm hm) (le_refl m)
      _ = m ^ 3 := by ring
  have hmul : 64 * m ≤ x - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hmul

theorem one_le_radius {x m : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) :
    1 ≤ radius x m := by
  have hc : (64 : ℝ) ≤ (center x m : ℝ) := by
    exact_mod_cast sixty_four_le_center hm hx
  have hs : (8 : ℝ) ≤ Real.sqrt (center x m : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith [show (8 : ℝ) ^ 2 = 64 by norm_num])
  unfold radius
  linarith

theorem div_two_mul_le_center {x m : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) :
    (x : ℝ) / (2 * (m : ℝ)) ≤ (center x m : ℝ) := by
  have hx1 : 1 ≤ x := one_le_x_of_cube_bound hm hx
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h2mR : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  rw [div_le_iff₀ h2mR]
  have hle : (x : ℝ) ≤ (m : ℝ) * ((center x m : ℝ) + 1) := by
    exact_mod_cast le_mul_center_add_one hx1 hm0
  have hc : (64 : ℝ) ≤ (center x m : ℝ) := by
    exact_mod_cast sixty_four_le_center hm hx
  have hdiff :
      (center x m : ℝ) * (2 * (m : ℝ)) - (m : ℝ) * ((center x m : ℝ) + 1) =
        (m : ℝ) * ((center x m : ℝ) - 1) := by
    ring
  have hnn : 0 ≤ (m : ℝ) * ((center x m : ℝ) - 1) :=
    mul_nonneg hmR.le (by linarith)
  linarith

theorem div_four_mul_le_of_tent_ne_zero {x m n : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x)
    (hn : tent x m (n : ℝ) ≠ 0) :
    (x : ℝ) / (4 * (m : ℝ)) ≤ (n : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h2mR : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have h4mR : (0 : ℝ) < 4 * (m : ℝ) := by linarith
  have hc : (x : ℝ) ≤ (center x m : ℝ) * (2 * (m : ℝ)) :=
    (div_le_iff₀ h2mR).mp (div_two_mul_le_center hm hx)
  have ht : (center x m : ℝ) / 2 < (n : ℝ) := center_div_two_lt_of_tent_ne_zero hn
  have hcn : (center x m : ℝ) * (2 * (m : ℝ)) ≤ (n : ℝ) * (4 * (m : ℝ)) := by
    have hdiff :
        (n : ℝ) * (4 * (m : ℝ)) - (center x m : ℝ) * (2 * (m : ℝ)) =
          (2 * (n : ℝ) - (center x m : ℝ)) * (2 * (m : ℝ)) := by
      ring
    have hnn : 0 ≤ (2 * (n : ℝ) - (center x m : ℝ)) * (2 * (m : ℝ)) :=
      mul_nonneg (by linarith) h2mR.le
    linarith
  exact (div_le_iff₀ h4mR).mpr (hc.trans hcn)

/-! ### Integer tent support enclosure and active-dilate bound -/

theorem tent_nat_mem_Icc {x m n : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x)
    (hn : tent x m (n : ℝ) ≠ 0) :
    n ∈ Icc 1 (2 * x - 1) := by
  have hx1 : 1 ≤ x := one_le_x_of_cube_bound hm hx
  have hlowR : (center x m : ℝ) / 2 < (n : ℝ) := center_div_two_lt_of_tent_ne_zero hn
  have hc0 : (0 : ℝ) ≤ (center x m : ℝ) := Nat.cast_nonneg _
  have hn_posR : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_posR
  have hubR : (n : ℝ) < (center x m : ℝ) + radius x m := (tent_ne_zero_bounds hn).2
  have hrR : radius x m ≤ (center x m : ℝ) / 2 := radius_le_center_div_two x m
  have h2c_nat : 2 * center x m < x :=
    lt_of_le_of_lt (Nat.mul_le_mul hm (le_refl (center x m))) (mul_center_lt hx1 (by omega))
  have h2cR : 2 * (center x m : ℝ) < (x : ℝ) := by exact_mod_cast h2c_nat
  have hn_ltR : (n : ℝ) < 2 * (x : ℝ) := by linarith
  have hn_lt : n < 2 * x := by exact_mod_cast hn_ltR
  rw [mem_Icc]
  omega

theorem tent_nat_mem_Icc_two_mul {x m n : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x)
    (hn : tent x m (n : ℝ) ≠ 0) :
    n ∈ Icc 1 (2 * x) := by
  have h := mem_Icc.mp (tent_nat_mem_Icc hm hx hn)
  rw [mem_Icc]
  omega

theorem dilate_lt_eight_mul_of_tent_ne_zero {x m n d : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x)
    (hn : tent x m (n : ℝ) ≠ 0) (hdn : d * n < 2 * x) :
    d < 8 * m := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h4mR : (0 : ℝ) < 4 * (m : ℝ) := by linarith
  have hxn : (x : ℝ) ≤ (n : ℝ) * (4 * (m : ℝ)) :=
    (div_le_iff₀ h4mR).mp (div_four_mul_le_of_tent_ne_zero hm hx hn)
  have hdnR : (d : ℝ) * (n : ℝ) < 2 * (x : ℝ) := by exact_mod_cast hdn
  have hlt : (d : ℝ) * (n : ℝ) < (8 * (m : ℝ)) * (n : ℝ) := by
    have heq : 2 * ((n : ℝ) * (4 * (m : ℝ))) = (8 * (m : ℝ)) * (n : ℝ) := by ring
    linarith
  by_contra hge
  have hdge : 8 * (m : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show 8 * m ≤ d by omega)
  have hle : (8 * (m : ℝ)) * (n : ℝ) ≤ (d : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hdge (Nat.cast_nonneg n)
  linarith

theorem dilate_le_eight_mul_of_tent_ne_zero {x m n d : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x)
    (hn : tent x m (n : ℝ) ≠ 0) (hdn : d * n < 2 * x) :
    d ≤ 8 * m :=
  (dilate_lt_eight_mul_of_tent_ne_zero hm hx hn hdn).le

/-! ### Exact natural-floor lower and upper endpoint isolation -/

private theorem false_of_x_lt_dilate_mul_radius_add_one {x m d : ℕ}
    (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x) (hd8 : d ≤ 8 * m)
    (hlt : (x : ℝ) < (d : ℝ) * (m : ℝ) * (radius x m + 1)) : False := by
  have hx1 : 1 ≤ x := one_le_x_of_cube_bound hm hx
  have hm0 : 0 < m := by omega
  have hxR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hr1 : 1 ≤ radius x m := one_le_radius hm hx
  have hd8R : (d : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast hd8
  have hstep1 : (d : ℝ) * (m : ℝ) * (radius x m + 1) ≤
      (8 * (m : ℝ)) * (m : ℝ) * (2 * radius x m) := by
    have hd_nn : 0 ≤ (8 * (m : ℝ) - (d : ℝ)) * ((m : ℝ) * (radius x m + 1)) :=
      mul_nonneg (by linarith) (mul_nonneg hmR.le (by linarith))
    have hr_nn : 0 ≤ ((8 * (m : ℝ)) * (m : ℝ)) * (2 * radius x m - (radius x m + 1)) :=
      mul_nonneg (mul_nonneg (by linarith) hmR.le) (by linarith)
    have e :
        (8 * (m : ℝ)) * (m : ℝ) * (2 * radius x m) - (d : ℝ) * (m : ℝ) * (radius x m + 1) =
          (8 * (m : ℝ) - (d : ℝ)) * ((m : ℝ) * (radius x m + 1)) +
            ((8 * (m : ℝ)) * (m : ℝ)) * (2 * radius x m - (radius x m + 1)) := by
      ring
    linarith
  have hbound : (x : ℝ) < 2 * (m : ℝ) ^ 2 * Real.sqrt (center x m : ℝ) := by
    have er : (8 * (m : ℝ)) * (m : ℝ) * (2 * radius x m) =
        2 * (m : ℝ) ^ 2 * Real.sqrt (center x m : ℝ) := by
      unfold radius
      ring
    linarith
  have hsq : (x : ℝ) ^ 2 < 4 * (m : ℝ) ^ 4 * (center x m : ℝ) := by
    have hsq0 : (x : ℝ) ^ 2 < (2 * (m : ℝ) ^ 2 * Real.sqrt (center x m : ℝ)) ^ 2 :=
      sq_lt_sq' (by linarith) hbound
    have esq : (2 * (m : ℝ) ^ 2 * Real.sqrt (center x m : ℝ)) ^ 2 =
        4 * (m : ℝ) ^ 4 * (center x m : ℝ) := by
      calc
        (2 * (m : ℝ) ^ 2 * Real.sqrt (center x m : ℝ)) ^ 2
            = 4 * (m : ℝ) ^ 4 * Real.sqrt (center x m : ℝ) ^ 2 := by ring
        _ = 4 * (m : ℝ) ^ 4 * (center x m : ℝ) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hm_sq : (m : ℝ) * (x : ℝ) ^ 2 < 4 * (m : ℝ) ^ 4 * ((m : ℝ) * (center x m : ℝ)) := by
    have hpos : 0 < (m : ℝ) * (4 * (m : ℝ) ^ 4 * (center x m : ℝ) - (x : ℝ) ^ 2) :=
      mul_pos hmR (by linarith)
    have emp : (m : ℝ) * (4 * (m : ℝ) ^ 4 * (center x m : ℝ) - (x : ℝ) ^ 2) =
        4 * (m : ℝ) ^ 4 * ((m : ℝ) * (center x m : ℝ)) - (m : ℝ) * (x : ℝ) ^ 2 := by
      ring
    linarith
  have hmc : (m : ℝ) * (center x m : ℝ) < (x : ℝ) := by
    exact_mod_cast mul_center_lt hx1 hm0
  have hub : 4 * (m : ℝ) ^ 4 * ((m : ℝ) * (center x m : ℝ)) ≤ 4 * (m : ℝ) ^ 4 * (x : ℝ) := by
    have hm4nn : 0 ≤ 4 * (m : ℝ) ^ 4 := by
      have heq : 4 * (m : ℝ) ^ 4 = (2 * (m : ℝ) ^ 2) ^ 2 := by ring
      rw [heq]
      exact sq_nonneg _
    have hnn : 0 ≤ 4 * (m : ℝ) ^ 4 * ((x : ℝ) - (m : ℝ) * (center x m : ℝ)) :=
      mul_nonneg hm4nn (by linarith)
    have emp : 4 * (m : ℝ) ^ 4 * ((x : ℝ) - (m : ℝ) * (center x m : ℝ)) =
        4 * (m : ℝ) ^ 4 * (x : ℝ) - 4 * (m : ℝ) ^ 4 * ((m : ℝ) * (center x m : ℝ)) := by
      ring
    linarith
  have hxR3 : 4096 * (m : ℝ) ^ 3 ≤ (x : ℝ) := by exact_mod_cast hx
  have hlb : 4 * (m : ℝ) ^ 4 * (x : ℝ) ≤ (m : ℝ) * (x : ℝ) ^ 2 := by
    have hm3nn : 0 ≤ (m : ℝ) ^ 3 := by
      have heq : (m : ℝ) ^ 3 = (m : ℝ) * (m : ℝ) ^ 2 := by ring
      rw [heq]
      exact mul_nonneg hmR.le (sq_nonneg _)
    have hnn : 0 ≤ ((m : ℝ) * (x : ℝ)) * ((x : ℝ) - 4 * (m : ℝ) ^ 3) :=
      mul_nonneg (mul_nonneg hmR.le hxR.le) (by linarith)
    have hdiff : (m : ℝ) * (x : ℝ) ^ 2 - 4 * (m : ℝ) ^ 4 * (x : ℝ) =
        ((m : ℝ) * (x : ℝ)) * ((x : ℝ) - 4 * (m : ℝ) ^ 3) := by
      ring
    linarith
  linarith

theorem lower_eq_of_tent_ne_zero {x m d n : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x)
    (hd : 0 < d) (hn : tent x m (n : ℝ) ≠ 0) (hlow : center x d = n) :
    d = m := by
  have hx1 : 1 ≤ x := one_le_x_of_cube_bound hm hx
  have hm0 : 0 < m := by omega
  have hd_lt_nat : d * n < x := hlow ▸ mul_center_lt hx1 hd
  have hd_le_nat : x ≤ d * (n + 1) := hlow ▸ le_mul_center_add_one hx1 hd
  have hd8 : d ≤ 8 * m :=
    dilate_le_eight_mul_of_tent_ne_zero hm hx hn (by omega : d * n < 2 * x)
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hxR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (d : ℝ) * (n : ℝ) < (x : ℝ) := by exact_mod_cast hd_lt_nat
  have hd2 : (x : ℝ) ≤ (d : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hd_le_nat
  have hm1 : (m : ℝ) * (center x m : ℝ) < (x : ℝ) := by
    exact_mod_cast mul_center_lt hx1 hm0
  have hm2 : (x : ℝ) ≤ (m : ℝ) * ((center x m : ℝ) + 1) := by
    exact_mod_cast le_mul_center_add_one hx1 hm0
  have htb := tent_ne_zero_bounds hn
  have hmd_pos : 0 < (d : ℝ) * (m : ℝ) := mul_pos hdR hmR
  rcases lt_trichotomy d m with hlt | rfl | hgt
  · exfalso
    have hdm : (d : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show d + 1 ≤ m by omega)
    have hp1 : 0 ≤ ((m : ℝ) - (d : ℝ) - 1) * (x : ℝ) := mul_nonneg (by linarith) hxR.le
    have hp2 : 0 ≤ (m : ℝ) * ((d : ℝ) * ((n : ℝ) + 1) - (x : ℝ)) :=
      mul_nonneg hmR.le (by linarith)
    have hp3 : 0 < (d : ℝ) * (m : ℝ) * ((center x m : ℝ) + radius x m - (n : ℝ)) :=
      mul_pos hmd_pos (by linarith [htb.2])
    have hp4 : 0 < (d : ℝ) * ((x : ℝ) - (m : ℝ) * (center x m : ℝ)) :=
      mul_pos hdR (by linarith)
    have hid :
        (d : ℝ) * (m : ℝ) * (radius x m + 1) - (x : ℝ) =
          ((m : ℝ) - (d : ℝ) - 1) * (x : ℝ) +
            (m : ℝ) * ((d : ℝ) * ((n : ℝ) + 1) - (x : ℝ)) +
            (d : ℝ) * (m : ℝ) * ((center x m : ℝ) + radius x m - (n : ℝ)) +
            (d : ℝ) * ((x : ℝ) - (m : ℝ) * (center x m : ℝ)) := by
      ring
    exact false_of_x_lt_dilate_mul_radius_add_one hm hx hd8 (by linarith)
  · rfl
  · exfalso
    have hmd : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show m + 1 ≤ d by omega)
    have hp1 : 0 ≤ ((d : ℝ) - (m : ℝ) - 1) * (x : ℝ) := mul_nonneg (by linarith) hxR.le
    have hp2 : 0 ≤ (d : ℝ) * ((m : ℝ) * ((center x m : ℝ) + 1) - (x : ℝ)) :=
      mul_nonneg hdR.le (by linarith)
    have hp3 : 0 < (d : ℝ) * (m : ℝ) * ((n : ℝ) - ((center x m : ℝ) - radius x m)) :=
      mul_pos hmd_pos (by linarith [htb.1])
    have hp4 : 0 < (m : ℝ) * ((x : ℝ) - (d : ℝ) * (n : ℝ)) :=
      mul_pos hmR (by linarith)
    have hid :
        (d : ℝ) * (m : ℝ) * (radius x m + 1) - (x : ℝ) =
          ((d : ℝ) - (m : ℝ) - 1) * (x : ℝ) +
            (d : ℝ) * ((m : ℝ) * ((center x m : ℝ) + 1) - (x : ℝ)) +
            (d : ℝ) * (m : ℝ) * ((n : ℝ) - ((center x m : ℝ) - radius x m)) +
            (m : ℝ) * ((x : ℝ) - (d : ℝ) * (n : ℝ)) := by
      ring
    exact false_of_x_lt_dilate_mul_radius_add_one hm hx hd8 (by linarith)

theorem tent_lower_eq_zero_of_ne {x m d : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x)
    (hd : 0 < d) (hne : d ≠ m) :
    tent x m (center x d : ℝ) = 0 := by
  by_contra hnz
  exact hne (lower_eq_of_tent_ne_zero hm hx hd hnz rfl)

theorem upper_eq_two_mul_of_tent_ne_zero {x m d n : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x)
    (hd : 0 < d) (hn : tent x m (n : ℝ) ≠ 0) (hupp : (2 * x - 1) / d = n) :
    d = 2 * m := by
  have hx1 : 1 ≤ x := one_le_x_of_cube_bound hm hx
  have hm0 : 0 < m := by omega
  have hstr :=
    (nat_straddle_iff_div (z := 2 * x) (d := d) (g := n) (by omega : 1 ≤ 2 * x) hd).mpr hupp.symm
  have hd_lt_nat : d * n < 2 * x := hstr.1
  have hd_le_nat : 2 * x ≤ d * (n + 1) := hstr.2
  have hd8 : d ≤ 8 * m := dilate_le_eight_mul_of_tent_ne_zero hm hx hn hd_lt_nat
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hxR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (d : ℝ) * (n : ℝ) < 2 * (x : ℝ) := by exact_mod_cast hd_lt_nat
  have hd2 : 2 * (x : ℝ) ≤ (d : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hd_le_nat
  have hm1 : (m : ℝ) * (center x m : ℝ) < (x : ℝ) := by
    exact_mod_cast mul_center_lt hx1 hm0
  have hm2 : (x : ℝ) ≤ (m : ℝ) * ((center x m : ℝ) + 1) := by
    exact_mod_cast le_mul_center_add_one hx1 hm0
  have htb := tent_ne_zero_bounds hn
  have hmd_pos : 0 < (d : ℝ) * (m : ℝ) := mul_pos hdR hmR
  rcases lt_trichotomy d (2 * m) with hlt | rfl | hgt
  · exfalso
    have hdm : (d : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast (show d + 1 ≤ 2 * m by omega)
    have hp1 : 0 ≤ (2 * (m : ℝ) - (d : ℝ) - 1) * (x : ℝ) := mul_nonneg (by linarith) hxR.le
    have hp2 : 0 ≤ (m : ℝ) * ((d : ℝ) * ((n : ℝ) + 1) - 2 * (x : ℝ)) :=
      mul_nonneg hmR.le (by linarith)
    have hp3 : 0 < (d : ℝ) * (m : ℝ) * ((center x m : ℝ) + radius x m - (n : ℝ)) :=
      mul_pos hmd_pos (by linarith [htb.2])
    have hp4 : 0 < (d : ℝ) * ((x : ℝ) - (m : ℝ) * (center x m : ℝ)) :=
      mul_pos hdR (by linarith)
    have hid :
        (d : ℝ) * (m : ℝ) * (radius x m + 1) - (x : ℝ) =
          (2 * (m : ℝ) - (d : ℝ) - 1) * (x : ℝ) +
            (m : ℝ) * ((d : ℝ) * ((n : ℝ) + 1) - 2 * (x : ℝ)) +
            (d : ℝ) * (m : ℝ) * ((center x m : ℝ) + radius x m - (n : ℝ)) +
            (d : ℝ) * ((x : ℝ) - (m : ℝ) * (center x m : ℝ)) := by
      ring
    exact false_of_x_lt_dilate_mul_radius_add_one hm hx hd8 (by linarith)
  · rfl
  · exfalso
    have hmd : 2 * (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show 2 * m + 1 ≤ d by omega)
    have hp1 : 0 ≤ ((d : ℝ) - 2 * (m : ℝ) - 1) * (x : ℝ) := mul_nonneg (by linarith) hxR.le
    have hp2 : 0 ≤ (d : ℝ) * ((m : ℝ) * ((center x m : ℝ) + 1) - (x : ℝ)) :=
      mul_nonneg hdR.le (by linarith)
    have hp3 : 0 < (d : ℝ) * (m : ℝ) * ((n : ℝ) - ((center x m : ℝ) - radius x m)) :=
      mul_pos hmd_pos (by linarith [htb.1])
    have hp4 : 0 < (m : ℝ) * (2 * (x : ℝ) - (d : ℝ) * (n : ℝ)) :=
      mul_pos hmR (by linarith)
    have hid :
        (d : ℝ) * (m : ℝ) * (radius x m + 1) - (x : ℝ) =
          ((d : ℝ) - 2 * (m : ℝ) - 1) * (x : ℝ) +
            (d : ℝ) * ((m : ℝ) * ((center x m : ℝ) + 1) - (x : ℝ)) +
            (d : ℝ) * (m : ℝ) * ((n : ℝ) - ((center x m : ℝ) - radius x m)) +
            (m : ℝ) * (2 * (x : ℝ) - (d : ℝ) * (n : ℝ)) := by
      ring
    exact false_of_x_lt_dilate_mul_radius_add_one hm hx hd8 (by linarith)

theorem tent_upper_eq_zero_of_ne_two_mul {x m d : ℕ} (hm : 2 ≤ m) (hx : 4096 * m ^ 3 ≤ x)
    (hd : 0 < d) (hne : d ≠ 2 * m) :
    tent x m (((2 * x - 1) / d : ℕ) : ℝ) = 0 := by
  by_contra hnz
  exact hne (upper_eq_two_mul_of_tent_ne_zero hm hx hd hnz rfl)

end DesertTargetAudit.V304
