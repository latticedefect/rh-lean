import V304Definitions

/-! V304 M1 geometry interface: exact floor/straddle identities, Möbius parity and
squarefree facts, and single finite tent support, envelope, and Lipschitz bounds.
Source candidate, pending compilation and review. -/

noncomputable section

open Finset

namespace DesertTargetAudit.V304
open UnequalSplit

/-! ### Exact integer floor and straddle boundary identities -/

theorem nat_straddle_iff_div {z d g : ℕ} (hz : 1 ≤ z) (hd : 0 < d) :
    d * g < z ∧ z ≤ d * (g + 1) ↔ g = (z - 1) / d := by
  have h1 : g ≤ (z - 1) / d ↔ d * g < z := by
    rw [Nat.le_div_iff_mul_le hd, mul_comm g d]
    omega
  have h2 : g + 1 ≤ (z - 1) / d ↔ d * (g + 1) < z := by
    rw [Nat.le_div_iff_mul_le hd, mul_comm (g + 1) d]
    omega
  omega

theorem center_eq_iff_straddle {x m g : ℕ} (hx : 1 ≤ x) (hm : 0 < m) :
    m * g < x ∧ x ≤ m * (g + 1) ↔ g = center x m :=
  nat_straddle_iff_div hx hm

theorem mul_center_lt {x m : ℕ} (hx : 1 ≤ x) (hm : 0 < m) :
    m * center x m < x :=
  ((nat_straddle_iff_div (g := center x m) hx hm).mpr rfl).1

theorem mul_center_le_sub_one {x m : ℕ} (hx : 1 ≤ x) (hm : 0 < m) :
    m * center x m ≤ x - 1 := by
  have h := mul_center_lt hx hm
  omega

theorem le_mul_center_add_one {x m : ℕ} (hx : 1 ≤ x) (hm : 0 < m) :
    x ≤ m * (center x m + 1) :=
  ((nat_straddle_iff_div (g := center x m) hx hm).mpr rfl).2

theorem ktildeZeroExt_center_eq_zero {x m : ℕ} (hx : 1 ≤ x) (hm : 0 < m) :
    ktildeZeroExt x 2 (m * center x m) = 0 :=
  ktildeZeroExt_eq_zero_of_lt (mul_center_lt hx hm)

theorem center_succ_mem_Ico {x m : ℕ} (hx : 1 ≤ x) (hm : 0 < m) (hmx : m ≤ x) :
    m * (center x m + 1) ∈ Ico x (2 * x) := by
  rw [mem_Ico]
  refine ⟨le_mul_center_add_one hx hm, ?_⟩
  have hlt : m * center x m < x := mul_center_lt hx hm
  have hexp : m * (center x m + 1) = m * center x m + m := by ring
  omega

theorem upper_double_eq_center {x m : ℕ} (hx : 1 ≤ x) (hm : 0 < m) :
    (2 * x - 1) / (2 * m) = center x m := by
  symm
  rw [← nat_straddle_iff_div (by omega : 1 ≤ 2 * x) (by omega : 0 < 2 * m)]
  have h1 : m * center x m < x := mul_center_lt hx hm
  have h2 : x ≤ m * (center x m + 1) := le_mul_center_add_one hx hm
  have e1 : 2 * m * center x m = 2 * (m * center x m) := by ring
  have e2 : 2 * m * (center x m + 1) = 2 * (m * (center x m + 1)) := by ring
  omega

theorem cast_pred_div_lt_div {z d : ℕ} (hz : 1 ≤ z) (hd : 0 < d) :
    (((z - 1) / d : ℕ) : ℝ) < (z : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [lt_div_iff₀ hdR, mul_comm]
  have hlt : d * ((z - 1) / d) < z :=
    ((nat_straddle_iff_div (g := (z - 1) / d) hz hd).mpr rfl).1
  exact_mod_cast hlt

theorem div_le_cast_pred_div_add_one {z d : ℕ} (hz : 1 ≤ z) (hd : 0 < d) :
    (z : ℝ) / (d : ℝ) ≤ (((z - 1) / d : ℕ) : ℝ) + 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdR, mul_comm]
  have hle : z ≤ d * ((z - 1) / d + 1) :=
    ((nat_straddle_iff_div (g := (z - 1) / d) hz hd).mpr rfl).2
  exact_mod_cast hle

theorem center_lt_div {x m : ℕ} (hx : 1 ≤ x) (hm : 0 < m) :
    (center x m : ℝ) < (x : ℝ) / (m : ℝ) :=
  cast_pred_div_lt_div hx hm

theorem div_le_center_add_one {x m : ℕ} (hx : 1 ≤ x) (hm : 0 < m) :
    (x : ℝ) / (m : ℝ) ≤ (center x m : ℝ) + 1 :=
  div_le_cast_pred_div_add_one hx hm

theorem upper_floor_lt_two_mul_div {x d : ℕ} (hx : 1 ≤ x) (hd : 0 < d) :
    (((2 * x - 1) / d : ℕ) : ℝ) < 2 * (x : ℝ) / (d : ℝ) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    cast_pred_div_lt_div (z := 2 * x) (by omega : 1 ≤ 2 * x) hd

theorem two_mul_div_le_upper_floor_add_one {x d : ℕ} (hx : 1 ≤ x) (hd : 0 < d) :
    2 * (x : ℝ) / (d : ℝ) ≤ (((2 * x - 1) / d : ℕ) : ℝ) + 1 := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    div_le_cast_pred_div_add_one (z := 2 * x) (by omega : 1 ≤ 2 * x) hd

/-! ### Möbius parity and squarefree facts -/

theorem mem_evenSquarefree {M m : ℕ} :
    m ∈ evenSquarefree M ↔ 2 ≤ m ∧ m ≤ M ∧ Even m ∧ Squarefree m := by
  simp only [evenSquarefree, mem_filter, mem_Icc, and_assoc]

theorem mu_double_even {m : ℕ} (hm : Even m) : V295.muAF (2 * m) = 0 := by
  have hnsf : ¬ Squarefree (2 * m) := by
    rcases hm with ⟨k, rfl⟩
    intro hsf
    have h2 : IsUnit 2 := hsf 2 ⟨k, by ring⟩
    rw [Nat.isUnit_iff] at h2
    omega
  have h0 : ArithmeticFunction.moebius (2 * m) = 0 :=
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf
  simp [V295.muAF, h0]

theorem abs_mu_of_squarefree {m : ℕ} (hm : Squarefree m) : |V295.muAF m| = 1 := by
  have hμ : ArithmeticFunction.moebius m = 1 ∨ ArithmeticFunction.moebius m = -1 :=
    ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hm)
  rcases hμ with h | h <;> simp [V295.muAF, h]

theorem abs_mu_evenSquarefree {M m : ℕ} (hm : m ∈ evenSquarefree M) :
    |V295.muAF m| = 1 :=
  abs_mu_of_squarefree (mem_evenSquarefree.mp hm).2.2.2

theorem mu_sq_of_squarefree {m : ℕ} (hm : Squarefree m) : V295.muAF m ^ 2 = 1 := by
  rw [← sq_abs, abs_mu_of_squarefree hm, one_pow]

theorem abs_mu_le_one (m : ℕ) : |V295.muAF m| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or m with h | h | h <;> simp [V295.muAF, h]

private theorem abs_muAF_real_le_one (m : ℕ) : |(V295.muAF m : ℝ)| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or m with h | h | h <;> simp [V295.muAF, h]

private theorem muAF_real_sq_of_squarefree {m : ℕ} (hm : Squarefree m) :
    (V295.muAF m : ℝ) ^ 2 = 1 := by
  have hμ : ArithmeticFunction.moebius m = 1 ∨ ArithmeticFunction.moebius m = -1 :=
    ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hm)
  rcases hμ with h | h
  · have h1 : (V295.muAF m : ℝ) = 1 := by simp [V295.muAF, h]
    rw [h1, one_pow]
  · have h1 : (V295.muAF m : ℝ) = -1 := by simp [V295.muAF, h]
    rw [h1]
    ring

/-! ### Single finite tent support, envelope, and Lipschitz bounds -/

theorem radius_nonneg (x m : ℕ) : 0 ≤ radius x m :=
  div_nonneg (Real.sqrt_nonneg (center x m : ℝ)) (by norm_num)

theorem radius_le_center_div_two (x m : ℕ) :
    radius x m ≤ (center x m : ℝ) / 2 := by
  rcases eq_or_ne (center x m) 0 with hc | hc
  · simp [radius, hc]
  · have hc1 : (1 : ℝ) ≤ (center x m : ℝ) := by
      exact_mod_cast (show 1 ≤ center x m by omega)
    have hsq : (center x m : ℝ) ≤ (4 * (center x m : ℝ)) ^ 2 := by
      have hexp :
          (4 * (center x m : ℝ)) ^ 2 - (center x m : ℝ) =
            15 * (center x m : ℝ) ^ 2 + ((center x m : ℝ) - 1) * (center x m : ℝ) := by
        ring
      have hnn1 : 0 ≤ (center x m : ℝ) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ ((center x m : ℝ) - 1) * (center x m : ℝ) :=
        mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    have hsqrt : Real.sqrt (center x m : ℝ) ≤ 4 * (center x m : ℝ) :=
      (Real.sqrt_le_left (by linarith)).mpr hsq
    unfold radius
    linarith

theorem tent_eq_zero_of_radius_le {x m : ℕ} {t : ℝ}
    (h : radius x m ≤ |t - (center x m : ℝ)|) : tent x m t = 0 := by
  unfold tent
  rw [max_eq_right (by linarith), mul_zero]

theorem tent_ne_zero_imp {x m : ℕ} {t : ℝ} (h : tent x m t ≠ 0) :
    |t - (center x m : ℝ)| < radius x m :=
  lt_of_not_ge fun hle => h (tent_eq_zero_of_radius_le hle)

theorem tent_ne_zero_bounds {x m : ℕ} {t : ℝ} (h : tent x m t ≠ 0) :
    (center x m : ℝ) - radius x m < t ∧ t < (center x m : ℝ) + radius x m := by
  have habs := abs_lt.mp (tent_ne_zero_imp h)
  constructor <;> linarith

theorem tent_ne_zero_closed_bounds {x m : ℕ} {t : ℝ} (h : tent x m t ≠ 0) :
    (center x m : ℝ) - radius x m ≤ t ∧ t ≤ (center x m : ℝ) + radius x m := by
  have hb := tent_ne_zero_bounds h
  exact ⟨hb.1.le, hb.2.le⟩

theorem center_div_two_lt_of_tent_ne_zero {x m : ℕ} {t : ℝ} (h : tent x m t ≠ 0) :
    (center x m : ℝ) / 2 < t := by
  have hb := (tent_ne_zero_bounds h).1
  have hr := radius_le_center_div_two x m
  linarith

theorem tent_zero (x m : ℕ) : tent x m 0 = 0 := by
  apply tent_eq_zero_of_radius_le
  have hc : (0 : ℝ) ≤ (center x m : ℝ) := Nat.cast_nonneg _
  have habs : |(0 : ℝ) - (center x m : ℝ)| = (center x m : ℝ) := by
    rw [zero_sub, abs_neg, abs_of_nonneg hc]
  have hr : radius x m ≤ (center x m : ℝ) / 2 := radius_le_center_div_two x m
  linarith

theorem test_zero (x M : ℕ) : test x M 0 = 0 := by
  simp only [test, tent_zero, sum_const_zero]

theorem tent_center (x m : ℕ) :
    tent x m (center x m : ℝ) = -V295.muAF m * radius x m / 4 := by
  unfold tent
  rw [sub_self, abs_zero, sub_zero, max_eq_left (radius_nonneg x m)]
  ring

theorem neg_mu_mul_tent_center (x : ℕ) {m : ℕ} (hm : Squarefree m) :
    -V295.muAF m * tent x m (center x m : ℝ) = Real.sqrt (center x m : ℝ) / 32 := by
  rw [tent_center]
  unfold radius
  have hsq : (V295.muAF m : ℝ) ^ 2 = 1 := muAF_real_sq_of_squarefree hm
  calc
    -(V295.muAF m : ℝ) * (-(V295.muAF m : ℝ) * (Real.sqrt (center x m : ℝ) / 8) / 4)
        = (V295.muAF m : ℝ) ^ 2 * (Real.sqrt (center x m : ℝ) / 32) := by ring
    _ = 1 * (Real.sqrt (center x m : ℝ) / 32) := by rw [hsq]
    _ = Real.sqrt (center x m : ℝ) / 32 := one_mul _

theorem abs_tent_le_radius (x m : ℕ) (t : ℝ) :
    |tent x m t| ≤ radius x m / 4 := by
  let w := max (radius x m - |t - (center x m : ℝ)|) 0
  have hw0 : 0 ≤ w := le_max_right _ _
  have hwr : w ≤ radius x m := by
    refine max_le ?_ (radius_nonneg x m)
    have habs : 0 ≤ |t - (center x m : ℝ)| := abs_nonneg _
    linarith
  have heq : tent x m t = -(V295.muAF m : ℝ) * (w / 4) := by
    dsimp only [tent, w]
    ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ w / 4)]
  have hμ : |(V295.muAF m : ℝ)| ≤ 1 := abs_muAF_real_le_one m
  calc
    |(V295.muAF m : ℝ)| * (w / 4) ≤ 1 * (w / 4) :=
      mul_le_mul_of_nonneg_right hμ (by linarith)
    _ ≤ radius x m / 4 := by linarith

theorem abs_tent_le_sqrt (x m : ℕ) (t : ℝ) :
    |tent x m t| ≤ Real.sqrt t / 4 := by
  by_cases h : tent x m t = 0
  · rw [h, abs_zero]
    have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    linarith
  · have ht : (center x m : ℝ) / 2 < t := center_div_two_lt_of_tent_ne_zero h
    have hc : (0 : ℝ) ≤ (center x m : ℝ) := Nat.cast_nonneg _
    have hsq : radius x m ^ 2 ≤ t := by
      unfold radius
      have hs2 : (Real.sqrt (center x m : ℝ) / 8) ^ 2 = (center x m : ℝ) / 64 := by
        calc
          (Real.sqrt (center x m : ℝ) / 8) ^ 2
              = Real.sqrt (center x m : ℝ) ^ 2 / 64 := by ring
          _ = (center x m : ℝ) / 64 := by rw [Real.sq_sqrt hc]
      linarith
    have hr : radius x m ≤ Real.sqrt t := Real.le_sqrt_of_sq_le hsq
    have htent : |tent x m t| ≤ radius x m / 4 := abs_tent_le_radius x m t
    linarith

private theorem abs_max_zero_sub_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  have hab : a - b ≤ |a - b| := le_abs_self (a - b)
  have hba : -(a - b) ≤ |a - b| := neg_le_abs (a - b)
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp only [max_eq_right ha, max_eq_right hb]
    constructor <;> linarith
  · simp only [max_eq_right ha, max_eq_left hb]
    constructor <;> linarith
  · simp only [max_eq_left ha, max_eq_right hb]
    constructor <;> linarith
  · simp only [max_eq_left ha, max_eq_left hb]
    constructor <;> linarith

private theorem abs_abs_sub_le (u v : ℝ) :
    |(|u| - |v|)| ≤ |u - v| := by
  have h1 : |u| ≤ |u - v| + |v| := by
    have h := abs_add_le (u - v) v
    rwa [sub_add_cancel] at h
  have h2 : |v| ≤ |u - v| + |u| := by
    have h := abs_add_le (v - u) u
    rwa [sub_add_cancel, abs_sub_comm v u] at h
  rw [abs_le]
  constructor <;> linarith

theorem abs_tent_sub_le (x m : ℕ) (s t : ℝ) :
    |tent x m s - tent x m t| ≤ |s - t| / 4 := by
  let c : ℝ := (center x m : ℝ)
  let r : ℝ := radius x m
  let ws : ℝ := max (r - |s - c|) 0
  let wt : ℝ := max (r - |t - c|) 0
  have hw : |ws - wt| ≤ |s - t| := by
    have hm1 : |ws - wt| ≤ |(r - |s - c|) - (r - |t - c|)| :=
      abs_max_zero_sub_le (r - |s - c|) (r - |t - c|)
    have hm2 : (r - |s - c|) - (r - |t - c|) = -(|s - c| - |t - c|) := by ring
    have hm3 : |(|s - c| - |t - c|)| ≤ |(s - c) - (t - c)| :=
      abs_abs_sub_le (s - c) (t - c)
    have hm4 : (s - c) - (t - c) = s - t := by ring
    rw [hm2, abs_neg] at hm1
    rw [hm4] at hm3
    exact hm1.trans hm3
  have heq : tent x m s - tent x m t = -(V295.muAF m : ℝ) * (ws - wt) * (1 / 4) := by
    dsimp only [tent, ws, wt, r, c]
    ring
  rw [heq, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hμ : |(V295.muAF m : ℝ)| ≤ 1 := abs_muAF_real_le_one m
  have hmul : |(V295.muAF m : ℝ)| * |ws - wt| ≤ 1 * |ws - wt| :=
    mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
  linarith

end DesertTargetAudit.V304
