import V314LogSBP

noncomputable section

open Finset
open scoped BigOperators

namespace DesertTargetAudit.V315

def interior (x w : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ (⌈w * x⌉₊ - 2)

def logWeightMass (x w : ℝ) : ℝ := ∑ n ∈ interior x w, V314.logWeight x w n

theorem two_width_bounds {w : ℝ} (hw : w = 2 ∨ w = 4) : 2 ≤ w ∧ w ≤ 4 := by
  rcases hw with rfl | rfl <;> norm_num

theorem two_width_card {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    3 ≤ (V282.blk x w).card := by
  have hL : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hxw : 2 * x ≤ w * x := mul_le_mul_of_nonneg_right (two_width_bounds hw).1 (by linarith)
  have hLB : ⌈x⌉₊ + 2 < ⌈w * x⌉₊ := by
    apply Nat.lt_ceil.mpr
    push_cast
    linarith
  rw [V312.card_blk]
  omega

theorem two_width_ceil {x w : ℝ} (hw : w = 2 ∨ w = 4) :
    (⌈w * x⌉₊ : ℝ) ≤ w * (⌈x⌉₊ : ℝ) := by
  have h := Nat.le_ceil x
  rcases hw with rfl | rfl
  · have : ⌈2 * x⌉₊ ≤ 2 * ⌈x⌉₊ := by
      apply Nat.ceil_le.mpr
      push_cast
      linarith
    exact_mod_cast this
  · have : ⌈4 * x⌉₊ ≤ 4 * ⌈x⌉₊ := by
      apply Nat.ceil_le.mpr
      push_cast
      linarith
    exact_mod_cast this

theorem logWeightMass_eq_endpoint {x w : ℝ} (hc : 2 ≤ (V282.blk x w).card) :
    logWeightMass x w = V314.logSlope (V282.kW x w) (⌈w * x⌉₊ - 2) -
      V314.logSlope (V282.kW x w) ⌈x⌉₊ := by
  have hb := V312.card_blk x w
  unfold logWeightMass interior V314.logWeight
  exact Finset.sum_Ico_sub _ (by omega)

theorem logWeightMass_zero_of_card_le_two {x w : ℝ}
    (hc : (V282.blk x w).card ≤ 2) : logWeightMass x w = 0 := by
  unfold logWeightMass interior
  rw [V314.interior_empty_of_card_le_two hc, Finset.sum_empty]

theorem logWeightMass_pos {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hc : 3 ≤ (V282.blk x w).card) : 0 < logWeightMass x w := by
  exact Finset.sum_pos (fun n hn => V314.logWeight_pos hx hw hc hn)
    (V314.interior_nonempty_of_three_le_card hc)

theorem halfMass_nonneg (x w : ℝ) : 0 ≤ V312.halfMass x w := by
  exact Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem recipMass_nonneg (x w : ℝ) : 0 ≤ V312.recipMass x w := by
  exact Finset.sum_nonneg (fun n _ => by positivity)

theorem halfMass_le_card_div_sqrt {x : ℝ} (w : ℝ) (hx : 0 < x) :
    V312.halfMass x w ≤ (V282.blk x w).card / Real.sqrt (⌈x⌉₊ : ℝ) := by
  have hL : (0 : ℝ) < (⌈x⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hx
  calc
    V312.halfMass x w ≤ ∑ _n ∈ V282.blk x w, 1 / Real.sqrt (⌈x⌉₊ : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hp := V282.pos_of_mem_blk hx hn
      have hLn : (⌈x⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast ((V312.mem_blk_iff x w n).mp hn).1
      rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, ← one_div]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL) (Real.sqrt_le_sqrt hLn)
    _ = _ := by simp [div_eq_mul_inv]

theorem kW_eq_recip (x w : ℝ) (n : ℕ) :
    V282.kW x w n = V312.halfMass x w / n - V312.recipMass x w / Real.sqrt n := by
  unfold V282.kW V312.halfMass V312.recipMass
  rw [sub_div]
  congr 1
  calc
    _ = (∑ n ∈ V282.blk x w, (1 : ℝ) / n) * (Real.sqrt n / n) := by ring
    _ = _ := by rw [Real.sqrt_div_self]; ring

theorem recip_kernel_difference (H Q a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (H / b^2 - Q / b) - (H / a^2 - Q / a) =
      (b - a) * (Q * a * b - H * (a + b)) / (a^2 * b^2) := by
  field_simp [ha.ne', hb.ne']
  ring

theorem kW_adjacent_nonincreasing {x w : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : 1 ≤ n) (hupper : (n + 1 : ℕ) ≤ 4 * ⌈x⌉₊) :
    V282.kW x w (n + 1) ≤ V282.kW x w n := by
  let a := Real.sqrt (n : ℝ)
  let b := Real.sqrt (n + 1 : ℕ)
  let l := Real.sqrt (⌈x⌉₊ : ℝ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hn0
  have hb : 0 < b := Real.sqrt_pos.mpr hn1
  have hl : 0 < l := Real.sqrt_pos.mpr (by exact_mod_cast Nat.ceil_pos.mpr hx)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  have ha2 : a^2 = n := Real.sq_sqrt hn0.le
  have hb2 : b^2 = (n + 1 : ℕ) := Real.sq_sqrt hn1.le
  have hl2 : l^2 = (⌈x⌉₊ : ℝ) := Real.sq_sqrt (by positivity)
  have hub : (n + 1 : ℝ) ≤ 4 * (⌈x⌉₊ : ℝ) := by exact_mod_cast hupper
  have hbl : b ≤ 2 * l := by
    push_cast at hb2
    nlinarith
  have hQ := recipMass_nonneg x w
  have hH := V312.sqrt_ceil_mul_recipMass_le_halfMass w hx
  have hhalf : V312.recipMass x w * (b / 2) ≤ V312.halfMass x w := by
    calc
      _ ≤ V312.recipMass x w * l := mul_le_mul_of_nonneg_left (by linarith) hQ
      _ ≤ _ := by simpa [l, mul_comm] using hH
  have hprod : V312.recipMass x w * a * b ≤ V312.halfMass x w * (a + b) := by
    calc
      _ ≤ (V312.recipMass x w * (b / 2)) * (a + b) := by
        have := mul_le_mul_of_nonneg_left (show a * b ≤ b / 2 * (a + b) by nlinarith) hQ
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hhalf (by positivity)
  apply sub_nonpos.mp
  have he1 : V282.kW x w n = V312.halfMass x w / a^2 - V312.recipMass x w / a := by
    rw [ha2, kW_eq_recip]
  have he2 : V282.kW x w (n + 1) = V312.halfMass x w / b^2 - V312.recipMass x w / b := by
    rw [hb2, kW_eq_recip]
  rw [he1, he2]
  rw [recip_kernel_difference _ _ _ _ ha hb]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) (sub_nonpos.mpr hprod)) (by positivity)

theorem logStep_lower {n : ℕ} (hn : 1 ≤ n) :
    1 / (n + 1 : ℕ) ≤ V314.logStep n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
  rw [Real.log_div hn0.ne' hn1.ne'] at h
  unfold V314.logStep
  have he : (n : ℝ) / (n + 1 : ℕ) - 1 = -(1 / (n + 1 : ℕ)) := by
    push_cast
    field_simp
    ring
  rw [he] at h
  linarith

theorem neg_logSlope_le_halfMass_div (x w : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    -V314.logSlope (V282.kW x w) n ≤ V312.halfMass x w / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hs := V314.logStep_pos hn
  have hrec : 1 / Real.sqrt (n + 1 : ℕ) ≤ 1 / Real.sqrt (n : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn0)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n))
  have hQ := mul_le_mul_of_nonneg_left hrec (recipMass_nonneg x w)
  have hdiff : V282.kW x w n - V282.kW x w (n + 1) ≤
      (V312.halfMass x w / n) * (1 / (n + 1 : ℕ)) := by
    rw [kW_eq_recip, kW_eq_recip]
    have he : V312.halfMass x w / n - V312.halfMass x w / (n + 1 : ℕ) =
        (V312.halfMass x w / n) * (1 / (n + 1 : ℕ)) := by
      push_cast
      field_simp
      ring
    simp only [mul_one_div] at hQ
    linarith
  have hstep := mul_le_mul_of_nonneg_left (logStep_lower hn)
    (div_nonneg (halfMass_nonneg x w) hn0.le)
  unfold V314.logSlope
  rw [← neg_div, neg_sub, div_le_iff₀ hs]
  exact hdiff.trans hstep

theorem logWeightMass_bounds {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    0 < logWeightMass x w ∧ logWeightMass x w ≤ (w - 1) / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hcard := two_width_card hx hw
  have hB := V312.card_blk x w
  have hL : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
  have hL0 : (0 : ℝ) < (⌈x⌉₊ : ℝ) := by exact_mod_cast hL
  have hceil := two_width_ceil (x := x) hw
  have hfour : ⌈w * x⌉₊ ≤ 4 * ⌈x⌉₊ := by
    have : (⌈w * x⌉₊ : ℝ) ≤ 4 * (⌈x⌉₊ : ℝ) :=
      hceil.trans (mul_le_mul_of_nonneg_right (two_width_bounds hw).2 hL0.le)
    exact_mod_cast this
  have hend : V314.logSlope (V282.kW x w) (⌈w * x⌉₊ - 2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · exact sub_nonpos.mpr (kW_adjacent_nonincreasing hx0 (by omega) (by omega))
    · exact (V314.logStep_pos (by omega)).le
  have hcount : ((V282.blk x w).card : ℝ) ≤ (w - 1) * (⌈x⌉₊ : ℝ) := by
    rw [hB, Nat.cast_sub (by omega : ⌈x⌉₊ ≤ ⌈w * x⌉₊)]
    nlinarith
  have hsL := Real.sqrt_pos.mpr hL0
  have hsx := Real.sqrt_pos.mpr hx0
  refine ⟨logWeightMass_pos hx0 (by have := (two_width_bounds hw).2; linarith) hcard, ?_⟩
  calc
    logWeightMass x w ≤ -V314.logSlope (V282.kW x w) ⌈x⌉₊ := by
      rw [logWeightMass_eq_endpoint (by omega)]
      linarith
    _ ≤ V312.halfMass x w / ⌈x⌉₊ := neg_logSlope_le_halfMass_div x w hL
    _ ≤ ((V282.blk x w).card / Real.sqrt (⌈x⌉₊ : ℝ)) / ⌈x⌉₊ :=
      div_le_div_of_nonneg_right (halfMass_le_card_div_sqrt w hx0) hL0.le
    _ ≤ (((w - 1) * (⌈x⌉₊ : ℝ)) / Real.sqrt (⌈x⌉₊ : ℝ)) / ⌈x⌉₊ :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcount hsL.le) hL0.le
    _ = (w - 1) / Real.sqrt (⌈x⌉₊ : ℝ) := by field_simp
    _ ≤ (w - 1) / Real.sqrt x :=
      div_le_div_of_nonneg_left (by have := (two_width_bounds hw).1; linarith) hsx
        (Real.sqrt_le_sqrt (Nat.le_ceil x))

theorem logWeightMass_mul_sqrt_bounds {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    0 < logWeightMass x w * Real.sqrt x ∧ logWeightMass x w * Real.sqrt x ≤ w - 1 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hp, hu⟩ := logWeightMass_bounds hx hw
  exact ⟨mul_pos hp hs, (le_div_iff₀ hs).mp hu⟩

end DesertTargetAudit.V315
