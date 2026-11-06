import Num45

open RiemannHypothesis
open scoped Nat

namespace Band

/-! The thesis's definitions, verbatim (WindowL2, StabilityBand, FiniteCertificate, BandKernel). -/

noncomputable abbrev halfWidth (x : ℝ) : ℝ := Real.log x / 2

noncomputable def combMass (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) else 0)

noncomputable def farFloor (x T : ℝ) : ℝ := archKernel T - 2 * combMass x

noncomputable def tailCos (a T : ℝ) (J : ℕ) : ℝ :=
  Real.sqrt (2 * a) * (2 * (T * a) ^ (2 * J) / ((2 * J)! : ℝ))

noncomputable def tailCosh (a : ℝ) (J : ℕ) : ℝ :=
  Real.sqrt (2 * a) * (2 * (a / 2) ^ (2 * J) / ((2 * J)! : ℝ))

noncomputable def coshBound (a : ℝ) : ℝ := Real.sqrt (2 * a) * Real.cosh (a / 2)

noncomputable def mbar (x T : ℝ) : ℝ :=
  max (archKernel T - archKernel 0) (4 * combMass x)

noncomputable def crossConst (a x T : ℝ) (J : ℕ) : ℝ :=
  2 * coshBound a * tailCosh a J + T * Real.sqrt (2 * a) * tailCos a T J * mbar x T / Real.pi

noncomputable def tailLoss (a x T : ℝ) (J : ℕ) : ℝ :=
  T * tailCos a T J ^ 2 * mbar x T / Real.pi

noncomputable def x₀ : ℝ := 299 / 100
noncomputable def T₀ : ℝ := 45
def J₀ : ℕ := 45
noncomputable def lam : ℝ := 2437 / 10 ^ 11

/-! ## The comb mass at 2.99: one term, `Λ(2)·2^{−1/2}` -/

theorem two_combMass_x₀ : 2 * combMass x₀ = Real.sqrt 2 * Real.log 2 := by
  have hfl : ⌊(299 / 100 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  unfold combMass x₀
  rw [hfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
  field_simp
  linarith [h]

/-! ## The half-width `a = log(2.99)/2 ∈ (0, 0.55]` -/

theorem halfWidth_pos : 0 < halfWidth x₀ := by
  unfold halfWidth x₀; have := Real.log_pos (by norm_num : (1 : ℝ) < 299 / 100); linarith

theorem halfWidth_le : halfWidth x₀ ≤ 11 / 20 := by
  unfold halfWidth x₀
  have he := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) < 299 / 100 / Real.exp 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h1
  have h2 : 299 / 100 / Real.exp 1 ≤ 299 / 100 / 2.7182818283 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) he.le
  linarith

theorem sqrt_two_a_le : Real.sqrt (2 * halfWidth x₀) ≤ 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have := Real.sqrt_le_sqrt (show 2 * halfWidth x₀ ≤ 4 by linarith [halfWidth_le])
  rw [h4] at this; exact this

/-! ## The factorial tails -/

theorem tailCos_le : tailCos (halfWidth x₀) T₀ J₀ ≤ 1 / 10 ^ 12 := by
  unfold tailCos T₀ J₀
  have ha := halfWidth_pos; have ha' := halfWidth_le
  have hp : (45 * halfWidth x₀) ^ (2 * 45) ≤ (45 * (11 / 20 : ℝ)) ^ (2 * 45) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hnum : (2 : ℝ) * (2 * (45 * (11 / 20 : ℝ)) ^ (2 * 45) / ((2 * 45)! : ℝ)) ≤ 1 / 10 ^ 12 := by
    norm_num [Nat.factorial]
  have hf : (0 : ℝ) < ((2 * 45)! : ℝ) := by positivity
  have hs := sqrt_two_a_le
  calc Real.sqrt (2 * halfWidth x₀) * (2 * (45 * halfWidth x₀) ^ (2 * 45) / ((2 * 45)! : ℝ))
      ≤ 2 * (2 * (45 * (11 / 20 : ℝ)) ^ (2 * 45) / ((2 * 45)! : ℝ)) := by
        apply mul_le_mul hs _ (by positivity) (by norm_num)
        exact div_le_div_of_nonneg_right (by linarith) hf.le
    _ ≤ 1 / 10 ^ 12 := hnum

theorem tailCosh_le : tailCosh (halfWidth x₀) J₀ ≤ 1 / 10 ^ 12 := by
  unfold tailCosh J₀
  have ha := halfWidth_pos; have ha' := halfWidth_le
  have hp : (halfWidth x₀ / 2) ^ (2 * 45) ≤ ((11 / 20 : ℝ) / 2) ^ (2 * 45) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hnum : (2 : ℝ) * (2 * ((11 / 20 : ℝ) / 2) ^ (2 * 45) / ((2 * 45)! : ℝ)) ≤ 1 / 10 ^ 12 := by
    norm_num [Nat.factorial]
  have hf : (0 : ℝ) < ((2 * 45)! : ℝ) := by positivity
  have hs := sqrt_two_a_le
  calc Real.sqrt (2 * halfWidth x₀) * (2 * (halfWidth x₀ / 2) ^ (2 * 45) / ((2 * 45)! : ℝ))
      ≤ 2 * (2 * ((11 / 20 : ℝ) / 2) ^ (2 * 45) / ((2 * 45)! : ℝ)) := by
        apply mul_le_mul hs _ (by positivity) (by norm_num)
        exact div_le_div_of_nonneg_right (by linarith) hf.le
    _ ≤ 1 / 10 ^ 12 := hnum

theorem coshBound_le : coshBound (halfWidth x₀) ≤ 6 := by
  unfold coshBound
  have ha := halfWidth_pos; have ha' := halfWidth_le
  have hc : Real.cosh (halfWidth x₀ / 2) ≤ 3 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (halfWidth x₀ / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(halfWidth x₀ / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have := Real.exp_one_lt_d9
    linarith
  have hs := sqrt_two_a_le
  nlinarith [Real.sqrt_nonneg (2 * halfWidth x₀), Real.cosh_pos (halfWidth x₀ / 2)]

/-! ## `mbar ≤ 907`, the far floor `> 1/4` -/

theorem combMass_x₀_le : 4 * combMass x₀ ≤ 2 := by
  have h := two_combMass_x₀
  have hs : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hl := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem mbar_le : mbar x₀ T₀ ≤ 907 := by
  unfold mbar T₀
  have h1 := Num45.archKernel_45_le
  have h2 := Num45.archKernel_zero_ge
  have h3 := combMass_x₀_le
  exact max_le (by linarith) (by linarith)

theorem mbar_nonneg : 0 ≤ mbar x₀ T₀ := by
  unfold mbar
  have h := two_combMass_x₀
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have : 0 ≤ Real.sqrt 2 * Real.log 2 := mul_nonneg (Real.sqrt_nonneg _) hl.le
  exact le_max_of_le_right (by linarith)

theorem tailCos_nonneg : 0 ≤ tailCos (halfWidth x₀) T₀ J₀ := by
  unfold tailCos T₀; have := halfWidth_pos; positivity

theorem tailCosh_nonneg : 0 ≤ tailCosh (halfWidth x₀) J₀ := by
  unfold tailCosh; have := halfWidth_pos; positivity

theorem coshBound_nonneg : 0 ≤ coshBound (halfWidth x₀) := by
  unfold coshBound; positivity

theorem farFloor_gt : 1 / 4 < farFloor x₀ T₀ := by
  unfold farFloor T₀
  have := Num45.archKernel_45_gt
  linarith [two_combMass_x₀]

/-! ## `hδ` and `hS` -/

theorem tailLoss_le : tailLoss (halfWidth x₀) x₀ T₀ J₀ ≤ 1 / 10 ^ 18 := by
  unfold tailLoss
  have hT : T₀ = 45 := rfl
  set t := tailCos (halfWidth x₀) T₀ J₀ with ht
  set m := mbar x₀ T₀ with hm
  have h1 : t ≤ 1 / 10 ^ 12 := tailCos_le
  have h0 : 0 ≤ t := tailCos_nonneg
  have h2 : m ≤ 907 := mbar_le
  have h3 : 0 ≤ m := mbar_nonneg
  have hsq : t ^ 2 ≤ 1 / 10 ^ 24 := by
    have := pow_le_pow_left₀ h0 h1 2; norm_num at this ⊢; linarith
  have hprod : T₀ * t ^ 2 * m ≤ 45 * (1 / 10 ^ 24) * 907 := by
    rw [hT]
    have := mul_le_mul hsq h2 h3 (by norm_num)
    nlinarith [sq_nonneg t]
  have hpi := Real.pi_gt_three
  rw [div_le_iff₀ Real.pi_pos]
  have : (45 : ℝ) * (1 / 10 ^ 24) * 907 ≤ 1 / 10 ^ 18 * 3 := by norm_num
  nlinarith

theorem hδ : tailLoss (halfWidth x₀) x₀ T₀ J₀ ≤ farFloor x₀ T₀ := by
  have h1 := tailLoss_le; have h2 := farFloor_gt
  have : (1 : ℝ) / 10 ^ 18 ≤ 1 / 4 := by norm_num
  linarith

theorem crossConst_le : crossConst (halfWidth x₀) x₀ T₀ J₀ ≤ 1 / 10 ^ 7 := by
  unfold crossConst
  have hT : T₀ = 45 := rfl
  set t := tailCos (halfWidth x₀) T₀ J₀
  set h := tailCosh (halfWidth x₀) J₀
  set b := coshBound (halfWidth x₀)
  set m := mbar x₀ T₀
  set r := Real.sqrt (2 * halfWidth x₀)
  have ht : t ≤ 1 / 10 ^ 12 := tailCos_le
  have hh : h ≤ 1 / 10 ^ 12 := tailCosh_le
  have hb : b ≤ 6 := coshBound_le
  have hm : m ≤ 907 := mbar_le
  have hr : r ≤ 2 := sqrt_two_a_le
  have h0t : 0 ≤ t := tailCos_nonneg
  have h0h : 0 ≤ h := tailCosh_nonneg
  have h0b : 0 ≤ b := coshBound_nonneg
  have h0m : 0 ≤ m := mbar_nonneg
  have h0r : 0 ≤ r := Real.sqrt_nonneg _
  have e1 : 2 * b * h ≤ 12 / 10 ^ 12 := by
    have := mul_le_mul hb hh h0h (by norm_num); nlinarith
  have e2 : T₀ * r * t * m ≤ 90 * 907 / 10 ^ 12 := by
    rw [hT]
    have a1 : r * t ≤ 2 * (1 / 10 ^ 12) := mul_le_mul hr ht h0t (by norm_num)
    have a2 : r * t * m ≤ 2 * (1 / 10 ^ 12) * 907 :=
      mul_le_mul a1 hm h0m (by norm_num)
    nlinarith [mul_nonneg h0r h0t]
  have hpi := Real.pi_gt_three
  have e3 : T₀ * r * t * m / Real.pi ≤ 90 * 907 / 10 ^ 12 := by
    have hT0 : (0 : ℝ) ≤ T₀ := by unfold T₀; norm_num
    have h00 : 0 ≤ T₀ * r * t * m := mul_nonneg (mul_nonneg (mul_nonneg hT0 h0r) h0t) h0m
    rw [div_le_iff₀ Real.pi_pos]; nlinarith
  have : (12 : ℝ) / 10 ^ 12 + 90 * 907 / 10 ^ 12 ≤ 1 / 10 ^ 7 := by norm_num
  linarith

theorem crossConst_nonneg : 0 ≤ crossConst (halfWidth x₀) x₀ T₀ J₀ := by
  unfold crossConst
  have hT : T₀ = 45 := rfl
  have hT0 : (0 : ℝ) ≤ T₀ := by unfold T₀; norm_num
  have h1 : 0 ≤ 2 * coshBound (halfWidth x₀) * tailCosh (halfWidth x₀) J₀ :=
    mul_nonneg (mul_nonneg (by norm_num) coshBound_nonneg) tailCosh_nonneg
  have h2 : 0 ≤ T₀ * Real.sqrt (2 * halfWidth x₀) * tailCos (halfWidth x₀) T₀ J₀ * mbar x₀ T₀ / Real.pi :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hT0 (Real.sqrt_nonneg _)) tailCos_nonneg)
      mbar_nonneg) Real.pi_pos.le
  linarith

theorem hS : crossConst (halfWidth x₀) x₀ T₀ J₀ ^ 2
    ≤ lam * (farFloor x₀ T₀ - tailLoss (halfWidth x₀) x₀ T₀ J₀) := by
  set c := crossConst (halfWidth x₀) x₀ T₀ J₀
  set d := tailLoss (halfWidth x₀) x₀ T₀ J₀
  set f := farFloor x₀ T₀
  have h1 : c ≤ 1 / 10 ^ 7 := crossConst_le
  have h0 : 0 ≤ c := crossConst_nonneg
  have h2 : d ≤ 1 / 10 ^ 18 := tailLoss_le
  have h3 : 1 / 4 < f := farFloor_gt
  have hsq : c ^ 2 ≤ 1 / 10 ^ 14 := by
    have := pow_le_pow_left₀ h0 h1 2; norm_num at this ⊢; linarith
  have hgap : (1 : ℝ) / 5 ≤ f - d := by
    have : (1 : ℝ) / 10 ^ 18 ≤ 1 / 20 := by norm_num
    linarith
  have hlam : lam = 2437 / 10 ^ 11 := rfl
  have : (1 : ℝ) / 10 ^ 14 ≤ 2437 / 10 ^ 11 * (1 / 5) := by norm_num
  rw [hlam]
  nlinarith

end Band
