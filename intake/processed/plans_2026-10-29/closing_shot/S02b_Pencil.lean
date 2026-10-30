import Mathlib
import Definitions.Def_RH_PhotonRenorm_HeckePoly

open Real

namespace RH.Shot

lemma cpow_re_im (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ((q : ℂ) ^ s).re = q ^ s.re * Real.cos (s.im * Real.log q) ∧
    ((q : ℂ) ^ s).im = q ^ s.re * Real.sin (s.im * Real.log q) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq', ← Complex.ofReal_log hq.le]
  have hre : ((Real.log q : ℂ) * s).re = Real.log q * s.re := by simp
  have him : ((Real.log q : ℂ) * s).im = Real.log q * s.im := by simp
  rw [Complex.exp_re, Complex.exp_im, hre, him, rpow_def_of_pos hq]
  constructor <;> ring_nf

theorem re_eq_half_of_real_of_lt (q : ℝ) (hq : 1 < q) (s : ℂ)
    (hreal : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0)
    (hlt : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ < 2 * √q) : s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have him : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im
      = (q ^ s.re - q ^ (1 - s.re)) * Real.sin (s.im * Real.log q) := by
    rw [Complex.add_im, (cpow_re_im q hq0 s).2, (cpow_re_im q hq0 (1 - s)).2]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    rw [show (0 - s.im) * Real.log q = -(s.im * Real.log q) by ring, Real.sin_neg]; ring
  have himz := hreal
  rw [him, mul_eq_zero, sub_eq_zero] at hreal
  rcases hreal with h | h
  · have := (Real.rpow_right_inj hq0 (ne_of_gt hq)).1 h; linarith
  · exfalso
    have hre : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re
        = (q ^ s.re + q ^ (1 - s.re)) * Real.cos (s.im * Real.log q) := by
      rw [Complex.add_re, (cpow_re_im q hq0 s).1, (cpow_re_im q hq0 (1 - s)).1]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      rw [show (0 - s.im) * Real.log q = -(s.im * Real.log q) by ring, Real.cos_neg]; ring
    have hnorm : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ = |((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re| := by
      rw [← Complex.abs_re_eq_norm.mpr himz]
    have hge : 2 * √q ≤ q ^ s.re + q ^ (1 - s.re) := by
      set a := q ^ s.re
      set b := q ^ (1 - s.re)
      have h1 : 0 < a := rpow_pos_of_pos hq0 _
      have h2 : 0 < b := rpow_pos_of_pos hq0 _
      have hprod : a * b = q := by simp only [a, b]; rw [← rpow_add hq0]; simp
      have hsq : √a * √b = √q := by rw [← sqrt_mul h1.le, hprod]
      have := sq_sqrt h1.le; have := sq_sqrt h2.le
      nlinarith [sq_nonneg (√a - √b), hsq]
    have hpos : 0 < q ^ s.re + q ^ (1 - s.re) := by positivity
    have hc : |Real.cos (s.im * Real.log q)| = 1 := by
      have h' := Real.sin_sq_add_cos_sq (s.im * Real.log q); rw [h] at h'
      have := sq_abs (Real.cos (s.im * Real.log q)); nlinarith [abs_nonneg (Real.cos (s.im * Real.log q))]
    rw [hnorm, hre, abs_mul, abs_of_pos hpos, hc, mul_one] at hlt
    linarith

theorem heckePoly_eq_zero_iff (a : ℝ) (p : ℕ) (hp : 0 < p) (s : ℂ) :
    RH.PhotonRenorm.heckePoly a p s = 0 ↔ (p : ℂ) ^ s + (p : ℂ) ^ (1 - s) = a := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hps : (p : ℂ) ^ s ≠ 0 := by simp [hp']
  have hinv : (p : ℂ) ^ (-s) = ((p : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have h1s : (p : ℂ) ^ (1 - s) = (p : ℂ) * ((p : ℂ) ^ s)⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hp', Complex.cpow_one, Complex.cpow_neg]
  unfold RH.PhotonRenorm.heckePoly
  rw [hinv, h1s]
  constructor
  · intro h
    have := congrArg (· * (p : ℂ) ^ s) h
    simp only [zero_mul] at this
    field_simp at this ⊢
    linear_combination this
  · intro h
    rw [← h]
    field_simp
    ring

theorem heckePoly_zero_re_eq_half (a : ℝ) (p : ℕ) (hp : 1 < p) (ha : a ^ 2 < 4 * p) (s : ℂ)
    (h : RH.PhotonRenorm.heckePoly a p s = 0) : s.re = 1 / 2 := by
  have hp0 : 0 < p := by omega
  have hlam := (heckePoly_eq_zero_iff a p hp0 s).1 h
  have hq : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcast : ((p : ℝ) : ℂ) = (p : ℂ) := by push_cast; rfl
  apply re_eq_half_of_real_of_lt (p : ℝ) hq s
  · rw [hcast, hlam]; simp
  · rw [hcast, hlam, Complex.norm_real, Real.norm_eq_abs]
    have : |a| < √(4 * p) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) ha
    rwa [Real.sqrt_mul (by norm_num), show √(4:ℝ) = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at this

theorem photon_outside_band (p : ℕ) : 4 * (p : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by
  nlinarith [sq_nonneg ((p:ℝ) - 1)]

end RH.Shot

#print axioms RH.Shot.heckePoly_eq_zero_iff
#print axioms RH.Shot.heckePoly_zero_re_eq_half
#print axioms RH.Shot.photon_outside_band
