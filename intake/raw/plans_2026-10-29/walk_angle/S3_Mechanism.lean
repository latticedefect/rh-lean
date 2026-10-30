open Real
namespace RH.WalkAngle

lemma cpow_re_im (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ((q : ℂ) ^ s).re = q ^ s.re * Real.cos (s.im * Real.log q) ∧
    ((q : ℂ) ^ s).im = q ^ s.re * Real.sin (s.im * Real.log q) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq', ← Complex.ofReal_log hq.le]
  have hre : ((Real.log q : ℂ) * s).re = Real.log q * s.re := by simp
  have him : ((Real.log q : ℂ) * s).im = Real.log q * s.im := by simp
  rw [Complex.exp_re, Complex.exp_im, hre, him, rpow_def_of_pos hq]
  constructor <;> ring_nf

theorem tree_im (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im
      = (q ^ s.re - q ^ (1 - s.re)) * Real.sin (s.im * Real.log q) := by
  rw [Complex.add_im, (cpow_re_im q hq s).2, (cpow_re_im q hq (1 - s)).2]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  rw [show (0 - s.im) * Real.log q = -(s.im * Real.log q) by ring, Real.sin_neg]
  ring

theorem tree_real_iff (q : ℝ) (hq : 1 < q) (s : ℂ) :
    ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0 ↔ s.re = 1 / 2 ∨ Real.sin (s.im * Real.log q) = 0 := by
  have hq0 : 0 < q := by linarith
  rw [tree_im q hq0, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · left; have := (Real.rpow_right_inj hq0 (ne_of_gt hq)).1 h; linarith
    · right; exact h
  · rintro (h | h)
    · left; rw [h]; norm_num
    · right; exact h

theorem re_eq_half_of_real_of_lt (q : ℝ) (hq : 1 < q) (s : ℂ)
    (hreal : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0)
    (hlt : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ < 2 * √q) : s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  rcases (tree_real_iff q hq s).1 hreal with h | h
  · exact h
  · exfalso
    have hc : Real.cos (s.im * Real.log q) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (s.im * Real.log q); rw [h] at this; linarith
    have hre : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re
        = (q ^ s.re + q ^ (1 - s.re)) * Real.cos (s.im * Real.log q) := by
      rw [Complex.add_re, (cpow_re_im q hq0 s).1, (cpow_re_im q hq0 (1 - s)).1]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      rw [show (0 - s.im) * Real.log q = -(s.im * Real.log q) by ring, Real.cos_neg]
      ring
    have hnorm : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ = |((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re| := by
      rw [← Complex.abs_re_eq_norm.mpr hreal]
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
    have habs : |((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re| = q ^ s.re + q ^ (1 - s.re) := by
      rw [hre, abs_mul, abs_of_pos hpos]
      have : |Real.cos (s.im * Real.log q)| = 1 := by
        have := sq_abs (Real.cos (s.im * Real.log q)); nlinarith [abs_nonneg (Real.cos (s.im * Real.log q))]
      rw [this, mul_one]
    rw [hnorm, habs] at hlt
    linarith

end RH.WalkAngle
