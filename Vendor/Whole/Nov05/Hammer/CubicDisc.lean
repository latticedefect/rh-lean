-- MOVED from intake/raw/plans_2026-11-05/hammer/CubicDisc.lean@b75b7a677 (whole file, raw).
import Mathlib.Analysis.Complex.Basic

-- Intake (not built), 2026-11-05: scratch file work_hammer/CubicDisc.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.CubicDisc; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.CubicDisc

/-! # A real cubic with nonnegative discriminant has only real roots (the d = 3 rung's algebra) -/

/-- `disc(aX³+bX²+cX+d) ≥ 0` and `a ≠ 0` force every complex root to be real. -/
theorem cubic_root_real_of_disc_nonneg {a b c d : ℝ} (ha : a ≠ 0)
    (hdisc : 0 ≤ 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2)
    {z : ℂ} (hz : (a : ℂ) * z ^ 3 + b * z ^ 2 + c * z + d = 0) : z.im = 0 := by
  by_contra hv
  set u := z.re
  set v := z.im
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.add_im, Complex.zero_re, Complex.zero_im] at hre him
  -- the third root r, from Vieta: b = −a(r + 2u)
  set r := -b / a - 2 * u with hr
  have hb : b = -a * (r + 2 * u) := by rw [hr]; field_simp; ring
  -- the imaginary equation fixes c, the real one fixes d
  have hc : c = a * (u ^ 2 + v ^ 2 + 2 * u * r) := by
    have h1 : v * (a * (3 * u ^ 2 - v ^ 2) + 2 * b * u + c) = 0 := by nlinarith [him]
    have h2 : a * (3 * u ^ 2 - v ^ 2) + 2 * b * u + c = 0 := (mul_eq_zero.mp h1).resolve_left hv
    rw [hb] at h2; nlinarith [h2]
  have hd : d = -a * r * (u ^ 2 + v ^ 2) := by
    rw [hb, hc] at hre; nlinarith [hre]
  have key : 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2
      = -4 * a ^ 4 * v ^ 2 * ((u - r) ^ 2 + v ^ 2) ^ 2 := by
    rw [hb, hc, hd]; ring
  rw [key] at hdisc
  have hv2 : 0 < v ^ 2 := by positivity
  have ha4 : 0 < a ^ 4 := by positivity
  have hq : 0 < ((u - r) ^ 2 + v ^ 2) ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos ha4 hv2) hq]

end RH.Plans.Hammer.CubicDisc
