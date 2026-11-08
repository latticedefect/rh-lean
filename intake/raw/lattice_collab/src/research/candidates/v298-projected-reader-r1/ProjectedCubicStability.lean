import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The elementary cubic stability step in the V298 projected-reader package.

This source formalizes the universal algebraic implication proposed in
V297/STABILITY_PROPOSAL.md. The coefficient inequalities remain explicit
hypotheses here; this module supplies no certificate or analytic bridge.
-/

namespace DesertTargetAudit.V298

/-- A real cubic with positive coefficients and positive cubic stability
determinant has no zero in the closed right half-plane. -/
theorem cubic_ne_zero_of_re_nonneg
    {a0 a1 a2 a3 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hstable : a3 * a0 < a2 * a1)
    {z : ℂ} (hz : 0 ≤ z.re) :
    (a3 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a1 : ℂ) * z +
      (a0 : ℂ) ≠ 0 := by
  intro hzero
  have hre :
      a3 * (z.re ^ 3 - 3 * z.re * z.im ^ 2) +
        a2 * (z.re ^ 2 - z.im ^ 2) + a1 * z.re + a0 = 0 := by
    calc
      a3 * (z.re ^ 3 - 3 * z.re * z.im ^ 2) +
          a2 * (z.re ^ 2 - z.im ^ 2) + a1 * z.re + a0 =
          ((a3 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a1 : ℂ) * z +
            (a0 : ℂ)).re := by
        simp only [pow_succ, pow_zero, Complex.add_re, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im]; ring
      _ = 0 := by rw [hzero, Complex.zero_re]
  by_cases himzero : z.im = 0
  · have h3 : 0 ≤ a3 * z.re ^ 3 :=
      mul_nonneg ha3.le (pow_nonneg hz 3)
    have h2 : 0 ≤ a2 * z.re ^ 2 :=
      mul_nonneg ha2.le (sq_nonneg z.re)
    have h1 : 0 ≤ a1 * z.re := mul_nonneg ha1.le hz
    have hpositive :
        0 < a3 * z.re ^ 3 + a2 * z.re ^ 2 + a1 * z.re + a0 :=
      add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg h3 h2) h1) ha0
    exact (ne_of_gt hpositive) (by simpa only [himzero, zero_pow (by decide :
      (2 : ℕ) ≠ 0), mul_zero, sub_zero] using hre)
  · have him :
        z.im * (a3 * (3 * z.re ^ 2 - z.im ^ 2) +
          2 * a2 * z.re + a1) = 0 := by
      calc
        z.im * (a3 * (3 * z.re ^ 2 - z.im ^ 2) +
            2 * a2 * z.re + a1) =
            ((a3 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a1 : ℂ) * z +
              (a0 : ℂ)).im := by
          simp only [pow_succ, pow_zero, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.one_re, Complex.one_im]; ring
        _ = 0 := by rw [hzero, Complex.zero_im]
    have hquot :
        a3 * (3 * z.re ^ 2 - z.im ^ 2) + 2 * a2 * z.re + a1 = 0 :=
      (mul_eq_zero.mp him).resolve_left himzero
    have hid :
        8 * a3 ^ 2 * z.re ^ 3 + 8 * a3 * a2 * z.re ^ 2 +
          2 * (a3 * a1 + a2 ^ 2) * z.re + (a2 * a1 - a3 * a0) = 0 := by
      calc
        8 * a3 ^ 2 * z.re ^ 3 + 8 * a3 * a2 * z.re ^ 2 +
            2 * (a3 * a1 + a2 ^ 2) * z.re + (a2 * a1 - a3 * a0) =
            (3 * a3 * z.re + a2) *
                (a3 * (3 * z.re ^ 2 - z.im ^ 2) + 2 * a2 * z.re + a1) -
              a3 * (a3 * (z.re ^ 3 - 3 * z.re * z.im ^ 2) +
                a2 * (z.re ^ 2 - z.im ^ 2) + a1 * z.re + a0) := by ring
        _ = 0 := by rw [hquot, hre]; ring
    have h3 : 0 ≤ 8 * a3 ^ 2 * z.re ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg a3)) (pow_nonneg hz 3)
    have h2 : 0 ≤ 8 * a3 * a2 * z.re ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha3.le) ha2.le)
        (sq_nonneg z.re)
    have h1 : 0 ≤ 2 * (a3 * a1 + a2 ^ 2) * z.re :=
      mul_nonneg (mul_nonneg (by norm_num)
        (add_nonneg (mul_nonneg ha3.le ha1.le) (sq_nonneg a2))) hz
    have hpositive :
        0 < 8 * a3 ^ 2 * z.re ^ 3 + 8 * a3 * a2 * z.re ^ 2 +
          2 * (a3 * a1 + a2 ^ 2) * z.re + (a2 * a1 - a3 * a0) :=
      add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg h3 h2) h1)
        (sub_pos.mpr hstable)
    exact (ne_of_gt hpositive) hid

/-- Every zero of a cubic satisfying the explicit stability inequalities
lies in the open left half-plane. -/
theorem cubic_root_re_neg
    {a0 a1 a2 a3 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hstable : a3 * a0 < a2 * a1)
    {z : ℂ}
    (hzero : (a3 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a1 : ℂ) * z +
      (a0 : ℂ) = 0) : z.re < 0 := by
  apply lt_of_not_ge
  intro hz
  exact cubic_ne_zero_of_re_nonneg ha0 ha1 ha2 ha3 hstable hz hzero

end DesertTargetAudit.V298
