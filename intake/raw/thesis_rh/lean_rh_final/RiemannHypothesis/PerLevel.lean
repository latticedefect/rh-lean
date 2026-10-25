import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# Per-level Ihara nonvanishing

Provenance: `lean_rh_v428/ClassicalRH/PerLevel.lean`, ported byte-identical
2026-07-04 (namespace map only) to close `DegreeForm`'s forward direction.

The per-level chain: Ramanujan bound → discriminant ≤ 0 → roots on critical circle
→ nonvanishing inside the circle.

Uses Mathlib's Vieta (`roots_quadratic_eq_pair_iff_of_ne_zero'`),
discriminant (`discrim`), and complex polynomial tools.
-/

namespace RiemannHypothesis.PerLevel

open Real Complex Polynomial

theorem ihara_discriminant_nonpos (q : ℝ) (hq : 0 ≤ q) (lam : ℝ)
    (h : |lam| ≤ 2 * sqrt q) :
    lam ^ 2 - 4 * q ≤ 0 := by
  have : lam ^ 2 ≤ (2 * sqrt q) ^ 2 := by
    calc lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
    _ ≤ (2 * sqrt q) ^ 2 := sq_le_sq' (by nlinarith [abs_nonneg lam]) h
  linarith [Real.sq_sqrt hq]

theorem cuspidal_on_critical_circle (q : ℝ) (hq : 0 < q) (lam : ℝ)
    (h_disc : lam ^ 2 - 4 * q ≤ 0) :
    ∀ u : ℂ, (q * u ^ 2 - lam * u + 1 = 0) →
    ‖u‖ = 1 / Real.sqrt q := by
  intro u hu
  set a := u.re; set b := u.im
  have hre : q * (a * a - b * b) - lam * a + 1 = 0 := by
    have := congr_arg Complex.re hu
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, zero_mul, sub_zero] at this
    linarith
  have him : b * (2 * q * a - lam) = 0 := by
    have := congr_arg Complex.im hu
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_im,
      Complex.add_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at this
    nlinarith
  have hkey : q * (a * a + b * b) = 1 := by
    rcases mul_eq_zero.mp him with hb | hab
    · simp only [hb, mul_zero, add_zero] at hre ⊢
      have hlam : lam = 2 * q * a := by
        nlinarith [sq_nonneg (2 * q * a - lam)]
      rw [hlam] at hre; nlinarith
    · have hlam : lam = 2 * q * a := by linarith
      rw [hlam] at hre; nlinarith
  have hns : Complex.normSq u = 1 / q := by
    have h1 : Complex.normSq u = a * a + b * b := Complex.normSq_apply u
    rw [h1]; field_simp; linarith
  rw [Complex.norm_def, hns, one_div, Real.sqrt_inv, one_div]

theorem cuspidal_nonvanishing_inside (q : ℝ) (hq : 0 < q) (lam : ℝ)
    (h_disc : lam ^ 2 - 4 * q ≤ 0) (u : ℂ) (hu : ‖u‖ < 1 / Real.sqrt q) :
    q * u ^ 2 - lam * u + 1 ≠ 0 := by
  intro h
  have hcirc : ‖u‖ = 1 / Real.sqrt q :=
    cuspidal_on_critical_circle q hq lam h_disc u h
  rw [hcirc] at hu
  exact lt_irrefl _ hu

end RiemannHypothesis.PerLevel

namespace RiemannHypothesis

open RiemannHypothesis.PerLevel

/-- The per-level nonvanishing is proved (axiom-free). -/
theorem perLevelNonvanishing :
    ∀ (q : ℝ), 0 < q → ∀ (a : ℝ), a ^ 2 - 4 * q ≤ 0 →
      ∀ u : ℂ, ‖u‖ < 1 / Real.sqrt q → q * u ^ 2 - a * u + 1 ≠ 0 :=
  fun q hq a h_disc u hu => cuspidal_nonvanishing_inside q hq a h_disc u hu

end RiemannHypothesis
