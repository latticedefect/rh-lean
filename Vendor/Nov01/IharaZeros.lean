-- VENDORED from intake/raw/plans_2026-11-01/hasse/IharaZeros.lean@8cebe31 (whole file; namespace ClassicalRH.Ihara): the module laid out at Gate A as Plans.Nov01.IharaZeros, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23. Do not edit; regenerate.
import Mathlib
import Vendor.Nov01.RamanujanBound

/-!
# Ihara Zeros on the Critical Circle

From the Ramanujan bound (ihara_discriminant_nonpos_vendored), the Ihara
quadratic q·u² - λ·u + 1 = 0 has non-positive discriminant for
every cuspidal eigenvalue. By Vieta's formulas, the product of
roots = 1/q, and complex conjugate roots give |u|² = 1/q,
hence |u| = 1/√q. Under u = q^{-s}, this is Re(s) = 1/2.

This is Step 4 of the classical RH proof chain.
-/

namespace RH.Thesis.Ihara

open Real Complex

/-- The Ihara substitution: |u| = 1/√q ↔ Re(s) = 1/2 under u = q^{-s}.
    Specifically: |q^{-s}| = q^{-Re(s)} = q^{-1/2} iff Re(s) = 1/2. -/
theorem ihara_substitution_vendored (q : ℝ) (hq : 1 < q) (s : ℝ) :
    q ^ (-s) = q ^ (-(1/2 : ℝ)) ↔ s = 1/2 := by
  rw [Real.rpow_right_inj (by linarith) (by linarith), neg_inj]

/-- Vieta: for the quadratic q·u² - λ·u + 1, the product of roots = 1/q.
    When discriminant ≤ 0, roots are conjugate, so |u|² = 1/q. -/
theorem vieta_product_of_roots_vendored (q : ℝ) (hq : 0 < q) (lam : ℝ)
    (_h_disc : lam ^ 2 - 4 * q ≤ 0) :
    ∀ u₁ u₂ : ℂ, (q * u₁ ^ 2 - lam * u₁ + 1 = 0) →
    (q * u₂ ^ 2 - lam * u₂ + 1 = 0) → u₁ ≠ u₂ →
    u₁ * u₂ = 1 / q := by
  intro u₁ u₂ h₁ h₂ hne
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  -- Key algebraic identity: u₂·(root eq for u₁) - u₁·(root eq for u₂)
  -- factors as (u₁ - u₂)·(q·u₁·u₂ - 1) = 0
  have key : (u₁ - u₂) * (↑q * u₁ * u₂ - 1) = 0 := by
    linear_combination u₂ * h₁ - u₁ * h₂
  -- Since u₁ ≠ u₂, the second factor must vanish: q·u₁·u₂ = 1
  have hmul : ↑q * u₁ * u₂ - 1 = 0 :=
    (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr hne)
  field_simp [hq']
  linear_combination hmul

/-- Critical circle: cuspidal Ihara zeros satisfy |u| = 1/√q.
    From Vieta (product = 1/q) + conjugate roots (disc ≤ 0). -/
theorem cuspidal_on_critical_circle_vendored (q : ℝ) (hq : 0 < q) (lam : ℝ)
    (h_disc : lam ^ 2 - 4 * q ≤ 0) :
    ∀ u : ℂ, (q * u ^ 2 - lam * u + 1 = 0) →
    ‖u‖ = 1 / Real.sqrt q := by
  intro u hu
  set a := u.re; set b := u.im
  -- Extract real and imaginary parts of the equation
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
  -- Key fact: q * normSq u = 1, by case split on imaginary part
  have hkey : q * (a * a + b * b) = 1 := by
    rcases mul_eq_zero.mp him with hb | hab
    · -- b = 0: u is real, discriminant forces 2qa = lam
      simp only [hb, mul_zero, add_zero] at hre ⊢
      have hlam : lam = 2 * q * a := by
        nlinarith [sq_nonneg (2 * q * a - lam)]
      rw [hlam] at hre; nlinarith
    · -- 2qa = lam: direct substitution gives q*(a²+b²) = 1
      have hlam : lam = 2 * q * a := by linarith
      rw [hlam] at hre; nlinarith
  -- Convert normSq u = 1/q to ‖u‖ = 1/√q
  have hns : Complex.normSq u = 1 / q := by
    have h1 : Complex.normSq u = a * a + b * b := Complex.normSq_apply u
    rw [h1]; field_simp; linarith
  rw [Complex.norm_def, hns, one_div, Real.sqrt_inv, one_div]

/-- **Step 4 (per-level nonvanishing).** The cuspidal Ihara factor
    `q·u² − λu + 1` is nonvanishing strictly inside the critical circle.
    Under the Ramanujan/discriminant condition `λ² − 4q ≤ 0` every root lies
    exactly on `‖u‖ = 1/√q` (`cuspidal_on_critical_circle_vendored`), so the factor
    cannot vanish for `‖u‖ < 1/√q`. Under the Ihara substitution `u = q^{-s}`
    this is the nonvanishing of the per-level Ihara determinant for
    `Re(s) > 1/2`. This is the proved antecedent consumed by the Euler-limit
    transfer (`RH.Thesis.Axioms.euler_limit_transfer`). -/
theorem cuspidal_nonvanishing_inside_vendored (q : ℝ) (hq : 0 < q) (lam : ℝ)
    (h_disc : lam ^ 2 - 4 * q ≤ 0) (u : ℂ) (hu : ‖u‖ < 1 / Real.sqrt q) :
    q * u ^ 2 - lam * u + 1 ≠ 0 := by
  intro h
  have hcirc : ‖u‖ = 1 / Real.sqrt q :=
    cuspidal_on_critical_circle_vendored q hq lam h_disc u h
  rw [hcirc] at hu
  exact lt_irrefl _ hu

end RH.Thesis.Ihara
