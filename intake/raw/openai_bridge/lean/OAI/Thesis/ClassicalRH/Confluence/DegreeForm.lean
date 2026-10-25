import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Norm
import OAI.Thesis.ClassicalRH.PerLevel

/-!
# The degree form and its PSD boundary = the critical circle

Work order C2 (`CARVE_NEW_PROOF.md`), formalizing `proof.md`'s "The critical circle ≡ the
PSD boundary of the degree form" identification (Theorem 3.1, script 68,
`_out/68_brandt_theta_degree_form.json`): the Ihara local-factor numerator
`deg(m − n·φ_Frob) = m² − amn + qn²` is an exact resultant/Vieta identity, its
positive-semidefiniteness on `ℝ²` is equivalent to the Ramanujan discriminant bound
`a² ≤ 4q`, which is (via `PerLevel`) equivalent to every root of `qu² − au + 1`
lying on the critical circle `‖u‖ = 1/√q`.

## Contents

* `degree_form_eval` — the field-theoretic ("resultant") identity:
  `n² · ((m/n)² − a·(m/n) + q) = m² − amn + qn²` for `n ≠ 0`.
* `degree_form_vieta` — the same content with no division at all, as the honest
  Vieta form: `(m − n·x₁)(m − n·x₂) = m² − amn + qn²` whenever `x₁ + x₂ = a` and
  `x₁ x₂ = q` — this is `Res_T(T² − aT + q, m − nT)` with no resultant machinery.
* `degree_form_psd_iff` — the binary quadratic form `(m, n) ↦ m² − amn + qn²`
  (with `q > 0`) is PSD on `ℝ²` iff `a² ≤ 4q` (the Ramanujan/Hasse bound).
* `psd_iff_roots_on_circle` — composing with `PerLevel`: for `q > 0`,
  `a² ≤ 4q ↔` every root `u` of `qu² − au + 1 = 0` has `‖u‖ = 1/√q`. The
  forward direction is `PerLevel.cuspidal_on_critical_circle`; the converse
  (the new content here) exhibits the two real roots explicitly via Mathlib's
  `quadratic_eq_zero_iff` and shows they cannot both sit on the critical circle
  unless `a² ≤ 4q` after all.
-/

namespace ClassicalRH.Confluence

open Real Complex

/-- The degree-form identity in field form (the "resultant" content, no
resultant machinery): clearing the denominator `n` recovers
`m² − amn + qn²` from the evaluation of `T² − aT + q` at `T = m/n`. -/
theorem degree_form_eval (a q m n : ℝ) (hn : n ≠ 0) :
    n ^ 2 * ((m / n) ^ 2 - a * (m / n) + q) = m ^ 2 - a * m * n + q * n ^ 2 := by
  field_simp

/-- The Vieta form of the same identity, with no division at all: if `x₁, x₂`
are the two roots of `T² − aT + q` (i.e. `x₁ + x₂ = a`, `x₁ x₂ = q`), then
`m² − amn + qn²` factors exactly as `(m − n x₁)(m − n x₂)` — the honest
resultant `Res_T(T² − aT + q, m − nT)`. -/
theorem degree_form_vieta (a q x1 x2 m n : ℝ) (hsum : x1 + x2 = a) (hprod : x1 * x2 = q) :
    (m - n * x1) * (m - n * x2) = m ^ 2 - a * m * n + q * n ^ 2 := by
  rw [← hsum, ← hprod]; ring

/-- The binary quadratic form `(m, n) ↦ m² − amn + qn²` (with `q > 0`) is
positive semidefinite on all of `ℝ²` iff `a² ≤ 4q` — the Ramanujan/Hasse
discriminant bound recovered as exactly the PSD boundary of the degree form. -/
theorem degree_form_psd_iff (a q : ℝ) (_hq : 0 < q) :
    (∀ m n : ℝ, 0 ≤ m ^ 2 - a * m * n + q * n ^ 2) ↔ a ^ 2 ≤ 4 * q := by
  constructor
  · intro h
    have h2 := h a 2
    nlinarith [h2]
  · intro h m n
    nlinarith [sq_nonneg (2 * m - a * n), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg n)]

/-- Composing with `PerLevel`: for `q > 0`, the Ramanujan/Hasse bound
`a² ≤ 4q` (equivalently, by `degree_form_psd_iff`, the PSD-ness of the degree
form) holds iff every root `u : ℂ` of `qu² − au + 1 = 0` lies on the critical
circle `‖u‖ = 1/√q`. -/
theorem psd_iff_roots_on_circle (a q : ℝ) (hq : 0 < q) :
    a ^ 2 ≤ 4 * q ↔ ∀ u : ℂ, q * u ^ 2 - a * u + 1 = 0 → ‖u‖ = 1 / Real.sqrt q := by
  constructor
  · intro h u hu
    exact ClassicalRH.PerLevel.cuspidal_on_critical_circle q hq a (by linarith) u hu
  · intro hall
    by_contra hcon
    push_neg at hcon
    -- hcon : 4 * q < a ^ 2
    have hqne : q ≠ 0 := hq.ne'
    have hd : (0 : ℝ) < a ^ 2 - 4 * q := by linarith
    set s : ℝ := Real.sqrt (a ^ 2 - 4 * q) with hs_def
    have hss : s * s = a ^ 2 - 4 * q := Real.mul_self_sqrt hd.le
    have hspos : 0 < s := Real.sqrt_pos.mpr hd
    have hdiscrim : discrim q (-a) 1 = s * s := by
      rw [hss]; unfold discrim; ring
    set x1 : ℝ := (-(-a) + s) / (2 * q) with hx1_def
    set x2 : ℝ := (-(-a) - s) / (2 * q) with hx2_def
    have hEq1 : q * (x1 * x1) + (-a) * x1 + 1 = 0 :=
      (quadratic_eq_zero_iff hqne hdiscrim x1).mpr (Or.inl rfl)
    have hEq2 : q * (x2 * x2) + (-a) * x2 + 1 = 0 :=
      (quadratic_eq_zero_iff hqne hdiscrim x2).mpr (Or.inr rfl)
    have hEq1' : q * x1 ^ 2 - a * x1 + 1 = 0 := by linear_combination hEq1
    have hEq2' : q * x2 ^ 2 - a * x2 + 1 = 0 := by linear_combination hEq2
    have hEqC1 : q * (x1 : ℂ) ^ 2 - a * (x1 : ℂ) + 1 = 0 := by exact_mod_cast hEq1'
    have hEqC2 : q * (x2 : ℂ) ^ 2 - a * (x2 : ℂ) + 1 = 0 := by exact_mod_cast hEq2'
    have hn1 : ‖(x1 : ℂ)‖ = 1 / Real.sqrt q := hall (x1 : ℂ) hEqC1
    have hn2 : ‖(x2 : ℂ)‖ = 1 / Real.sqrt q := hall (x2 : ℂ) hEqC2
    have habs1 : |x1| = 1 / Real.sqrt q := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]; exact hn1
    have habs2 : |x2| = 1 / Real.sqrt q := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]; exact hn2
    have habseq : |x1| = |x2| := by rw [habs1, habs2]
    rcases abs_eq_abs.mp habseq with heq | heq
    · -- x1 = x2 forces s = 0, contradicting hspos
      have hdiff : x1 - x2 = s / q := by rw [hx1_def, hx2_def]; field_simp; ring
      have hz : (0 : ℝ) = s / q := by rw [← hdiff, heq]; ring
      have : s = 0 := by
        field_simp at hz
        linarith [hz]
      linarith [hspos, this]
    · -- x1 = -x2 forces a = 0, contradicting hd (since then a² − 4q = −4q < 0)
      have hsum0 : x1 + x2 = 0 := by rw [heq]; ring
      have hsuma : x1 + x2 = a / q := by rw [hx1_def, hx2_def]; field_simp; ring
      rw [hsum0] at hsuma
      have ha0 : a = 0 := by
        field_simp at hsuma
        linarith [hsuma]
      rw [ha0] at hd
      nlinarith [hd, hq]

end ClassicalRH.Confluence
