import RHClose.BudgetKernel
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Differential identity for the budget reduction

The polynomial reduction gives a derivative of the actual real kernel. Full-line
integration by parts then gives the cosine/sine transform identity, with explicit
integrability hypotheses. No initial zero strip or real-rooted conclusion is assumed.

Corpus foundations: SpherePacking's integration corpus was searched together with
Mathlib, ClassicalRH, RiemannHypothesis and PrimeNumberTheoremAnd for integral/derivative
and integration-by-parts identities. The direct reusable helper is Mathlib's
`integral_eq_zero_of_hasDerivAt_of_integrable`; sibling examples are
RiemannHypothesis/Oscillator.lean and RiemannHypothesis/GuinandWeil.lean.
-/

namespace RHClose.BudgetDifferential

open Polynomial MeasureTheory RHClose.BudgetKernel RHClose.DeBruijnBudget

noncomputable section

/-- The exact real kernel derivative induced by the polynomial reduction. -/
theorem kernel_hasDerivAt_of_factor (lam a : ℝ) (f g : ℝ[X])
    (hfactor : (X - C a) * g = C (2 * lam) * X * f - derivative f) (u : ℝ) :
    HasDerivAt (kernel lam f)
      (-(Real.cosh u - a) * Real.sinh u * kernel lam g u) u := by
  have hev := congrArg (fun p : ℝ[X] => p.eval (Real.cosh u)) hfactor
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
  have hdf : (derivative f).eval (Real.cosh u) =
      2 * lam * Real.cosh u * f.eval (Real.cosh u) -
        (Real.cosh u - a) * g.eval (Real.cosh u) := by linarith
  have hp := (f.hasDerivAt (Real.cosh u)).comp u (Real.hasDerivAt_cosh u)
  have he := (((Real.hasDerivAt_cosh u).pow 2).const_mul (-lam)).exp
  convert he.mul hp using 1
  dsimp [kernel]
  rw [hdf]
  ring

/-- Full-line integration by parts for the actual cosine transform. All three
analytic hypotheses are explicit; the polynomial factor identity supplies the
derivative. In particular the statement also includes `z = 0` without division. -/
theorem budgetTransform_reduction_ibp_of_integrable (lam a : ℝ) (f g : ℝ[X])
    (hfactor : (X - C a) * g = C (2 * lam) * X * f - derivative f) (z : ℂ)
    (hcos : Integrable (fun u : ℝ =>
      (kernel lam f u : ℂ) * Complex.cos (z * u)))
    (hsin : Integrable (fun u : ℝ =>
      (kernel lam f u : ℂ) * Complex.sin (z * u)))
    (hrhs : Integrable (fun u : ℝ =>
      (((Real.cosh u - a) * Real.sinh u * kernel lam g u : ℝ) : ℂ) *
        Complex.sin (z * u))) :
    z * budgetTransform lam (fun u => f.eval (Real.cosh u)) z =
      ∫ u : ℝ,
        (((Real.cosh u - a) * Real.sinh u * kernel lam g u : ℝ) : ℂ) *
          Complex.sin (z * u) := by
  have hsderiv (u : ℝ) :
      HasDerivAt (fun v : ℝ => Complex.sin (z * v))
        (Complex.cos (z * u) * z) u := by
    simpa only [mul_one] using
      (((hasDerivAt_id (u : ℂ)).const_mul z).csin).comp_ofReal
  have hd (u : ℝ) :
      HasDerivAt (fun v : ℝ => (kernel lam f v : ℂ) * Complex.sin (z * v))
        (z * ((kernel lam f u : ℂ) * Complex.cos (z * u)) -
          (((Real.cosh u - a) * Real.sinh u * kernel lam g u : ℝ) : ℂ) *
            Complex.sin (z * u)) u := by
    convert ((kernel_hasDerivAt_of_factor lam a f g hfactor u).ofReal_comp).mul
      (hsderiv u) using 1; push_cast; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((hcos.const_mul z).sub hrhs) hsin
  rw [integral_sub (hcos.const_mul z) hrhs, integral_const_mul] at hzero
  change z * (∫ u : ℝ, (kernel lam f u : ℂ) * Complex.cos (z * u)) = _
  exact sub_eq_zero.mp hzero

end

end RHClose.BudgetDifferential
