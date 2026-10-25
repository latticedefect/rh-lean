import RHClose.verification.September21PolyaSturmDivergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
The Sturm operator of the Pólya kernel is a nonpositive Dirichlet form.

`September21PolyaSturmDivergence` puts the Pólya kernel in divergence form
`Phi = (1/2) exp(-u/2) (exp u * T')'`. The operator behind it is
`L g = g'' + g' = exp (-u) * (exp u * g')'`, self-adjoint for the weight
`exp u`.

Here we integrate by parts on a window's support and obtain

    ∫ g * (exp u * L g)  =  - ∫ exp u * (g')²,

a Dirichlet form with weight `exp u`, and the cross form

    ∫ f * (exp u * L g)  =  - ∫ exp u * f' * g'.

The boundary terms vanish because a window is zero beyond `log x / 2`.

This file proves the interval identities only. It does not pass to the whole
line, does not sum over the theta index, does not identify the result with
`polyaWeightedEnergy`, and proves no Poincaré or Selberg bound.
-/

namespace RHClose.Verification.SturmDirichletForm

open MeasureTheory intervalIntegral
open RiemannHypothesis

noncomputable section

/-- The Sturm operator `L g = g'' + g'`. -/
def sturmOp (g : ℝ → ℝ) (u : ℝ) : ℝ := deriv (deriv g) u + deriv g u

/-- A window is twice differentiable with continuous derivatives. -/
theorem window_contDiff_deriv {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg.smooth).2

theorem window_differentiable {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Differentiable ℝ g :=
  (contDiff_infty_iff_deriv.mp hg.smooth).1

/-- The weighted flux `exp u * g'` has derivative `exp u * L g`. -/
theorem hasDerivAt_flux {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t * deriv g t)
      (Real.exp u * sturmOp g u) u := by
  have hd : HasDerivAt (deriv g) (deriv (deriv g) u) u :=
    ((contDiff_infty_iff_deriv.mp (window_contDiff_deriv hg)).1 u).hasDerivAt
  have h := (Real.hasDerivAt_exp u).mul hd
  refine h.congr_deriv ?_
  unfold sturmOp
  ring

/-- A window vanishes at `±R` beyond its support radius. -/
theorem log_half_pos {x : ℝ} (hx : 1 < x) : 0 < Real.log x / 2 := by
  have := Real.log_pos hx; linarith

theorem window_zero_at {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x)
    {R : ℝ} (hR : Real.log x / 2 < R) : g R = 0 ∧ g (-R) = 0 := by
  have hRpos : 0 < R := lt_trans (log_half_pos hx) hR
  constructor
  · exact hg.support R (by rwa [abs_of_pos hRpos])
  · exact hg.support (-R) (by rwa [abs_neg, abs_of_pos hRpos])

/-- **The cross Dirichlet identity.** -/
theorem integral_mul_sturm {x : ℝ} {f g : ℝ → ℝ}
    (hf : IsWindow x f) (hg : IsWindow x g) (hx : 1 < x)
    {R : ℝ} (hR : Real.log x / 2 < R) :
    (∫ u in (-R)..R, f u * (Real.exp u * sturmOp g u)) =
      - ∫ u in (-R)..R, Real.exp u * (deriv f u * deriv g u) := by
  have hu' : IntervalIntegrable (deriv f) volume (-R) R :=
    ((window_contDiff_deriv hf).continuous).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun u => Real.exp u * sturmOp g u) volume (-R) R := by
    have : Continuous (fun u : ℝ => Real.exp u * sturmOp g u) := by
      unfold sturmOp
      exact Real.continuous_exp.mul
        (((contDiff_infty_iff_deriv.mp (window_contDiff_deriv hg)).2).continuous.add
          (window_contDiff_deriv hg).continuous)
    exact this.intervalIntegrable _ _
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (v := fun t : ℝ => Real.exp t * deriv g t)
    (u' := deriv f) (v' := fun u => Real.exp u * sturmOp g u)
    (fun w _ => (window_differentiable hf w).hasDerivAt)
    (fun w _ => hasDerivAt_flux hg w) hu' hv'
  rw [H]
  obtain ⟨hFR, hFnR⟩ := window_zero_at hf hx hR
  rw [hFR, hFnR]
  simp only [zero_mul, sub_zero, zero_sub]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  ring

/-- **The Dirichlet form: the Sturm operator is nonpositive.** -/
theorem integral_self_sturm {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x)
    {R : ℝ} (hR : Real.log x / 2 < R) :
    (∫ u in (-R)..R, g u * (Real.exp u * sturmOp g u)) =
      - ∫ u in (-R)..R, Real.exp u * (deriv g u) ^ 2 := by
  rw [integral_mul_sturm hg hg hx hR]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  ring

/-- **Nonpositivity.** The weight `exp u` is positive, so the form is `≤ 0`. -/
theorem integral_self_sturm_nonpos {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x)
    {R : ℝ} (hR : Real.log x / 2 < R) :
    (∫ u in (-R)..R, g u * (Real.exp u * sturmOp g u)) ≤ 0 := by
  rw [integral_self_sturm hg hx hR]
  have hRpos : 0 < R := lt_trans (log_half_pos hx) hR
  have hnn : 0 ≤ ∫ u in (-R)..R, Real.exp u * (deriv g u) ^ 2 := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u _
    positivity
  linarith

end

end RHClose.Verification.SturmDirichletForm

#print axioms RHClose.Verification.SturmDirichletForm.integral_mul_sturm
#print axioms RHClose.Verification.SturmDirichletForm.integral_self_sturm
#print axioms RHClose.Verification.SturmDirichletForm.integral_self_sturm_nonpos
