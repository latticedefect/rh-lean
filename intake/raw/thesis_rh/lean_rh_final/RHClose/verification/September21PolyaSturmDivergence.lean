import RiemannHypothesis.PolyaKernel

/-!
The Pólya kernel is a divergence-form operator in the window coordinate.

In the window coordinate `u` (with `y = exp (2u)` on the imaginary axis, where
`dy/y = 2 du` is hyperbolic length), each Pólya term satisfies

    polyaTerm n u = (1/2) * exp (u/2) * ( T'' + T' )(u),      T = thetaU n,

and `T'' + T' = exp (-u) * (exp u * T')'`, so

    polyaTerm n u = (1/2) * exp (-u/2) * ( exp u * T' )'(u).

That second form is Sturm–Liouville divergence form with weight `exp u`: the
shape that integrates by parts into a Dirichlet form.

This file proves the termwise identities only. It performs no integration by
parts, interchanges nothing with the sum, identifies no modular form, and
constructs no window map or energy comparison.
-/

namespace RHClose.Verification.PolyaSturmDivergence

open Real

noncomputable section

/-- The theta term in the window coordinate: `exp (-π n² exp (2u))`. -/
def thetaU (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

theorem hasDerivAt_expTwo (u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * u) * 2) u := by
  have h : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  exact h.exp

/-- First `u`-derivative of the theta term. -/
theorem hasDerivAt_thetaU (n : ℕ) (u : ℝ) :
    HasDerivAt (thetaU n)
      (thetaU n u * (-(2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))) u := by
  have hin : HasDerivAt (fun t : ℝ => -(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * t)))
      (-(Real.pi * (n : ℝ) ^ 2 * (Real.exp (2 * u) * 2))) u :=
    ((hasDerivAt_expTwo u).const_mul (Real.pi * (n : ℝ) ^ 2)).neg
  refine (hin.exp).congr_deriv ?_
  unfold thetaU
  ring

theorem deriv_thetaU (n : ℕ) (u : ℝ) :
    deriv (thetaU n) u =
      thetaU n u * (-(2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) :=
  (hasDerivAt_thetaU n u).deriv

/-- Second `u`-derivative of the theta term. -/
theorem hasDerivAt_deriv_thetaU (n : ℕ) (u : ℝ) :
    HasDerivAt (deriv (thetaU n))
      (thetaU n u * (4 * (Real.pi * (n : ℝ) ^ 2) ^ 2 * Real.exp (4 * u)
        - 4 * (Real.pi * (n : ℝ) ^ 2) * Real.exp (2 * u))) u := by
  have hfun : deriv (thetaU n) =
      fun t => thetaU n t * (-(2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * t))) := by
    funext t; exact deriv_thetaU n t
  rw [hfun]
  have h2 : HasDerivAt
      (fun t : ℝ => -(2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * t)))
      (-(2 * Real.pi * (n : ℝ) ^ 2 * (Real.exp (2 * u) * 2))) u :=
    ((hasDerivAt_expTwo u).const_mul (2 * Real.pi * (n : ℝ) ^ 2)).neg
  have h := (hasDerivAt_thetaU n u).mul h2
  refine h.congr_deriv ?_
  have h4 : Real.exp (4 * u) = Real.exp (2 * u) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; ring_nf
  rw [h4]; ring

/-- **The Sturm combination `T'' + T'`.** -/
theorem sturm_combination (n : ℕ) (u : ℝ) :
    deriv (deriv (thetaU n)) u + deriv (thetaU n) u =
      thetaU n u * (4 * (Real.pi * (n : ℝ) ^ 2) ^ 2 * Real.exp (4 * u)
        - 6 * (Real.pi * (n : ℝ) ^ 2) * Real.exp (2 * u)) := by
  rw [(hasDerivAt_deriv_thetaU n u).deriv, deriv_thetaU]
  ring

/-- **Each Pólya term is `(1/2) exp (u/2)` times the Sturm combination.** -/
theorem polya_term_eq_sturm (n : ℕ) (u : ℝ) :
    (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) *
      Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) =
    (1 / 2 : ℝ) * Real.exp (u / 2) *
      (deriv (deriv (thetaU n)) u + deriv (thetaU n) u) := by
  rw [sturm_combination]
  have h9 : Real.exp (9 * u / 2) =
      Real.exp (u / 2) * (Real.exp (2 * u) * Real.exp (2 * u)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h5 : Real.exp (5 * u / 2) = Real.exp (u / 2) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (4 * u) = Real.exp (2 * u) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; ring_nf
  unfold thetaU
  rw [h9, h5, h4]
  ring

/-- **Divergence form.** `exp u * T'` has derivative `exp u * (T'' + T')`. -/
theorem hasDerivAt_weighted_flux (n : ℕ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t * deriv (thetaU n) t)
      (Real.exp u * (deriv (deriv (thetaU n)) u + deriv (thetaU n) u)) u := by
  have h := (Real.hasDerivAt_exp u).mul (hasDerivAt_deriv_thetaU n u)
  refine h.congr_deriv ?_
  rw [(hasDerivAt_deriv_thetaU n u).deriv, deriv_thetaU]
  ring

/-- **The Pólya term in Sturm–Liouville divergence form with weight `exp u`.** -/
theorem polya_term_eq_divergence (n : ℕ) (u : ℝ) :
    (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) *
      Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) =
    (1 / 2 : ℝ) * Real.exp (-(u / 2)) *
      deriv (fun t : ℝ => Real.exp t * deriv (thetaU n) t) u := by
  rw [(hasDerivAt_weighted_flux n u).deriv, polya_term_eq_sturm]
  have hexp : Real.exp (u / 2) = Real.exp (-(u / 2)) * Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]; ring

/-- **`Phi` in divergence form**, termwise. -/
theorem polya_eq_divergence_tsum (u : ℝ) :
    RiemannHypothesis.PolyaKernel.Phi u =
      ∑' n : ℕ, (1 / 2 : ℝ) * Real.exp (-(u / 2)) *
        deriv (fun t : ℝ => Real.exp t * deriv (thetaU n) t) u := by
  unfold RiemannHypothesis.PolyaKernel.Phi
  exact tsum_congr fun n => polya_term_eq_divergence n u

end

end RHClose.Verification.PolyaSturmDivergence

#print axioms RHClose.Verification.PolyaSturmDivergence.sturm_combination
#print axioms RHClose.Verification.PolyaSturmDivergence.polya_term_eq_sturm
#print axioms RHClose.Verification.PolyaSturmDivergence.polya_term_eq_divergence
#print axioms RHClose.Verification.PolyaSturmDivergence.polya_eq_divergence_tsum
