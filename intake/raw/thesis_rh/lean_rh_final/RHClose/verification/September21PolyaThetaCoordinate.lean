import RiemannHypothesis.PolyaKernel

/-!
The Pólya kernel in theta coordinates on the imaginary axis.

With `y = exp (2u)`, each term of `Phi` factors as `exp (5u/2)` times
`(2 π² n⁴ y − 3 π n²) exp (−π n² y)`, and that bracket is exactly
`(2y ∂²_y + 3 ∂_y)` applied to the theta term `exp (−π n² y)`.

So `Phi` is a second-order differential operator in `y` applied termwise to
the theta series on the imaginary axis, rescaled by `exp (5u/2)`.

This file proves the termwise statements only. It does not interchange the
operator with the sum, does not identify the sum with a modular theta
function, and constructs no window map or measure comparison.
-/

namespace RHClose.Verification.PolyaThetaCoordinate

open Real

noncomputable section

/-- The theta term on the imaginary axis. -/
def thetaTerm (n : ℕ) (y : ℝ) : ℝ := Real.exp (-(Real.pi * (n : ℝ) ^ 2 * y))

/-- First `y`-derivative of the theta term. -/
theorem hasDerivAt_thetaTerm (n : ℕ) (y : ℝ) :
    HasDerivAt (thetaTerm n)
      (thetaTerm n y * -(Real.pi * (n : ℝ) ^ 2)) y := by
  have h : HasDerivAt (fun t : ℝ => -(Real.pi * (n : ℝ) ^ 2 * t))
      (-(Real.pi * (n : ℝ) ^ 2)) y := by
    simpa using (((hasDerivAt_id y).const_mul (Real.pi * (n : ℝ) ^ 2)).neg)
  exact h.exp

theorem deriv_thetaTerm (n : ℕ) (y : ℝ) :
    deriv (thetaTerm n) y = -(Real.pi * (n : ℝ) ^ 2) * thetaTerm n y := by
  rw [(hasDerivAt_thetaTerm n y).deriv]; ring

/-- Second `y`-derivative of the theta term. -/
theorem deriv2_thetaTerm (n : ℕ) (y : ℝ) :
    deriv (deriv (thetaTerm n)) y =
      (Real.pi * (n : ℝ) ^ 2) ^ 2 * thetaTerm n y := by
  have hfun : deriv (thetaTerm n) =
      fun t => -(Real.pi * (n : ℝ) ^ 2) * thetaTerm n t := by
    funext t; exact deriv_thetaTerm n t
  rw [hfun]
  rw [deriv_const_mul _ (hasDerivAt_thetaTerm n y).differentiableAt]
  rw [(hasDerivAt_thetaTerm n y).deriv]
  ring

/-- **The bracket is the second-order operator `2y ∂² + 3∂` on the theta
term.** -/
theorem bracket_eq_operator (n : ℕ) (y : ℝ) :
    (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * y - 3 * Real.pi * (n : ℝ) ^ 2) *
        thetaTerm n y =
      2 * y * deriv (deriv (thetaTerm n)) y + 3 * deriv (thetaTerm n) y := by
  rw [deriv2_thetaTerm, deriv_thetaTerm]
  ring

/-- **Each Pólya term is `exp (5u/2)` times the bracket at `y = exp (2u)`.** -/
theorem polya_term_factor (n : ℕ) (u : ℝ) :
    (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) *
      Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) =
    Real.exp (5 * u / 2) *
      ((2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (2 * u)
          - 3 * Real.pi * (n : ℝ) ^ 2) * thetaTerm n (Real.exp (2 * u))) := by
  have h : Real.exp (9 * u / 2) = Real.exp (5 * u / 2) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; ring_nf
  unfold thetaTerm
  rw [h]; ring

/-- **The Pólya kernel termwise in theta coordinates**: with `y = exp (2u)`,
the `n`-th term of `Phi u` is `exp (5u/2) · (2y ∂²_y + 3 ∂_y)` applied to the
theta term. -/
theorem polya_term_eq_theta_operator (n : ℕ) (u : ℝ) :
    (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) *
      Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) =
    Real.exp (5 * u / 2) *
      (2 * Real.exp (2 * u) *
          deriv (deriv (thetaTerm n)) (Real.exp (2 * u)) +
        3 * deriv (thetaTerm n) (Real.exp (2 * u))) := by
  rw [polya_term_factor n u, bracket_eq_operator n (Real.exp (2 * u))]

/-- **`Phi` in theta coordinates**, as a sum of the operator applied termwise. -/
theorem polya_eq_theta_operator_tsum (u : ℝ) :
    RiemannHypothesis.PolyaKernel.Phi u =
      ∑' n : ℕ, Real.exp (5 * u / 2) *
        (2 * Real.exp (2 * u) *
            deriv (deriv (thetaTerm n)) (Real.exp (2 * u)) +
          3 * deriv (thetaTerm n) (Real.exp (2 * u))) := by
  unfold RiemannHypothesis.PolyaKernel.Phi
  exact tsum_congr fun n => polya_term_eq_theta_operator n u

end

end RHClose.Verification.PolyaThetaCoordinate

#print axioms RHClose.Verification.PolyaThetaCoordinate.bracket_eq_operator
#print axioms RHClose.Verification.PolyaThetaCoordinate.polya_term_eq_theta_operator
#print axioms RHClose.Verification.PolyaThetaCoordinate.polya_eq_theta_operator_tsum
