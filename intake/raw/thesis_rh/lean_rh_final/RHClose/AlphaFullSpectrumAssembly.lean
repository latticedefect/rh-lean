import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.BigOperators.Field

/-!
# The full-spectrum alpha closure polynomial

Chapter 6 writes the level-167 fixed-point equation in logarithmic-derivative form

`beta - c = beta * P'(beta) / P(beta)`,

where `P` is the degree-15 Brandt characteristic polynomial and `c = 122 + delta`.
Clearing the single denominator gives

`(beta - c) P(beta) = beta P'(beta)`.

This file records that exact assembly without choosing the coefficients of `P` or the
vacuum shift `delta`.  It also proves the structural `15 + 1 = 16` fact: if `P` is monic
of degree `n`, then the cleared closure polynomial is monic of degree `n + 1`.

The result is purely algebraic.  It does not prove irreducibility, root interlacing, the
value of the distinguished root, or any Riemann-hypothesis estimate.
-/

namespace RHClose.AlphaFullSpectrumAssembly

open Polynomial

variable {R : Type*} [Field R]

/-- The denominator-cleared full-spectrum fixed-point polynomial
`(X - c) P - X P'`. -/
noncomputable def closurePolynomial (P : R[X]) (c : R) : R[X] :=
  (X - C c) * P - X * derivative P

/-- Evaluation exposes the complete cleared equation, with no spectral mode split. -/
theorem closurePolynomial_eval (P : R[X]) (c beta : R) :
    (closurePolynomial P c).eval beta =
      (beta - c) * P.eval beta - beta * (derivative P).eval beta := by
  simp [closurePolynomial]

/-- Away from a pole of the resolvent, vanishing of the cleared polynomial is exactly
the logarithmic-derivative fixed-point equation. -/
theorem closurePolynomial_eval_eq_zero_iff (P : R[X]) (c beta : R)
    (hP : P.eval beta ≠ 0) :
    (closurePolynomial P c).eval beta = 0 ↔
      beta - c = beta * ((derivative P).eval beta / P.eval beta) := by
  rw [closurePolynomial_eval]
  constructor
  · intro h
    rw [← mul_div_assoc, eq_div_iff hP]
    exact sub_eq_zero.mp h
  · intro h
    apply sub_eq_zero.mpr
    rw [← mul_div_assoc, eq_div_iff hP] at h
    exact h

/-- A characteristic polynomial written in its spectral basis. -/
noncomputable def spectralPolynomial {ι : Type*} (s : Finset ι) (lambda : ι → R) : R[X] :=
  ∏ i ∈ s, (X - C (lambda i))

/-- The logarithmic derivative of the complete spectral product is the sum of all pole
terms.  This is the exact aggregate identity that is lost if the modes are inspected one
at a time. -/
theorem spectralPolynomial_logDerivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (lambda : ι → R) (beta : R)
    (hne : ∀ i ∈ s, beta - lambda i ≠ 0) :
    (derivative (spectralPolynomial s lambda)).eval beta /
        (spectralPolynomial s lambda).eval beta =
      ∑ i ∈ s, 1 / (beta - lambda i) := by
  simp only [spectralPolynomial, derivative_prod_finset, derivative_sub, derivative_X,
    derivative_C, sub_zero, mul_one, eval_finset_sum, eval_prod, eval_sub, eval_X,
    eval_C]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase s (fun j => beta - lambda j) hi]
  have hrest : (∏ j ∈ s.erase i, (beta - lambda j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact hne j (Finset.mem_of_mem_erase hj)
  apply (div_eq_iff (mul_ne_zero (hne i hi) hrest)).2
  simp [hne i hi]

/-- For an explicitly split spectrum, the one cleared polynomial equation assembles every
mode at once.  No individual pole equation is substituted for the complete sum. -/
theorem spectralClosure_eval_eq_zero_iff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (lambda : ι → R) (c beta : R)
    (hne : ∀ i ∈ s, beta - lambda i ≠ 0) :
    (closurePolynomial (spectralPolynomial s lambda) c).eval beta = 0 ↔
      beta - c = ∑ i ∈ s, beta / (beta - lambda i) := by
  have hEval : (spectralPolynomial s lambda).eval beta ≠ 0 := by
    simp only [spectralPolynomial, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr hne
  rw [closurePolynomial_eval_eq_zero_iff _ _ _ hEval,
    spectralPolynomial_logDerivative s lambda beta hne]
  simp [Finset.mul_sum, div_eq_mul_inv]

/-- Clearing the logarithmic derivative adds exactly one degree.  The `X P'` term has
degree at most `n`, while `(X-c)P` is monic of degree `n+1`, so cancellation of the new
leading coefficient is impossible. -/
theorem closurePolynomial_isMonicOfDegree {P : R[X]} {c : R} {n : Nat}
    (hP : IsMonicOfDegree P n) :
    IsMonicOfDegree (closurePolynomial P c) (n + 1) := by
  unfold closurePolynomial
  have hmain : IsMonicOfDegree ((X - C c) * P) (1 + n) :=
    (isMonicOfDegree_X_sub_one c).mul hP
  have hsmall : (X * derivative P).natDegree < 1 + n := by
    cases n with
    | zero =>
        have hPone : P = 1 := isMonicOfDegree_zero_iff.mp hP
        simp [hPone]
    | succ n =>
        calc
          (X * derivative P).natDegree ≤ X.natDegree + (derivative P).natDegree :=
            natDegree_mul_le
          _ ≤ 1 + (P.natDegree - 1) :=
            Nat.add_le_add natDegree_X_le (natDegree_derivative_le P)
          _ = 1 + n := by rw [hP.natDegree_eq]; omega
          _ < 1 + Nat.succ n := by omega
  simpa [Nat.add_comm] using hmain.sub hsmall

/-- The level-167 numerical specialization: fifteen Brandt modes plus the scalar closure
coordinate give a degree-sixteen monic polynomial. -/
theorem degree_fifteen_closure_is_degree_sixteen {P : R[X]} {c : R}
    (hP : IsMonicOfDegree P 15) :
    IsMonicOfDegree (closurePolynomial P c) 16 := by
  simpa using closurePolynomial_isMonicOfDegree hP

end RHClose.AlphaFullSpectrumAssembly
