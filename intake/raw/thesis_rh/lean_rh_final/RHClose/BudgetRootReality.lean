/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.NewmanMonotone

/-!
# Real zeros of the Gaussian derivative polynomial

If `P` has only real zeros and `a > 0`, then `P' - a X P` has only real zeros.
For a nonreal `z`, the real-rootedness hypothesis gives `P(z) ≠ 0`. A zero of the
new polynomial would give `P'(z) / P(z) = a z`, whose imaginary part has the same
sign as `Im z`. The logarithmic derivative of a nonconstant real-rooted polynomial
has the opposite sign; a constant polynomial has logarithmic derivative zero.

This theorem-grade step stands on `RHClose/NewmanMonotone.lean`, specifically
`im_logDeriv_mul_im_neg` and its explicit handling of constant polynomials.
The corpus search covered SpherePacking, Mathlib, ClassicalRH, RiemannHypothesis,
and PrimeNumberTheoremAnd under `derivative`, `realRoots`, and logarithmic-derivative
names. Mathlib's `Algebra/Polynomial/Splits.lean` supplies the finite logarithmic
derivative identity; `Analysis/Complex/Polynomial/GaussLucas.lean` uses the same
identity for derivative roots. The existing RHClose sign theorem supplies exactly
the stronger relation needed here.
-/

namespace RHClose.BudgetRootReality

open Polynomial

/-- Subtracting a positive real multiple of `X P` from `P'` preserves real zeros.
The hypothesis excludes the zero polynomial, and nonzero constants are included. -/
theorem im_eq_zero_of_derivative_sub_mul_X (P : ℂ[X]) (a : ℝ) (ha : 0 < a)
    (hreal : ∀ z : ℂ, P.eval z = 0 → z.im = 0) :
    ∀ z : ℂ, (derivative P - C (a : ℂ) * X * P).eval z = 0 → z.im = 0 := by
  intro z hzero
  by_contra him
  have hPz : P.eval z ≠ 0 := fun h => him (hreal z h)
  have hP : P ≠ 0 := by
    intro h
    apply hPz
    simp [h]
  rw [eval_sub, eval_mul, eval_mul, eval_C, eval_X] at hzero
  have hratio : (derivative P).eval z / P.eval z = (a : ℂ) * z :=
    (div_eq_iff hPz).mpr (sub_eq_zero.mp hzero)
  have hsign : ((derivative P).eval z / P.eval z).im * z.im ≤ 0 := by
    rcases Nat.eq_zero_or_pos P.natDegree with hdeg | hdeg
    · have hderiv : derivative P = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
        simp
      rw [hderiv]
      simp
    · exact (RHClose.NewmanMonotone.im_logDeriv_mul_im_neg P hP hdeg hreal z him).le
  rw [hratio] at hsign
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hsign
  have hpos : 0 < a * z.im ^ 2 := mul_pos ha (sq_pos_of_ne_zero him)
  nlinarith

/-- The polynomial factor in the derivative of `exp(-λ z²) P(z)` has only real zeros. -/
theorem im_eq_zero_of_gaussian_derivative (P : ℂ[X]) (lam : ℝ) (hlam : 0 < lam)
    (hreal : ∀ z : ℂ, P.eval z = 0 → z.im = 0) :
    ∀ z : ℂ, (derivative P - C ((2 * lam : ℝ) : ℂ) * X * P).eval z = 0 → z.im = 0 :=
  im_eq_zero_of_derivative_sub_mul_X P (2 * lam) (mul_pos (by norm_num) hlam) hreal

/-- A quotient of the Gaussian derivative polynomial has negative real roots if it is
positive on the nonnegative real axis. The factor identity supplies real-rootedness;
positivity excludes zero and positive roots. -/
theorem negative_roots_of_gaussian_factor (P g : ℝ[X]) (lam a : ℝ) (hlam : 0 < lam)
    (hreal : ∀ z : ℂ, aeval z P = 0 → z.im = 0)
    (hfactor : (X - C a) * g = C (2 * lam) * X * P - derivative P)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < g.eval x) :
    ∀ z : ℂ, aeval z g = 0 → z.im = 0 ∧ z.re < 0 := by
  intro z hz
  have hreal_map : ∀ w : ℂ, (P.map (algebraMap ℝ ℂ)).eval w = 0 → w.im = 0 := by
    simpa only [eval_map_algebraMap] using hreal
  have hderiv : aeval z (derivative P) = ((2 * lam : ℝ) : ℂ) * z * aeval z P := by
    have heval := congrArg (fun q : ℝ[X] => aeval z q) hfactor
    simp only [map_mul, map_sub, aeval_C, aeval_X, hz, mul_zero] at heval
    simpa using (sub_eq_zero.mp heval.symm).symm
  have hroot :
      (derivative (P.map (algebraMap ℝ ℂ)) -
        C ((2 * lam : ℝ) : ℂ) * X * P.map (algebraMap ℝ ℂ)).eval z = 0 := by
    rw [derivative_map, eval_sub, eval_mul, eval_mul, eval_C, eval_X,
      eval_map_algebraMap, eval_map_algebraMap]
    exact sub_eq_zero.mpr hderiv
  have him : z.im = 0 :=
    im_eq_zero_of_gaussian_derivative (P.map (algebraMap ℝ ℂ)) lam hlam hreal_map z hroot
  have hzreal : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  have hzeval : aeval (algebraMap ℝ ℂ z.re) g = 0 := by
    change aeval (z.re : ℂ) g = 0
    rwa [hzreal]
  have hgcast : ((g.eval z.re : ℝ) : ℂ) = 0 := by
    simpa only [aeval_algebraMap_apply_eq_algebraMap_eval] using hzeval
  have hgeval : g.eval z.re = 0 := Complex.ofReal_eq_zero.mp hgcast
  refine ⟨him, lt_of_not_ge fun hnonneg => ?_⟩
  exact (hpos z.re hnonneg).ne' hgeval

end RHClose.BudgetRootReality
