import RHClose.PolyaPrimeNumberTheorem
import Mathlib.NumberTheory.AbelSummation

/-!
# Abel summation for finite Pólya prime blocks

Verification receipts and current status are recorded in
`POLYA-PRIME-TAIL-2026-09-06.md`.

This file isolates the exact discrepancy between a finite von Mangoldt weighted
sum and its continuous-density integral.  It applies Mathlib's Abel summation
formula and one ordinary integration by parts.  No Pólya-tail limit, spectral
gap, or RH conclusion is asserted.

Corpus search: Mathlib `NumberTheory/AbelSummation.lean:129-158` provides
`sum_mul_eq_sub_sub_integral_mul`; Mathlib
`NumberTheory/Chebyshev.lean:86-88` identifies the cumulative von Mangoldt sum
with `Chebyshev.psi`; and Mathlib
`MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean:142-147`
provides the product integration-by-parts identity.  Searches for the combined
`psi-t` discrepancy under `Abel`, `von Mangoldt discrepancy`, and `psi error`
in `RHClose/`, `RiemannHypothesis/`, `ClassicalRH/`,
`PrimeNumberTheoremAnd/`, Mathlib, and Sphere-Packing-Lean found no existing
statement of this exact form.
-/

namespace RHClose.PolyaPrimeAbel

open MeasureTheory Set
open scoped ArithmeticFunction BigOperators Interval

/-- Difference between a finite von Mangoldt weighted sum and its continuum
`dt` model on `(a,b]`. -/
noncomputable def primeAbelDiscrepancy (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
      f n * (ArithmeticFunction.vonMangoldt n : ℝ)) -
    ∫ t in Set.Ioc a b, f t

/-- Exact finite Abel discrepancy.  The endpoint hypotheses remove both
boundary terms, leaving only the Chebyshev-psi error `psi(t)-t`. -/
theorem primeAbelDiscrepancy_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hfa : f a = 0) (hfb : f b = 0) :
    primeAbelDiscrepancy f a b =
      -∫ t in Set.Ioc a b, deriv f t * (Chebyshev.psi t - t) := by
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t := by
    intro t _
    exact hf.differentiable_one t
  have hderivInt : IntegrableOn (deriv f) (Set.Icc a b) :=
    hf.continuous_deriv_one.integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul
    (c := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ))
    ha hab hdiff hderivInt
  have habel' :
      (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
          f n * (ArithmeticFunction.vonMangoldt n : ℝ)) =
        -∫ t in Set.Ioc a b, deriv f t * Chebyshev.psi t := by
    simpa only [Chebyshev.psi_eq_sum_Icc, hfa, hfb, zero_mul, sub_zero,
      neg_zero, zero_sub] using habel

  have hfid : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => s) 1 t := fun t _ => hasDerivAt_id t
  have hfderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt f (deriv f t) t := by
    intro t _
    exact (hf.differentiable_one t).hasDerivAt
  have honeInt : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable a b
  have hderivInterval : IntervalIntegrable (deriv f) volume a b :=
    hf.continuous_deriv_one.intervalIntegrable a b
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => t) (u' := fun _ : ℝ => (1 : ℝ))
    (v := f) (v' := deriv f) hfid hfderiv honeInt hderivInterval
  have hparts' :
      (∫ t in Set.Ioc a b, t * deriv f t) =
        -∫ t in Set.Ioc a b, f t := by
    rw [← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab]
    simpa only [hfa, hfb, mul_zero, one_mul, sub_zero, neg_zero, zero_sub] using hparts

  have hpsiInt : IntegrableOn
      (fun t : ℝ => deriv f t * Chebyshev.psi t) (Set.Icc a b) := by
    simpa only [Chebyshev.psi_eq_sum_Icc] using
      (integrableOn_mul_sum_Icc
        (c := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ))
        ha hderivInt)
  have htInt : IntegrableOn (fun t : ℝ => t * deriv f t) (Set.Icc a b) :=
    (continuous_id.mul hf.continuous_deriv_one).integrableOn_Icc
  have hsplit :
      (∫ t in Set.Ioc a b, deriv f t * (Chebyshev.psi t - t)) =
        (∫ t in Set.Ioc a b, deriv f t * Chebyshev.psi t) -
          ∫ t in Set.Ioc a b, t * deriv f t := by
    rw [show (fun t : ℝ => deriv f t * (Chebyshev.psi t - t)) =
        (fun t => deriv f t * Chebyshev.psi t - t * deriv f t) by
      funext t
      ring]
    exact MeasureTheory.integral_sub
      (hpsiInt.mono_set Set.Ioc_subset_Icc_self)
      (htInt.mono_set Set.Ioc_subset_Icc_self)

  unfold primeAbelDiscrepancy
  rw [habel', hsplit, hparts']
  ring

#print axioms primeAbelDiscrepancy
#print axioms primeAbelDiscrepancy_eq

end RHClose.PolyaPrimeAbel
