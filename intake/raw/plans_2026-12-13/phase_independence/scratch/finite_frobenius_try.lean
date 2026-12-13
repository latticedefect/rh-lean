-- Quick test (2026-12-13): RH.GeometricClock.no_single_frobenius says no single length c has log p ∈ c·ℕ for every prime.
-- From the ℚ-linear independence of the prime logarithms (RH.PhaseIndependence.log_primes_linearIndependent): no finite
-- family of lengths generates them over ℤ. Not filed; elaborated against .lake/phase_independence_scratch.
import Mathlib
import PrimeTouch

open RH.PhaseIndependence

theorem no_finite_frobenius : ¬ ∃ (k : ℕ) (c : Fin k → ℝ) (n : Nat.Primes → Fin k → ℤ),
    ∀ p : Nat.Primes, Real.log (p.val : ℝ) = ∑ j, (n p j : ℝ) * c j := by
  rintro ⟨k, c, n, h⟩
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range c)
  have hmem : ∀ p : Nat.Primes, Real.log (p.val : ℝ) ∈ V := fun p => by
    rw [h p]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← zsmul_eq_mul]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
  let f : Nat.Primes → V := fun p => ⟨Real.log (p.val : ℝ), hmem p⟩
  have hf : LinearIndependent ℚ f := LinearIndependent.of_comp V.subtype log_primes_linearIndependent
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range c)
  have : Finite Nat.Primes := hf.finite
  exact (Nat.infinite_setOfPred_prime.to_subtype).not_finite this

#print axioms no_finite_frobenius
