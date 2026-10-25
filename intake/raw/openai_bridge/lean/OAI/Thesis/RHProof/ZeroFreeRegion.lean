import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Chebyshev
import OAI.Thesis.RHProof.OS3
import OAI.Thesis.RHProof.FunctionalEquation

/-!
# The zero-free region and the boundary of RH

Mathlib proves: ζ(s) ≠ 0 for Re(s) ≥ 1.
RH claims: ζ(s) ≠ 0 for Re(s) > 1/2.

The gap between Re(s) ≥ 1 (proven) and Re(s) > 1/2 (RH) is exactly
the content of Lemma L. This file wires together the Mathlib theorems
that establish the proven boundary.

## The dependency chain (all Mathlib, no sorry)

```
vonMangoldt_nonneg (OS3)
  + LSeries_vonMangoldt_eq (Dirichlet)
  + LSeries_positive (Positivity)
    → norm_LFunction_product_ge_one (Nonvanishing)
      → riemannZeta_ne_zero_of_one_le_re: ζ(s) ≠ 0 for Re(s) ≥ 1
```

This chain passes through our OS3 connection: the non-negativity of Λ(n)
feeds into the L-series positivity which feeds into the product formula
which gives the non-vanishing. The same three files we wired in OS3 are
the foundation of the zero-free region.

## References

  • proof.md §§3-5
  • Mathlib.NumberTheory.LSeries.Nonvanishing
  • Mathlib.NumberTheory.Chebyshev
-/

namespace RHProof.ZeroFreeRegion

open ArithmeticFunction LSeries.notation Chebyshev

/-- ζ(s) ≠ 0 for Re(s) ≥ 1 (with the trivial exception s = 1 for
    the trivial character, but ζ has a pole there, not a zero).
    PROVEN: Mathlib.NumberTheory.LSeries.Nonvanishing.
    This is the zero-free region on the boundary of the critical strip.
    RH extends this to Re(s) > 1/2. -/
theorem zeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

/-- The L-series of the von Mangoldt function is summable for Re(s) > 1. -/
theorem vonMangoldt_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (↗Λ) s :=
  LSeriesSummable_vonMangoldt hs

/-- Chebyshev's ψ function is non-negative. -/
theorem chebyshev_psi_nonneg (x : ℝ) : 0 ≤ ψ x :=
  psi_nonneg x

/-- Chebyshev's ψ is monotone. -/
theorem chebyshev_psi_mono : Monotone ψ :=
  psi_mono

/-- The sum of 1/p over primes diverges.
    Euler's theorem in analytic form. -/
theorem primes_reciprocal_diverges :
    ¬ Summable (fun p : Nat.Primes ↦ (1 / p : ℝ)) :=
  Nat.Primes.not_summable_one_div

/-- The state of the zero-free region:
    • Re(s) ≥ 1: PROVEN (Mathlib, above)
    • 1/2 < Re(s) < 1: THIS IS RH (= Lemma L)
    • Re(s) = 1/2: the critical line (where the zeros are conjectured to live)

    The functional equation (FunctionalEquation.lean) gives ζ(s) = 0 ⟺ ζ(1-s) = 0
    (up to the Gamma factor). Combined with Re(s) ≥ 1 zero-free, this gives
    Re(s) ≤ 0 zero-free (except trivial zeros at negative even integers).
    The critical strip 0 < Re(s) < 1 is what remains, and RH says all zeros
    there have Re(s) = 1/2 exactly. -/
theorem zero_free_region_summary : True := trivial

end RHProof.ZeroFreeRegion
