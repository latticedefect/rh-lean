import RHClose.GlobalPeterssonLift
import RHClose.PolyaPeterssonEdge
import RHClose.PolyaPrimeEnergyLimit

/-!
Welding the Petersson harmonic synthesis to the arithmetic prime energy.

`GlobalPeterssonLift` proves, for any harmonic weights and any Hilbert-valued
teeth, that the weighted spectral energy is nonnegative and that a Petersson
Gram of the form `δ + error` makes it the diagonal tooth energy plus an
explicitly bounded covariance error.

`PolyaPeterssonEdge.norm_sq_primeEdgeLp` says the tooth norms ARE the Pólya
weighted prime terms: `‖primeEdgeLp f n‖² = fullWeightedPrimeTerm f n`.

Instantiating one at the other gives the Petersson trace formula in the
project's own coordinates: a manifestly nonnegative spectral average on the
left, the arithmetic prime energy on the right, and the Kloosterman–Bessel
covariance error in between.

The Petersson expansion `δ + error` is a hypothesis here, as in the source
module; nothing is asserted about the size of `error`, which is the classical
level-aspect estimate.
-/

namespace RHClose.Verification.PeterssonPrimeWeld

open Finset MeasureTheory
open RHClose.GlobalPeterssonLift RHClose.PolyaPeterssonEdge
open RHClose.PolyaPrimeEnergyLimit
open scoped BigOperators RealInnerProductSpace

variable {Form : Type*} [Fintype Form]

/-- **The weld.** The harmonic synthesis energy of the Pólya prime teeth is
the arithmetic prime energy plus the covariance error. -/
theorem harmonicSynthesisEnergy_primeEdge
    (weight : Form → ℝ) (heckeCoeff : Form → ℕ → ℝ)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (support : Finset ℕ) (err : ℕ → ℕ → ℝ)
    (htrace : ∀ m ∈ support, ∀ n ∈ support,
      peterssonGram weight heckeCoeff m n = (if m = n then 1 else 0) + err m n) :
    harmonicSynthesisEnergy weight heckeCoeff (primeEdgeLp f hfc hfs) support =
      (∑ n ∈ support, fullWeightedPrimeTerm f n) +
        ∑ m ∈ support, ∑ n ∈ support,
          err m n * ⟪primeEdgeLp f hfc hfs m, primeEdgeLp f hfc hfs n⟫ := by
  rw [harmonicSynthesisEnergy_eq_sum_normSq_add_error weight heckeCoeff
    (primeEdgeLp f hfc hfs) support err htrace]
  congr 1
  exact Finset.sum_congr rfl fun n _ => norm_sq_primeEdgeLp f hfc hfs n

/-- **The arithmetic consequence.** Nonnegativity of the spectral side gives a
lower bound on the prime energy in terms of the covariance error alone. -/
theorem primeEnergy_ge_neg_error
    (weight : Form → ℝ) (heckeCoeff : Form → ℕ → ℝ)
    (hweight : ∀ psi, 0 ≤ weight psi)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (support : Finset ℕ) (err : ℕ → ℕ → ℝ)
    (htrace : ∀ m ∈ support, ∀ n ∈ support,
      peterssonGram weight heckeCoeff m n = (if m = n then 1 else 0) + err m n) :
    -(∑ m ∈ support, ∑ n ∈ support,
        |err m n| * ‖primeEdgeLp f hfc hfs m‖ * ‖primeEdgeLp f hfc hfs n‖) ≤
      ∑ n ∈ support, fullWeightedPrimeTerm f n := by
  have hnn := harmonicSynthesisEnergy_nonneg weight heckeCoeff
    (primeEdgeLp f hfc hfs) support hweight
  have heq := harmonicSynthesisEnergy_primeEdge weight heckeCoeff f hfc hfs
    support err htrace
  have hbound := abs_error_contraction_le (primeEdgeLp f hfc hfs) support err
  have hlow := (abs_le.mp hbound).1
  have hhigh := (abs_le.mp hbound).2
  rw [heq] at hnn
  linarith [hnn, hlow, hhigh]

/-- **The sandwich.** The prime energy differs from the nonnegative spectral
average by at most the error majorant, in both directions. -/
theorem abs_primeEnergy_sub_synthesis_le
    (weight : Form → ℝ) (heckeCoeff : Form → ℕ → ℝ)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (support : Finset ℕ) (err : ℕ → ℕ → ℝ)
    (htrace : ∀ m ∈ support, ∀ n ∈ support,
      peterssonGram weight heckeCoeff m n = (if m = n then 1 else 0) + err m n) :
    |(∑ n ∈ support, fullWeightedPrimeTerm f n) -
        harmonicSynthesisEnergy weight heckeCoeff (primeEdgeLp f hfc hfs) support| ≤
      ∑ m ∈ support, ∑ n ∈ support,
        |err m n| * ‖primeEdgeLp f hfc hfs m‖ * ‖primeEdgeLp f hfc hfs n‖ := by
  have heq := harmonicSynthesisEnergy_primeEdge weight heckeCoeff f hfc hfs
    support err htrace
  have hbound := abs_error_contraction_le (primeEdgeLp f hfc hfs) support err
  rw [heq]
  have : (∑ n ∈ support, fullWeightedPrimeTerm f n) -
      ((∑ n ∈ support, fullWeightedPrimeTerm f n) +
        ∑ m ∈ support, ∑ n ∈ support,
          err m n * ⟪primeEdgeLp f hfc hfs m, primeEdgeLp f hfc hfs n⟫) =
      -(∑ m ∈ support, ∑ n ∈ support,
          err m n * ⟪primeEdgeLp f hfc hfs m, primeEdgeLp f hfc hfs n⟫) := by
    ring
  rw [this, abs_neg]
  exact hbound

end RHClose.Verification.PeterssonPrimeWeld

#print axioms RHClose.Verification.PeterssonPrimeWeld.harmonicSynthesisEnergy_primeEdge
#print axioms RHClose.Verification.PeterssonPrimeWeld.primeEnergy_ge_neg_error
#print axioms RHClose.Verification.PeterssonPrimeWeld.abs_primeEnergy_sub_synthesis_le
