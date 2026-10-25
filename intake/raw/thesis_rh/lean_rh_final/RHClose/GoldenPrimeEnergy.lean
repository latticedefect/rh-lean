import RHClose.GoldenPrimeArithmetic
import RHClose.PolyaWeightedIdentity

/-!
# The reconstructed golden prime weights in the complete Pólya energy

This connects Möbius extraction from golden arithmetic depth to the existing
all-index prime-energy consumer. It retains every prime power and the actual
Pólya weighted jump. All normalization factors are explicit, including log φ.

The result is an exact reconstruction of one part of the full Weil form,
not its sharp lower bound. The archimedean energy and pole correction remain
in the final identity. Reuses `PolyaPrimeEnergyLimit` for summability and
arithmetic-level convergence, and `PolyaWeightedIdentity` for the Weil form.
-/

namespace RHClose.GoldenPrimeEnergy

open ArithmeticFunction RHClose.GoldenPrimeArithmetic
open RHClose.WeightedJumpIdentity RHClose.PolyaPrimeEnergyLimit
open RHClose.PolyaWeightedIdentity RHClose.PolyaLevyEnergyLimit
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open scoped ArithmeticFunction

noncomputable section

/-- A prime-energy term assembled from supplied golden-depth weights. -/
def termFromWeights (a : ArithmeticFunction ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (logScale * a n / Real.goldenRatio ^ (depth n / 2)) *
    weightedJump Phi f (logScale * depth n)

theorem reconstructed_term_eq (f : ℝ → ℝ) (n : ℕ) :
    termFromWeights primeWeight f n = fullWeightedPrimeTerm f n := by
  by_cases hn : n = 0
  · subst n
    simp [termFromWeights, fullWeightedPrimeTerm]
  · rw [termFromWeights, logScale_mul_primeWeight, logScale_mul_depth,
      golden_rpow_half_depth hn]
    rfl

/-- At p^k the weight is the prime depth, while the jump is k times that
depth. The prime-power multiplicity is retained exactly. -/
theorem reconstructed_prime_power (f : ℝ → ℝ) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    termFromWeights primeWeight f (p ^ k) =
      (logScale * depth p / Real.goldenRatio ^ ((k : ℝ) * depth p / 2)) *
        weightedJump Phi f (logScale * ((k : ℝ) * depth p)) := by
  rw [termFromWeights, primeWeight_prime_pow hp hk, depth_pow]

/-- Full series; its summability on windows is proved below. -/
def energyFromWeights (a : ArithmeticFunction ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, termFromWeights a f n

theorem reconstructed_energy_eq (f : ℝ → ℝ) :
    energyFromWeights primeWeight f = fullWeightedPrimeEnergy f := by
  unfold energyFromWeights fullWeightedPrimeEnergy
  exact tsum_congr (reconstructed_term_eq f)

theorem reconstructed_terms_summable {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Summable (termFromWeights primeWeight f) := by
  exact (summable_fullWeightedPrimeTerm hx hf).congr
    (fun n => (reconstructed_term_eq f n).symm)

/-- These cutoffs run through every arithmetic index, not a selection of
integer golden powers. -/
theorem reconstructed_cutoffs_tendsto {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Filter.Tendsto
      (fun P : ℕ => ∑ n ∈ Finset.range (P + 1), termFromWeights primeWeight f n)
      Filter.atTop (nhds (fullWeightedPrimeEnergy f)) := by
  simpa only [reconstructed_term_eq, fullWeightedPrimeEnergyTo] using
    fullWeightedPrimeEnergyTo_tendsto hx hf

/-- Any supplier satisfying the full Ward convolution gives precisely the
prime energy consumed by the RH route. No separate prime-energy match is
assumed here: it follows from the arithmetic uniqueness theorem. -/
theorem energy_eq_of_ward (a : ArithmeticFunction ℝ)
    (ha : a * (sigma 1 : ArithmeticFunction ℝ) =
      depth * (pow 1 : ArithmeticFunction ℝ)) (f : ℝ → ℝ) :
    energyFromWeights a f = fullWeightedPrimeEnergy f := by
  rw [primeWeight_unique a ha]
  exact reconstructed_energy_eq f

/-- The actual complete Weil form with its prime side reconstructed from
the golden-depth Ward data. The remaining RH task is a quantitative bound
on this whole expression, not identification of its prime weights. -/
theorem weilForm_eq_reconstructed_energy {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    weilForm x (fun w => Phi w * f w) =
      fullWeightedLevyEnergy f + energyFromWeights primeWeight f -
        (1 / 8) * polyaVarianceCorrection f := by
  rw [reconstructed_energy_eq]
  exact weilForm_eq_polyaWeightedEnergy_sub_correction hx hf

end
end RHClose.GoldenPrimeEnergy

#print axioms RHClose.GoldenPrimeEnergy.reconstructed_term_eq
#print axioms RHClose.GoldenPrimeEnergy.reconstructed_prime_power
#print axioms RHClose.GoldenPrimeEnergy.reconstructed_energy_eq
#print axioms RHClose.GoldenPrimeEnergy.reconstructed_terms_summable
#print axioms RHClose.GoldenPrimeEnergy.reconstructed_cutoffs_tendsto
#print axioms RHClose.GoldenPrimeEnergy.energy_eq_of_ward
#print axioms RHClose.GoldenPrimeEnergy.weilForm_eq_reconstructed_energy
