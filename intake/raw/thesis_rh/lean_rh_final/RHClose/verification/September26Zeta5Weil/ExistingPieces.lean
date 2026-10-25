import RHClose.Zeta5WeilTransfer
import RHClose.GoldenPrimeEnergy
import RHClose.GoldenWeylVarianceDensity

/-!
Verification-only composition of existing pieces. This tests the actual
normalizations together, and transports the existing small-window sign.
It does not introduce another production interface or a new global estimate.
-/

namespace RHClose.Verification.Zeta5ExistingPieces

open MeasureTheory Set
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.Zeta5WeilTransfer RHClose.GoldenPrimeEnergy
open RHClose.GoldenPrimeArithmetic RHClose.PolyaWeightedIdentity
open RHClose.PolyaWeightedEnergyLimit RHClose.PolyaLevyEnergyLimit
open RHClose.PolyaProbability RHClose.GoldenWeylVarianceDensity

/-- The new ζ(5) expression and the existing prime/Weyl expression are
exactly the same form, at every admissible window and width. -/
theorem all_pieces_agree {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    2 * poleMoment (fun w => Phi w * f w)^2 +
      weightEnergy (fun w => Phi w * f w) +
      archKernel 0 * (∫ w, (Phi w * f w)^2) -
      2 * primeComb x (fun w => Phi w * f w) =
    fullWeightedLevyEnergy f + energyFromWeights primeWeight f -
      ∫ z : ℝ × ℝ in {z | z.1 < z.2}, endpointFourChannelNorm f z
        ∂(volume.prod volume) := by
  rw [← weilForm_eq_zeta5_weight hx (polya_mul_isWindow hf),
    weilForm_eq_reconstructed_energy hx hf,
    oriented_endpointFourChannelNorm_eq_eighth_variance (window_memLp_polyaMeasure hf),
    variance_eq_polyaVarianceCorrection hf]
  ring

/-- Existing stability really does supply the full sign in its proved
width range, including the ζ(5) representation and all remaining terms. -/
theorem existing_band_closes_zeta5_form :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, 1 < x → x < X →
      ∀ g : ℝ → ℝ, IsWindow x g →
        0 ≤ 2 * poleMoment g^2 + weightEnergy g +
          archKernel 0 * (∫ w, g w^2) - 2 * primeComb x g := by
  obtain ⟨X, hX, hband⟩ := TheSwing.exists_stability_region_unconditional
  refine ⟨X, hX, ?_⟩
  intro x hx hlt g hg
  rw [← weilForm_eq_zeta5_weight hx hg]
  exact hband x hx hlt g hg

/-- In the same proved band, the total energy does dominate the actual
four-Weyl-channel norm. This is a reuse check, not a larger stability band. -/
theorem existing_band_pays_weyl_norm :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, 1 < x → x < X →
      ∀ f : ℝ → ℝ, IsWindow x f →
        (∫ z : ℝ × ℝ in {z | z.1 < z.2}, endpointFourChannelNorm f z
          ∂(volume.prod volume)) ≤
        fullWeightedLevyEnergy f + energyFromWeights primeWeight f := by
  obtain ⟨X, hX, hband⟩ := existing_band_closes_zeta5_form
  refine ⟨X, hX, ?_⟩
  intro x hx hlt f hf
  have h := hband x hx hlt (fun w => Phi w * f w) (polya_mul_isWindow hf)
  rw [all_pieces_agree hx hf] at h
  exact sub_nonneg.mp h

end RHClose.Verification.Zeta5ExistingPieces

#print axioms RHClose.Verification.Zeta5ExistingPieces.all_pieces_agree
#print axioms RHClose.Verification.Zeta5ExistingPieces.existing_band_closes_zeta5_form
#print axioms RHClose.Verification.Zeta5ExistingPieces.existing_band_pays_weyl_norm
#print axioms RHClose.PolyaCutoffMoments.poleMoment_Phi
#print axioms RHClose.PolyaWeightedIdentity.weilForm_eq_polyaWeightedEnergy_sub_correction
