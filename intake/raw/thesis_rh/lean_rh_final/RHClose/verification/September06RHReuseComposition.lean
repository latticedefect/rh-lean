import RHClose.PolyaWeightedIdentity
import RiemannHypothesis.MatrixBlock
import RiemannHypothesis.TheClose

/-!
Verification-only composition of existing bricks. No new analytic estimate,
production wrapper, Gate import, or claimed progress on the global gap.
The point is that an existing Weil certificate's sign conclusion transfers
directly to the Pólya coordinates; no new weighted norm comparison is needed
for this conclusion. All hypotheses of the old certificate remain required.
-/

namespace RHClose.Verification.RHReuseComposition

open RiemannHypothesis RHClose.PolyaWeightedIdentity
open RHClose.PolyaWeightedEnergyLimit

theorem gap_of_stabilityAt {x : ℝ} (hx : 1 < x)
    (h : WidthInduction.StabilityAt x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    (1 / 8) * polyaVarianceCorrection f ≤ polyaWeightedEnergy f :=
  (weilForm_polya_mul_nonneg_iff_gap hx hf).1 (h _ (polya_mul_isWindow hf))

theorem gap_of_headCertificate {x T : ℝ} (hx : 1 < x) (hT : 0 < T)
    (h : StabilityBand.HeadCertificate x T) {y : ℝ} (hy : 1 < y) (hyx : y ≤ x)
    {f : ℝ → ℝ} (hf : IsWindow y f) :
    (1 / 8) * polyaVarianceCorrection f ≤ polyaWeightedEnergy f :=
  gap_of_stabilityAt hy
    (StabilityBand.stability_band_of_certificate' hx hT h y hy hyx) hf

theorem existing_base_gives_gap_region :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ x : ℝ, 1 < x → x < X₀ →
      ∀ f : ℝ → ℝ, IsWindow x f →
        (1 / 8) * polyaVarianceCorrection f ≤ polyaWeightedEnergy f := by
  obtain ⟨X₀, hX₀, hband⟩ := TheClose.stability_unconditional_band
  exact ⟨X₀, hX₀, fun x hx hlt f hf => gap_of_stabilityAt hx (hband x hx hlt) hf⟩

#print axioms gap_of_stabilityAt
#print axioms gap_of_headCertificate
#print axioms existing_base_gives_gap_region

end RHClose.Verification.RHReuseComposition
