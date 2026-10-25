import RHClose.OctantGoldenBridge
import RHClose.InvolutedBornWave

/-!
# OctantCompleteWaveStitch -- the spherical octant normalizes the complete wave

Three mutually orthogonal great-circle planes cut the unit sphere into eight
congruent right spherical triangles.  `OctantGoldenBridge` proves that the
area fraction of one chamber is exactly `1/8`.  This file composes that
geometric identity with the complete Born-wave identities.

The resulting endpoint formula no longer needs two roots of the golden
polynomial as hypotheses: the spherical octant supplies the same coefficient
directly.  This removes one finite normalization premise.  It does not identify
the finite photon load with the continuum Polya variance, and hence does not
prove RH.
-/

namespace RHClose.OctantCompleteWaveStitch

open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.GlobalBornSquareChannel
open RHClose.OctantGoldenBridge
open Matrix
open MeasureTheory ProbabilityTheory

noncomputable section

variable {H p : ℕ}

/-- The octant fraction turns the complete Born photon load into exactly one
eighth of the full all-cross-term Eichler height Gram. -/
theorem octantFraction_mul_photonLoad_eq_eighth_heightGram
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (psi : Fin H → ℝ) :
    sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) /
          (4 * Real.pi) *
        weightedPhotonLoad (fun i => 1 / M.weight i)
          (completeHeckeWave S support coefficient psi) =
      (1 / 8 : ℝ) *
        (∑ m ∈ support, ∑ n ∈ support, coefficient m * coefficient n *
          RHClose.DeBruijnBudget.heightGram M.toHeckeInnerProduct psi m n) := by
  rw [spherical_octant_fraction_eq_eighth,
    completeWave_photonLoad_eq_heightGram]

/-- On a simultaneous Hecke eigenline, the same geometric octant produces
one eighth of the complete eigenpacket square. -/
theorem octantFraction_mul_photonLoad_eigen_sq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient lambda : ℕ → ℝ) (psi : Fin H → ℝ)
    (heigen : ∀ n ∈ support,
      realHeckeMatrix S n *ᵥ psi = lambda n • psi) :
    sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) /
          (4 * Real.pi) *
        weightedPhotonLoad (fun i => 1 / M.weight i)
          (completeHeckeWave S support coefficient psi) =
      (1 / 8 : ℝ) *
        ((∑ n ∈ support, coefficient n * lambda n) ^ 2 *
          M.toHeckeInnerProduct.ip psi psi) := by
  rw [spherical_octant_fraction_eq_eighth,
    completeWave_photonLoad_eigen_sq S M support coefficient lambda psi heigen]

/-- All endpoint signs give the same positive octant-normalized photon load.
Unlike the golden-root version, this statement has no polynomial-root or
distinct-root hypotheses: only the actual endpoint eigenvalue and
`epsilon^2 = 1` remain. -/
theorem octantFraction_mul_photonLoad_eq_signed_eighth_interference
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (weight : Fin H → ℝ) (psi : Fin H → ℝ)
    (epsilon : ℝ)
    (hendpoint : realHeckeMatrix S p *ᵥ psi = epsilon • psi)
    (hepsilon : epsilon ^ 2 = 1) :
    sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) /
          (4 * Real.pi) *
        weightedPhotonLoad weight (completeHeckeWave S support coefficient psi) =
      (epsilon / 8) *
        weightedPairing weight (completeHeckeWave S support coefficient psi)
          (realHeckeMatrix S p *ᵥ completeHeckeWave S support coefficient psi) := by
  rw [spherical_octant_fraction_eq_eighth,
    completeWave_photonLoad_eq_normSquare,
    completeWave_endpoint_interference_eigen
      S support coefficient weight psi epsilon hendpoint]
  calc
    (1 / 8 : ℝ) * weightedNormSquare weight
        (completeHeckeWave S support coefficient psi) =
      (epsilon ^ 2 / 8) * weightedNormSquare weight
        (completeHeckeWave S support coefficient psi) := by rw [hepsilon]
    _ = (epsilon / 8) *
        (epsilon * weightedNormSquare weight
          (completeHeckeWave S support coefficient psi)) := by ring

/-- The still-missing finite-to-continuum transport is now an exact iff:
matching the octant-normalized complete Born load to the oriented four-channel
norm is equivalent to matching the unscaled photon load to the full Polya
variance.  Thus the spherical coefficient itself contributes no remaining
analytic assumption. -/
theorem octantCompleteWave_eq_fourChannel_iff_photonLoad_eq_variance
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (psi : Fin H → ℝ)
    {f : ℝ → ℝ}
    (hf : MemLp f 2 RHClose.PolyaProbability.polyaMeasure) :
    (sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) /
          (4 * Real.pi) *
        weightedPhotonLoad (fun i => 1 / M.weight i)
          (completeHeckeWave S support coefficient psi) =
      ∫ z : ℝ × ℝ in {z | z.1 < z.2},
        RHClose.GoldenWeylVarianceDensity.endpointFourChannelNorm f z
          ∂(volume.prod volume)) ↔
      weightedPhotonLoad (fun i => 1 / M.weight i)
          (completeHeckeWave S support coefficient psi) =
        variance f RHClose.PolyaProbability.polyaMeasure := by
  rw [spherical_octant_fraction_eq_eighth,
    RHClose.GoldenWeylVarianceDensity.oriented_endpointFourChannelNorm_eq_eighth_variance hf]
  constructor <;> intro h <;> linarith

#print axioms octantFraction_mul_photonLoad_eq_eighth_heightGram
#print axioms octantFraction_mul_photonLoad_eigen_sq
#print axioms octantFraction_mul_photonLoad_eq_signed_eighth_interference
#print axioms octantCompleteWave_eq_fourChannel_iff_photonLoad_eq_variance

end

end RHClose.OctantCompleteWaveStitch
