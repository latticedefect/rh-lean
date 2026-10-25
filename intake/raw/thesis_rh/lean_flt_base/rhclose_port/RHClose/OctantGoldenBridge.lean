import RHClose.GoldenEighth
import RHClose.GoldenWeylVarianceDensity

/-!
# OctantGoldenBridge -- three orthogonal axes, eight spherical chambers, and the golden phase

Three mutually orthogonal great-circle planes divide the unit sphere into eight
congruent right spherical triangles.  Each triangle has angles
`pi/2, pi/2, pi/2`; Gauss--Bonnet identifies its area with its spherical
excess, hence with `pi/2`.  Dividing by the sphere area `4*pi` gives `1/8`.

The eight chambers have sign labels `(Fin 3 -> Bool)`, exactly the
`{+1,-1}^3` face-label space used by Chapter 4 receipt 188.  This module
records the normalization and its exact equality with the already formalized
golden orbit phase at Hecke prime `q=2`.  It also records the complete
three-axis square: the common `[111]` component cancels and only the
two-dimensional transverse plane remains.

This is an exact normalization/finite-geometry bridge.  It does not prove
that a physical packing realizes the Pólya energy inequality, nor does it
prove RH.  The use of spherical excess as area is the classical unit-sphere
Gauss--Bonnet theorem; below we formalize the resulting exact algebra.
-/

namespace RHClose.OctantGoldenBridge

open RHClose.GoldenEighth
open MeasureTheory ProbabilityTheory

noncomputable section

/-- A spherical octant is labeled by the signs of three orthogonal
coordinates. -/
abbrev Octant := Fin 3 → Bool

/-- Three independent signs give exactly eight spherical chambers. -/
theorem card_octant : Fintype.card Octant = 8 := by
  decide

/-- Spherical excess of a triangle with angles `a,b,c` on the unit sphere. -/
def sphericalExcess (a b c : ℝ) : ℝ := a + b + c - Real.pi

/-- A triangle with three right spherical angles has excess `pi/2`. -/
theorem three_right_angles_excess :
    sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) =
      Real.pi / 2 := by
  unfold sphericalExcess
  ring

/-- Eight right spherical octants exhaust the unit-sphere area `4*pi`. -/
theorem eight_octant_excess_eq_sphere_area :
    8 * sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) =
      4 * Real.pi := by
  rw [three_right_angles_excess]
  ring

/-- The Gauss--Bonnet area fraction of one spherical octant is exactly
`1/8`. -/
theorem spherical_octant_fraction_eq_eighth :
    sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) /
        (4 * Real.pi) = 1 / 8 := by
  rw [three_right_angles_excess]
  field_simp [ne_of_gt Real.pi_pos]
  norm_num

/-- The spherical-octant fraction and the golden orbit-trace phase are the
same exact scalar.  The two derivations remain logically independent. -/
theorem spherical_octant_fraction_eq_goldenPhase :
    sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) /
        (4 * Real.pi) = orbitTraceCosSq (-1) 2 := by
  rw [spherical_octant_fraction_eq_eighth,
    orbitTraceCosSq_neg_one_two]

/-- The same scalar is the inverse squared Ramanujan edge scale at the unique
prime in the golden window. -/
theorem spherical_octant_fraction_eq_inverseEdgeSquare :
    sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) /
        (4 * Real.pi) = inverseEdgeSquare 2 := by
  rw [spherical_octant_fraction_eq_eighth]
  norm_num [inverseEdgeSquare]

/-- The already-constructed four-channel endpoint wave is exactly one
spherical octant of the Pólya variance.  This is the continuum normalization
stitch; it does not assert that the arithmetic packing pays this norm. -/
theorem oriented_fourChannel_eq_sphericalOctant_variance
    {f : ℝ → ℝ}
    (hf : MemLp f 2 RHClose.PolyaProbability.polyaMeasure) :
    (∫ z : ℝ × ℝ in {z | z.1 < z.2},
        RHClose.GoldenWeylVarianceDensity.endpointFourChannelNorm f z
          ∂(volume.prod volume)) =
      (sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) /
          (4 * Real.pi)) *
        variance f RHClose.PolyaProbability.polyaMeasure := by
  rw [RHClose.GoldenWeylVarianceDensity.oriented_endpointFourChannelNorm_eq_eighth_variance hf,
    spherical_octant_fraction_eq_eighth]
  ring

/-- Equivalently, the same continuum norm is the golden orbit phase times
the Pólya variance. -/
theorem oriented_fourChannel_eq_goldenPhase_variance
    {f : ℝ → ℝ}
    (hf : MemLp f 2 RHClose.PolyaProbability.polyaMeasure) :
    (∫ z : ℝ × ℝ in {z | z.1 < z.2},
        RHClose.GoldenWeylVarianceDensity.endpointFourChannelNorm f z
          ∂(volume.prod volume)) =
      orbitTraceCosSq (-1) 2 *
        variance f RHClose.PolyaProbability.polyaMeasure := by
  rw [RHClose.GoldenWeylVarianceDensity.oriented_endpointFourChannelNorm_eq_eighth_variance hf,
    orbitTraceCosSq_neg_one_two]
  ring

/-- The complete three-axis squared wave.  Its common `[111]` component
cancels exactly, leaving three times the transverse energy. -/
theorem three_axis_complete_square (a b c : ℝ) :
    (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 =
      3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 := by
  ring

/-- Complex-amplitude form of the same complete-square identity. -/
theorem three_axis_complete_normSq (a b c : ℂ) :
    Complex.normSq (a - b) + Complex.normSq (b - c) +
        Complex.normSq (c - a) =
      3 * (Complex.normSq a + Complex.normSq b + Complex.normSq c) -
        Complex.normSq (a + b + c) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im]
  ring

#print axioms card_octant
#print axioms three_right_angles_excess
#print axioms eight_octant_excess_eq_sphere_area
#print axioms spherical_octant_fraction_eq_eighth
#print axioms spherical_octant_fraction_eq_goldenPhase
#print axioms spherical_octant_fraction_eq_inverseEdgeSquare
#print axioms oriented_fourChannel_eq_sphericalOctant_variance
#print axioms oriented_fourChannel_eq_goldenPhase_variance
#print axioms three_axis_complete_square
#print axioms three_axis_complete_normSq

end

end RHClose.OctantGoldenBridge
