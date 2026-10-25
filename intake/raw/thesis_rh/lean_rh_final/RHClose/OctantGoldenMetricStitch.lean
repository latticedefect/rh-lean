import RHClose.OctantMatchingEnergy
import RHClose.MetricCovariantGolden

/-!
# OctantGoldenMetricStitch -- matching energy in the golden metric frame

`OctantMatchingEnergy` identifies the normalized jitterbug matching energy
with the transverse `A2` norm.  `MetricCovariantGolden` supplies the triangular
frame whose Euclidean pullback is that same `A2` metric.  This file composes
the two exact statements.

The result is the Lean algebraic core of receipt 347's finite Brandt
embedding.  It does not formalize the receipt's actual 15-dimensional Brandt
matrix or any cofinal Pólya limit.
-/

namespace RHClose.OctantGoldenMetricStitch

open Matrix
open RHClose.OctantUniformQuotient
open RHClose.OctantMatchingEnergy
open RHClose.MetricCovariantGolden

noncomputable section

/-- The two transverse octant coefficients. -/
def transverseVector (q : PhotonGoldenCoords) : Fin 2 → ℝ :=
  ![q.goldenXY, q.goldenYZ]

/-- The same coefficients in the symmetric Euclidean golden frame. -/
def goldenFrameVector (q : PhotonGoldenCoords) : Fin 2 → ℝ :=
  octantToGolden *ᵥ transverseVector q

private theorem sqrt_three_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := by
  exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The octant `A2` norm is twice the Euclidean norm in the golden frame. -/
theorem transverseA2Norm_eq_two_goldenFrame_norm (q : PhotonGoldenCoords) :
    transverseA2Norm q =
      2 * dotProduct (goldenFrameVector q) (goldenFrameVector q) := by
  simp [transverseA2Norm, goldenFrameVector, transverseVector,
    octantToGolden, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sqrt_three_sq]

/-- End-to-end finite stitch: after the combinatorial factor `32`, the
jitterbug matching energy is exactly twice the Euclidean golden-frame norm. -/
theorem normalized_matchingEnergy_eq_two_goldenFrame_norm
    (q : PhotonGoldenCoords) :
    (1 / 32 : ℝ) * goldenMatchingEnergy q =
      2 * dotProduct (goldenFrameVector q) (goldenFrameVector q) := by
  rw [normalized_goldenMatchingEnergy_eq_A2,
    transverseA2Norm_eq_two_goldenFrame_norm]

/-- Equivalently, the raw matching energy is `64` times the Euclidean
golden-frame norm. -/
theorem matchingEnergy_eq_sixtyFour_goldenFrame_norm
    (q : PhotonGoldenCoords) :
    goldenMatchingEnergy q =
      64 * dotProduct (goldenFrameVector q) (goldenFrameVector q) := by
  rw [goldenMatchingEnergy_eq_thirtyTwo_A2,
    transverseA2Norm_eq_two_goldenFrame_norm]
  ring

#print axioms transverseA2Norm_eq_two_goldenFrame_norm
#print axioms normalized_matchingEnergy_eq_two_goldenFrame_norm
#print axioms matchingEnergy_eq_sixtyFour_goldenFrame_norm

end

end RHClose.OctantGoldenMetricStitch
