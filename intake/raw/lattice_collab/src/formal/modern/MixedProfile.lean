import LatticeIntegral
import SphereMeasure

/-! Literal ordered two-rotation profiles on the existing probability sphere. -/
noncomputable section
namespace DesertOctavian

/-- The first argument rotates first; the second rotates second. -/
def orderedSphereProfile (x z : VecR) : ClockSphere → ℝ :=
  fun y => fieldNormPoly (leftRotate z (leftRotate x (unweigh y)))

theorem fieldNormPoly_two_rotations (x z y : VecR)
    (hx : 0 < normSq x) (hz : 0 < normSq z) :
    fieldNormPoly (leftRotate z (leftRotate x y)) =
      fieldNormPoly (star z (star x y)) / (normSq z ^ 4 * normSq x ^ 4) := by
  have h8 : (Real.sqrt (normSq x)) ^ 8 = normSq x ^ 4 := by
    calc
      _ = ((Real.sqrt (normSq x)) ^ 2) ^ 4 := by ring
      _ = _ := by rw [Real.sq_sqrt hx.le]
  rw [fieldNormPoly_leftRotate z _ hz, leftRotate, star_smul_right,
    fieldNormPoly_smul, inv_pow, h8]
  ring

theorem orderedSphereProfile_shell_formula {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) (y : ClockSphere) :
    orderedSphereProfile (physicalVec k) (physicalVec l) y =
      fieldNormPoly (star (physicalVec l) (star (physicalVec k) (unweigh y))) /
        (n : ℝ) ^ 8 := by
  unfold orderedSphereProfile
  rw [fieldNormPoly_two_rotations _ _ _
    (physicalVec_norm_pos hn hk) (physicalVec_norm_pos hn hl),
    physicalVec_norm_shell hk, physicalVec_norm_shell hl]
  ring

#print axioms fieldNormPoly_two_rotations
#print axioms orderedSphereProfile_shell_formula
end DesertOctavian
