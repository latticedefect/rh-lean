import ClockAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace DesertOctavian.V149

/-- Real extension of an actual rational matrix in the original PB coordinates. -/
noncomputable def rationalMatrixReal (M : Matrix (Fin 8) (Fin 8) ℚ) : VecR →ₗ[ℝ] VecR :=
  (M.map (Rat.castHom ℝ)).mulVecLin

theorem rationalMatrixReal_apply (M : Matrix (Fin 8) (Fin 8) ℚ) (y : VecR) (i : Fin 8) :
    rationalMatrixReal M y i = ∑ j, (M i j : ℝ) * y j := rfl

theorem rationalMatrixReal_castQ (M : Matrix (Fin 8) (Fin 8) ℚ) (x : VecQ) :
    rationalMatrixReal M (castQ x) = castQ (M.mulVec x) := by
  funext i
  simp [rationalMatrixReal_apply, castQ, Matrix.mulVec, dotProduct]

theorem rationalMatrixReal_rational (M : Matrix (Fin 8) (Fin 8) ℚ) :
    ∀ x : VecQ, ∃ z : VecQ, rationalMatrixReal M (castQ x) = castQ z := by
  intro x
  exact ⟨M.mulVec x, rationalMatrixReal_castQ M x⟩

/-- Physical norm preservation forces invertibility; no inverse is postulated. -/
theorem physical_isometry_injective (T : VecR →ₗ[ℝ] VecR)
    (hq : ∀ y, normSq (T y) = normSq y) : Function.Injective T := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply (normSq_eq_zero_iff (x - y)).mp
  rw [← hq, map_sub, hxy, sub_self]
  exact (normSq_eq_zero_iff 0).mpr rfl

noncomputable def physicalIsometryEquiv (T : VecR →ₗ[ℝ] VecR)
    (hq : ∀ y, normSq (T y) = normSq y) : VecR ≃ₗ[ℝ] VecR :=
  LinearEquiv.ofBijective T
    ⟨physical_isometry_injective T hq,
      LinearMap.surjective_of_injective (physical_isometry_injective T hq)⟩

theorem physicalIsometryEquiv_apply (T : VecR →ₗ[ℝ] VecR)
    (hq : ∀ y, normSq (T y) = normSq y) (y : VecR) :
    physicalIsometryEquiv T hq y = T y := rfl

/-- Linked signs suffice for the original degree-eight profile, pointwise. -/
theorem fieldNormPoly_of_linked_signs (u v : VecR) (e d : Bool)
    (hq : normSq u = normSq v)
    (h2 : cm2 u = (if e then 1 else -1) * cm2 v)
    (h3 : cm3 u = (if d then 1 else -1) * cm3 v)
    (h6 : cm6 u = (if e then 1 else -1) * (if d then 1 else -1) * cm6 v) :
    fieldNormPoly u = fieldNormPoly v := by
  unfold fieldNormPoly
  rw [hq, h2, h3, h6]
  cases e <;> cases d <;> norm_num <;> ring

end DesertOctavian.V149
