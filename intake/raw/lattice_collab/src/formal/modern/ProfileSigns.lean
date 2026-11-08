import ProfileCore
import ModulusRigidity
import SignedDescent

namespace DesertOctavian.V149

/-- The full actual profile criterion: two linked signs, uniform in every real input. -/
theorem rational_isometry_profile_iff (T : VecR ≃ₗ[ℝ] VecR)
    (hRat : ∀ x : VecQ, ∃ z : VecQ, T (castQ x) = castQ z)
    (hq : ∀ y, normSq (T y) = normSq y) :
    (∀ y, fieldNormPoly (T y) = fieldNormPoly y) ↔
      ∃ e d : Bool, ∀ y,
        cm2 (T y) = (if e then 1 else -1) * cm2 y ∧
        cm3 (T y) = (if d then 1 else -1) * cm3 y ∧
        cm6 (T y) = (if e then 1 else -1) * (if d then 1 else -1) * cm6 y := by
  constructor
  · intro hp
    obtain ⟨e, d, hmatch⟩ := real_profile_modulus_match T hq hp
    exact ⟨e, d, modulus_match_linked_signs T hRat e d hmatch⟩
  · rintro ⟨e, d, hs⟩ y
    obtain ⟨h2, h3, h6⟩ := hs y
    exact fieldNormPoly_of_linked_signs (T y) y e d (hq y) h2 h3 h6

theorem rational_linear_profile_iff (T : VecR →ₗ[ℝ] VecR)
    (hRat : ∀ x : VecQ, ∃ z : VecQ, T (castQ x) = castQ z)
    (hq : ∀ y, normSq (T y) = normSq y) :
    (∀ y, fieldNormPoly (T y) = fieldNormPoly y) ↔
      ∃ e d : Bool, ∀ y,
        cm2 (T y) = (if e then 1 else -1) * cm2 y ∧
        cm3 (T y) = (if d then 1 else -1) * cm3 y ∧
        cm6 (T y) = (if e then 1 else -1) * (if d then 1 else -1) * cm6 y :=
  rational_isometry_profile_iff (physicalIsometryEquiv T hq) hRat hq

theorem continuous_normSq : Continuous (normSq : VecR → ℝ) := by
  unfold normSq
  fun_prop

/-- Preserving the physical form over rationals already forces preservation over reals. -/
theorem rationalMatrixReal_isometry (M : Matrix (Fin 8) (Fin 8) ℚ)
    (hq : ∀ x : VecQ, normSq (M.mulVec x) = normSq x) :
    ∀ y, normSq (rationalMatrixReal M y) = normSq y := by
  have ht : Continuous (rationalMatrixReal M) :=
    (rationalMatrixReal M).continuous_of_finiteDimensional
  have heq : (fun y => normSq (rationalMatrixReal M y)) = (normSq : VecR → ℝ) := by
    apply denseRange_castQ.equalizer (continuous_normSq.comp ht) continuous_normSq
    funext x
    change normSq (rationalMatrixReal M (castQ x)) = normSq (castQ x)
    rw [rationalMatrixReal_castQ]
    change normR (castQ (M.mulVec x)) = normR (castQ x)
    rw [normSq_ratCast, normSq_ratCast, hq]
  exact congr_fun heq

/-- Original-coordinate rational-matrix endpoint with no real-isometry or inverse premise. -/
theorem rational_matrix_profile_iff (M : Matrix (Fin 8) (Fin 8) ℚ)
    (hq : ∀ x : VecQ, normSq (M.mulVec x) = normSq x) :
    (∀ y : VecR, fieldNormPoly (rationalMatrixReal M y) = fieldNormPoly y) ↔
      ∃ e d : Bool, ∀ y : VecR,
        cm2 (rationalMatrixReal M y) = (if e then 1 else -1) * cm2 y ∧
        cm3 (rationalMatrixReal M y) = (if d then 1 else -1) * cm3 y ∧
        cm6 (rationalMatrixReal M y) =
          (if e then 1 else -1) * (if d then 1 else -1) * cm6 y :=
  rational_linear_profile_iff (rationalMatrixReal M)
    (rationalMatrixReal_rational M) (rationalMatrixReal_isometry M hq)

end DesertOctavian.V149
