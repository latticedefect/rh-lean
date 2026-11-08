import FieldGalois
import PlaneOrientation
import ProfileSigns

namespace DesertOctavian.V150

/-- The actual multiplicative identity in rational PB coordinates. -/
def fieldOneQ : VecQ := ![1, 0, 0, 0, 0, 0, 0, 0]

theorem castQ_fieldOne : castQ fieldOneQ = realAxis := by
  ext i
  fin_cases i <;> norm_num [castQ, fieldOneQ, realAxis, Fin.isValue]

/-- Rationality and one matched physical modulus determine the full semilinear map. -/
theorem rational_matched_place_representation (T : VecR →ₗ[ℝ] VecR)
    (hRat : ∀ x : VecQ, ∃ z : VecQ, T (castQ x) = castQ z)
    (e d : Bool)
    (hmatch : ∀ y, V149.placeModulus (true, true) (T y) =
      V149.placeModulus (e, d) y) :
    ∃ a : VecQ, ∃ k : Bool, V138.FieldUnit a ∧
      ∀ y : VecR, T y = fieldMul (castQ a) (V146.galoisMap e d k y) := by
  obtain ⟨hnorm, k, horient⟩ := matched_place_orientation T (e, d) hmatch
  obtain ⟨a, ha⟩ := hRat fieldOneQ
  rw [castQ_fieldOne] at ha
  have hunit : V138.FieldUnit a := by
    apply fieldUnit_of_place_norm
    rw [← ha]
    exact hnorm
  have hreal (y : VecR) : V149.placeReal (true, true) (T y) =
      V149.placeReal (true, true) (fieldMul (castQ a) (V146.galoisMap e d k y)) := by
    rw [placeReal_fieldMul, placeReal_galoisMap, placeImag_galoisMap]
    have h := (horient y).1
    rw [ha] at h
    simpa only [V146.galoisSign, mul_assoc, mul_left_comm, mul_comm, add_comm] using h
  have himag (y : VecR) : V149.placeImag (true, true) (T y) =
      V149.placeImag (true, true) (fieldMul (castQ a) (V146.galoisMap e d k y)) := by
    rw [placeImag_fieldMul, placeReal_galoisMap, placeImag_galoisMap]
    have h := (horient y).2
    rw [ha] at h
    simpa only [V146.galoisSign, mul_assoc, mul_left_comm, mul_comm, add_comm] using h
  have hrational (x : VecQ) :
      T (castQ x) = fieldMul (castQ a) (V146.galoisMap e d k (castQ x)) := by
    obtain ⟨z, hz⟩ := hRat x
    have hc : fieldMul (castQ a) (V146.galoisMap e d k (castQ x)) =
        castQ (fieldMul a (V146.galoisMap e d k x)) := by
      rw [galoisMap_castQ, fieldMul_ratCast]
    rw [hz, hc]
    apply congrArg castQ
    apply rational_place_injective
    · simpa only [hz, hc] using hreal (castQ x)
    · simpa only [hz, hc] using himag (castQ x)
  refine ⟨a, k, hunit, ?_⟩
  have heq : (fun y => T y) =
      (fun y => fieldMul (castQ a) (V146.galoisMap e d k y)) := by
    apply V149.denseRange_castQ.equalizer T.continuous_of_finiteDimensional
      (continuous_fieldGalois (castQ a) e d k)
    funext x
    exact hrational x
  exact congr_fun heq

/-- Full-profile symmetry on the actual rational PB space is semilinear. -/
theorem rational_linear_profile_representation (T : VecR →ₗ[ℝ] VecR)
    (hRat : ∀ x : VecQ, ∃ z : VecQ, T (castQ x) = castQ z)
    (hq : ∀ y, normSq (T y) = normSq y)
    (hN : ∀ y, fieldNormPoly (T y) = fieldNormPoly y) :
    ∃ a : VecQ, ∃ e d k : Bool, V138.FieldUnit a ∧
      ∀ y : VecR, T y = fieldMul (castQ a) (V146.galoisMap e d k y) := by
  obtain ⟨e, d, hm⟩ := V149.real_profile_modulus_match
    (V149.physicalIsometryEquiv T hq) hq hN
  have hm' : ∀ y, V149.placeModulus (true, true) (T y) =
      V149.placeModulus (e, d) y := by
    simpa only [V149.placeModulus, V149.placeA, V149.placeB, ↓reduceIte,
      V149.physicalIsometryEquiv_apply] using hm
  obtain ⟨a, k, hu, heq⟩ := rational_matched_place_representation T hRat e d hm'
  exact ⟨a, e, d, k, hu, heq⟩

/-- Every rational matrix symmetry has field-unit-times-Galois representation. -/
theorem rational_matrix_profile_representation (M : Matrix (Fin 8) (Fin 8) ℚ)
    (hq : ∀ x : VecQ, normSq (M.mulVec x) = normSq x)
    (hN : ∀ y : VecR, fieldNormPoly (V149.rationalMatrixReal M y) = fieldNormPoly y) :
    ∃ a : VecQ, ∃ e d k : Bool, V138.FieldUnit a ∧
      ∀ y : VecR, V149.rationalMatrixReal M y =
        fieldMul (castQ a) (V146.galoisMap e d k y) :=
  rational_linear_profile_representation (V149.rationalMatrixReal M)
    (V149.rationalMatrixReal_rational M) (V149.rationalMatrixReal_isometry M hq) hN

end DesertOctavian.V150
