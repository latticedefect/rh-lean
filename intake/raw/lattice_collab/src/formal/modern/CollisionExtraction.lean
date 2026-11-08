import CollisionCore
import ScaledAdjoint
import SemilinearProfile

namespace DesertOctavian.V151

/-- The literal inverse-outer admission operator for all eight Galois labels. -/
def admissionOperator {R : Type*} [Field R] (b a : Fin 8 → R)
    (e d k : Bool) (v : Fin 8 → R) : Fin 8 → R :=
  (-(normSq b)⁻¹) • fieldMul a (V146.galoisMap e d k (V134.outer b v))

/-- Exact identification with the existing negative-epsilon admission operator. -/
theorem admissionOperator_negative {R : Type*} [Field R] (b a v : Fin 8 → R)
    (d k : Bool) :
    admissionOperator b a false d k v = V146.negativeOperator d k b a v := by
  simp only [admissionOperator, V146.negativeOperator, V146.rawNegativeOperator,
    neg_smul, smul_neg]

theorem castQ_injective : Function.Injective castQ := by
  intro x y h
  ext k
  have hk := congrFun h k
  change (x k : ℝ) = (y k : ℝ) at hk
  exact_mod_cast hk

theorem admissionOperator_castQ (b a v : VecQ) (e d k : Bool) :
    admissionOperator (castQ b) (castQ a) e d k (castQ v) =
      castQ (admissionOperator b a e d k v) := by
  have ho : V134.outer (castQ b) (castQ v) = castQ (V134.outer b v) :=
    outerLinear_castQ b v
  simp only [admissionOperator, ho, V150.galoisMap_castQ, fieldMul_ratCast,
    castQ_smul, Rat.cast_neg, Rat.cast_inv]
  change (-(normR (castQ b))⁻¹) • _ = _
  rw [normSq_ratCast]

/-- Removing the normalized outer preserves the literal ordered pair. -/
theorem collision_cancel_outer (b i j v : VecR) (hb : b ≠ 0) :
    collisionLinear b i j (-(normalizedOuterLinear b v)) = normalizedPairLinear i j v := by
  change normalizedPairLinear i j
    (((normalizedOuterLinear b).comp (-normalizedOuterLinear b)) v) = _
  rw [normalizedOuterLinear_inverse_right b (ne_of_gt (normSq_pos b hb))]
  rfl

/-- Representation of the collision map supplies the actual normalized admission equation. -/
theorem admission_eq_pair (b i j a : VecR) (e d k : Bool) (hb : b ≠ 0)
    (hrep : ∀ y, collisionLinear b i j y = fieldMul a (V146.galoisMap e d k y))
    (v : VecR) :
    admissionOperator b a e d k v = (normSq i)⁻¹ • star j (star i v) := by
  calc
    admissionOperator b a e d k v =
        (-(normSq b)⁻¹) • collisionLinear b i j (V134.outer b v) := by
      rw [admissionOperator, hrep]
    _ = collisionLinear b i j ((-(normSq b)⁻¹) • V134.outer b v) := by
      rw [map_smul]
    _ = collisionLinear b i j (-(normalizedOuterLinear b v)) := by
      rw [normalizedOuterLinear_apply, neg_smul]
    _ = normalizedPairLinear i j v := collision_cancel_outer b i j v hb
    _ = _ := normalizedPairLinear_apply i j v

/-- Full-profile collisions with rational data have one fixed rational field-unit representation. -/
theorem actual_collision_representation (b i j : VecQ) (hb : b ≠ 0)
    (hi : 0 < normSq i) (hij : normSq i = normSq j)
    (hN : ∀ y : VecR,
      fieldNormPoly (collisionLinear (castQ b) (castQ i) (castQ j) y) = fieldNormPoly y) :
    ∃ a : VecQ, ∃ e d k : Bool, V138.FieldUnit a ∧
      ∀ y : VecR, collisionLinear (castQ b) (castQ i) (castQ j) y =
        fieldMul (castQ a) (V146.galoisMap e d k y) :=
  V150.rational_linear_profile_representation
    (collisionLinear (castQ b) (castQ i) (castQ j))
    (collisionLinear_rational b i j) (collisionLinear_castQ_isometry b i j hb hi hij) hN

/-- Every actual rational collision supplies the full admission data and its exact scalar. -/
theorem actual_collision_admission (b i j : VecQ) (hb : b ≠ 0)
    (hi : 0 < normSq i) (hij : normSq i = normSq j)
    (hN : ∀ y : VecR,
      fieldNormPoly (collisionLinear (castQ b) (castQ i) (castQ j) y) = fieldNormPoly y) :
    ∃ a : VecQ, ∃ e d k : Bool, V138.FieldUnit a ∧
      (∀ y : VecR, collisionLinear (castQ b) (castQ i) (castQ j) y =
        fieldMul (castQ a) (V146.galoisMap e d k y)) ∧
      (∀ y : VecR, admissionOperator (castQ b) (castQ a) e d k y =
        (normSq (castQ i))⁻¹ • star (castQ j) (star (castQ i) y)) ∧
      (∀ v z : VecR,
        V133.weightedInner (admissionOperator (castQ b) (castQ a) e d k v) z +
        V133.weightedInner v (admissionOperator (castQ b) (castQ a) e d k z) =
          (2 * V133.weightedInner (castQ j) (octConj (castQ i)) / normSq (castQ i)) *
            V133.weightedInner v z) ∧
      V138.ScalarSymmetric (admissionOperator (castQ b) (castQ a) e d k) := by
  obtain ⟨a, e, d, k, hu, hrep⟩ := actual_collision_representation b i j hb hi hij hN
  have heq := admission_eq_pair (castQ b) (castQ i) (castQ j) (castQ a) e d k
    (castQ_ne_zero b hb) hrep
  have hs (v z : VecR) :
      V133.weightedInner (admissionOperator (castQ b) (castQ a) e d k v) z +
      V133.weightedInner v (admissionOperator (castQ b) (castQ a) e d k z) =
        (2 * V133.weightedInner (castQ j) (octConj (castQ i)) / normSq (castQ i)) *
          V133.weightedInner v z := by
    rw [heq v, heq z]
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      scaled_pair_symmetric_part (normSq (castQ i))⁻¹ (castQ i) (castQ j) v z
  exact ⟨a, e, d, k, hu, hrep, heq, hs,
    ⟨2 * V133.weightedInner (castQ j) (octConj (castQ i)) / normSq (castQ i), hs⟩⟩

/-- The same witnesses supply rational admission, with the exact rational scalar. -/
theorem actual_collision_rational_admission (b i j : VecQ) (hb : b ≠ 0)
    (hi : 0 < normSq i) (hij : normSq i = normSq j)
    (hN : ∀ y : VecR,
      fieldNormPoly (collisionLinear (castQ b) (castQ i) (castQ j) y) = fieldNormPoly y) :
    ∃ a : VecQ, ∃ e d k : Bool, V138.FieldUnit a ∧
      (∀ y : VecR, collisionLinear (castQ b) (castQ i) (castQ j) y =
        fieldMul (castQ a) (V146.galoisMap e d k y)) ∧
      (∀ y : VecR, admissionOperator (castQ b) (castQ a) e d k y =
        (normSq (castQ i))⁻¹ • star (castQ j) (star (castQ i) y)) ∧
      (∀ y : VecQ, admissionOperator b a e d k y =
        (normSq i)⁻¹ • star j (star i y)) ∧
      (∀ v z : VecQ, V133.weightedInner (admissionOperator b a e d k v) z +
        V133.weightedInner v (admissionOperator b a e d k z) =
          (2 * V133.weightedInner j (octConj i) / normSq i) * V133.weightedInner v z) ∧
      V138.ScalarSymmetric (admissionOperator b a e d k) := by
  obtain ⟨a, e, d, k, hu, hrep, heqR, _, _⟩ := actual_collision_admission b i j hb hi hij hN
  have heqQ (v : VecQ) : admissionOperator b a e d k v =
      (normSq i)⁻¹ • star j (star i v) := by
    apply castQ_injective
    have h := heqR (castQ v)
    rw [admissionOperator_castQ, ← normalizedPairLinear_apply,
      normalizedPairLinear_castQ] at h
    simpa only [normalizedPairLinear_apply] using h
  have hs (v z : VecQ) : V133.weightedInner (admissionOperator b a e d k v) z +
      V133.weightedInner v (admissionOperator b a e d k z) =
        (2 * V133.weightedInner j (octConj i) / normSq i) * V133.weightedInner v z := by
    rw [heqQ v, heqQ z]
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      scaled_pair_symmetric_part (normSq i)⁻¹ i j v z
  exact ⟨a, e, d, k, hu, hrep, heqR, heqQ, hs,
    ⟨2 * V133.weightedInner j (octConj i) / normSq i, hs⟩⟩

end DesertOctavian.V151
