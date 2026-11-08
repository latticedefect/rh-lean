import Collision

/-! The literal normalized collision operator on the original PB coordinates.
Linearity, physical norm preservation, inverses and rationality are derived
from the actual octavian multiplication laws. -/
namespace DesertOctavian.V151

section Ring

variable {R : Type*} [CommRing R]

def outerLinear (b : Fin 8 → R) : (Fin 8 → R) →ₗ[R] (Fin 8 → R) where
  toFun := V134.outer b
  map_add' := by
    intro u v
    simp only [V134.outer, star_add_right]
  map_smul' := by
    intro a v
    simp only [V134.outer, star_smul_right, RingHom.id_apply]

theorem outerLinear_apply (b v : Fin 8 → R) :
    outerLinear b v = V134.outer b v := rfl

end Ring

section Field

variable {R : Type*} [Field R]

def normalizedOuterLinear (b : Fin 8 → R) : (Fin 8 → R) →ₗ[R] (Fin 8 → R) :=
  (normSq b)⁻¹ • outerLinear b

/-- The input factor is i and the outer left factor is j. -/
def normalizedPairLinear (i j : Fin 8 → R) : (Fin 8 → R) →ₗ[R] (Fin 8 → R) :=
  (normSq i)⁻¹ • V133.pairOperator j (octConj i)

def collisionLinear (b i j : Fin 8 → R) : (Fin 8 → R) →ₗ[R] (Fin 8 → R) :=
  (normalizedPairLinear i j).comp (normalizedOuterLinear b)

theorem normalizedOuterLinear_apply (b v : Fin 8 → R) :
    normalizedOuterLinear b v = (normSq b)⁻¹ • V134.outer b v := rfl

theorem normalizedPairLinear_apply (i j v : Fin 8 → R) :
    normalizedPairLinear i j v = (normSq i)⁻¹ • star j (star i v) := by
  simp only [normalizedPairLinear, LinearMap.smul_apply, V133.pairOperator_apply,
    octConj_involutive]

theorem collisionLinear_apply (b i j v : Fin 8 → R) :
    collisionLinear b i j v =
      (normSq i)⁻¹ • star j (star i (normalizedOuterLinear b v)) := by
  rw [collisionLinear, LinearMap.comp_apply, normalizedPairLinear_apply]

theorem normalizedOuterLinear_norm (b v : Fin 8 → R) (hb : normSq b ≠ 0) :
    normSq (normalizedOuterLinear b v) = normSq v := by
  rw [normalizedOuterLinear_apply, normSq_smul, V134.outer_norm]
  field_simp [hb]

theorem normalizedPairLinear_norm (i j v : Fin 8 → R)
    (hi : normSq i ≠ 0) (hij : normSq i = normSq j) :
    normSq (normalizedPairLinear i j v) = normSq v := by
  rw [normalizedPairLinear_apply, normSq_smul, normSq_star, normSq_star, ← hij]
  field_simp [hi]

/-- The normalized outer has square minus the identity whenever its norm is nonzero. -/
theorem normalizedOuterLinear_square (b : Fin 8 → R) (hb : normSq b ≠ 0) :
    (normalizedOuterLinear b).comp (normalizedOuterLinear b) = -LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, normalizedOuterLinear_apply, V134.outer_smul,
    V134.outer_square, smul_smul, LinearMap.neg_apply, LinearMap.id_apply]
  have hs : (normSq b)⁻¹ * ((normSq b)⁻¹ * (-(normSq b)^2)) = -1 := by
    field_simp [hb]
  rw [hs, neg_one_smul]

theorem normalizedOuterLinear_inverse_left (b : Fin 8 → R) (hb : normSq b ≠ 0) :
    (-normalizedOuterLinear b).comp (normalizedOuterLinear b) = LinearMap.id := by
  rw [LinearMap.neg_comp, normalizedOuterLinear_square b hb, neg_neg]

theorem normalizedOuterLinear_inverse_right (b : Fin 8 → R) (hb : normSq b ≠ 0) :
    (normalizedOuterLinear b).comp (-normalizedOuterLinear b) = LinearMap.id := by
  rw [LinearMap.comp_neg, normalizedOuterLinear_square b hb, neg_neg]

end Field

theorem normalizedOuterLinear_eq_actual (b v : VecR) :
    normalizedOuterLinear b v = V134.normalizedActualOuter b v := rfl

theorem collisionLinear_isometry (b i j : VecR) (hb : b ≠ 0)
    (hi : 0 < normSq i) (hij : normSq i = normSq j) (v : VecR) :
    normSq (collisionLinear b i j v) = normSq v := by
  rw [collisionLinear, LinearMap.comp_apply,
    normalizedPairLinear_norm i j _ (ne_of_gt hi) hij,
    normalizedOuterLinear_norm b v (ne_of_gt (normSq_pos b hb))]

theorem octConj_castQ (v : VecQ) : octConj (castQ v) = castQ (octConj v) := by
  ext k
  fin_cases k <;> simp [castQ, octConj]

theorem castQ_h : castQ (V134.h : VecQ) = (V134.h : VecR) := by
  ext k
  fin_cases k <;> simp [castQ, V134.h]

theorem castQ_smul (a : ℚ) (v : VecQ) :
    castQ (a • v) = (a : ℝ) • castQ v := by
  ext k
  simp [castQ]

theorem outerLinear_castQ (b v : VecQ) :
    outerLinear (castQ b) (castQ v) = castQ (outerLinear b v) := by
  simp only [outerLinear_apply, V134.outer, octConj_castQ, ← castQ_h, star_ratCast]

theorem normalizedOuterLinear_castQ (b v : VecQ) :
    normalizedOuterLinear (castQ b) (castQ v) = castQ (normalizedOuterLinear b v) := by
  change (normSq (castQ b))⁻¹ • outerLinear (castQ b) (castQ v) = _
  rw [outerLinear_castQ]
  change (normR (castQ b))⁻¹ • castQ (outerLinear b v) = _
  rw [normSq_ratCast]
  simp only [normalizedOuterLinear, LinearMap.smul_apply, castQ_smul, Rat.cast_inv]

theorem normalizedPairLinear_castQ (i j v : VecQ) :
    normalizedPairLinear (castQ i) (castQ j) (castQ v) =
      castQ (normalizedPairLinear i j v) := by
  simp only [normalizedPairLinear_apply, star_ratCast, castQ_smul]
  change (normR (castQ i))⁻¹ • _ = _
  rw [normSq_ratCast, Rat.cast_inv]

theorem collisionLinear_castQ (b i j v : VecQ) :
    collisionLinear (castQ b) (castQ i) (castQ j) (castQ v) =
      castQ (collisionLinear b i j v) := by
  simp only [collisionLinear, LinearMap.comp_apply, normalizedOuterLinear_castQ,
    normalizedPairLinear_castQ]

theorem collisionLinear_rational (b i j : VecQ) :
    ∀ v : VecQ, ∃ z : VecQ,
      collisionLinear (castQ b) (castQ i) (castQ j) (castQ v) = castQ z := by
  intro v
  exact ⟨collisionLinear b i j v, collisionLinear_castQ b i j v⟩

theorem castQ_ne_zero (b : VecQ) (hb : b ≠ 0) : castQ b ≠ 0 := by
  intro h
  apply hb
  ext k
  have hk := congrFun h k
  change (b k : ℝ) = 0 at hk
  exact_mod_cast hk

/-- Physical isometry on every real input follows from rational collision data. -/
theorem collisionLinear_castQ_isometry (b i j : VecQ) (hb : b ≠ 0)
    (hi : 0 < normSq i) (hij : normSq i = normSq j) (v : VecR) :
    normSq (collisionLinear (castQ b) (castQ i) (castQ j) v) = normSq v := by
  apply collisionLinear_isometry (castQ b) (castQ i) (castQ j) (castQ_ne_zero b hb)
  · change 0 < normR (castQ i)
    rw [normSq_ratCast]
    exact_mod_cast hi
  · change normR (castQ i) = normR (castQ j)
    rw [normSq_ratCast, normSq_ratCast, hij]

end DesertOctavian.V151
