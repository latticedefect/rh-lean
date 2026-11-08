import BalancedPlane

namespace DesertOctavian.V134

variable {R : Type*} [CommRing R]

theorem circle_cm2 (x y : R) (v : Fin 8 → R) :
    cm2 (fieldMul (circle x y) v) = (x^2+y^2)*cm2 v := by
  simp only [cm2, fieldMul, circle, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem circle_cm3 (x y : R) (v : Fin 8 → R) :
    cm3 (fieldMul (circle x y) v) = (x^2+y^2)*cm3 v := by
  simp only [cm3, fieldMul, circle, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem circle_cm6 (x y : R) (v : Fin 8 → R) :
    cm6 (fieldMul (circle x y) v) = (x^2+y^2)*cm6 v := by
  simp only [cm6, fieldMul, circle, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The literal coordinate field-norm polynomial is preserved by a unit circle multiplier. -/
theorem circle_fieldNormPoly (x y : R) (v : Fin 8 → R) (hxy : x^2+y^2=1) :
    fieldNormPoly (fieldMul (circle x y) v) = fieldNormPoly v := by
  simp only [fieldNormPoly, circle_norm, circle_cm2, circle_cm3, circle_cm6,
    hxy, one_mul]

theorem h_twice (v : Fin 8 → R) : star h (star h v) = -v := by
  funext k
  fin_cases k <;> simp [h, star, Matrix.cons_val]

theorem outer_smul (b v : Fin 8 → R) (c : R) :
    outer b (c • v) = c • outer b v := by
  simp only [outer, star_smul_right]

/-- The actual unnormalized outer operator has square minus its norm squared. -/
theorem outer_square (b v : Fin 8 → R) :
    outer b (outer b v) = (-(normSq b)^2) • v := by
  simp only [outer, star_octConj_left, star_smul_right, h_twice]
  have hn (z : Fin 8 → R) : star b (-z) = -star b z := by
    simpa only [neg_one_smul] using star_smul_right (-1 : R) b z
  rw [hn, star_octConj_right]
  simp only [smul_neg, smul_smul, neg_smul, pow_two]

noncomputable def normalizedActualOuter (b v : VecR) : VecR :=
  (normSq b)⁻¹ • outer b v

theorem normalized_twist_composition (b v : VecR) (x y : ℝ) (hb : b ≠ 0) :
    normalizedOuter b x y (normalizedActualOuter b v) = -fieldMul (circle x y) v := by
  have hq : normSq b ≠ 0 := ne_of_gt (normSq_pos b hb)
  rw [normalizedOuter_apply, normalizedActualOuter, outer_smul, outer_square]
  change (normSq b)⁻¹ • circleLinear x y
    ((normSq b)⁻¹ • ((-(normSq b)^2) • v)) = _
  rw [map_smul, map_smul, smul_smul, smul_smul]
  have hs : (normSq b)⁻¹ * (normSq b)⁻¹ * (-(normSq b)^2) = -1 := by
    field_simp [hq]
  rw [hs, neg_one_smul]
  rfl

/-- Direct construction of a full polynomial-profile collision; no converse
    classification of profile preservers is used. -/
theorem normalized_twist_profile (b v : VecR) (x y : ℝ)
    (hb : b ≠ 0) (hxy : x^2+y^2=1) :
    fieldNormPoly (normalizedOuter b x y (normalizedActualOuter b v)) =
      fieldNormPoly v := by
  rw [normalized_twist_composition b v x y hb, fieldNormPoly_neg,
    circle_fieldNormPoly x y v hxy]

/-- Every input in the proved represented plane gives an actual profile collision. -/
theorem represented_plane_profile (s u t w x y : ℝ) (i v : VecR)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : x^2+y^2=1) (hi : i ≠ 0)
    (hp : ∃ a c : ℝ, i = a • octConj (leftFactor s t) + c • rightFactor u w x y) :
    fieldNormPoly ((normSq i)⁻¹ •
      star (normalizedOuter (quaternion s u t w) x y (octConj i))
        (star i (normalizedActualOuter (quaternion s u t w) v))) = fieldNormPoly v := by
  rw [(represented_input_iff_plane s u t w x y i hb hbal hxy hi).mpr hp]
  exact normalized_twist_profile _ v x y hb hxy

end DesertOctavian.V134
