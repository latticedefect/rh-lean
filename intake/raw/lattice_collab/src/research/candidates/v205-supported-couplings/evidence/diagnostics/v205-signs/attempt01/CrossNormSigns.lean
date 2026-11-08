import ProfileSigns
import ClockGeometry

namespace DesertOctavian.V205

open V149

theorem embeddingModulus_smul (a b c : ℝ) (v : VecR) :
    embeddingModulus a b (c • v) = c ^ 2 * embeddingModulus a b v := by
  simp only [embeddingModulus, Pi.smul_apply, smul_eq_mul]
  ring

theorem embeddingModulus_leftRotate (a b : ℝ) (x v : VecR)
    (hx : 0 < normSq x) :
    embeddingModulus a b (leftRotate x v) =
      embeddingModulus a b (star x v) / normSq x := by
  rw [leftRotate, embeddingModulus_smul, inv_pow, Real.sq_sqrt hx.le]
  exact mul_comm _ _

/-- Real kernel rigidity is used before rational descent, so no rationality
of the square-root-normalized relative map is assumed. -/
theorem cross_norm_modulus_match (x y : VecR)
    (hx : 0 < normSq x) (hy : 0 < normSq y)
    (hp : ∀ v, fieldNormPoly (leftRotate x v) = fieldNormPoly (leftRotate y v)) :
    ∃ e d : Bool, ∀ v,
      normSq x * embeddingModulus (Real.sqrt 2) (Real.sqrt 3) (star y v) =
      normSq y * embeddingModulus (if e then Real.sqrt 2 else -Real.sqrt 2)
        (if d then Real.sqrt 3 else -Real.sqrt 3) (star x v) := by
  let T := (leftRotateEquiv x hx).symm.trans (leftRotateEquiv y hy)
  have hT (v : VecR) : T (leftRotate x v) = leftRotate y v := by
    change leftRotate y (leftRotate (octConj x) (leftRotate x v)) = _
    rw [leftRotate_inverse x v hx]
  have hq (v : VecR) : normSq (T v) = normSq v := by
    change normSq (leftRotate y (leftRotate (octConj x) v)) = _
    rw [leftRotate_norm y _ hy,
      leftRotate_norm (octConj x) v (by simpa only [normSq_octConj] using hx)]
  have hN (v : VecR) : fieldNormPoly (T v) = fieldNormPoly v := by
    change fieldNormPoly (leftRotate y (leftRotate (octConj x) v)) = _
    have h := hp (leftRotate (octConj x) v)
    rw [leftRotate_inverse_right x v hx] at h
    exact h.symm
  obtain ⟨e, d, hm⟩ := real_profile_modulus_match T hq hN
  refine ⟨e, d, ?_⟩
  intro v
  have h := hm (leftRotate x v)
  rw [hT, embeddingModulus_leftRotate _ _ y v hy,
    embeddingModulus_leftRotate _ _ x v hx] at h
  have hc := (div_eq_div_iff (ne_of_gt hy) (ne_of_gt hx)).mp h
  nlinarith [hc]

/-- Rational weights clear both physical norms before comparing the four
independent radical coefficients. -/
theorem rational_scaled_modulus_coefficients (a b : ℚ) (x z : VecQ) (e d : Bool)
    (h : (a : ℝ) * embeddingModulus (Real.sqrt 2) (Real.sqrt 3) (castQ z) =
      (b : ℝ) * embeddingModulus (if e then Real.sqrt 2 else -Real.sqrt 2)
        (if d then Real.sqrt 3 else -Real.sqrt 3) (castQ x)) :
    a * normSq z = b * normSq x ∧
      a * cm2 z = (if e then 1 else -1) * b * cm2 x ∧
      a * cm3 z = (if d then 1 else -1) * b * cm3 x ∧
      a * cm6 z = (if e then 1 else -1) * (if d then 1 else -1) * b * cm6 x := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he : (if e then Real.sqrt 2 else -Real.sqrt 2) ^ 2 = 2 := by
    cases e <;> simp [h2]
  have hd : (if d then Real.sqrt 3 else -Real.sqrt 3) ^ 2 = 3 := by
    cases d <;> simp [h3]
  rw [embeddingModulus_coordinates _ _ _ h2 h3,
    embeddingModulus_coordinates _ _ _ he hd] at h
  simp only [normSq_ratCast, cm2_castQ, cm3_castQ, cm6_castQ] at h
  have hr := radical_relation_zero
    (a * normSq z - b * normSq x)
    (a * cm2 z - (if e then 1 else -1) * b * cm2 x)
    (a * cm3 z - (if d then 1 else -1) * b * cm3 x)
    (a * cm6 z - (if e then 1 else -1) * (if d then 1 else -1) * b * cm6 x) (by
      cases e <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        push_cast <;> linear_combination h)
  exact ⟨sub_eq_zero.mp hr.1, sub_eq_zero.mp hr.2.1,
    sub_eq_zero.mp hr.2.2.1, sub_eq_zero.mp hr.2.2.2⟩

/-- Coefficient descent is performed only on rational inputs, then extended
to all real inputs by density and continuity of the actual quadratic forms. -/
theorem cross_norm_modulus_linked_signs (x y : VecQ) (e d : Bool)
    (hm : ∀ v : VecR,
      normSq (castQ x) * embeddingModulus (Real.sqrt 2) (Real.sqrt 3)
        (star (castQ y) v) =
      normSq (castQ y) * embeddingModulus (if e then Real.sqrt 2 else -Real.sqrt 2)
        (if d then Real.sqrt 3 else -Real.sqrt 3) (star (castQ x) v)) :
    ∀ v : VecR,
      normSq (castQ x) * cm2 (star (castQ y) v) =
        (if e then 1 else -1) * normSq (castQ y) * cm2 (star (castQ x) v) ∧
      normSq (castQ x) * cm3 (star (castQ y) v) =
        (if d then 1 else -1) * normSq (castQ y) * cm3 (star (castQ x) v) ∧
      normSq (castQ x) * cm6 (star (castQ y) v) =
        (if e then 1 else -1) * (if d then 1 else -1) *
          normSq (castQ y) * cm6 (star (castQ x) v) := by
  have hr (v : VecQ) :
      normSq (castQ x) * cm2 (star (castQ y) (castQ v)) =
        (if e then 1 else -1) * normSq (castQ y) * cm2 (star (castQ x) (castQ v)) ∧
      normSq (castQ x) * cm3 (star (castQ y) (castQ v)) =
        (if d then 1 else -1) * normSq (castQ y) * cm3 (star (castQ x) (castQ v)) ∧
      normSq (castQ x) * cm6 (star (castQ y) (castQ v)) =
        (if e then 1 else -1) * (if d then 1 else -1) *
          normSq (castQ y) * cm6 (star (castQ x) (castQ v)) := by
    have h := hm (castQ v)
    simp only [star_ratCast, normSq_ratCast] at h
    obtain ⟨_, h2, h3, h6⟩ := rational_scaled_modulus_coefficients
      (normSq x) (normSq y) (star x v) (star y v) e d h
    simp only [star_ratCast, normSq_ratCast, cm2_castQ, cm3_castQ, cm6_castQ]
    cases e <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 h3 h6 ⊢ <;>
      exact ⟨by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h6⟩
  have hx : Continuous (star (castQ x)) := (leftLinear (castQ x)).continuous_of_finiteDimensional
  have hy : Continuous (star (castQ y)) := (leftLinear (castQ y)).continuous_of_finiteDimensional
  have h2 : (fun v => normSq (castQ x) * cm2 (star (castQ y) v)) =
      (fun v => (if e then 1 else -1) * normSq (castQ y) * cm2 (star (castQ x) v)) :=
    denseRange_castQ.equalizer (continuous_const.mul (continuous_cm2.comp hy))
      (continuous_const.mul (continuous_cm2.comp hx)) (funext fun v => (hr v).1)
  have h3 : (fun v => normSq (castQ x) * cm3 (star (castQ y) v)) =
      (fun v => (if d then 1 else -1) * normSq (castQ y) * cm3 (star (castQ x) v)) :=
    denseRange_castQ.equalizer (continuous_const.mul (continuous_cm3.comp hy))
      (continuous_const.mul (continuous_cm3.comp hx)) (funext fun v => (hr v).2.1)
  have h6 : (fun v => normSq (castQ x) * cm6 (star (castQ y) v)) =
      (fun v => (if e then 1 else -1) * (if d then 1 else -1) *
        normSq (castQ y) * cm6 (star (castQ x) v)) :=
    denseRange_castQ.equalizer (continuous_const.mul (continuous_cm6.comp hy))
      (continuous_const.mul (continuous_cm6.comp hx)) (funext fun v => (hr v).2.2)
  intro v
  exact ⟨congr_fun h2 v, congr_fun h3 v, congr_fun h6 v⟩

/-- Linked scaled signs suffice pointwise, including unequal physical norms. -/
theorem cross_norm_profile_of_signs (x y v : VecR) (e d : Bool)
    (hx : 0 < normSq x) (hy : 0 < normSq y)
    (h2 : normSq x * cm2 (star y v) = (if e then 1 else -1) * normSq y * cm2 (star x v))
    (h3 : normSq x * cm3 (star y v) = (if d then 1 else -1) * normSq y * cm3 (star x v))
    (h6 : normSq x * cm6 (star y v) =
      (if e then 1 else -1) * (if d then 1 else -1) * normSq y * cm6 (star x v)) :
    fieldNormPoly (leftRotate x v) = fieldNormPoly (leftRotate y v) := by
  symm
  apply fieldNormPoly_of_linked_signs (leftRotate y v) (leftRotate x v) e d
  · rw [leftRotate_norm y v hy, leftRotate_norm x v hx]
  · simp only [leftRotate, cm2_smul, inv_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
    field_simp [ne_of_gt hx, ne_of_gt hy]
    nlinarith [h2]
  · simp only [leftRotate, cm3_smul, inv_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
    field_simp [ne_of_gt hx, ne_of_gt hy]
    nlinarith [h3]
  · simp only [leftRotate, cm6_smul, inv_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
    field_simp [ne_of_gt hx, ne_of_gt hy]
    nlinarith [h6]

/-- The universal actual rational full-profile criterion at any two positive
physical norms. The relative normalized map need not be rational. -/
theorem cross_norm_profile_iff (x y : VecQ)
    (hx : 0 < normSq (castQ x)) (hy : 0 < normSq (castQ y)) :
    (∀ v : VecR, fieldNormPoly (leftRotate (castQ x) v) =
      fieldNormPoly (leftRotate (castQ y) v)) ↔
    ∃ e d : Bool, ∀ v : VecR,
      normSq (castQ x) * cm2 (star (castQ y) v) =
        (if e then 1 else -1) * normSq (castQ y) * cm2 (star (castQ x) v) ∧
      normSq (castQ x) * cm3 (star (castQ y) v) =
        (if d then 1 else -1) * normSq (castQ y) * cm3 (star (castQ x) v) ∧
      normSq (castQ x) * cm6 (star (castQ y) v) =
        (if e then 1 else -1) * (if d then 1 else -1) *
          normSq (castQ y) * cm6 (star (castQ x) v) := by
  constructor
  · intro hp
    obtain ⟨e, d, hm⟩ := cross_norm_modulus_match (castQ x) (castQ y) hx hy hp
    exact ⟨e, d, cross_norm_modulus_linked_signs x y e d hm⟩
  · rintro ⟨e, d, hs⟩ v
    obtain ⟨h2, h3, h6⟩ := hs v
    exact cross_norm_profile_of_signs (castQ x) (castQ y) v e d hx hy h2 h3 h6

end DesertOctavian.V205
