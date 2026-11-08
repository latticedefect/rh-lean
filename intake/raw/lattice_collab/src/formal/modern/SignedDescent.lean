import RadicalDescent

namespace DesertOctavian.V149

theorem cm2_castQ (x : VecQ) : cm2 (castQ x) = ((cm2 x : ℚ) : ℝ) := by
  simp only [cm2, castQ, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]

theorem cm3_castQ (x : VecQ) : cm3 (castQ x) = ((cm3 x : ℚ) : ℝ) := by
  simp only [cm3, castQ, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]

theorem cm6_castQ (x : VecQ) : cm6 (castQ x) = ((cm6 x : ℚ) : ℝ) := by
  simp only [cm6, castQ, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]

/-- One exact modulus equality on rational vectors determines all four rational
coefficients. The third sign is the product of the first two. -/
theorem rational_modulus_coefficients (x z : VecQ) (e d : Bool)
    (h : embeddingModulus (Real.sqrt 2) (Real.sqrt 3) (castQ z) =
      embeddingModulus (if e then Real.sqrt 2 else -Real.sqrt 2)
        (if d then Real.sqrt 3 else -Real.sqrt 3) (castQ x)) :
    normSq z = normSq x ∧
      cm2 z = (if e then 1 else -1) * cm2 x ∧
      cm3 z = (if d then 1 else -1) * cm3 x ∧
      cm6 z = (if e then 1 else -1) * (if d then 1 else -1) * cm6 x := by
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
    (normSq z - normSq x)
    (cm2 z - (if e then 1 else -1) * cm2 x)
    (cm3 z - (if d then 1 else -1) * cm3 x)
    (cm6 z - (if e then 1 else -1) * (if d then 1 else -1) * cm6 x) (by
      cases e <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        push_cast <;> linear_combination h)
  exact ⟨sub_eq_zero.mp hr.1, sub_eq_zero.mp hr.2.1,
    sub_eq_zero.mp hr.2.2.1, sub_eq_zero.mp hr.2.2.2⟩

/-- Rational PB coordinate vectors are dense in the real PB coordinate space. -/
theorem denseRange_castQ : DenseRange castQ := by
  exact DenseRange.piMap (fun _ : Fin 8 => Rat.isDenseEmbedding_coe_real.dense)

theorem continuous_cm2 : Continuous (cm2 : VecR → ℝ) := by
  unfold cm2
  fun_prop

theorem continuous_cm3 : Continuous (cm3 : VecR → ℝ) := by
  unfold cm3
  fun_prop

theorem continuous_cm6 : Continuous (cm6 : VecR → ℝ) := by
  unfold cm6
  fun_prop

/-- The exact rational coefficient comparison extends to every real vector;
no rationality condition is imposed on the test vector. -/
theorem modulus_match_linked_signs (T : VecR ≃ₗ[ℝ] VecR)
    (hQ : ∀ x : VecQ, ∃ z : VecQ, T (castQ x) = castQ z) (e d : Bool)
    (h : ∀ y : VecR, embeddingModulus (Real.sqrt 2) (Real.sqrt 3) (T y) =
      embeddingModulus (if e then Real.sqrt 2 else -Real.sqrt 2)
        (if d then Real.sqrt 3 else -Real.sqrt 3) y) :
    ∀ y : VecR,
      cm2 (T y) = (if e then 1 else -1) * cm2 y ∧
      cm3 (T y) = (if d then 1 else -1) * cm3 y ∧
      cm6 (T y) = (if e then 1 else -1) * (if d then 1 else -1) * cm6 y := by
  have hrat (x : VecQ) :
      cm2 (T (castQ x)) = (if e then 1 else -1) * cm2 (castQ x) ∧
      cm3 (T (castQ x)) = (if d then 1 else -1) * cm3 (castQ x) ∧
      cm6 (T (castQ x)) =
        (if e then 1 else -1) * (if d then 1 else -1) * cm6 (castQ x) := by
    obtain ⟨z, hz⟩ := hQ x
    have hm := h (castQ x)
    rw [hz] at hm ⊢
    obtain ⟨_, h2, h3, h6⟩ := rational_modulus_coefficients x z e d hm
    simp only [cm2_castQ, cm3_castQ, cm6_castQ]
    cases e <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 h3 h6 ⊢ <;>
      exact ⟨by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h6⟩
  have hT : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have h2 : (fun y => cm2 (T y)) = (fun y => (if e then 1 else -1) * cm2 y) :=
    denseRange_castQ.equalizer (continuous_cm2.comp hT)
      (continuous_const.mul continuous_cm2) (funext fun x => (hrat x).1)
  have h3 : (fun y => cm3 (T y)) = (fun y => (if d then 1 else -1) * cm3 y) :=
    denseRange_castQ.equalizer (continuous_cm3.comp hT)
      (continuous_const.mul continuous_cm3) (funext fun x => (hrat x).2.1)
  have h6 : (fun y => cm6 (T y)) =
      (fun y => (if e then 1 else -1) * (if d then 1 else -1) * cm6 y) :=
    denseRange_castQ.equalizer (continuous_cm6.comp hT)
      (continuous_const.mul continuous_cm6) (funext fun x => (hrat x).2.2)
  intro y
  exact ⟨congr_fun h2 y, congr_fun h3 y, congr_fun h6 y⟩

end DesertOctavian.V149
