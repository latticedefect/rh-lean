import Shared

namespace DesertOctavian.V134

noncomputable def circleLinear (x y : ℝ) : VecR →ₗ[ℝ] VecR where
  toFun := fieldMul (circle x y)
  map_add' := by
    intro a b
    funext i
    fin_cases i <;>
      simp only [fieldMul, circle, Pi.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> ring
  map_smul' := by
    intro a b
    funext i
    fin_cases i <;>
      simp only [fieldMul, circle, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- The actual normalized field-circle twist of the outer operator. -/
noncomputable def normalizedOuter (b : VecR) (x y : ℝ) : VecR →ₗ[ℝ] VecR where
  toFun := fun v => (normSq b)⁻¹ • fieldMul (circle x y) (outer b v)
  map_add' := by
    intro v z
    simp only [outer, star_add_right]
    change (normSq b)⁻¹ • circleLinear x y (_ + _) = _
    rw [map_add, smul_add]
    rfl
  map_smul' := by
    intro c v
    simp only [outer, star_smul_right]
    change (normSq b)⁻¹ • circleLinear x y (c • _) = _
    rw [map_smul, smul_comm]
    rfl

theorem normalizedOuter_apply (b v : VecR) (x y : ℝ) :
    normalizedOuter b x y v = (normSq b)⁻¹ • fieldMul (circle x y) (outer b v) := rfl

theorem normalizedOuter_norm (b v : VecR) (x y : ℝ)
    (hb : b ≠ 0) (hxy : x^2+y^2=1) :
    normSq (normalizedOuter b x y v) = normSq v := by
  rw [normalizedOuter_apply, normSq_smul, circle_norm, outer_norm, hxy, one_mul]
  field_simp [ne_of_gt (normSq_pos b hb)]

/-- Positive norm of the field-coordinate part follows from balance and nonzero b. -/
theorem balanced_positive (s u t w : ℝ)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2)) :
    0 < s^2+t^2 := by
  have hn := normSq_pos _ hb
  rw [normSq_quaternion] at hn
  linarith

theorem balanced_gram_positive (s u t w x y : ℝ)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : x^2+y^2=1) :
    0 < V133.gram2 (leftFactor s t) (octConj (rightFactor u w x y)) := by
  simp only [V133.gram2, normSq_octConj, normSq_leftFactor, normSq_rightFactor,
    factor_orthogonal, zero_pow (by decide : 2 ≠ 0), sub_zero, hxy, one_mul]
  have hp := balanced_positive s u t w hb hbal
  have hu : 0 < 2*(u^2+w^2) := by linarith
  exact mul_pos (mul_pos (by norm_num) hp) hu

theorem normalizedOuter_balanced (s u t w x y : ℝ) (v : VecR)
    (hbal : s^2+t^2=2*(u^2+w^2)) :
    normalizedOuter (quaternion s u t w) x y v =
      (normSq (quaternion s u t w))⁻¹ •
        star (leftFactor s t) (star (rightFactor u w x y) v) := by
  rw [normalizedOuter_apply, balanced_circle_outer s u t w x y v hbal]

/-- Inverting the actual input factor converts normalized representation to
    the complete continuation factorization equation. -/
theorem normalized_representation_iff (T : VecR →ₗ[ℝ] VecR) (i : VecR)
    (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star (T (octConj i)) (star i v) = T v) ↔
    (∀ v, T (star (octConj i) v) = star (T (octConj i)) v) := by
  have hq : normSq i ≠ 0 := ne_of_gt (normSq_pos i hi)
  constructor
  · intro hr v
    have hh := hr (star (octConj i) v)
    rw [star_octConj_right, star_smul_right, smul_smul, inv_mul_cancel₀ hq,
      one_smul] at hh
    exact hh.symm
  · intro hf v
    have hh := hf (star i v)
    rw [star_octConj_left, map_smul] at hh
    rw [← hh, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Complete represented input plane for every balanced nonzero outer factor
    and every unit field-circle multiplier. No profile descent is assumed. -/
theorem represented_input_iff_plane (s u t w x y : ℝ) (i : VecR)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : x^2+y^2=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ •
      star (normalizedOuter (quaternion s u t w) x y (octConj i)) (star i v) =
        normalizedOuter (quaternion s u t w) x y v) ↔
    ∃ a c : ℝ, i = a • octConj (leftFactor s t) + c • rightFactor u w x y := by
  rw [normalized_representation_iff _ i hi]
  have hq : (normSq (quaternion s u t w))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (normSq_pos _ hb))
  have he : (∀ v, normalizedOuter (quaternion s u t w) x y (star (octConj i) v) =
      star (normalizedOuter (quaternion s u t w) x y (octConj i)) v) ↔
      (∀ v, star (leftFactor s t) (star (rightFactor u w x y) (star (octConj i) v)) =
        star (star (leftFactor s t) (star (rightFactor u w x y) (octConj i))) v) := by
    simp only [normalizedOuter_balanced s u t w x y _ hbal, star_smul_left]
    constructor
    · intro hh v
      exact (smul_right_injective _ hq) (hh v)
    · intro hh v
      rw [hh v]
  rw [he]
  have hf := V133.factorization_iff_plane (leftFactor s t)
    (octConj (rightFactor u w x y)) (octConj i)
    (balanced_gram_positive s u t w x y hb hbal hxy)
  simp only [octConj_involutive] at hf
  rw [hf]
  constructor
  · rintro ⟨a,c,hac⟩
    refine ⟨a,c,?_⟩
    have hh := congrArg octConj hac
    simpa only [octConj_combination, octConj_involutive] using hh
  · rintro ⟨a,c,hac⟩
    refine ⟨a,c,?_⟩
    rw [hac, octConj_combination, octConj_involutive]

private theorem star_unit (a : VecR) : star a ![1,0,0,0,0,0,0,0] = a := by
  funext k
  fin_cases k <;> simp [star, Matrix.cons_val]

theorem normalized_representation_output (T : VecR →ₗ[ℝ] VecR) (i j : VecR)
    (hi : i ≠ 0)
    (hr : ∀ v, (normSq i)⁻¹ • star j (star i v) = T v) :
    j = T (octConj i) := by
  have hq : normSq i ≠ 0 := ne_of_gt (normSq_pos i hi)
  have hp : star i (octConj i) = normSq i • ![1,0,0,0,0,0,0,0] := by
    have hh := star_octConj_right i ![1,0,0,0,0,0,0,0]
    rw [star_unit] at hh
    exact hh
  have hh := hr (octConj i)
  simpa only [hp, star_smul_right, star_unit, smul_smul, inv_mul_cancel₀ hq,
    one_smul] using hh

/-- Every represented output factor is forced, and the input plane is exhaustive. -/
theorem represented_pair_iff (s u t w x y : ℝ) (i j : VecR)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : x^2+y^2=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v) =
      normalizedOuter (quaternion s u t w) x y v) ↔
    j = normalizedOuter (quaternion s u t w) x y (octConj i) ∧
      ∃ a c : ℝ, i = a • octConj (leftFactor s t) + c • rightFactor u w x y := by
  constructor
  · intro hr
    have hj := normalized_representation_output _ i j hi hr
    refine ⟨hj, ?_⟩
    rw [hj] at hr
    exact (represented_input_iff_plane s u t w x y i hb hbal hxy hi).mp hr
  · rintro ⟨hj,hplane⟩
    rw [hj]
    exact (represented_input_iff_plane s u t w x y i hb hbal hxy hi).mpr hplane

theorem represented_output_norm (b i : VecR) (x y : ℝ)
    (hb : b ≠ 0) (hxy : x^2+y^2=1) :
    normSq (normalizedOuter b x y (octConj i)) = normSq i := by
  rw [normalizedOuter_norm b (octConj i) x y hb hxy, normSq_octConj]

end DesertOctavian.V134
