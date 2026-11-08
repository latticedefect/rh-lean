import ConjugateSlice

namespace DesertOctavian.V137
open V134

variable {R : Type*} [CommRing R]

def ckMultiplier (x y : R) : Fin 8 → R := slice 0 x 0 y

def ckLeft (x y : R) : Fin 8 → R := slice 0 (-y) 0 (2*x)

def ckRight (s t : R) : Fin 8 → R := slice (-s) 0 t 0

private theorem ck_decomposition_0 (s u t x y : R) (v : Fin 8 → R) :
    (-fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v))) 0 =
      ((2*u) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*u^2) • fieldMul (ckMultiplier x y) (fieldConj (star h v))) 0 := by
  simp only [ckMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem ck_decomposition_1 (s u t x y : R) (v : Fin 8 → R) :
    (-fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v))) 1 =
      ((2*u) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*u^2) • fieldMul (ckMultiplier x y) (fieldConj (star h v))) 1 := by
  simp only [ckMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem ck_decomposition_2 (s u t x y : R) (v : Fin 8 → R) :
    (-fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v))) 2 =
      ((2*u) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*u^2) • fieldMul (ckMultiplier x y) (fieldConj (star h v))) 2 := by
  simp only [ckMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem ck_decomposition_3 (s u t x y : R) (v : Fin 8 → R) :
    (-fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v))) 3 =
      ((2*u) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*u^2) • fieldMul (ckMultiplier x y) (fieldConj (star h v))) 3 := by
  simp only [ckMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem ck_decomposition_4 (s u t x y : R) (v : Fin 8 → R) :
    (-fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v))) 4 =
      ((2*u) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*u^2) • fieldMul (ckMultiplier x y) (fieldConj (star h v))) 4 := by
  simp only [ckMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem ck_decomposition_5 (s u t x y : R) (v : Fin 8 → R) :
    (-fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v))) 5 =
      ((2*u) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*u^2) • fieldMul (ckMultiplier x y) (fieldConj (star h v))) 5 := by
  simp only [ckMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem ck_decomposition_6 (s u t x y : R) (v : Fin 8 → R) :
    (-fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v))) 6 =
      ((2*u) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*u^2) • fieldMul (ckMultiplier x y) (fieldConj (star h v))) 6 := by
  simp only [ckMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem ck_decomposition_7 (s u t x y : R) (v : Fin 8 → R) :
    (-fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v))) 7 =
      ((2*u) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*u^2) • fieldMul (ckMultiplier x y) (fieldConj (star h v))) 7 := by
  simp only [ckMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Actual noncircular field-conjugated operator decomposition, with imbalance retained. -/
theorem ck_outer_decomposition (s u t x y : R) (v : Fin 8 → R) :
    -fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v)) =
      (2*u) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*u^2) • fieldMul (ckMultiplier x y) (fieldConj (star h v)) := by
  funext n
  fin_cases n
  · exact ck_decomposition_0 s u t x y v
  · exact ck_decomposition_1 s u t x y v
  · exact ck_decomposition_2 s u t x y v
  · exact ck_decomposition_3 s u t x y v
  · exact ck_decomposition_4 s u t x y v
  · exact ck_decomposition_5 s u t x y v
  · exact ck_decomposition_6 s u t x y v
  · exact ck_decomposition_7 s u t x y v

theorem ck_balanced_outer (s u t x y : R) (v : Fin 8 → R)
    (hbal : s^2+t^2=2*u^2) :
    -fieldMul (ckMultiplier x y) (fieldConj (outer (quaternion s u t 0) v)) =
      (2*u) • star (ckLeft x y) (star (ckRight s t) v) := by
  rw [ck_outer_decomposition, hbal, sub_self, zero_smul, sub_zero]

theorem ck_left_norm (x y : R) : normSq (ckLeft x y) = 2*(6*x^2+3*y^2) := by
  simp only [ckLeft, slice, normSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem ck_right_norm (s t : R) : normSq (ckRight s t) = s^2+t^2 := by
  simp only [ckRight, slice, normSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem ck_orthogonal (s t x y : R) :
    V133.weightedInner (ckLeft x y) (octConj (ckRight s t)) = 0 := by
  simp [V133.weightedInner, ckLeft, ckRight, slice, octConj]

theorem ck_input_norm (s u t x y l k : R)
    (hbal : s^2+t^2=2*u^2) (hxy : 6*x^2+3*y^2=1) :
    normSq (ckIn s u t x y l k) = 2*u^2*(l^2+k^2) := by
  simp only [ckIn, slice, normSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination l^2*hbal + (2*k^2*u^2)*hxy

theorem ck_output_norm (s u t x y l k : R)
    (hbal : s^2+t^2=2*u^2) (hxy : 6*x^2+3*y^2=1) :
    normSq (ckOut s u t x y l k) = 2*u^2*(l^2+k^2) := by
  simp only [ckOut, slice, normSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination k^2*hbal + (2*l^2*u^2)*hxy

theorem ck_twist_normSq (x y : R) (v : Fin 8 → R) :
    normSq (fieldMul (ckMultiplier x y) (fieldConj v)) =
      (6*x^2+3*y^2)*normSq v := by
  simp only [normSq, fieldMul, fieldConj, ckMultiplier, slice,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem ck_twist_cm2 (x y : R) (v : Fin 8 → R) :
    cm2 (fieldMul (ckMultiplier x y) (fieldConj v)) =
      (6*x^2+3*y^2)*cm2 v := by
  simp only [cm2, fieldMul, fieldConj, ckMultiplier, slice,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem ck_twist_cm3 (x y : R) (v : Fin 8 → R) :
    cm3 (fieldMul (ckMultiplier x y) (fieldConj v)) =
      (6*x^2+3*y^2)*cm3 v := by
  simp only [cm3, fieldMul, fieldConj, ckMultiplier, slice,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem ck_twist_cm6 (x y : R) (v : Fin 8 → R) :
    cm6 (fieldMul (ckMultiplier x y) (fieldConj v)) =
      (6*x^2+3*y^2)*cm6 v := by
  simp only [cm6, fieldMul, fieldConj, ckMultiplier, slice,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem ck_twist_profile (x y : R) (v : Fin 8 → R) (hxy : 6*x^2+3*y^2=1) :
    fieldNormPoly (fieldMul (ckMultiplier x y) (fieldConj v)) = fieldNormPoly v := by
  simp only [fieldNormPoly, ck_twist_normSq, ck_twist_cm2, ck_twist_cm3,
    ck_twist_cm6, hxy, one_mul]

noncomputable def ckTwistLinear (x y : ℝ) : VecR →ₗ[ℝ] VecR where
  toFun := fun v => fieldMul (ckMultiplier x y) (fieldConj v)
  map_add' := by
    intro a b
    funext i
    fin_cases i <;>
      simp only [fieldMul, fieldConj, ckMultiplier, slice, Pi.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  map_smul' := by
    intro a b
    funext i
    fin_cases i <;>
      simp only [fieldMul, fieldConj, ckMultiplier, slice, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- Inverse convention: B = M_a c_K A_b⁻¹, hence the minus sign before outer. -/
noncomputable def ckOperator (b : VecR) (x y : ℝ) : VecR →ₗ[ℝ] VecR where
  toFun := fun v => (normSq b)⁻¹ • -ckTwistLinear x y (outer b v)
  map_add' := by
    intro v z
    simp only [outer, star_add_right, map_add, neg_add, smul_add]
  map_smul' := by
    intro c v
    simp only [outer, star_smul_right]
    change (normSq b)⁻¹ • -ckTwistLinear x y (c • _) = c • ((normSq b)⁻¹ • _)
    rw [map_smul, ← smul_neg, smul_comm]

theorem ckOperator_apply (b v : VecR) (x y : ℝ) :
    ckOperator b x y v =
      (normSq b)⁻¹ • -fieldMul (ckMultiplier x y) (fieldConj (outer b v)) := rfl

theorem ckOperator_balanced (s u t x y : ℝ) (v : VecR)
    (hbal : s^2+t^2=2*u^2) :
    ckOperator (quaternion s u t 0) x y v =
      ((normSq (quaternion s u t 0))⁻¹*(2*u)) •
        star (ckLeft x y) (star (ckRight s t) v) := by
  rw [ckOperator_apply, ck_balanced_outer s u t x y v hbal, smul_smul]

theorem ck_inverse_composition (b v : VecR) (x y : ℝ) (hb : b ≠ 0) :
    ckOperator b x y (normalizedActualOuter b v) =
      fieldMul (ckMultiplier x y) (fieldConj v) := by
  have hq : normSq b ≠ 0 := ne_of_gt (normSq_pos b hb)
  change (normSq b)⁻¹ • -ckTwistLinear x y
    (outer b ((normSq b)⁻¹ • outer b v)) = _
  rw [outer_smul, outer_square, map_smul, map_smul]
  rw [← neg_smul, smul_smul, smul_smul]
  have hs : (normSq b)⁻¹ * (-(normSq b)⁻¹) * (-(normSq b)^2) = 1 := by
    field_simp [hq]
  rw [hs, one_smul]
  rfl

theorem ckOperator_norm (b v : VecR) (x y : ℝ)
    (hb : b ≠ 0) (hxy : 6*x^2+3*y^2=1) :
    normSq (ckOperator b x y v) = normSq v := by
  have hn (w : VecR) : normSq (-w) = normSq w := by
    simpa using normSq_smul (-1 : ℝ) w
  rw [ckOperator_apply, normSq_smul, hn, ck_twist_normSq, outer_norm, hxy, one_mul]
  field_simp [ne_of_gt (normSq_pos b hb)]

theorem ck_balanced_u_ne_zero (s u t : ℝ)
    (hb : quaternion s u t 0 ≠ 0) (hbal : s^2+t^2=2*u^2) : u ≠ 0 := by
  have hn := normSq_pos _ hb
  rw [normSq_quaternion] at hn
  intro hu
  rw [hu] at hn hbal
  nlinarith

theorem ck_gram_positive (s u t x y : ℝ)
    (hb : quaternion s u t 0 ≠ 0) (hbal : s^2+t^2=2*u^2)
    (hxy : 6*x^2+3*y^2=1) :
    0 < V133.gram2 (ckLeft x y) (octConj (ckRight s t)) := by
  simp only [V133.gram2, ck_orthogonal, normSq_octConj, ck_left_norm,
    ck_right_norm, hxy, mul_one, zero_pow (by decide : 2 ≠ 0), sub_zero]
  have hu := ck_balanced_u_ne_zero s u t hb hbal
  rw [hbal]
  positivity

theorem ck_input_plane (s u t x y l k : ℝ) :
    ckIn s u t x y l k = (-k*u) • octConj (ckLeft x y) + l • ckRight s t := by
  funext n
  fin_cases n <;> simp [ckIn, slice, ckLeft, ckRight, octConj]
  ring

/-- Exhaustive represented plane for this actual operator; no profile converse is used. -/
theorem ck_represented_input_iff (s u t x y : ℝ) (i : VecR)
    (hb : quaternion s u t 0 ≠ 0) (hbal : s^2+t^2=2*u^2)
    (hxy : 6*x^2+3*y^2=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ •
      star (ckOperator (quaternion s u t 0) x y (octConj i)) (star i v) =
        ckOperator (quaternion s u t 0) x y v) ↔
      ∃ l k : ℝ, i = ckIn s u t x y l k := by
  rw [normalized_representation_iff _ i hi]
  have hu := ck_balanced_u_ne_zero s u t hb hbal
  have hq : (normSq (quaternion s u t 0))⁻¹*(2*u) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (ne_of_gt (normSq_pos _ hb)))
      (mul_ne_zero (by norm_num) hu)
  have he : (∀ v, ckOperator (quaternion s u t 0) x y (star (octConj i) v) =
      star (ckOperator (quaternion s u t 0) x y (octConj i)) v) ↔
      (∀ v, star (ckLeft x y) (star (ckRight s t) (star (octConj i) v)) =
        star (star (ckLeft x y) (star (ckRight s t) (octConj i))) v) := by
    simp only [ckOperator_balanced s u t x y _ hbal, star_smul_left]
    constructor
    · intro hh v
      exact (smul_right_injective _ hq) (hh v)
    · intro hh v
      rw [hh v]
  rw [he]
  have hf := V133.factorization_iff_plane (ckLeft x y) (octConj (ckRight s t))
    (octConj i) (ck_gram_positive s u t x y hb hbal hxy)
  simp only [octConj_involutive] at hf
  rw [hf]
  constructor
  · rintro ⟨a,c,hac⟩
    refine ⟨c,-a/u,?_⟩
    have hh := congrArg octConj hac
    simp only [octConj_combination, octConj_involutive] at hh
    rw [ck_input_plane]
    have ha : -(-a/u)*u=a := by field_simp [hu]
    rw [ha]
    exact hh
  · rintro ⟨l,k,rfl⟩
    refine ⟨-k*u,l,?_⟩
    rw [ck_input_plane, octConj_combination, octConj_involutive]

private theorem ck_swap_0 (s u t x y l k : R)
    (_hbal : s^2+t^2=2*u^2) (hxy : 6*x^2+3*y^2=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (ckIn s u t x y l k))) 0 =
      ((2*u) • ckOut s u t x y l k) 0 := by
  simp only [ckLeft, ckRight, ckIn, ckOut, slice, star, octConj, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-2*k*u*s)*hxy

private theorem ck_swap_1 (s u t x y l k : R)
    (_hbal : s^2+t^2=2*u^2) (_hxy : 6*x^2+3*y^2=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (ckIn s u t x y l k))) 1 =
      ((2*u) • ckOut s u t x y l k) 1 := by
  simp only [ckLeft, ckRight, ckIn, ckOut, slice, star, octConj, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem ck_swap_2 (s u t x y l k : R)
    (_hbal : s^2+t^2=2*u^2) (_hxy : 6*x^2+3*y^2=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (ckIn s u t x y l k))) 2 =
      ((2*u) • ckOut s u t x y l k) 2 := by
  simp only [ckLeft, ckRight, ckIn, ckOut, slice, star, octConj, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem ck_swap_3 (s u t x y l k : R)
    (hbal : s^2+t^2=2*u^2) (_hxy : 6*x^2+3*y^2=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (ckIn s u t x y l k))) 3 =
      ((2*u) • ckOut s u t x y l k) 3 := by
  simp only [ckLeft, ckRight, ckIn, ckOut, slice, star, octConj, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-l*y)*hbal

private theorem ck_swap_4 (s u t x y l k : R)
    (_hbal : s^2+t^2=2*u^2) (hxy : 6*x^2+3*y^2=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (ckIn s u t x y l k))) 4 =
      ((2*u) • ckOut s u t x y l k) 4 := by
  simp only [ckLeft, ckRight, ckIn, ckOut, slice, star, octConj, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-2*k*u*t)*hxy

private theorem ck_swap_5 (s u t x y l k : R)
    (_hbal : s^2+t^2=2*u^2) (_hxy : 6*x^2+3*y^2=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (ckIn s u t x y l k))) 5 =
      ((2*u) • ckOut s u t x y l k) 5 := by
  simp only [ckLeft, ckRight, ckIn, ckOut, slice, star, octConj, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem ck_swap_6 (s u t x y l k : R)
    (hbal : s^2+t^2=2*u^2) (_hxy : 6*x^2+3*y^2=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (ckIn s u t x y l k))) 6 =
      ((2*u) • ckOut s u t x y l k) 6 := by
  simp only [ckLeft, ckRight, ckIn, ckOut, slice, star, octConj, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (2*l*x)*hbal

private theorem ck_swap_7 (s u t x y l k : R)
    (_hbal : s^2+t^2=2*u^2) (_hxy : 6*x^2+3*y^2=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (ckIn s u t x y l k))) 7 =
      ((2*u) • ckOut s u t x y l k) 7 := by
  simp only [ckLeft, ckRight, ckIn, ckOut, slice, star, octConj, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem ck_factor_swap (s u t x y l k : R)
    (hbal : s^2+t^2=2*u^2) (hxy : 6*x^2+3*y^2=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (ckIn s u t x y l k))) =
      (2*u) • ckOut s u t x y l k := by
  funext n
  fin_cases n
  · exact ck_swap_0 s u t x y l k hbal hxy
  · exact ck_swap_1 s u t x y l k hbal hxy
  · exact ck_swap_2 s u t x y l k hbal hxy
  · exact ck_swap_3 s u t x y l k hbal hxy
  · exact ck_swap_4 s u t x y l k hbal hxy
  · exact ck_swap_5 s u t x y l k hbal hxy
  · exact ck_swap_6 s u t x y l k hbal hxy
  · exact ck_swap_7 s u t x y l k hbal hxy

theorem ck_forced_output (s u t x y l k : ℝ)
    (hb : quaternion s u t 0 ≠ 0) (hbal : s^2+t^2=2*u^2)
    (hxy : 6*x^2+3*y^2=1) :
    ckOperator (quaternion s u t 0) x y (octConj (ckIn s u t x y l k)) =
      ckOut s u t x y l k := by
  rw [ckOperator_balanced s u t x y _ hbal, ck_factor_swap s u t x y l k hbal hxy,
    smul_smul]
  have hu := ck_balanced_u_ne_zero s u t hb hbal
  have hn : normSq (quaternion s u t 0) = 4*u^2 := by
    rw [normSq_quaternion, hbal]
    ring
  have hs : (normSq (quaternion s u t 0))⁻¹*(2*u)*(2*u)=1 := by
    rw [hn]
    field_simp [hu]
    ring
  rw [hs, one_smul]

theorem ck_swap_operator (s u t x y l k : ℝ)
    (hb : quaternion s u t 0 ≠ 0) (hbal : s^2+t^2=2*u^2)
    (hxy : 6*x^2+3*y^2=1) (hi : ckIn s u t x y l k ≠ 0) (v : VecR) :
    (normSq (ckIn s u t x y l k))⁻¹ •
      star (ckOut s u t x y l k) (star (ckIn s u t x y l k) v) =
        ckOperator (quaternion s u t 0) x y v := by
  rw [← ck_forced_output s u t x y l k hb hbal hxy]
  exact (ck_represented_input_iff s u t x y _ hb hbal hxy hi).mpr ⟨l,k,rfl⟩ v

/-- All represented pairs for the specified conjugated operator, with forced output. -/
theorem ck_represented_pair_iff (s u t x y : ℝ) (i j : VecR)
    (hb : quaternion s u t 0 ≠ 0) (hbal : s^2+t^2=2*u^2)
    (hxy : 6*x^2+3*y^2=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v) = ckOperator (quaternion s u t 0) x y v) ↔
      ∃ l k : ℝ, i = ckIn s u t x y l k ∧ j = ckOut s u t x y l k := by
  constructor
  · intro hr
    have hj := normalized_representation_output _ i j hi hr
    rw [hj] at hr
    obtain ⟨l,k,hi'⟩ := (ck_represented_input_iff s u t x y i hb hbal hxy hi).mp hr
    refine ⟨l,k,hi',?_⟩
    rw [hj, hi', ck_forced_output s u t x y l k hb hbal hxy]
  · rintro ⟨l,k,rfl,rfl⟩
    exact ck_swap_operator s u t x y l k hb hbal hxy hi

/-- Literal ordered composition equals the field-conjugated multiplier on every input. -/
theorem ck_swap_composition (s u t x y l k : ℝ)
    (hb : quaternion s u t 0 ≠ 0) (hbal : s^2+t^2=2*u^2)
    (hxy : 6*x^2+3*y^2=1) (hi : ckIn s u t x y l k ≠ 0) (v : VecR) :
    (normSq (ckIn s u t x y l k))⁻¹ • star (ckOut s u t x y l k)
      (star (ckIn s u t x y l k) (normalizedActualOuter (quaternion s u t 0) v)) =
      fieldMul (ckMultiplier x y) (fieldConj v) := by
  rw [ck_swap_operator s u t x y l k hb hbal hxy hi,
    ck_inverse_composition _ v x y hb]

/-- Full polynomial-profile collision on the actual ordered octavian maps. -/
theorem ck_swap_profile (s u t x y l k : ℝ)
    (hb : quaternion s u t 0 ≠ 0) (hbal : s^2+t^2=2*u^2)
    (hxy : 6*x^2+3*y^2=1) (hi : ckIn s u t x y l k ≠ 0) (v : VecR) :
    fieldNormPoly ((normSq (ckIn s u t x y l k))⁻¹ • star (ckOut s u t x y l k)
      (star (ckIn s u t x y l k) (normalizedActualOuter (quaternion s u t 0) v))) =
        fieldNormPoly v := by
  rw [ck_swap_composition s u t x y l k hb hbal hxy hi]
  exact ck_twist_profile x y v hxy

end DesertOctavian.V137
