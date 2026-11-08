import Operator

namespace DesertOctavian.V138
open V134 V137
variable {R : Type*} [CommRing R]

/-- Full four-coordinate multiplier, retaining both outer labels u,w. -/
def fullMultiplier (u w x y : R) : Fin 8 → R := ![0,0,-w*y,u*x,0,0,u*y,w*x]

def fullIn (s u t w x y l k : R) : Fin 8 → R :=
  slice (-l*s) (-k*(u^2+w^2)*y) (l*t) (2*k*(u^2+w^2)*x)

def fullOut (s u t w x y l k : R) : Fin 8 → R :=
  slice (-k*s) (-l*(u^2+w^2)*y) (-k*t) (2*l*(u^2+w^2)*x)

/-- Actual field product; this is field-unit normalization, not q(a)=1. -/
theorem full_field_product (u w x y : R) :
    fieldMul (fullMultiplier u w x y) (fieldConj (fullMultiplier u w x y)) =
      ![(u^2+w^2)*(6*x^2+3*y^2),0,0,0,0,0,0,0] := by
  funext n
  fin_cases n <;>
    simp only [fullMultiplier,fieldMul,fieldConj,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> ring

private theorem full_decomposition_0 (s u t w x y : R) (v : Fin 8 → R) :
    (-fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v))) 0 =
      ((2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*(u^2+w^2)) • fieldMul (fullMultiplier u w x y) (fieldConj (star h v))) 0 := by
  simp only [fullMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem full_decomposition_1 (s u t w x y : R) (v : Fin 8 → R) :
    (-fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v))) 1 =
      ((2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*(u^2+w^2)) • fieldMul (fullMultiplier u w x y) (fieldConj (star h v))) 1 := by
  simp only [fullMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem full_decomposition_2 (s u t w x y : R) (v : Fin 8 → R) :
    (-fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v))) 2 =
      ((2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*(u^2+w^2)) • fieldMul (fullMultiplier u w x y) (fieldConj (star h v))) 2 := by
  simp only [fullMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem full_decomposition_3 (s u t w x y : R) (v : Fin 8 → R) :
    (-fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v))) 3 =
      ((2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*(u^2+w^2)) • fieldMul (fullMultiplier u w x y) (fieldConj (star h v))) 3 := by
  simp only [fullMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem full_decomposition_4 (s u t w x y : R) (v : Fin 8 → R) :
    (-fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v))) 4 =
      ((2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*(u^2+w^2)) • fieldMul (fullMultiplier u w x y) (fieldConj (star h v))) 4 := by
  simp only [fullMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem full_decomposition_5 (s u t w x y : R) (v : Fin 8 → R) :
    (-fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v))) 5 =
      ((2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*(u^2+w^2)) • fieldMul (fullMultiplier u w x y) (fieldConj (star h v))) 5 := by
  simp only [fullMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem full_decomposition_6 (s u t w x y : R) (v : Fin 8 → R) :
    (-fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v))) 6 =
      ((2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*(u^2+w^2)) • fieldMul (fullMultiplier u w x y) (fieldConj (star h v))) 6 := by
  simp only [fullMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem full_decomposition_7 (s u t w x y : R) (v : Fin 8 → R) :
    (-fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v))) 7 =
      ((2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*(u^2+w^2)) • fieldMul (fullMultiplier u w x y) (fieldConj (star h v))) 7 := by
  simp only [fullMultiplier, ckLeft, ckRight, slice, outer, quaternion, h,
    fieldMul, fieldConj, star, octConj, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Universal table identity, including the exact imbalance correction. -/
theorem full_outer_decomposition (s u t w x y : R) (v : Fin 8 → R) :
    -fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v)) =
      (2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) -
        (s^2+t^2-2*(u^2+w^2)) • fieldMul (fullMultiplier u w x y) (fieldConj (star h v)) := by
  funext n
  fin_cases n
  · exact full_decomposition_0 s u t w x y v
  · exact full_decomposition_1 s u t w x y v
  · exact full_decomposition_2 s u t w x y v
  · exact full_decomposition_3 s u t w x y v
  · exact full_decomposition_4 s u t w x y v
  · exact full_decomposition_5 s u t w x y v
  · exact full_decomposition_6 s u t w x y v
  · exact full_decomposition_7 s u t w x y v

theorem full_balanced_outer (s u t w x y : R) (v : Fin 8 → R)
    (hbal : s^2+t^2=2*(u^2+w^2)) :
    -fieldMul (fullMultiplier u w x y) (fieldConj (outer (quaternion s u t w) v)) =
      (2*(u^2+w^2)) • star (ckLeft x y) (star (ckRight s t) v) := by
  rw [full_outer_decomposition,hbal,sub_self,zero_smul,sub_zero]

theorem full_twist_normSq (u w x y : R) (v : Fin 8 → R) :
    normSq (fieldMul (fullMultiplier u w x y) (fieldConj v)) =
      ((u^2+w^2)*(6*x^2+3*y^2))*normSq v := by
  simp only [normSq,fieldMul,fieldConj,fullMultiplier,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem full_twist_cm2 (u w x y : R) (v : Fin 8 → R) :
    cm2 (fieldMul (fullMultiplier u w x y) (fieldConj v)) =
      ((u^2+w^2)*(6*x^2+3*y^2))*cm2 v := by
  simp only [cm2,fieldMul,fieldConj,fullMultiplier,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem full_twist_cm3 (u w x y : R) (v : Fin 8 → R) :
    cm3 (fieldMul (fullMultiplier u w x y) (fieldConj v)) =
      ((u^2+w^2)*(6*x^2+3*y^2))*cm3 v := by
  simp only [cm3,fieldMul,fieldConj,fullMultiplier,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem full_twist_cm6 (u w x y : R) (v : Fin 8 → R) :
    cm6 (fieldMul (fullMultiplier u w x y) (fieldConj v)) =
      ((u^2+w^2)*(6*x^2+3*y^2))*cm6 v := by
  simp only [cm6,fieldMul,fieldConj,fullMultiplier,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem full_twist_profile (u w x y : R) (v : Fin 8 → R)
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    fieldNormPoly (fieldMul (fullMultiplier u w x y) (fieldConj v)) = fieldNormPoly v := by
  simp only [fieldNormPoly,full_twist_normSq,full_twist_cm2,full_twist_cm3,
    full_twist_cm6,hxy,one_mul]

noncomputable def fullTwistLinear (u w x y : ℝ) : VecR →ₗ[ℝ] VecR where
  toFun := fun v => fieldMul (fullMultiplier u w x y) (fieldConj v)
  map_add' := by
    intro a b
    funext i
    fin_cases i <;>
      simp only [fieldMul,fieldConj,fullMultiplier,Pi.add_apply,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
        Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> ring
  map_smul' := by
    intro a b
    funext i
    fin_cases i <;>
      simp only [fieldMul,fieldConj,fullMultiplier,Pi.smul_apply,
        smul_eq_mul,RingHom.id_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> ring

/-- B=M_a c_K A_b inverse, using the actual normalized outer operator. -/
noncomputable def fullOperator (b : VecR) (u w x y : ℝ) : VecR →ₗ[ℝ] VecR where
  toFun := fun v => (normSq b)⁻¹ • -fullTwistLinear u w x y (outer b v)
  map_add' := by
    intro v z
    simp only [outer,star_add_right,map_add,neg_add,smul_add]
  map_smul' := by
    intro c v
    simp only [outer,star_smul_right]
    change (normSq b)⁻¹ • -fullTwistLinear u w x y (c • _) = c • ((normSq b)⁻¹ • _)
    rw [map_smul,← smul_neg,smul_comm]

theorem fullOperator_apply (b v : VecR) (u w x y : ℝ) :
    fullOperator b u w x y v =
      (normSq b)⁻¹ • -fieldMul (fullMultiplier u w x y) (fieldConj (outer b v)) := rfl

theorem full_inverse_composition (b v : VecR) (u w x y : ℝ) (hb : b ≠ 0) :
    fullOperator b u w x y (normalizedActualOuter b v) =
      fieldMul (fullMultiplier u w x y) (fieldConj v) := by
  have hq : normSq b ≠ 0 := ne_of_gt (normSq_pos b hb)
  change (normSq b)⁻¹ • -fullTwistLinear u w x y
    (outer b ((normSq b)⁻¹ • outer b v)) = _
  rw [outer_smul,outer_square,map_smul,map_smul]
  rw [← neg_smul,smul_smul,smul_smul]
  have hs : (normSq b)⁻¹ * (-(normSq b)⁻¹) * (-(normSq b)^2) = 1 := by
    field_simp [hq]
  rw [hs,one_smul]
  rfl

theorem fullOperator_norm (b v : VecR) (u w x y : ℝ)
    (hb : b ≠ 0) (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    normSq (fullOperator b u w x y v) = normSq v := by
  have hn (z : VecR) : normSq (-z) = normSq z := by
    simpa using normSq_smul (-1 : ℝ) z
  rw [fullOperator_apply,normSq_smul,hn,full_twist_normSq,outer_norm,hxy,one_mul]
  field_simp [ne_of_gt (normSq_pos b hb)]

theorem full_balanced_U_pos (s u t w : ℝ)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2)) :
    0 < u^2+w^2 := by
  have hn := normSq_pos _ hb
  rw [normSq_quaternion] at hn
  linarith

theorem fullOperator_balanced (s u t w x y : ℝ) (v : VecR)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2)) :
    fullOperator (quaternion s u t w) u w x y v =
      (1/2 : ℝ) • star (ckLeft x y) (star (ckRight s t) v) := by
  rw [fullOperator_apply,full_balanced_outer s u t w x y v hbal,smul_smul]
  have hU := ne_of_gt (full_balanced_U_pos s u t w hb hbal)
  have hn : normSq (quaternion s u t w)=4*(u^2+w^2) := by
    rw [normSq_quaternion,hbal]; ring
  have hs : (normSq (quaternion s u t w))⁻¹*(2*(u^2+w^2))=(1/2:ℝ) := by
    rw [hn]
    field_simp [hU]
    ring
  rw [hs]

theorem full_gram_positive (s u t w x y : ℝ)
    (_hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    0 < V133.gram2 (ckLeft x y) (octConj (ckRight s t)) := by
  simp only [V133.gram2,ck_orthogonal,normSq_octConj,ck_left_norm,
    ck_right_norm,zero_pow (by decide : 2 ≠ 0),sub_zero]
  rw [hbal]
  nlinarith

theorem full_input_plane (s u t w x y l k : ℝ) :
    fullIn s u t w x y l k = (-(k*(u^2+w^2))) • octConj (ckLeft x y) + l • ckRight s t := by
  funext n
  fin_cases n <;> simp [fullIn,slice,ckLeft,ckRight,octConj]
  ring

/-- Exact represented plane for the specified full-family operator. -/
theorem full_represented_input_iff (s u t w x y : ℝ) (i : VecR)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ •
      star (fullOperator (quaternion s u t w) u w x y (octConj i)) (star i v) =
        fullOperator (quaternion s u t w) u w x y v) ↔
      ∃ l k : ℝ, i = fullIn s u t w x y l k := by
  rw [normalized_representation_iff _ i hi]
  have hU := ne_of_gt (full_balanced_U_pos s u t w hb hbal)
  have he : (∀ v, fullOperator (quaternion s u t w) u w x y (star (octConj i) v) =
      star (fullOperator (quaternion s u t w) u w x y (octConj i)) v) ↔
      (∀ v, star (ckLeft x y) (star (ckRight s t) (star (octConj i) v)) =
        star (star (ckLeft x y) (star (ckRight s t) (octConj i))) v) := by
    simp only [fullOperator_balanced s u t w x y _ hb hbal,star_smul_left]
    constructor
    · intro hh v
      exact (smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0)) (hh v)
    · intro hh v
      rw [hh v]
  rw [he]
  have hf := V133.factorization_iff_plane (ckLeft x y) (octConj (ckRight s t))
    (octConj i) (full_gram_positive s u t w x y hb hbal hxy)
  simp only [octConj_involutive] at hf
  rw [hf]
  constructor
  · rintro ⟨a,c,hac⟩
    refine ⟨c,-a/(u^2+w^2),?_⟩
    have hh := congrArg octConj hac
    simp only [octConj_combination,octConj_involutive] at hh
    rw [full_input_plane]
    have ha : -((-a/(u^2+w^2))*(u^2+w^2))=a := by field_simp [hU]
    rw [ha]
    exact hh
  · rintro ⟨l,k,rfl⟩
    refine ⟨-(k*(u^2+w^2)),l,?_⟩
    rw [full_input_plane,octConj_combination,octConj_involutive]

private theorem full_swap_0 (s u t w x y l k : R)
    (_hbal : s^2+t^2=2*(u^2+w^2)) (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (fullIn s u t w x y l k))) 0 =
      ((2:R) • fullOut s u t w x y l k) 0 := by
  simp only [ckLeft,ckRight,fullIn,fullOut,slice,star,octConj,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-2*k*s)*hxy

private theorem full_swap_1 (s u t w x y l k : R)
    (_hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (fullIn s u t w x y l k))) 1 =
      ((2:R) • fullOut s u t w x y l k) 1 := by
  simp only [ckLeft,ckRight,fullIn,fullOut,slice,star,octConj,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem full_swap_2 (s u t w x y l k : R)
    (_hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (fullIn s u t w x y l k))) 2 =
      ((2:R) • fullOut s u t w x y l k) 2 := by
  simp only [ckLeft,ckRight,fullIn,fullOut,slice,star,octConj,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem full_swap_3 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (fullIn s u t w x y l k))) 3 =
      ((2:R) • fullOut s u t w x y l k) 3 := by
  simp only [ckLeft,ckRight,fullIn,fullOut,slice,star,octConj,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-l*y)*hbal

private theorem full_swap_4 (s u t w x y l k : R)
    (_hbal : s^2+t^2=2*(u^2+w^2)) (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (fullIn s u t w x y l k))) 4 =
      ((2:R) • fullOut s u t w x y l k) 4 := by
  simp only [ckLeft,ckRight,fullIn,fullOut,slice,star,octConj,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (-2*k*t)*hxy

private theorem full_swap_5 (s u t w x y l k : R)
    (_hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (fullIn s u t w x y l k))) 5 =
      ((2:R) • fullOut s u t w x y l k) 5 := by
  simp only [ckLeft,ckRight,fullIn,fullOut,slice,star,octConj,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

private theorem full_swap_6 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (fullIn s u t w x y l k))) 6 =
      ((2:R) • fullOut s u t w x y l k) 6 := by
  simp only [ckLeft,ckRight,fullIn,fullOut,slice,star,octConj,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (2*l*x)*hbal

private theorem full_swap_7 (s u t w x y l k : R)
    (_hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (fullIn s u t w x y l k))) 7 =
      ((2:R) • fullOut s u t w x y l k) 7 := by
  simp only [ckLeft,ckRight,fullIn,fullOut,slice,star,octConj,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem full_factor_swap (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    star (ckLeft x y) (star (ckRight s t) (octConj (fullIn s u t w x y l k))) =
      (2:R) • fullOut s u t w x y l k := by
  funext n
  fin_cases n
  · exact full_swap_0 s u t w x y l k hbal hxy
  · exact full_swap_1 s u t w x y l k hbal hxy
  · exact full_swap_2 s u t w x y l k hbal hxy
  · exact full_swap_3 s u t w x y l k hbal hxy
  · exact full_swap_4 s u t w x y l k hbal hxy
  · exact full_swap_5 s u t w x y l k hbal hxy
  · exact full_swap_6 s u t w x y l k hbal hxy
  · exact full_swap_7 s u t w x y l k hbal hxy

theorem full_forced_output (s u t w x y l k : ℝ)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    fullOperator (quaternion s u t w) u w x y (octConj (fullIn s u t w x y l k)) =
      fullOut s u t w x y l k := by
  rw [fullOperator_balanced s u t w x y _ hb hbal,full_factor_swap s u t w x y l k hbal hxy,
    smul_smul]
  norm_num

theorem full_input_norm (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    normSq (fullIn s u t w x y l k) = 2*(u^2+w^2)*(l^2+k^2) := by
  simp only [fullIn,slice,normSq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination l^2*hbal + (2*k^2*(u^2+w^2))*hxy

theorem full_output_norm (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    normSq (fullOut s u t w x y l k) = 2*(u^2+w^2)*(l^2+k^2) := by
  simp only [fullOut,slice,normSq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination k^2*hbal + (2*l^2*(u^2+w^2))*hxy

theorem full_swap_operator (s u t w x y l k : ℝ)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) (hi : fullIn s u t w x y l k ≠ 0) (v : VecR) :
    (normSq (fullIn s u t w x y l k))⁻¹ •
      star (fullOut s u t w x y l k) (star (fullIn s u t w x y l k) v) =
        fullOperator (quaternion s u t w) u w x y v := by
  rw [← full_forced_output s u t w x y l k hb hbal hxy]
  exact (full_represented_input_iff s u t w x y _ hb hbal hxy hi).mpr ⟨l,k,rfl⟩ v

theorem full_represented_pair_iff (s u t w x y : ℝ) (i j : VecR)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v) = fullOperator (quaternion s u t w) u w x y v) ↔
      ∃ l k : ℝ, i = fullIn s u t w x y l k ∧ j = fullOut s u t w x y l k := by
  constructor
  · intro hr
    have hj := normalized_representation_output _ i j hi hr
    rw [hj] at hr
    obtain ⟨l,k,hi'⟩ := (full_represented_input_iff s u t w x y i hb hbal hxy hi).mp hr
    refine ⟨l,k,hi',?_⟩
    rw [hj,hi',full_forced_output s u t w x y l k hb hbal hxy]
  · rintro ⟨l,k,rfl,rfl⟩
    exact full_swap_operator s u t w x y l k hb hbal hxy hi

theorem full_swap_composition (s u t w x y l k : ℝ)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) (hi : fullIn s u t w x y l k ≠ 0) (v : VecR) :
    (normSq (fullIn s u t w x y l k))⁻¹ • star (fullOut s u t w x y l k)
      (star (fullIn s u t w x y l k) (normalizedActualOuter (quaternion s u t w) v)) =
      fieldMul (fullMultiplier u w x y) (fieldConj v) := by
  rw [full_swap_operator s u t w x y l k hb hbal hxy hi,
    full_inverse_composition _ v u w x y hb]

theorem full_swap_profile (s u t w x y l k : ℝ)
    (hb : quaternion s u t w ≠ 0) (hbal : s^2+t^2=2*(u^2+w^2))
    (hxy : (u^2+w^2)*(6*x^2+3*y^2)=1) (hi : fullIn s u t w x y l k ≠ 0) (v : VecR) :
    fieldNormPoly ((normSq (fullIn s u t w x y l k))⁻¹ • star (fullOut s u t w x y l k)
      (star (fullIn s u t w x y l k) (normalizedActualOuter (quaternion s u t w) v))) =
        fieldNormPoly v := by
  rw [full_swap_composition s u t w x y l k hb hbal hxy hi]
  exact full_twist_profile u w x y v hxy

end DesertOctavian.V138
