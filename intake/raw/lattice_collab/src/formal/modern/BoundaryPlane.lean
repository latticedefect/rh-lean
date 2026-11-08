import BoundaryKernel

namespace DesertOctavian.V139
open V133 V134 V137 V138

variable {R : Type*} [CommRing R]

def planeP (p0 p1 : R) : Fin 8 → R := ![0,0,p0,0,p1,0,0,0]
def planeQ (q0 q1 : R) : Fin 8 → R := ![0,0,0,q0,0,0,q1,0]
def planeIn (p0 p1 q0 q1 l k : R) : Fin 8 → R :=
  l • planeP p0 p1 + k • planeQ q0 q1

theorem planeP_norm (p0 p1 : R) : normSq (planeP p0 p1) = 3*p0^2+p1^2 := by
  simp [planeP,normSq]

theorem planeQ_norm (q0 q1 : R) : normSq (planeQ q0 q1) = 6*q0^2+3*q1^2 := by
  simp [planeQ,normSq]

theorem plane_orthogonal (p0 p1 q0 q1 : R) :
    weightedInner (planeP p0 p1) (octConj (planeQ q0 q1)) = 0 := by
  simp [planeP,planeQ,weightedInner,octConj]

theorem planeP_conj (p0 p1 : R) : octConj (planeP p0 p1) = -planeP p0 p1 := by
  funext n; fin_cases n <;> simp [planeP,octConj]

theorem planeQ_conj (q0 q1 : R) : octConj (planeQ q0 q1) = -planeQ q0 q1 := by
  funext n; fin_cases n <;> simp [planeQ,octConj]

theorem planeIn_norm (p0 p1 q0 q1 l k : R) :
    normSq (planeIn p0 p1 q0 q1 l k) =
      l^2*normSq (planeP p0 p1)+k^2*normSq (planeQ q0 q1) := by
  simp [planeIn,planeP,planeQ,normSq]; ring

private theorem boundary_outer (u t w : R) (v : Fin 8 → R)
    (hb : t^2=2*(u^2+w^2)) :
    outer (quaternion 0 u t w) v = (2*t) • star (quaternion 0 u 0 w) v := by
  funext n
  fin_cases n <;> simp only [outer,quaternion,star,octConj,h,Pi.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue,
    zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one,neg_zero]
  · linear_combination (-(v 4))*hb
  · linear_combination (-(v 5))*hb
  · linear_combination (v 6)*hb
  · linear_combination (v 7)*hb
  · linear_combination (v 0)*hb
  · linear_combination (v 1)*hb
  · linear_combination (-(v 2))*hb
  · linear_combination (-(v 3))*hb

section Field
variable {K : Type*} [Field K] [CharZero K]

def planeOut (t p0 p1 q0 q1 l k : K) : Fin 8 → K :=
  (t/2) • ((k*normSq (planeQ q0 q1)) • planeP p0 p1 -
    (l*normSq (planeP p0 p1)) • planeQ q0 q1)

/-- Rational labels of the full s=0 multiplier; no square root is used. -/
def planeMultiplier (u w p0 p1 q0 q1 : K) : Fin 8 → K :=
  boundaryS u w (-p1*q1/2) (p1*q0) (3*p0*q0) ((3/2)*p0*q1)

/-- The signs follow the literal pure-imaginary octavian multiplication. -/
theorem plane_forced_output (t p0 p1 q0 q1 l k : K) :
    (t/2) • star (planeP p0 p1)
      (star (planeQ q0 q1) (octConj (planeIn p0 p1 q0 q1 l k))) =
        planeOut t p0 p1 q0 q1 l k := by
  funext n
  fin_cases n <;> simp only [planeOut,planeIn,planeP,planeQ,star,octConj,normSq,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul,neg_zero] <;> ring

private theorem boundary_raw_factor_0 (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v 0 =
      ((2*t*(u^2+w^2)) • star (planeP p0 p1) (star (planeQ q0 q1) v)) 0 := by
  rw [rawConjugateOperator,boundary_outer u t w v hb]
  simp only [planeMultiplier,boundaryS,planeP,planeQ,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem boundary_raw_factor_1 (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v 1 =
      ((2*t*(u^2+w^2)) • star (planeP p0 p1) (star (planeQ q0 q1) v)) 1 := by
  rw [rawConjugateOperator,boundary_outer u t w v hb]
  simp only [planeMultiplier,boundaryS,planeP,planeQ,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem boundary_raw_factor_2 (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v 2 =
      ((2*t*(u^2+w^2)) • star (planeP p0 p1) (star (planeQ q0 q1) v)) 2 := by
  rw [rawConjugateOperator,boundary_outer u t w v hb]
  simp only [planeMultiplier,boundaryS,planeP,planeQ,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem boundary_raw_factor_3 (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v 3 =
      ((2*t*(u^2+w^2)) • star (planeP p0 p1) (star (planeQ q0 q1) v)) 3 := by
  rw [rawConjugateOperator,boundary_outer u t w v hb]
  simp only [planeMultiplier,boundaryS,planeP,planeQ,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem boundary_raw_factor_4 (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v 4 =
      ((2*t*(u^2+w^2)) • star (planeP p0 p1) (star (planeQ q0 q1) v)) 4 := by
  rw [rawConjugateOperator,boundary_outer u t w v hb]
  simp only [planeMultiplier,boundaryS,planeP,planeQ,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem boundary_raw_factor_5 (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v 5 =
      ((2*t*(u^2+w^2)) • star (planeP p0 p1) (star (planeQ q0 q1) v)) 5 := by
  rw [rawConjugateOperator,boundary_outer u t w v hb]
  simp only [planeMultiplier,boundaryS,planeP,planeQ,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem boundary_raw_factor_6 (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v 6 =
      ((2*t*(u^2+w^2)) • star (planeP p0 p1) (star (planeQ q0 q1) v)) 6 := by
  rw [rawConjugateOperator,boundary_outer u t w v hb]
  simp only [planeMultiplier,boundaryS,planeP,planeQ,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem boundary_raw_factor_7 (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v 7 =
      ((2*t*(u^2+w^2)) • star (planeP p0 p1) (star (planeQ q0 q1) v)) 7 := by
  rw [rawConjugateOperator,boundary_outer u t w v hb]
  simp only [planeMultiplier,boundaryS,planeP,planeQ,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem boundary_raw_factor (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v =
      (2*t*(u^2+w^2)) • star (planeP p0 p1) (star (planeQ q0 q1) v) := by
  funext n
  fin_cases n
  · exact boundary_raw_factor_0 u t w p0 p1 q0 q1 v hb
  · exact boundary_raw_factor_1 u t w p0 p1 q0 q1 v hb
  · exact boundary_raw_factor_2 u t w p0 p1 q0 q1 v hb
  · exact boundary_raw_factor_3 u t w p0 p1 q0 q1 v hb
  · exact boundary_raw_factor_4 u t w p0 p1 q0 q1 v hb
  · exact boundary_raw_factor_5 u t w p0 p1 q0 q1 v hb
  · exact boundary_raw_factor_6 u t w p0 p1 q0 q1 v hb
  · exact boundary_raw_factor_7 u t w p0 p1 q0 q1 v hb

/-- Actual normalized operator, with the original outer factor retained. -/
theorem boundary_operator_factor (u t w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    normalizedConjugateOperator (quaternion 0 u t w)
      (planeMultiplier u w p0 p1 q0 q1) v =
        (t/2) • star (planeP p0 p1) (star (planeQ q0 q1) v) := by
  rw [normalizedConjugateOperator,boundary_raw_factor u t w p0 p1 q0 q1 v hb,smul_smul]
  have hn : normSq (quaternion 0 u t w)=4*(u^2+w^2) := by
    rw [normSq_quaternion]; simp only [zero_pow (by decide : 2 ≠ 0),zero_add,hb]; ring
  congr 1
  rw [hn]
  field_simp [hU]
  ring

/-- Full field-unit normalization expressed on the two plane factors. -/
theorem planeMultiplier_unit_iff (u w p0 p1 q0 q1 : K) (hU : u^2+w^2 ≠ 0) :
    FieldUnit (planeMultiplier u w p0 p1 q0 q1) ↔
      (u^2+w^2)*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=2 := by
  rw [planeMultiplier,boundaryS_field_unit_iff _ _ _ _ _ _ hU,planeP_norm,planeQ_norm]
  constructor
  · rintro ⟨hh,_⟩
    linear_combination 2*hh
  · intro hh
    constructor
    · linear_combination (1/2:K)*hh
    · ring

theorem plane_unit_norm_product (u t w p0 p1 q0 q1 : K)
    (hb : t^2=2*(u^2+w^2))
    (hu : (u^2+w^2)*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=2) :
    (t/2)^2*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=1 := by
  linear_combination (normSq (planeP p0 p1)*normSq (planeQ q0 q1)/4)*hb + (1/2:K)*hu

theorem planeOut_norm (t p0 p1 q0 q1 l k : K)
    (hu : (t/2)^2*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=1) :
    normSq (planeOut t p0 p1 q0 q1 l k) = normSq (planeIn p0 p1 q0 q1 l k) := by
  rw [planeP_norm,planeQ_norm] at hu
  simp only [planeOut,planeIn,planeP,planeQ,normSq,Pi.smul_apply,Pi.add_apply,
    Pi.sub_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (l^2*(3*p0^2+p1^2)+k^2*(6*q0^2+3*q1^2))*hu

end Field

/-- Linear map used only to apply the existing complete real Gram theorem. -/
noncomputable def planeOperator (t p0 p1 q0 q1 : ℝ) : VecR →ₗ[ℝ] VecR :=
  (t/2) • pairOperator (planeP p0 p1) (octConj (planeQ q0 q1))

theorem planeOperator_apply (t p0 p1 q0 q1 : ℝ) (v : VecR) :
    planeOperator t p0 p1 q0 q1 v =
      (t/2) • star (planeP p0 p1) (star (planeQ q0 q1) v) := by
  simp only [planeOperator,LinearMap.smul_apply,pairOperator_apply,octConj_involutive]

theorem plane_gram_positive (t p0 p1 q0 q1 : ℝ)
    (hu : (t/2)^2*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=1) :
    0 < gram2 (planeP p0 p1) (octConj (planeQ q0 q1)) := by
  rw [gram2,plane_orthogonal,normSq_octConj]
  have hp := mul_nonneg (normSq_nonneg (planeP p0 p1)) (normSq_nonneg (planeQ q0 q1))
  nlinarith [sq_nonneg (t/2)]

/-- Complete real input plane, with no assumption that the input is factored. -/
theorem plane_represented_input_iff (t p0 p1 q0 q1 : ℝ) (i : VecR)
    (hu : (t/2)^2*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ •
      star (planeOperator t p0 p1 q0 q1 (octConj i)) (star i v) =
        planeOperator t p0 p1 q0 q1 v) ↔
      ∃ l k : ℝ, i = planeIn p0 p1 q0 q1 l k := by
  rw [normalized_representation_iff _ i hi]
  have ht : t/2 ≠ 0 := by intro ht; rw [ht] at hu; norm_num at hu
  have he : (∀ v, planeOperator t p0 p1 q0 q1 (star (octConj i) v) =
      star (planeOperator t p0 p1 q0 q1 (octConj i)) v) ↔
      (∀ v, star (planeP p0 p1) (star (planeQ q0 q1) (star (octConj i) v)) =
        star (star (planeP p0 p1) (star (planeQ q0 q1) (octConj i))) v) := by
    simp only [planeOperator_apply,star_smul_left]
    constructor
    · intro hh v; exact (smul_right_injective _ ht) (hh v)
    · intro hh v; rw [hh v]
  rw [he]
  have hf := factorization_iff_plane (planeP p0 p1) (octConj (planeQ q0 q1))
    (octConj i) (plane_gram_positive t p0 p1 q0 q1 hu)
  simp only [octConj_involutive] at hf
  rw [hf]
  constructor
  · rintro ⟨a,c,hac⟩
    refine ⟨-a,c,?_⟩
    have hh := congrArg octConj hac
    simpa only [octConj_combination,octConj_involutive,planeP_conj,
      smul_neg,neg_smul,planeIn] using hh
  · rintro ⟨l,k,rfl⟩
    refine ⟨-l,k,?_⟩
    simp only [planeIn,octConj_combination,planeP_conj,smul_neg,neg_smul]

theorem plane_represented_pair_iff (t p0 p1 q0 q1 : ℝ) (i j : VecR)
    (hu : (t/2)^2*normSq (planeP p0 p1)*normSq (planeQ q0 q1)=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v) = planeOperator t p0 p1 q0 q1 v) ↔
      ∃ l k : ℝ, i = planeIn p0 p1 q0 q1 l k ∧ j = planeOut t p0 p1 q0 q1 l k := by
  constructor
  · intro hr
    have hj := normalized_representation_output _ i j hi hr
    rw [hj] at hr
    obtain ⟨l,k,hi'⟩ := (plane_represented_input_iff t p0 p1 q0 q1 i hu hi).mp hr
    refine ⟨l,k,hi',?_⟩
    rw [hj,hi',planeOperator_apply,plane_forced_output]
  · rintro ⟨l,k,rfl,rfl⟩
    have hh := (plane_represented_input_iff t p0 p1 q0 q1 _ hu hi).mpr ⟨l,k,rfl⟩
    simpa only [planeOperator_apply,plane_forced_output] using hh

/-- Complete represented pairs for the literal original normalized operator. -/
theorem boundary_represented_pair_iff (u t w p0 p1 q0 q1 : ℝ) (i j : VecR)
    (hb : t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (ha : FieldUnit (planeMultiplier u w p0 p1 q0 q1)) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v) =
      normalizedConjugateOperator (quaternion 0 u t w) (planeMultiplier u w p0 p1 q0 q1) v) ↔
      ∃ l k : ℝ, i = planeIn p0 p1 q0 q1 l k ∧ j = planeOut t p0 p1 q0 q1 l k := by
  have hu := plane_unit_norm_product u t w p0 p1 q0 q1 hb
    ((planeMultiplier_unit_iff u w p0 p1 q0 q1 hU).mp ha)
  simpa only [boundary_operator_factor u t w p0 p1 q0 q1 _ hb hU,planeOperator_apply]
    using plane_represented_pair_iff t p0 p1 q0 q1 i j hu hi


private theorem field_twist_smul (a v : VecR) (r : ℝ) :
    fieldMul a (fieldConj (r • v)) = r • fieldMul a (fieldConj v) := by
  funext n
  fin_cases n <;> simp only [fieldMul,fieldConj,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

/-- Literal source relation, retaining field conjugation and the original
normalized octavian outer map as different operations. -/
theorem boundary_inverse_composition (b a v : VecR) (hb : b ≠ 0) :
    normalizedConjugateOperator b a (normalizedActualOuter b v) = fieldMul a (fieldConj v) := by
  have hq : normSq b ≠ 0 := ne_of_gt (normSq_pos b hb)
  unfold normalizedConjugateOperator rawConjugateOperator normalizedActualOuter
  rw [outer_smul,outer_square,field_twist_smul,field_twist_smul]
  rw [← neg_smul,smul_smul,smul_smul]
  have hh : (normSq b)⁻¹ * (-(normSq b)⁻¹) * (-(normSq b)^2) = 1 := by
    field_simp [hq]
  rw [hh,one_smul]

theorem boundary_plane_source_relation (u t w p0 p1 q0 q1 l k : ℝ) (v : VecR)
    (hb : t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (ha : FieldUnit (planeMultiplier u w p0 p1 q0 q1))
    (hi : planeIn p0 p1 q0 q1 l k ≠ 0) :
    (normSq (planeIn p0 p1 q0 q1 l k))⁻¹ •
      star (planeOut t p0 p1 q0 q1 l k) (star (planeIn p0 p1 q0 q1 l k)
        (normalizedActualOuter (quaternion 0 u t w) v)) =
      fieldMul (planeMultiplier u w p0 p1 q0 q1) (fieldConj v) := by
  have hr := (boundary_represented_pair_iff u t w p0 p1 q0 q1 _ _ hb hU ha hi).mpr
    ⟨l,k,rfl,rfl⟩
  rw [hr]
  apply boundary_inverse_composition
  intro hh
  have hu : u=0 := by simpa [quaternion] using congrFun hh 1
  have hw : w=0 := by simpa [quaternion] using congrFun hh 5
  exact hU (by simp [hu,hw])

end DesertOctavian.V139
