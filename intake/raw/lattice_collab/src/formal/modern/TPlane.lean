import BoundaryRankOne

namespace DesertOctavian.V140
open V133 V134 V137 V138 V139

variable {R : Type*} [CommRing R]

def tP (p0 p1 : R) : Fin 8 → R := ![0,0,0,p0,0,0,p1,0]
def tQ (q0 q1 : R) : Fin 8 → R := ![q0,0,0,0,0,0,0,q1]
def tIn (p0 p1 q0 q1 l k : R) : Fin 8 → R :=
  l • tP p0 p1 + k • tQ q0 q1

theorem tP_norm (p0 p1 : R) : normSq (tP p0 p1) = 6*p0^2+3*p1^2 := by
  simp [tP,normSq]

theorem tQ_norm (q0 q1 : R) : normSq (tQ q0 q1) = q0^2+6*q1^2 := by
  simp [tQ,normSq]

theorem t_orthogonal (p0 p1 q0 q1 : R) :
    weightedInner (tP p0 p1) (octConj (tQ q0 q1)) = 0 := by
  simp [tP,tQ,weightedInner,octConj]

theorem tP_conj (p0 p1 : R) : octConj (tP p0 p1) = -tP p0 p1 := by
  funext n; fin_cases n <;> simp [tP,octConj]

theorem tIn_norm (p0 p1 q0 q1 l k : R) :
    normSq (tIn p0 p1 q0 q1 l k) =
      l^2*normSq (tP p0 p1)+k^2*normSq (tQ q0 q1) := by
  simp [tIn,tP,tQ,normSq]; ring

private theorem t_boundary_outer (s u w : R) (v : Fin 8 → R)
    (hb : s^2=2*(u^2+w^2)) :
    outer (quaternion s u 0 w) v = (-2*s) • star h (star (quaternion 0 u 0 w) v) := by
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

def tOut (s p0 p1 q0 q1 l k : K) : Fin 8 → K :=
  (s/2) • ((k*normSq (tQ q0 q1)) • tP p0 p1 +
    (l*normSq (tP p0 p1)) • octConj (tQ q0 q1))

/-- Rational labels of the full t=0 multiplier; no square root is used. -/
def tMultiplier (u w p0 p1 q0 q1 : K) : Fin 8 → K :=
  boundaryT u w (-p1*q0/2) (p0*q0) (3*p1*q1) (3*p0*q1)

/-- The signs follow the literal octavian multiplication, including Q’s scalar coordinate. -/
theorem t_forced_output (s p0 p1 q0 q1 l k : K) :
    (s/2) • star (tP p0 p1)
      (star (tQ q0 q1) (octConj (tIn p0 p1 q0 q1 l k))) =
        tOut s p0 p1 q0 q1 l k := by
  funext n
  fin_cases n <;> simp only [tOut,tIn,tP,tQ,star,octConj,normSq,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul,neg_zero] <;> ring

private theorem t_boundary_raw_factor_0 (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v 0 =
      ((2*s*(u^2+w^2)) • star (tP p0 p1) (star (tQ q0 q1) v)) 0 := by
  rw [rawConjugateOperator,t_boundary_outer s u w v hb]
  simp only [tMultiplier,boundaryT,tP,tQ,h,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem t_boundary_raw_factor_1 (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v 1 =
      ((2*s*(u^2+w^2)) • star (tP p0 p1) (star (tQ q0 q1) v)) 1 := by
  rw [rawConjugateOperator,t_boundary_outer s u w v hb]
  simp only [tMultiplier,boundaryT,tP,tQ,h,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem t_boundary_raw_factor_2 (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v 2 =
      ((2*s*(u^2+w^2)) • star (tP p0 p1) (star (tQ q0 q1) v)) 2 := by
  rw [rawConjugateOperator,t_boundary_outer s u w v hb]
  simp only [tMultiplier,boundaryT,tP,tQ,h,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem t_boundary_raw_factor_3 (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v 3 =
      ((2*s*(u^2+w^2)) • star (tP p0 p1) (star (tQ q0 q1) v)) 3 := by
  rw [rawConjugateOperator,t_boundary_outer s u w v hb]
  simp only [tMultiplier,boundaryT,tP,tQ,h,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem t_boundary_raw_factor_4 (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v 4 =
      ((2*s*(u^2+w^2)) • star (tP p0 p1) (star (tQ q0 q1) v)) 4 := by
  rw [rawConjugateOperator,t_boundary_outer s u w v hb]
  simp only [tMultiplier,boundaryT,tP,tQ,h,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem t_boundary_raw_factor_5 (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v 5 =
      ((2*s*(u^2+w^2)) • star (tP p0 p1) (star (tQ q0 q1) v)) 5 := by
  rw [rawConjugateOperator,t_boundary_outer s u w v hb]
  simp only [tMultiplier,boundaryT,tP,tQ,h,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem t_boundary_raw_factor_6 (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v 6 =
      ((2*s*(u^2+w^2)) • star (tP p0 p1) (star (tQ q0 q1) v)) 6 := by
  rw [rawConjugateOperator,t_boundary_outer s u w v hb]
  simp only [tMultiplier,boundaryT,tP,tQ,h,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem t_boundary_raw_factor_7 (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v 7 =
      ((2*s*(u^2+w^2)) • star (tP p0 p1) (star (tQ q0 q1) v)) 7 := by
  rw [rawConjugateOperator,t_boundary_outer s u w v hb]
  simp only [tMultiplier,boundaryT,tP,tQ,h,quaternion,fieldMul,fieldConj,star,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ring

private theorem t_boundary_raw_factor (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) :
    rawConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v =
      (2*s*(u^2+w^2)) • star (tP p0 p1) (star (tQ q0 q1) v) := by
  funext n
  fin_cases n
  · exact t_boundary_raw_factor_0 s u w p0 p1 q0 q1 v hb
  · exact t_boundary_raw_factor_1 s u w p0 p1 q0 q1 v hb
  · exact t_boundary_raw_factor_2 s u w p0 p1 q0 q1 v hb
  · exact t_boundary_raw_factor_3 s u w p0 p1 q0 q1 v hb
  · exact t_boundary_raw_factor_4 s u w p0 p1 q0 q1 v hb
  · exact t_boundary_raw_factor_5 s u w p0 p1 q0 q1 v hb
  · exact t_boundary_raw_factor_6 s u w p0 p1 q0 q1 v hb
  · exact t_boundary_raw_factor_7 s u w p0 p1 q0 q1 v hb

/-- Actual normalized operator, with the original outer factor retained. -/
theorem t_operator_factor (s u w p0 p1 q0 q1 : K) (v : Fin 8 → K)
    (hb : s^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    normalizedConjugateOperator (quaternion s u 0 w)
      (tMultiplier u w p0 p1 q0 q1) v =
        (s/2) • star (tP p0 p1) (star (tQ q0 q1) v) := by
  rw [normalizedConjugateOperator,t_boundary_raw_factor s u w p0 p1 q0 q1 v hb,smul_smul]
  have hn : normSq (quaternion s u 0 w)=4*(u^2+w^2) := by
    rw [normSq_quaternion]; simp only [zero_pow (by decide : 2 ≠ 0),add_zero,hb]; ring
  congr 1
  rw [hn]
  field_simp [hU]
  ring

/-- Full field-unit normalization expressed on the two plane factors. -/
theorem tMultiplier_unit_iff (u w p0 p1 q0 q1 : K) (hU : u^2+w^2 ≠ 0) :
    FieldUnit (tMultiplier u w p0 p1 q0 q1) ↔
      (u^2+w^2)*normSq (tP p0 p1)*normSq (tQ q0 q1)=2 := by
  rw [tMultiplier,boundaryT_field_unit_iff _ _ _ _ _ _ hU,tP_norm,tQ_norm]
  constructor
  · rintro ⟨hh,_⟩
    linear_combination 2*hh
  · intro hh
    constructor
    · linear_combination (1/2:K)*hh
    · ring

theorem t_unit_norm_product (s u w p0 p1 q0 q1 : K)
    (hb : s^2=2*(u^2+w^2))
    (hu : (u^2+w^2)*normSq (tP p0 p1)*normSq (tQ q0 q1)=2) :
    (s/2)^2*normSq (tP p0 p1)*normSq (tQ q0 q1)=1 := by
  linear_combination (normSq (tP p0 p1)*normSq (tQ q0 q1)/4)*hb + (1/2:K)*hu

theorem tOut_norm (s p0 p1 q0 q1 l k : K)
    (hu : (s/2)^2*normSq (tP p0 p1)*normSq (tQ q0 q1)=1) :
    normSq (tOut s p0 p1 q0 q1 l k) = normSq (tIn p0 p1 q0 q1 l k) := by
  rw [tP_norm,tQ_norm] at hu
  simp only [tOut,tIn,tP,tQ,octConj,normSq,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linear_combination (l^2*(6*p0^2+3*p1^2)+k^2*(q0^2+6*q1^2))*hu

end Field

/-- Linear map used only to apply the existing complete real Gram theorem. -/
noncomputable def tOperator (s p0 p1 q0 q1 : ℝ) : VecR →ₗ[ℝ] VecR :=
  (s/2) • pairOperator (tP p0 p1) (octConj (tQ q0 q1))

theorem tOperator_apply (s p0 p1 q0 q1 : ℝ) (v : VecR) :
    tOperator s p0 p1 q0 q1 v =
      (s/2) • star (tP p0 p1) (star (tQ q0 q1) v) := by
  simp only [tOperator,LinearMap.smul_apply,pairOperator_apply,octConj_involutive]

theorem t_gram_positive (s p0 p1 q0 q1 : ℝ)
    (hu : (s/2)^2*normSq (tP p0 p1)*normSq (tQ q0 q1)=1) :
    0 < gram2 (tP p0 p1) (octConj (tQ q0 q1)) := by
  rw [gram2,t_orthogonal,normSq_octConj]
  have hp := mul_nonneg (normSq_nonneg (tP p0 p1)) (normSq_nonneg (tQ q0 q1))
  nlinarith [sq_nonneg (s/2)]

/-- Complete real input plane, with no assumption that the input is factored. -/
theorem t_represented_input_iff (s p0 p1 q0 q1 : ℝ) (i : VecR)
    (hu : (s/2)^2*normSq (tP p0 p1)*normSq (tQ q0 q1)=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ •
      star (tOperator s p0 p1 q0 q1 (octConj i)) (star i v) =
        tOperator s p0 p1 q0 q1 v) ↔
      ∃ l k : ℝ, i = tIn p0 p1 q0 q1 l k := by
  rw [normalized_representation_iff _ i hi]
  have ht : s/2 ≠ 0 := by intro ht; rw [ht] at hu; norm_num at hu
  have he : (∀ v, tOperator s p0 p1 q0 q1 (star (octConj i) v) =
      star (tOperator s p0 p1 q0 q1 (octConj i)) v) ↔
      (∀ v, star (tP p0 p1) (star (tQ q0 q1) (star (octConj i) v)) =
        star (star (tP p0 p1) (star (tQ q0 q1) (octConj i))) v) := by
    simp only [tOperator_apply,star_smul_left]
    constructor
    · intro hh v; exact (smul_right_injective _ ht) (hh v)
    · intro hh v; rw [hh v]
  rw [he]
  have hf := factorization_iff_plane (tP p0 p1) (octConj (tQ q0 q1))
    (octConj i) (t_gram_positive s p0 p1 q0 q1 hu)
  simp only [octConj_involutive] at hf
  rw [hf]
  constructor
  · rintro ⟨a,c,hac⟩
    refine ⟨-a,c,?_⟩
    have hh := congrArg octConj hac
    simpa only [octConj_combination,octConj_involutive,tP_conj,
      smul_neg,neg_smul,tIn] using hh
  · rintro ⟨l,k,rfl⟩
    refine ⟨-l,k,?_⟩
    simp only [tIn,octConj_combination,tP_conj,smul_neg,neg_smul]

theorem t_represented_pair_iff (s p0 p1 q0 q1 : ℝ) (i j : VecR)
    (hu : (s/2)^2*normSq (tP p0 p1)*normSq (tQ q0 q1)=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v) = tOperator s p0 p1 q0 q1 v) ↔
      ∃ l k : ℝ, i = tIn p0 p1 q0 q1 l k ∧ j = tOut s p0 p1 q0 q1 l k := by
  constructor
  · intro hr
    have hj := normalized_representation_output _ i j hi hr
    rw [hj] at hr
    obtain ⟨l,k,hi'⟩ := (t_represented_input_iff s p0 p1 q0 q1 i hu hi).mp hr
    refine ⟨l,k,hi',?_⟩
    rw [hj,hi',tOperator_apply,t_forced_output]
  · rintro ⟨l,k,rfl,rfl⟩
    have hh := (t_represented_input_iff s p0 p1 q0 q1 _ hu hi).mpr ⟨l,k,rfl⟩
    simpa only [tOperator_apply,t_forced_output] using hh

/-- Complete represented pairs for the literal original normalized operator. -/
theorem t_boundary_represented_pair_iff (s u w p0 p1 q0 q1 : ℝ) (i j : VecR)
    (hb : s^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (ha : FieldUnit (tMultiplier u w p0 p1 q0 q1)) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v) =
      normalizedConjugateOperator (quaternion s u 0 w) (tMultiplier u w p0 p1 q0 q1) v) ↔
      ∃ l k : ℝ, i = tIn p0 p1 q0 q1 l k ∧ j = tOut s p0 p1 q0 q1 l k := by
  have hu := t_unit_norm_product s u w p0 p1 q0 q1 hb
    ((tMultiplier_unit_iff u w p0 p1 q0 q1 hU).mp ha)
  simpa only [t_operator_factor s u w p0 p1 q0 q1 _ hb hU,tOperator_apply]
    using t_represented_pair_iff s p0 p1 q0 q1 i j hu hi


theorem t_source_relation (s u w p0 p1 q0 q1 l k : ℝ) (v : VecR)
    (hb : s^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (ha : FieldUnit (tMultiplier u w p0 p1 q0 q1))
    (hi : tIn p0 p1 q0 q1 l k ≠ 0) :
    (normSq (tIn p0 p1 q0 q1 l k))⁻¹ •
      star (tOut s p0 p1 q0 q1 l k) (star (tIn p0 p1 q0 q1 l k)
        (normalizedActualOuter (quaternion s u 0 w) v)) =
      fieldMul (tMultiplier u w p0 p1 q0 q1) (fieldConj v) := by
  have hr := (t_boundary_represented_pair_iff s u w p0 p1 q0 q1 _ _ hb hU ha hi).mpr
    ⟨l,k,rfl,rfl⟩
  rw [hr]
  apply boundary_inverse_composition
  intro hh
  have hu : u=0 := by simpa [quaternion] using congrFun hh 1
  have hw : w=0 := by simpa [quaternion] using congrFun hh 5
  exact hU (by simp [hu,hw])

end DesertOctavian.V140
