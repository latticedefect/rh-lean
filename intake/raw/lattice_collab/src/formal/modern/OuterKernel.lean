import ExtraSix
import Detection

/-! Complete identity-Galois multiplier kernel on the explicit generic b₄=0
stratum. The multiplier is unrestricted in all eight original coordinates. -/
namespace DesertOctavian.V152
open V134 V138 V133
variable {R : Type*} [CommRing R]

/-- The two surviving coordinates, with the actual field multiplication. -/
def identityMultiplier (x y : R) : Fin 8 → R := ![x,0,0,0,0,0,y,0]

def transverseSum (b : Fin 8 → R) : R := b 1^2+b 3^2+b 5^2+b 6^2

def rawIdentityOperator (b a v : Fin 8 → R) : Fin 8 → R :=
  -fieldMul a (outer b v)

/-- The actual weighted symmetric part X+X*, before normalization. -/
def rawIdentitySym (b a v : Fin 8 → R) : Fin 8 → R :=
  -fieldMul a (outer b v) + outer b (fieldMul (fieldConj a) v)

/-- Remove the scalar diagonal; indices are output row, input column. -/
def rawIdentityConstraint (b a : Fin 8 → R) (i j : Fin 8) : R :=
  rawIdentitySym b a (coordinateBasis j) i -
    (if i=j then rawIdentitySym b a (coordinateBasis 0) 0 else 0)

private theorem constraint_02 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 0 2 = -12*b 0*(2*a 3*b 5-a 4*b 2+2*a 7*b 1) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb]
  ring

private theorem constraint_13 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 1 3 = 12*b 0*(2*a 3*b 5+a 4*b 2+2*a 7*b 1) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb]
  ring

private theorem constraint_03 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 0 3 = 24*b 0*(a 1*b 6+a 4*b 3+a 5*b 2) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb]
  ring

private theorem constraint_12 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 1 2 = -12*b 0*(a 1*b 6+a 4*b 3-a 5*b 2) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb]
  ring

private theorem constraint_01 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 0 1 =
      4*(6*a 2*b 0*b 7+a 5*radialImbalance b+6*a 7*b 0*b 2) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb]
  ring

private theorem constraint_23 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 2 3 =
      -4*(6*a 2*b 0*b 7+a 5*radialImbalance b-6*a 7*b 0*b 2) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb]
  ring

private theorem constraint_07 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 0 7 = -12*radialImbalance b*a 3+24*b 0*b 7*a 4 := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb]
  ring

private theorem constraint_06 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 0 6 =
      -6*(4*a 1*b 0*b 3+a 2*radialImbalance b-4*a 3*b 0*b 1-
        2*a 4*b 0*b 6-4*a 5*b 0*b 7+4*a 7*b 0*b 5) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb]
  ring

private theorem constraint_17 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 1 7 =
      6*(4*a 1*b 0*b 3-a 2*radialImbalance b-4*a 3*b 0*b 1-
        2*a 4*b 0*b 6+4*a 5*b 0*b 7+4*a 7*b 0*b 5) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb]
  ring

private theorem constraint_04 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 0 4 = 8*b 0*(a 1*b 1-a 5*b 5) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb]
  ring

private theorem constraint_44 (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 4 4 = 16*b 0*(a 1*b 5+a 5*b 1) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb]
  ring

/-- Six exact certificate identities from the original multiplication tables. -/
theorem identity_constraint_certificate (b a : Fin 8 → R) (hb : b 4=0) :
    rawIdentityConstraint b a 0 2+rawIdentityConstraint b a 1 3=24*b 0*b 2*a 4 ∧
    rawIdentityConstraint b a 0 3+2*rawIdentityConstraint b a 1 2=48*b 0*b 2*a 5 ∧
    rawIdentityConstraint b a 0 1+rawIdentityConstraint b a 2 3=48*b 0*b 2*a 7 ∧
    rawIdentityConstraint b a 0 7= -12*radialImbalance b*a 3+24*b 0*b 7*a 4 ∧
    rawIdentityConstraint b a 0 6+rawIdentityConstraint b a 1 7=
      -12*radialImbalance b*a 2+48*b 0*b 7*a 5 ∧
    12*b 1*rawIdentityConstraint b a 0 4-
      2*b 3*(rawIdentityConstraint b a 0 6-rawIdentityConstraint b a 1 7)+
      6*b 5*rawIdentityConstraint b a 4 4+4*b 6*rawIdentityConstraint b a 0 3=
      48*b 0*(2*a 1*transverseSum b-2*a 3*b 1*b 3+a 4*b 3*b 6+
        2*a 5*b 2*b 6+2*a 7*b 3*b 5) := by
  rw [constraint_02 b a hb, constraint_13 b a hb, constraint_03 b a hb,
    constraint_12 b a hb, constraint_01 b a hb, constraint_23 b a hb,
    constraint_07 b a hb, constraint_06 b a hb, constraint_17 b a hb,
    constraint_04 b a hb, constraint_44 b a hb]
  unfold transverseSum
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · rfl
  constructor <;> ring

private theorem inner_neg_left (v z : Fin 8 → R) :
    weightedInner (-v) z = -weightedInner v z := by
  simp only [weightedInner, Pi.neg_apply]
  ring

private theorem inner_neg_right (v z : Fin 8 → R) :
    weightedInner v (-z) = -weightedInner v z := by
  rw [weightedInner_comm, inner_neg_left, weightedInner_comm z v]

theorem rawIdentitySym_inner (b a v z : Fin 8 → R) :
    weightedInner v (rawIdentitySym b a z) =
      weightedInner (rawIdentityOperator b a v) z +
        weightedInner v (rawIdentityOperator b a z) := by
  simp only [rawIdentitySym, rawIdentityOperator, weightedInner_add_right,
    inner_neg_left, inner_neg_right, weightedInner_field, weightedInner_outer]
  ring

private theorem multiplier_action (x y : R) (v : Fin 8 → R) :
    fieldMul (identityMultiplier x y) v = x • v+y • fieldMul imaginary6 v := by
  funext i
  fin_cases i <;> simp [identityMultiplier, imaginary6, fieldMul] <;> ring

private theorem multiplier_conj (x y : R) :
    fieldConj (identityMultiplier x y) = identityMultiplier x (-y) := by
  ext i
  fin_cases i <;> simp [identityMultiplier, fieldConj]

theorem rawIdentitySym_multiplier (b v : Fin 8 → R) (x y : R) :
    rawIdentitySym b (identityMultiplier x y) v = (-y) • anti6 b v := by
  rw [rawIdentitySym, multiplier_action, multiplier_conj, multiplier_action]
  change -(x • outer b v+y • fieldMul imaginary6 (outer b v))+
      V151.outerLinear b (x • v+(-y) • fieldMul imaginary6 v) = _
  rw [map_add, map_smul, map_smul, V151.outerLinear_apply, V151.outerLinear_apply]
  funext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, anti6]
  ring

theorem raw_identity_symmetric_formula (b v z : Fin 8 → R) (x y : R)
    (hb : b 4=0) :
    weightedInner (rawIdentityOperator b (identityMultiplier x y) v) z+
      weightedInner v (rawIdentityOperator b (identityMultiplier x y) z)=
      (12*y*b 0*b 2)*weightedInner v z := by
  rw [← rawIdentitySym_inner, rawIdentitySym_multiplier,
    anti6_of_support b z (by simp [Extra6Support, hb]),
    smul_smul, weightedInner_smul_right]
  rw [hb]
  ring

section Field
variable {K : Type*} [Field K] [CharZero K]

private theorem inner_ext_right (x y : Fin 8 → K)
    (he : ∀ v, weightedInner v x=weightedInner v y) : x=y := by
  funext i
  have hh := he (coordinateBasis i)
  fin_cases i <;> simpa [weightedInner, coordinateBasis] using hh

theorem raw_constraints_of_scalar (b a : Fin 8 → K)
    (hs : ScalarSymmetric (rawIdentityOperator b a)) :
    ∀ i j, rawIdentityConstraint b a i j=0 := by
  rcases hs with ⟨c,hc⟩
  have hx (z) : rawIdentitySym b a z=c • z := by
    apply inner_ext_right
    intro v
    rw [rawIdentitySym_inner, hc, weightedInner_smul_right]
  intro i j
  simp only [rawIdentityConstraint, hx, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i=j
  · subst j
    simp [coordinateBasis]
  · simp [coordinateBasis, hij, Ne.symm hij]

/-- Necessity for an arbitrary eight-coordinate multiplier. -/
theorem raw_identity_kernel_necessity (b a : Fin 8 → K)
    (hb : b 4=0) (h0 : b 0≠0) (h2 : b 2≠0)
    (hα : radialImbalance b≠0) (hU : transverseSum b≠0)
    (hs : ScalarSymmetric (rawIdentityOperator b a)) :
    a=identityMultiplier (a 0) (a 6) := by
  have hc := raw_constraints_of_scalar b a hs
  rcases identity_constraint_certificate b a hb with ⟨e4,e5,e7,e3,e2,e1⟩
  simp only [hc, add_zero, mul_zero, sub_zero] at e4 e5 e7 e3 e2 e1
  have ha4 : a 4=0 := (mul_eq_zero.mp e4.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) h0) h2)
  have ha5 : a 5=0 := (mul_eq_zero.mp e5.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) h0) h2)
  have ha7 : a 7=0 := (mul_eq_zero.mp e7.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) h0) h2)
  rw [ha4, mul_zero, add_zero] at e3
  rw [ha5, mul_zero, add_zero] at e2
  have ha3 : a 3=0 := (mul_eq_zero.mp e3.symm).resolve_left
    (mul_ne_zero (by norm_num) hα)
  have ha2 : a 2=0 := (mul_eq_zero.mp e2.symm).resolve_left
    (mul_ne_zero (by norm_num) hα)
  simp only [ha3, ha4, ha5, ha7, mul_zero, zero_mul, sub_zero, add_zero] at e1
  have hprod : 2*a 1*transverseSum b=0 :=
    (mul_eq_zero.mp e1.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have ha1 : a 1=0 := (mul_eq_zero.mp
    ((mul_eq_zero.mp hprod).resolve_right hU)).resolve_left (by norm_num)
  funext i
  fin_cases i <;> simp [identityMultiplier, ha1, ha2, ha3, ha4, ha5, ha7]

/-- Complete kernel; no multiplier-support premise is used. -/
theorem raw_identity_scalar_iff (b a : Fin 8 → K)
    (hb : b 4=0) (h0 : b 0≠0) (h2 : b 2≠0)
    (hα : radialImbalance b≠0) (hU : transverseSum b≠0) :
    ScalarSymmetric (rawIdentityOperator b a) ↔ ∃ x y, a=identityMultiplier x y := by
  constructor
  · intro hs
    exact ⟨a 0,a 6,raw_identity_kernel_necessity b a hb h0 h2 hα hU hs⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨12*y*b 0*b 2,fun v z => raw_identity_symmetric_formula b v z x y hb⟩

omit [CharZero K] in
theorem identityMultiplier_fieldUnit_iff (x y : K) :
    FieldUnit (identityMultiplier x y) ↔ x^2+3*y^2=1 := by
  have hp : fieldMul (identityMultiplier x y) (fieldConj (identityMultiplier x y))=
      ![x^2+3*y^2,0,0,0,0,0,0,0] := by
    funext i
    fin_cases i <;> simp [identityMultiplier, fieldMul, fieldConj] <;> ring
  unfold FieldUnit
  rw [hp]
  constructor
  · intro hh
    exact congrFun hh 0
  · intro hh
    rw [hh]

omit [CharZero K] in
theorem admissionOperator_identity (b a v : Fin 8 → K) :
    V151.admissionOperator b a true true true v=(normSq b)⁻¹ • rawIdentityOperator b a v := by
  have hg : V146.galoisMap true true true (outer b v)=outer b v := by
    funext i
    fin_cases i <;> simp [V146.galoisMap, V146.galoisSign]
  rw [V151.admissionOperator, hg, rawIdentityOperator]
  funext i
  simp

omit [CharZero K] in
private theorem identity_scalar_smul_iff (r : K) (hr : r≠0)
    (T : (Fin 8 → K) → (Fin 8 → K)) :
    ScalarSymmetric (fun v => r • T v) ↔ ScalarSymmetric T := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c/r,?_⟩
    intro v z
    have hh := hc v z
    rw [weightedInner_smul_left, weightedInner_smul_right, ← mul_add] at hh
    apply mul_left_cancel₀ hr
    rw [hh]
    field_simp
  · rintro ⟨c,hc⟩
    refine ⟨r*c,?_⟩
    intro v z
    rw [weightedInner_smul_left, weightedInner_smul_right, ← mul_add, hc]
    ring

omit [CharZero K] in
/-- The exact scalar for the actual normalized V151 identity-Galois operator. -/
theorem actual_identity_symmetric_formula (b v z : Fin 8 → K) (x y : K)
    (hb : b 4=0) :
    weightedInner (V151.admissionOperator b (identityMultiplier x y) true true true v) z+
      weightedInner v (V151.admissionOperator b (identityMultiplier x y) true true true z)=
      (12*y*b 0*b 2/normSq b)*weightedInner v z := by
  rw [admissionOperator_identity, admissionOperator_identity,
    weightedInner_smul_left, weightedInner_smul_right, ← mul_add,
    raw_identity_symmetric_formula b v z x y hb]
  simp only [div_eq_mul_inv]
  ring

/-- Complete full8 kernel on the stated generic stratum, with nonzero norm explicit. -/
theorem actual_identity_scalar_iff (b a : Fin 8 → K)
    (hb : b 4=0) (h0 : b 0≠0) (h2 : b 2≠0)
    (hα : radialImbalance b≠0) (hU : transverseSum b≠0) (hq : normSq b≠0) :
    ScalarSymmetric (V151.admissionOperator b a true true true) ↔
      ∃ x y, a=identityMultiplier x y := by
  have hop : V151.admissionOperator b a true true true=
      fun v => (normSq b)⁻¹ • rawIdentityOperator b a v :=
    funext (admissionOperator_identity b a)
  rw [hop, identity_scalar_smul_iff _ (inv_ne_zero hq),
    raw_identity_scalar_iff b a hb h0 h2 hα hU]

/-- The full field-unit locus is the conic x²+3y²=1, not just a physical norm test. -/
theorem actual_identity_fieldUnit_iff (b a : Fin 8 → K)
    (hb : b 4=0) (h0 : b 0≠0) (h2 : b 2≠0)
    (hα : radialImbalance b≠0) (hU : transverseSum b≠0) (hq : normSq b≠0) :
    (ScalarSymmetric (V151.admissionOperator b a true true true) ∧ FieldUnit a) ↔
      ∃ x y, a=identityMultiplier x y ∧ x^2+3*y^2=1 := by
  rw [actual_identity_scalar_iff b a hb h0 h2 hα hU hq]
  constructor
  · rintro ⟨⟨x,y,rfl⟩,hu⟩
    exact ⟨x,y,rfl,(identityMultiplier_fieldUnit_iff x y).mp hu⟩
  · rintro ⟨x,y,rfl,hu⟩
    exact ⟨⟨x,y,rfl⟩,(identityMultiplier_fieldUnit_iff x y).mpr hu⟩

end Field

end DesertOctavian.V152
