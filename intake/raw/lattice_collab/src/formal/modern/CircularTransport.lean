import CircularKernel
import GaloisTransport

namespace DesertOctavian.V143
open V134 V135 V138 V142

variable {R : Type*} [CommRing R]

private theorem conjugate_add (a b : Fin 8 → R) :
    fieldConj (a+b) = fieldConj a + fieldConj b := by
  funext n
  fin_cases n <;> simp [fieldConj,Matrix.cons_val,add_comm]

private theorem conjugate_smul (c : R) (a : Fin 8 → R) :
    fieldConj (c • a) = c • fieldConj a := by
  funext n
  fin_cases n <;> simp [fieldConj,Matrix.cons_val]

private theorem conjugate_tau (a : Fin 8 → R) :
    fieldConj (tauH (fieldConj a)) = tauH a := by
  funext n
  fin_cases n <;> simp [fieldConj,tauH,Matrix.cons_val]

private theorem conjugate_clock (a : Fin 8 → R) :
    fieldConj (clockField (fieldConj a)) = -clockField a := by
  funext n
  fin_cases n <;> simp [fieldConj,clockField_coordinates,Matrix.cons_val]

private theorem negative_clock_move (a v : Fin 8 → R) :
    fieldMul a (-clockField v) = fieldMul (-clockField a) v := by
  funext n
  fin_cases n <;>
    simp only [clockField_coordinates,fieldMul,Pi.neg_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

/-- The exact imbalance survives transport; it disappears only on balance. -/
theorem circular_core_with_imbalance (s u t w : R) (v : Fin 8 → R) :
    tauH (outer (quaternion s u t w) v) -
      (s^2+t^2-2*(u^2+w^2)) • clockField (v+star h v) =
      -clockField (outer (quaternion (-t) u s w) v) := by
  have hh := congrArg fieldConj (tau_core_transport_with_imbalance s u t w v)
  rw [conjugate_add,conjugate_smul,conjugate_tau,conjugate_clock,conjugate_clock] at hh
  simpa only [smul_neg,sub_eq_add_neg] using hh

theorem circular_core_transport (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    tauH (outer (quaternion s u t w) v) =
      -clockField (outer (quaternion (-t) u s w) v) := by
  simpa only [hb,sub_self,zero_smul,sub_zero] using
    circular_core_with_imbalance s u t w v

private theorem conjugate_neg (a : Fin 8 → R) :
    fieldConj (-a) = -fieldConj a := by
  funext n
  fin_cases n <;> simp [fieldConj,Matrix.cons_val]

private theorem field_mul_neg_both_0 (a b : Fin 8 → R) :
    fieldMul (-a) (-b) 0 = fieldMul a b 0 := by
  simp only [fieldMul,Pi.neg_apply,Matrix.cons_val_zero,
    Fin.isValue,mul_neg,neg_mul,neg_neg]

private theorem field_mul_neg_both_1 (a b : Fin 8 → R) :
    fieldMul (-a) (-b) 1 = fieldMul a b 1 := by
  simp only [fieldMul,Pi.neg_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.isValue,mul_neg,neg_mul,neg_neg]

private theorem field_mul_neg_both_2 (a b : Fin 8 → R) :
    fieldMul (-a) (-b) 2 = fieldMul a b 2 := by
  simp only [fieldMul,Pi.neg_apply,
    Matrix.cons_val,Fin.isValue,mul_neg,neg_mul,neg_neg]

private theorem field_mul_neg_both_3 (a b : Fin 8 → R) :
    fieldMul (-a) (-b) 3 = fieldMul a b 3 := by
  simp only [fieldMul,Pi.neg_apply,
    Matrix.cons_val,Fin.isValue,mul_neg,neg_mul,neg_neg]

private theorem field_mul_neg_both_4 (a b : Fin 8 → R) :
    fieldMul (-a) (-b) 4 = fieldMul a b 4 := by
  simp only [fieldMul,Pi.neg_apply,
    Matrix.cons_val,Fin.isValue,mul_neg,neg_mul,neg_neg]

private theorem field_mul_neg_both_5 (a b : Fin 8 → R) :
    fieldMul (-a) (-b) 5 = fieldMul a b 5 := by
  simp only [fieldMul,Pi.neg_apply,
    Matrix.cons_val,Fin.isValue,mul_neg,neg_mul,neg_neg]

private theorem field_mul_neg_both_6 (a b : Fin 8 → R) :
    fieldMul (-a) (-b) 6 = fieldMul a b 6 := by
  simp only [fieldMul,Pi.neg_apply,
    Matrix.cons_val,Fin.isValue,mul_neg,neg_mul,neg_neg]

private theorem field_mul_neg_both_7 (a b : Fin 8 → R) :
    fieldMul (-a) (-b) 7 = fieldMul a b 7 := by
  simp only [fieldMul,Pi.neg_apply,
    Matrix.cons_val,Fin.isValue,mul_neg,neg_mul,neg_neg]

private theorem field_mul_neg_both (a b : Fin 8 → R) :
    fieldMul (-a) (-b) = fieldMul a b := by
  funext n
  fin_cases n
  · exact field_mul_neg_both_0 a b
  · exact field_mul_neg_both_1 a b
  · exact field_mul_neg_both_2 a b
  · exact field_mul_neg_both_3 a b
  · exact field_mul_neg_both_4 a b
  · exact field_mul_neg_both_5 a b
  · exact field_mul_neg_both_6 a b
  · exact field_mul_neg_both_7 a b

/-- Clock rotation with its required minus sign preserves the whole field product. -/
theorem negative_clock_field_product (a : Fin 8 → R) :
    fieldMul (-clockField a) (fieldConj (-clockField a)) =
      fieldMul a (fieldConj a) := by
  rw [conjugate_neg,field_mul_neg_both,clockField_field_product]

section Field
variable {K : Type*} [Field K]

/-- Literal tau_H branch: there is no field conjugation in this operator. -/
noncomputable def circularTauOperator (b a v : Fin 8 → K) : Fin 8 → K :=
  (normSq b)⁻¹ • -fieldMul a (tauH (outer b v))

/-- Same represented operator, with the data rotated and both signs retained. -/
theorem circularTau_transport (s u t w : K) (a v : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    circularTauOperator (quaternion s u t w) a v =
      identityOperator (quaternion (-t) u s w) (-clockField a) v := by
  unfold circularTauOperator identityOperator rawIdentityOperator
  rw [circular_core_transport s u t w v hb,negative_clock_move,galoisOuter_normSq]

/-- Explicit inverse; it changes neither member of a represented ordered pair. -/
theorem circularTau_inverse_transport (s u t w : K) (a v : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    identityOperator (quaternion s u t w) a v =
      circularTauOperator (quaternion t u (-s) w) (clockField a) v := by
  have hb' : t^2+(-s)^2=2*(u^2+w^2) := by linear_combination hb
  simpa only [neg_neg,clockField_inverse] using
    (circularTau_transport t u (-s) w (clockField a) v hb').symm

theorem fieldUnit_negative_clock_iff (a : Fin 8 → K) :
    FieldUnit (-clockField a) ↔ FieldUnit a := by
  unfold FieldUnit
  rw [negative_clock_field_product]

end Field

/-- The full generic tau_H unit kernel is the same circular plane. -/
theorem circularTau_admissible_iff (s u t w : ℝ) (a : VecR)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0) :
    (ScalarSymmetric (circularTauOperator (quaternion s u t w) a) ∧ FieldUnit a) ↔
      ∃ x y : ℝ, a=circle x y ∧ x^2+y^2=1 := by
  have hop : circularTauOperator (quaternion s u t w) a =
      identityOperator (quaternion (-t) u s w) (-clockField a) := by
    funext v
    exact circularTau_transport s u t w a v hb
  rw [hop,← fieldUnit_negative_clock_iff a,
    identity_admissible_iff (-t) u s w (-clockField a)
      (galoisOuter_balanced s u t w hb) (neg_ne_zero.mpr ht) hs]
  constructor
  · rintro ⟨x,y,ha,hxy⟩
    refine ⟨-y,x,?_,?_⟩
    · have hh := congrArg clockField ha
      rw [clockField_inv] at hh
      simpa [clockField_coordinates,circle,Matrix.cons_val] using hh
    · nlinarith [hxy]
  · rintro ⟨x,y,rfl,hxy⟩
    refine ⟨y,-x,?_,?_⟩
    · funext n
      fin_cases n <;> simp [clockField_coordinates,circle,Matrix.cons_val]
    · nlinarith [hxy]

end DesertOctavian.V143
