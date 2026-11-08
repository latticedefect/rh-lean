import BoundaryKernel
import LatticeSlice

namespace DesertOctavian.V142
open V134 V135 V138

variable {R : Type*} [CommRing R]

/-- The actual Galois sign action tau_H = (+,-,+). -/
def tauH (v : Fin 8 → R) : Fin 8 → R :=
  ![v 0,v 1,-v 2,-v 3,v 4,v 5,-v 6,-v 7]

/-- Multiplication by the field clock h=e4. -/
def clockField (a : Fin 8 → R) : Fin 8 → R := fieldMul h a

theorem clockField_coordinates (a : Fin 8 → R) :
    clockField a = ![-a 4,-a 5,-a 6,-a 7,a 0,a 1,a 2,a 3] := by
  funext n
  fin_cases n <;> simp [clockField,fieldMul,h,Matrix.cons_val]

/-- The multiplier transport has the explicit inverse -h. -/
theorem clockField_inv (a : Fin 8 → R) : clockField (-clockField a) = a := by
  funext n
  fin_cases n <;> simp [clockField_coordinates,Matrix.cons_val]

theorem clockField_inverse (a : Fin 8 → R) : -clockField (clockField a) = a := by
  funext n
  fin_cases n <;> simp [clockField_coordinates,Matrix.cons_val]

theorem clockField_bijective : Function.Bijective (clockField (R:=R)) := by
  constructor
  · intro a b hab
    have hh := congrArg (fun v => -clockField v) hab
    simpa only [clockField_inverse] using hh
  · intro a
    exact ⟨-clockField a,clockField_inv a⟩

theorem clockField_field_product (a : Fin 8 → R) :
    fieldMul (clockField a) (fieldConj (clockField a)) = fieldMul a (fieldConj a) := by
  funext n
  fin_cases n <;>
    simp only [clockField_coordinates,fieldMul,fieldConj,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem clockField_move (a v : Fin 8 → R) :
    fieldMul a (clockField v) = fieldMul (clockField a) v := by
  funext n
  fin_cases n <;>
    simp only [clockField_coordinates,fieldMul,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Fin.isValue] <;> ring

private theorem core_transport_0 (s u t w : R) (v : Fin 8 → R) :
    (tauH (fieldConj (outer (quaternion s u t w) v)) +
      (s^2+t^2-2*(u^2+w^2)) • clockField (fieldConj (v+star h v))) 0 =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) 0 := by
  simp only [tauH,clockField_coordinates,fieldConj,outer,quaternion,star,octConj,h,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zero_mul,mul_zero,add_zero,zero_add,
    one_mul,mul_one,neg_zero]
  ring

private theorem core_transport_1 (s u t w : R) (v : Fin 8 → R) :
    (tauH (fieldConj (outer (quaternion s u t w) v)) +
      (s^2+t^2-2*(u^2+w^2)) • clockField (fieldConj (v+star h v))) 1 =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) 1 := by
  simp only [tauH,clockField_coordinates,fieldConj,outer,quaternion,star,octConj,h,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zero_mul,mul_zero,add_zero,zero_add,
    one_mul,mul_one,neg_zero]
  ring

private theorem core_transport_2 (s u t w : R) (v : Fin 8 → R) :
    (tauH (fieldConj (outer (quaternion s u t w) v)) +
      (s^2+t^2-2*(u^2+w^2)) • clockField (fieldConj (v+star h v))) 2 =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) 2 := by
  simp only [tauH,clockField_coordinates,fieldConj,outer,quaternion,star,octConj,h,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zero_mul,mul_zero,add_zero,zero_add,
    one_mul,mul_one,neg_zero]
  ring

private theorem core_transport_3 (s u t w : R) (v : Fin 8 → R) :
    (tauH (fieldConj (outer (quaternion s u t w) v)) +
      (s^2+t^2-2*(u^2+w^2)) • clockField (fieldConj (v+star h v))) 3 =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) 3 := by
  simp only [tauH,clockField_coordinates,fieldConj,outer,quaternion,star,octConj,h,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zero_mul,mul_zero,add_zero,zero_add,
    one_mul,mul_one,neg_zero]
  ring

private theorem core_transport_4 (s u t w : R) (v : Fin 8 → R) :
    (tauH (fieldConj (outer (quaternion s u t w) v)) +
      (s^2+t^2-2*(u^2+w^2)) • clockField (fieldConj (v+star h v))) 4 =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) 4 := by
  simp only [tauH,clockField_coordinates,fieldConj,outer,quaternion,star,octConj,h,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zero_mul,mul_zero,add_zero,zero_add,
    one_mul,mul_one,neg_zero]
  ring

private theorem core_transport_5 (s u t w : R) (v : Fin 8 → R) :
    (tauH (fieldConj (outer (quaternion s u t w) v)) +
      (s^2+t^2-2*(u^2+w^2)) • clockField (fieldConj (v+star h v))) 5 =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) 5 := by
  simp only [tauH,clockField_coordinates,fieldConj,outer,quaternion,star,octConj,h,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zero_mul,mul_zero,add_zero,zero_add,
    one_mul,mul_one,neg_zero]
  ring

private theorem core_transport_6 (s u t w : R) (v : Fin 8 → R) :
    (tauH (fieldConj (outer (quaternion s u t w) v)) +
      (s^2+t^2-2*(u^2+w^2)) • clockField (fieldConj (v+star h v))) 6 =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) 6 := by
  simp only [tauH,clockField_coordinates,fieldConj,outer,quaternion,star,octConj,h,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zero_mul,mul_zero,add_zero,zero_add,
    one_mul,mul_one,neg_zero]
  ring

private theorem core_transport_7 (s u t w : R) (v : Fin 8 → R) :
    (tauH (fieldConj (outer (quaternion s u t w) v)) +
      (s^2+t^2-2*(u^2+w^2)) • clockField (fieldConj (v+star h v))) 7 =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) 7 := by
  simp only [tauH,clockField_coordinates,fieldConj,outer,quaternion,star,octConj,h,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zero_mul,mul_zero,add_zero,zero_add,
    one_mul,mul_one,neg_zero]
  ring

/-- Unnormalized identity with the exact imbalance error retained. -/
theorem tau_core_transport_with_imbalance (s u t w : R) (v : Fin 8 → R) :
    tauH (fieldConj (outer (quaternion s u t w) v)) +
      (s^2+t^2-2*(u^2+w^2)) • clockField (fieldConj (v+star h v)) =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) := by
  funext n
  fin_cases n
  · exact core_transport_0 s u t w v
  · exact core_transport_1 s u t w v
  · exact core_transport_2 s u t w v
  · exact core_transport_3 s u t w v
  · exact core_transport_4 s u t w v
  · exact core_transport_5 s u t w v
  · exact core_transport_6 s u t w v
  · exact core_transport_7 s u t w v

theorem tau_core_transport (s u t w : R) (v : Fin 8 → R)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    tauH (fieldConj (outer (quaternion s u t w) v)) =
      clockField (fieldConj (outer (quaternion (-t) u s w) v)) := by
  simpa only [hb,sub_self,zero_smul,add_zero] using
    tau_core_transport_with_imbalance s u t w v

/-- Balance transfers by rotating the real and h coordinates. -/
theorem galoisOuter_balanced (s u t w : R)
    (hb : s^2+t^2=2*(u^2+w^2)) : (-t)^2+s^2=2*(u^2+w^2) := by
  linear_combination hb

/-- The transport preserves the physical norm before any balance assumption. -/
theorem galoisOuter_normSq (s u t w : R) :
    normSq (quaternion (-t) u s w) = normSq (quaternion s u t w) := by
  rw [normSq_quaternion,normSq_quaternion]
  ring

section Field
variable {K : Type*} [Field K]

/-- The tau_H c_K operator in the original literal order and normalization. -/
noncomputable def tauOperator (b a v : Fin 8 → K) : Fin 8 → K :=
  (normSq b)⁻¹ • -fieldMul a (tauH (fieldConj (outer b v)))

/-- Arbitrary multipliers, including all boundary and zero coordinates. -/
theorem tauOperator_transport (s u t w : K) (a v : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    tauOperator (quaternion s u t w) a v =
      normalizedConjugateOperator (quaternion (-t) u s w) (clockField a) v := by
  unfold tauOperator normalizedConjugateOperator rawConjugateOperator
  rw [tau_core_transport s u t w v hb,clockField_move,galoisOuter_normSq]

/-- Explicit inverse transport, retaining the same represented input and output. -/
theorem tauOperator_inverse_transport (s u t w : K) (a v : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    normalizedConjugateOperator (quaternion s u t w) a v =
      tauOperator (quaternion t u (-s) w) (-clockField a) v := by
  have hb' : t^2+(-s)^2=2*(u^2+w^2) := by linear_combination hb
  simpa only [neg_neg,clockField_inv] using
    (tauOperator_transport t u (-s) w (-clockField a) v hb').symm

theorem fieldUnit_clockField_iff (a : Fin 8 → K) :
    FieldUnit (clockField a) ↔ FieldUnit a := by
  unfold FieldUnit
  rw [clockField_field_product]

end Field

/-- Rotation preserves both directions of original octB/12 lattice membership,
including half-integral u,w. It does not change either represented factor. -/
theorem galoisOuter_lattice_iff (s u t w : ℝ) :
    InOriginalLattice (quaternion (-t) u s w) ↔
      InOriginalLattice (quaternion s u t w) := by
  rw [quaternion_lattice_iff,quaternion_lattice_iff]
  constructor
  · rintro ⟨⟨T,hT⟩,hs,hu,hw⟩
    refine ⟨hs,⟨-T,?_⟩,hu,hw⟩
    push_cast
    linarith
  · rintro ⟨hs,⟨T,hT⟩,hu,hw⟩
    refine ⟨⟨-T,?_⟩,hs,hu,hw⟩
    push_cast
    linarith

end DesertOctavian.V142
