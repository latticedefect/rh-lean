import KernelAdmission

namespace DesertOctavian.V141
open V134 V135 V137 V138

noncomputable def genericRatCast (a : Fin 8 → ℚ) : VecR := fun n => (a n : ℝ)

theorem generic_cast_quaternion (s u t w : ℚ) :
    genericRatCast (quaternion s u t w)=quaternion (s:ℝ) (u:ℝ) (t:ℝ) (w:ℝ) := by
  funext n
  fin_cases n <;> simp [genericRatCast,quaternion]

theorem generic_cast_multiplier (u w x y : ℚ) :
    genericRatCast (fullMultiplier u w x y)=fullMultiplier (u:ℝ) (w:ℝ) (x:ℝ) (y:ℝ) := by
  funext n
  fin_cases n <;> simp [genericRatCast,fullMultiplier]

/-- Arbitrary actual rational generic kernel units, not an assumed constructed
multiplier, supply the exact represented family and real operator. -/
theorem generic_actual_multiplier (s u t w : ℚ) (a : Fin 8 → ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0)
    (hscalar : ScalarSymmetric (normalizedConjugateOperator (quaternion s u t w) a))
    (hunit : FieldUnit a) :
    ∃ x y : ℚ, a=fullMultiplier u w x y ∧
      (u^2+w^2)*(6*x^2+3*y^2)=1 ∧
      ∀ v : VecR,
        normalizedConjugateOperator (genericRatCast (quaternion s u t w)) (genericRatCast a) v =
          fullOperator (quaternion (s:ℝ) (u:ℝ) (t:ℝ) (w:ℝ)) (u:ℝ) (w:ℝ) (x:ℝ) (y:ℝ) v := by
  have hU : u^2+w^2≠0 := by
    intro hz
    rw [hz] at hbal
    nlinarith [sq_pos_of_ne_zero hs,sq_nonneg t]
  have hc := (actual_scalar_iff_constraints s u t w a hbal hU).mp hscalar
  obtain ⟨x,y,rfl⟩ := (generic_kernel_iff s u t w a hs ht hU).mp hc
  refine ⟨x,y,rfl,(full_unit_iff u w x y).mp hunit,?_⟩
  intro v
  rw [generic_cast_quaternion,generic_cast_multiplier]
  rfl

end DesertOctavian.V141
