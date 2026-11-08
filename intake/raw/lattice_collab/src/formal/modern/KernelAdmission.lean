import BoundaryKernel
import FullConjugateReturn

namespace DesertOctavian.V138
open V134

/-- The generic actual scalar-adjoint kernel has a rational field-unit point
exactly when its outer norm parameter is represented by X²+2Y². This theorem
quantifies over arbitrary rational multipliers, not only a constructed family. -/
theorem rational_actual_unit_admission_iff (s u t w : ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hs : s ≠ 0) (ht : t ≠ 0) :
    (∃ a : Fin 8 → ℚ,
      ScalarSymmetric (normalizedConjugateOperator (quaternion s u t w) a) ∧
        FieldUnit a) ↔ ∃ r z : ℚ, u^2+w^2=r^2+2*z^2 := by
  have hU : u^2+w^2 ≠ 0 := by
    intro hz
    rw [hz] at hbal
    have hsp := sq_pos_of_ne_zero hs
    nlinarith [sq_nonneg t]
  have he : (∃ a : Fin 8 → ℚ,
      ScalarSymmetric (normalizedConjugateOperator (quaternion s u t w) a) ∧
        FieldUnit a) ↔ ∃ x y : ℚ, FieldUnit (fullMultiplier u w x y) := by
    constructor
    · rintro ⟨a,hscalar,hunit⟩
      have hc := (actual_scalar_iff_constraints s u t w a hbal hU).mp hscalar
      obtain ⟨x,y,rfl⟩ := (generic_kernel_iff s u t w a hs ht hU).mp hc
      exact ⟨x,y,hunit⟩
    · rintro ⟨x,y,hunit⟩
      refine ⟨fullMultiplier u w x y,?_,hunit⟩
      apply (actual_scalar_iff_constraints s u t w _ hbal hU).mpr
      exact (generic_kernel_iff s u t w _ hs ht hU).mpr ⟨x,y,rfl⟩
  rw [he]
  simpa only [FieldUnit] using rational_full_unit_admission_iff u w hU

end DesertOctavian.V138
