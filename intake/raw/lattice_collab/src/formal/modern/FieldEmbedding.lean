import ModulusGeometry
import RadicalDescent
import BoundaryKernel

namespace DesertOctavian.V150
open V149

/-- Evaluation of the literal PB table at any of its four real places. -/
theorem placeReal_fieldMul (p : Place) (x y : VecR) :
    placeReal p (fieldMul x y) =
      placeReal p x * placeReal p y - placeImag p x * placeImag p y := by
  simp only [placeReal, placeImag, fieldMul, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  rw [placeA_sq, placeB_sq]
  ring

theorem placeImag_fieldMul (p : Place) (x y : VecR) :
    placeImag p (fieldMul x y) =
      placeReal p x * placeImag p y + placeImag p x * placeReal p y := by
  simp only [placeReal, placeImag, fieldMul, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val]
  ring_nf
  rw [placeA_sq, placeB_sq]
  ring

theorem placeReal_fieldConj (p : Place) (x : VecR) :
    placeReal p (fieldConj x) = placeReal p x := by
  simp [placeReal, fieldConj]

theorem placeImag_fieldConj (p : Place) (x : VecR) :
    placeImag p (fieldConj x) = -placeImag p x := by
  simp [placeImag, fieldConj]
  ring

theorem placeReal_one (p : Place) :
    placeReal p (![1,0,0,0,0,0,0,0] : VecR) = 1 := by simp [placeReal]

theorem placeImag_one (p : Place) :
    placeImag p (![1,0,0,0,0,0,0,0] : VecR) = 0 := by simp [placeImag]

theorem castQ_one :
    castQ (![1,0,0,0,0,0,0,0] : VecQ) = (![1,0,0,0,0,0,0,0] : VecR) := by
  funext i
  fin_cases i <;> simp [castQ]

theorem fieldConj_castQ (a : VecQ) :
    fieldConj (castQ a) = castQ (fieldConj a) := by
  funext i
  fin_cases i <;> simp [fieldConj, castQ]

/-- One place is injective on rational PB coordinates, not on all real vectors. -/
theorem rational_place_injective (x y : VecQ)
    (hr : placeReal (true, true) (castQ x) = placeReal (true, true) (castQ y))
    (hi : placeImag (true, true) (castQ x) = placeImag (true, true) (castQ y)) :
    x = y := by
  have hr' : ((x 0 - y 0 : ℚ) : ℝ) + ((x 1 - y 1 : ℚ) : ℝ) * Real.sqrt 2 +
      ((x 2 - y 2 : ℚ) : ℝ) * Real.sqrt 3 +
      ((x 3 - y 3 : ℚ) : ℝ) * (Real.sqrt 2 * Real.sqrt 3) = 0 := by
    simp only [placeReal, placeA, placeB, castQ, LinearMap.coe_mk, AddHom.coe_mk,
      ↓reduceIte] at hr
    push_cast
    linear_combination hr
  have hi' : ((x 4 - y 4 : ℚ) : ℝ) + ((x 5 - y 5 : ℚ) : ℝ) * Real.sqrt 2 +
      ((x 6 - y 6 : ℚ) : ℝ) * Real.sqrt 3 +
      ((x 7 - y 7 : ℚ) : ℝ) * (Real.sqrt 2 * Real.sqrt 3) = 0 := by
    simp only [placeImag, placeA, placeB, castQ, LinearMap.coe_mk, AddHom.coe_mk,
      ↓reduceIte] at hi
    push_cast
    linear_combination hi
  obtain ⟨h0, h1, h2, h3⟩ := radical_relation_zero _ _ _ _ hr'
  obtain ⟨h4, h5, h6, h7⟩ := radical_relation_zero _ _ _ _ hi'
  funext i
  fin_cases i
  all_goals first | exact sub_eq_zero.mp h0 | exact sub_eq_zero.mp h1 |
    exact sub_eq_zero.mp h2 | exact sub_eq_zero.mp h3 | exact sub_eq_zero.mp h4 |
    exact sub_eq_zero.mp h5 | exact sub_eq_zero.mp h6 | exact sub_eq_zero.mp h7

/-- Rationality upgrades a unit norm at one place to the full eight-coordinate equation. -/
theorem fieldUnit_of_place_norm (a : VecQ)
    (h : placeReal (true, true) (castQ a) ^ 2 +
      placeImag (true, true) (castQ a) ^ 2 = 1) : V138.FieldUnit a := by
  unfold V138.FieldUnit
  apply rational_place_injective
  · rw [castQ_one, ← fieldMul_ratCast, ← fieldConj_castQ, placeReal_fieldMul,
      placeReal_fieldConj, placeImag_fieldConj, placeReal_one]
    nlinarith [h]
  · rw [castQ_one, ← fieldMul_ratCast, ← fieldConj_castQ, placeImag_fieldMul,
      placeReal_fieldConj, placeImag_fieldConj, placeImag_one]
    ring

theorem fieldUnit_iff_plus_modulus (a : VecQ) :
    V138.FieldUnit a ↔ placeModulus (true, true) (castQ a) = 1 := by
  constructor
  · intro h
    have hc := congrArg castQ h
    rw [castQ_one, ← fieldMul_ratCast, ← fieldConj_castQ] at hc
    have hr := congrArg (placeReal (true, true)) hc
    rw [placeReal_fieldMul, placeReal_fieldConj, placeImag_fieldConj,
      placeReal_one] at hr
    change placeReal (true, true) (castQ a) ^ 2 +
      placeImag (true, true) (castQ a) ^ 2 = 1
    nlinarith [hr]
  · exact fieldUnit_of_place_norm a

end DesertOctavian.V150
