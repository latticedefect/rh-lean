import ExtraSix
import PlaceCoordinates
import EnvelopeCore

/-! Unit-free energy commutation on the actual real PB vectors. -/
namespace DesertOctavian.V165
open V133

/-- The actual field multiplier composed with its weighted adjoint. -/
def fieldEnergy (a : VecR) : VecR := fieldMul a (fieldConj a)

/-- Associativity of the literal real field table follows at all four actual places. -/
theorem fieldMul_assoc_real (a b x : VecR) :
    fieldMul (fieldMul a b) x = fieldMul a (fieldMul b x) := by
  apply V161.eq_of_place_coordinates
  · intro p
    simp only [V150.placeReal_fieldMul, V150.placeImag_fieldMul]
    ring
  · intro p
    simp only [V150.placeReal_fieldMul, V150.placeImag_fieldMul]
    ring

/-- Commutativity retains every real PB coordinate, including all zero strata. -/
theorem fieldMul_comm_real (a b : VecR) : fieldMul a b = fieldMul b a := by
  apply V161.eq_of_place_coordinates
  · intro p
    simp only [V150.placeReal_fieldMul]
    ring
  · intro p
    simp only [V150.placeImag_fieldMul]
    ring

noncomputable def fieldMulLinear (a : VecR) : VecR →ₗ[ℝ] VecR where
  toFun := fieldMul a
  map_add' := V164.fieldMul_add_right a
  map_smul' := by
    intro r x
    exact V164.fieldMul_smul_right r a x

theorem fieldMulLinear_apply (a x : VecR) :
    fieldMulLinear a x = fieldMul a x := rfl

/-- The physical quadratic form determines its real weighted bilinear form. -/
theorem weightedInner_of_norm_isometry (F : VecR →ₗ[ℝ] VecR)
    (hFq : ∀ x, normSq (F x) = normSq x) (x y : VecR) :
    weightedInner (F x) (F y) = weightedInner x y := by
  have h := hFq (x + y)
  rw [map_add, normSq_add, normSq_add, hFq x, hFq y] at h
  linarith

/-- Nondegeneracy is for the actual physical weighted form on all real vectors. -/
theorem eq_of_weightedInner_right {x y : VecR}
    (h : ∀ v, weightedInner v x = weightedInner v y) : x = y := by
  have hz : normSq (x - y) = 0 := by
    rw [← weightedInner_self, weightedInner_sub_left,
      weightedInner_comm x (x - y), weightedInner_comm y (x - y), h (x - y)]
    exact sub_self _
  exact sub_eq_zero.mp ((normSq_eq_zero_iff (x - y)).mp hz)

/-- A supplied right inverse of a physical isometry is its weighted adjoint. -/
theorem weightedInner_isometry_inverse (F G : VecR →ₗ[ℝ] VecR)
    (hFG : ∀ x, F (G x) = x) (hFq : ∀ x, normSq (F x) = normSq x)
    (x y : VecR) : weightedInner (F x) y = weightedInner x (G y) := by
  simpa only [hFG] using weightedInner_of_norm_isometry F hFq x (G y)

/-- Every admitted real multiplier commutes through the isometry at its energy.
No unit or nonpreservation hypothesis is required. -/
theorem fieldEnergy_commutes (F G : VecR →ₗ[ℝ] VecR)
    (hFG : ∀ x, F (G x) = x) (hFq : ∀ x, normSq (F x) = normSq x)
    (a : VecR) (ha : V138.ScalarSymmetric (fun x => fieldMul a (F x)))
    (x : VecR) :
    F (fieldMul (fieldEnergy a) x) = fieldMul (fieldEnergy a) (F x) := by
  let B : VecR →ₗ[ℝ] VecR := (fieldMulLinear a).comp F
  let D : VecR →ₗ[ℝ] VecR := G.comp (fieldMulLinear (fieldConj a))
  have hadj (u v : VecR) : weightedInner (B u) v = weightedInner u (D v) := by
    change weightedInner (fieldMul a (F u)) v =
      weightedInner u (G (fieldMul (fieldConj a) v))
    rw [V152.weightedInner_field, weightedInner_isometry_inverse F G hFG hFq]
  obtain ⟨c, hc⟩ := ha
  have hsum (v : VecR) : D v + B v = c • v := by
    apply eq_of_weightedInner_right
    intro u
    rw [weightedInner_add_right, weightedInner_smul_right, ← hadj]
    exact hc u v
  have hD (v : VecR) : D v = c • v - B v := eq_sub_of_add_eq (hsum v)
  have hnormal (v : VecR) : B (D v) = D (B v) := by
    rw [hD v, map_sub, map_smul, hD (B v)]
  have henergy (v : VecR) :
      fieldMul (fieldEnergy a) v = G (fieldMul (fieldEnergy a) (F v)) := by
    have hn := hnormal v
    change fieldMul a (F (G (fieldMul (fieldConj a) v))) =
      G (fieldMul (fieldConj a) (fieldMul a (F v))) at hn
    rw [hFG, ← fieldMul_assoc_real, ← fieldMul_assoc_real,
      fieldMul_comm_real (fieldConj a) a] at hn
    exact hn
  calc
    F (fieldMul (fieldEnergy a) x) =
        F (G (fieldMul (fieldEnergy a) (F x))) := congrArg F (henergy x)
    _ = fieldMul (fieldEnergy a) (F x) := hFG _

end DesertOctavian.V165
