import EnvelopeCore
import PlaceCoordinates

namespace DesertOctavian.V165
open V149

/-- The real coordinate of the actual field energy is the place modulus. -/
theorem placeReal_energyMultiplier (p : Place) (a : VecR) :
    placeReal p (fieldMul a (fieldConj a)) = placeModulus p a := by
  rw [V150.placeReal_fieldMul, V150.placeReal_fieldConj, V150.placeImag_fieldConj]
  change placeReal p a * placeReal p a - placeImag p a * (-placeImag p a) =
    placeReal p a ^ 2 + placeImag p a ^ 2
  ring

/-- The imaginary coordinate of the actual field energy vanishes. -/
theorem placeImag_energyMultiplier (p : Place) (a : VecR) :
    placeImag p (fieldMul a (fieldConj a)) = 0 := by
  rw [V150.placeImag_fieldMul, V150.placeReal_fieldConj, V150.placeImag_fieldConj]
  ring

/-- Field energy scales the real coordinate at each actual place. -/
theorem placeReal_fieldEnergy (p : Place) (a x : VecR) :
    placeReal p (fieldMul (fieldMul a (fieldConj a)) x) =
      placeModulus p a * placeReal p x := by
  rw [V150.placeReal_fieldMul, placeReal_energyMultiplier, placeImag_energyMultiplier]
  ring

/-- Field energy scales the imaginary coordinate by the same actual modulus. -/
theorem placeImag_fieldEnergy (p : Place) (a x : VecR) :
    placeImag p (fieldMul (fieldMul a (fieldConj a)) x) =
      placeModulus p a * placeImag p x := by
  rw [V150.placeImag_fieldMul, placeReal_energyMultiplier, placeImag_energyMultiplier]
  ring

/-- Every actual place lift is an eigenspace vector for field energy. -/
theorem fieldEnergy_placeLift (a : VecR) (q : Place) (r i : ℝ) :
    fieldMul (fieldMul a (fieldConj a)) (placeLift q r i) =
      placeModulus q a • placeLift q r i := by
  apply V161.eq_of_place_coordinates
  · intro p
    rw [placeReal_fieldEnergy, map_smul, V161.placeReal_placeLift]
    by_cases hpq : p = q
    · simp [hpq]
    · simp [hpq]
  · intro p
    rw [placeImag_fieldEnergy, map_smul, V161.placeImag_placeLift]
    by_cases hpq : p = q
    · simp [hpq]
    · simp [hpq]

/-- An actual two-dimensional place input has a nonzero output at another place.
The two places may coincide; no genericity or nonzero-coordinate premise is hidden. -/
def MixesPlaces (F : VecR →ₗ[ℝ] VecR) (p q : Place) : Prop :=
  ∃ r i : ℝ, placeReal p (F (placeLift q r i)) ≠ 0 ∨
    placeImag p (F (placeLift q r i)) ≠ 0

/-- Energy commutation gives the real-coordinate block equation. -/
theorem placeReal_block_energy_eq (F : VecR →ₗ[ℝ] VecR) (a : VecR)
    (p q : Place)
    (hcomm : ∀ x : VecR,
      F (fieldMul (fieldMul a (fieldConj a)) x) =
        fieldMul (fieldMul a (fieldConj a)) (F x)) (r i : ℝ) :
    placeModulus p a * placeReal p (F (placeLift q r i)) =
      placeModulus q a * placeReal p (F (placeLift q r i)) := by
  have h := congrArg (placeReal p) (hcomm (placeLift q r i))
  simpa only [fieldEnergy_placeLift, map_smul, smul_eq_mul,
    placeReal_fieldEnergy] using h.symm

/-- Energy commutation gives the imaginary-coordinate block equation. -/
theorem placeImag_block_energy_eq (F : VecR →ₗ[ℝ] VecR) (a : VecR)
    (p q : Place)
    (hcomm : ∀ x : VecR,
      F (fieldMul (fieldMul a (fieldConj a)) x) =
        fieldMul (fieldMul a (fieldConj a)) (F x)) (r i : ℝ) :
    placeModulus p a * placeImag p (F (placeLift q r i)) =
      placeModulus q a * placeImag p (F (placeLift q r i)) := by
  have h := congrArg (placeImag p) (hcomm (placeLift q r i))
  simpa only [fieldEnergy_placeLift, map_smul, smul_eq_mul,
    placeImag_fieldEnergy] using h.symm

/-- Every nonzero actual place block forces equal moduli of an arbitrary
multiplier whose field energy commutes with the real linear map. -/
theorem placeModulus_eq_of_commutes_of_mixes (F : VecR →ₗ[ℝ] VecR) (a : VecR)
    (p q : Place)
    (hcomm : ∀ x : VecR,
      F (fieldMul (fieldMul a (fieldConj a)) x) =
        fieldMul (fieldMul a (fieldConj a)) (F x))
    (hmix : MixesPlaces F p q) : placeModulus p a = placeModulus q a := by
  rcases hmix with ⟨r, i, hr | hi⟩
  · exact mul_right_cancel₀ hr (placeReal_block_energy_eq F a p q hcomm r i)
  · exact mul_right_cancel₀ hi (placeImag_block_energy_eq F a p q hcomm r i)

end DesertOctavian.V165
