import FieldEmbedding
import ZeroAdmission

namespace DesertOctavian.V161
open V149

/-- Each actual place lift is linear in its two real coordinates. -/
theorem placeLift_linear (p : Place) (r i : ℝ) :
    placeLift p r i = r • placeLift p 1 0 + i • placeLift p 0 1 := by
  funext j
  fin_cases j <;> simp [placeLift] <;> ring

/-- A lift contributes its real coordinate only at its own place. -/
theorem placeReal_placeLift (p q : Place) (r i : ℝ) :
    placeReal p (placeLift q r i) = if p = q then r else 0 := by
  have h2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rcases p with ⟨e, d⟩
  rcases q with ⟨f, g⟩
  cases e <;> cases d <;> cases f <;> cases g <;>
    simp [placeReal, placeLift, placeA, placeB] <;> ring_nf <;>
      simp [h2, h3] <;> ring

/-- A lift contributes its imaginary coordinate only at its own place. -/
theorem placeImag_placeLift (p q : Place) (r i : ℝ) :
    placeImag p (placeLift q r i) = if p = q then i else 0 := by
  have h2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rcases p with ⟨e, d⟩
  rcases q with ⟨f, g⟩
  cases e <;> cases d <;> cases f <;> cases g <;>
    simp [placeImag, placeLift, placeA, placeB] <;> ring_nf <;>
      simp [h2, h3] <;> ring

/-- Synthesis from arbitrary four-place data recovers every real coordinate. -/
theorem placeReal_sum_placeLift (r i : Place → ℝ) (p : Place) :
    placeReal p (∑ q : Place, placeLift q (r q) (i q)) = r p := by
  simp [map_sum, placeReal_placeLift]

/-- Synthesis from arbitrary four-place data recovers every imaginary coordinate. -/
theorem placeImag_sum_placeLift (r i : Place → ℝ) (p : Place) :
    placeImag p (∑ q : Place, placeLift q (r q) (i q)) = i p := by
  simp [map_sum, placeImag_placeLift]

/-- All four actual places reconstruct every real PB vector. -/
theorem sum_placeLift_coordinates (a : VecR) :
    (∑ p : Place, placeLift p (placeReal p a) (placeImag p a)) = a := by
  have h2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  funext j
  fin_cases j <;>
    simp [Fintype.sum_prod_type, Finset.sum_apply, placeLift, placeReal,
      placeImag, placeA, placeB] <;> ring_nf <;> simp [h2, h3] <;> ring

/-- Equality at every place is equality of arbitrary real PB vectors. -/
theorem eq_of_place_coordinates {a b : VecR}
    (hr : ∀ p : Place, placeReal p a = placeReal p b)
    (hi : ∀ p : Place, placeImag p a = placeImag p b) : a = b := by
  rw [← sum_placeLift_coordinates a, ← sum_placeLift_coordinates b]
  apply Finset.sum_congr rfl
  intro p _
  rw [hr p, hi p]

/-- The joint map of four places, with both coordinates retained, is injective. -/
theorem place_coordinates_injective :
    Function.Injective (fun a : VecR => fun p : Place => (placeReal p a, placeImag p a)) := by
  intro a b h
  apply eq_of_place_coordinates
  · intro p
    exact congrArg Prod.fst (congrFun h p)
  · intro p
    exact congrArg Prod.snd (congrFun h p)

/-- The full real field-unit equation is exactly four unit-circle equations. -/
theorem fieldUnit_iff_place_norm (a : VecR) :
    V138.FieldUnit a ↔ ∀ p : Place, placeReal p a ^ 2 + placeImag p a ^ 2 = 1 := by
  constructor
  · intro ha p
    obtain ⟨hn, h2, h3, h6⟩ := (V154.fieldUnit_iff_modulus a).mp ha
    change embeddingModulus (placeA p) (placeB p) a = 1
    rw [embeddingModulus_coordinates _ _ _ (placeA_sq p) (placeB_sq p),
      hn, h2, h3, h6]
    ring
  · intro ha
    unfold V138.FieldUnit
    apply eq_of_place_coordinates
    · intro p
      rw [V150.placeReal_fieldMul, V150.placeReal_fieldConj,
        V150.placeImag_fieldConj, V150.placeReal_one]
      nlinarith [ha p]
    · intro p
      rw [V150.placeImag_fieldMul, V150.placeReal_fieldConj,
        V150.placeImag_fieldConj, V150.placeImag_one]
      ring

end DesertOctavian.V161
