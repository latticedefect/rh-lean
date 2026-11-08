import PlaceCoordinates
import CircleFiber
import AdmissionProper

namespace DesertOctavian.V161
open V149

/-- Coefficients of a real functional in the four actual place planes. -/
noncomputable def realCoefficient (ℓ : VecR →ₗ[ℝ] ℝ) (p : Place) : ℝ :=
  ℓ (placeLift p 1 0)

noncomputable def imagCoefficient (ℓ : VecR →ₗ[ℝ] ℝ) (p : Place) : ℝ :=
  ℓ (placeLift p 0 1)

theorem linear_functional_place_expansion (ℓ : VecR →ₗ[ℝ] ℝ) (a : VecR) :
    ℓ a = ∑ p : Place,
      (realCoefficient ℓ p * placeReal p a + imagCoefficient ℓ p * placeImag p a) := by
  conv_lhs => rw [← sum_placeLift_coordinates a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [placeLift_linear]
  simp only [map_add, map_smul, smul_eq_mul, realCoefficient, imagCoefficient]
  ring

/-- The chosen place depends only on the nonzero functional. -/
theorem exists_nonzero_place_coefficient (ℓ : VecR →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    ∃ p : Place, realCoefficient ℓ p ≠ 0 ∨ imagCoefficient ℓ p ≠ 0 := by
  by_contra h
  push_neg at h
  apply hℓ
  apply LinearMap.ext
  intro a
  rw [linear_functional_place_expansion]
  simp [fun p => (h p).1, fun p => (h p).2]

/-- Full field units on one affine linear level with the other places fixed. -/
def unitLinearFiber (ℓ : VecR →ₗ[ℝ] ℝ) (c : ℝ) (p : Place)
    (r i : Place → ℝ) : Set VecR :=
  {a | V138.FieldUnit a ∧ ℓ a = c ∧
    ∀ q : Place, q ≠ p → placeReal q a = r q ∧ placeImag q a = i q}

theorem unitLinearFiber_encard_le_two (ℓ : VecR →ₗ[ℝ] ℝ) (c : ℝ)
    (p : Place) (r i : Place → ℝ)
    (hp : realCoefficient ℓ p ≠ 0 ∨ imagCoefficient ℓ p ≠ 0) :
    (unitLinearFiber ℓ c p r i).encard ≤ 2 := by
  classical
  let rest : ℝ := ∑ q ∈ Finset.univ.erase p,
      (realCoefficient ℓ q * r q + imagCoefficient ℓ q * i q)
  apply encard_le_two_of_injOn_lineCircleFiber
    (f := fun a => (placeReal p a, placeImag p a)) (c := c - rest) hp
  · intro a ha
    rcases ha with ⟨hu, hc, hf⟩
    constructor
    · exact (fieldUnit_iff_place_norm a).mp hu p
    · have hexp := linear_functional_place_expansion ℓ a
      have hrest : (∑ q ∈ Finset.univ.erase p,
          (realCoefficient ℓ q * placeReal q a + imagCoefficient ℓ q * placeImag q a)) = rest := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [(hf q (Finset.mem_erase.mp hq).1).1, (hf q (Finset.mem_erase.mp hq).1).2]
      have hsum := Finset.sum_erase_add (s := Finset.univ)
        (fun q => realCoefficient ℓ q * placeReal q a + imagCoefficient ℓ q * placeImag q a)
        (Finset.mem_univ p)
      rw [hrest, ← hexp, hc] at hsum
      dsimp
      linarith
  · intro a ha b hb hab
    apply eq_of_place_coordinates
    · intro q
      by_cases hq : q = p
      · subst q
        exact congrArg Prod.fst hab
      · exact ((ha.2.2 q hq).1).trans ((hb.2.2 q hq).1).symm
    · intro q
      by_cases hq : q = p
      · subst q
        exact congrArg Prod.snd hab
      · exact ((ha.2.2 q hq).2).trans ((hb.2.2 q hq).2).symm

/-- Every nonzero linear constraint has one uniformly finite place direction. -/
theorem exists_place_all_unitLinearFibers_encard_le_two
    (ℓ : VecR →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    ∃ p : Place, ∀ (c : ℝ) (r i : Place → ℝ),
      (unitLinearFiber ℓ c p r i).encard ≤ 2 := by
  obtain ⟨p, hp⟩ := exists_nonzero_place_coefficient ℓ hℓ
  exact ⟨p, fun c r i => unitLinearFiber_encard_le_two ℓ c p r i hp⟩

/-- The same fibers on any proper real linear subspace. -/
def unitSubmoduleFiber (K : Submodule ℝ VecR) (p : Place)
    (r i : Place → ℝ) : Set VecR :=
  {a | V138.FieldUnit a ∧ a ∈ K ∧
    ∀ q : Place, q ≠ p → placeReal q a = r q ∧ placeImag q a = i q}

theorem exists_place_all_unitSubmoduleFibers_encard_le_two
    (K : Submodule ℝ VecR) (hK : K ≠ ⊤) :
    ∃ p : Place, ∀ (r i : Place → ℝ),
      (unitSubmoduleFiber K p r i).encard ≤ 2 := by
  obtain ⟨ℓ, hℓ, hzero⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hK) inferInstance
  obtain ⟨p, hp⟩ := exists_place_all_unitLinearFibers_encard_le_two ℓ hℓ
  refine ⟨p, fun r i => ?_⟩
  apply (Set.encard_le_encard (t := unitLinearFiber ℓ 0 p r i) ?_).trans (hp 0 r i)
  intro a ha
  refine ⟨ha.1, ?_, ha.2.2⟩
  have hz : ℓ a ∈ K.map ℓ := ⟨a, ha.2.1, rfl⟩
  rw [hzero] at hz
  exact hz

/-- Literal actual admission, with all eight Galois labels and full field units. -/
def actualAdmissionFiber (b : VecR) (e d k : Bool) (p : Place)
    (r i : Place → ℝ) : Set VecR :=
  {a | V138.FieldUnit a ∧ V138.ScalarSymmetric (V151.admissionOperator b a e d k) ∧
    ∀ q : Place, q ≠ p → placeReal q a = r q ∧ placeImag q a = i q}

theorem actualAdmissionFiber_eq_unitSubmoduleFiber (b : VecR) (e d k : Bool)
    (p : Place) (r i : Place → ℝ) :
    actualAdmissionFiber b e d k p r i =
      unitSubmoduleFiber (V160.admissionSubmodule (V160.inverseOuterGalois b e d k)) p r i := by
  ext a
  simp only [actualAdmissionFiber, unitSubmoduleFiber, Set.mem_setOf_eq,
    V160.mem_actual_admissionSubmodule_iff]

/-- A nonzero actual outer has one place with at most two admitted unit completions,
uniformly in all choices of the other three places. -/
theorem actual_admission_exists_place_encard_le_two (b : VecR) (hb : b ≠ 0)
    (e d k : Bool) :
    ∃ p : Place, ∀ (r i : Place → ℝ),
      (actualAdmissionFiber b e d k p r i).encard ≤ 2 := by
  obtain ⟨p, hp⟩ := exists_place_all_unitSubmoduleFibers_encard_le_two
    (V160.admissionSubmodule (V160.inverseOuterGalois b e d k))
    (V160.real_admissionSubmodule_ne_top b hb e d k)
  refine ⟨p, fun r i => ?_⟩
  rw [actualAdmissionFiber_eq_unitSubmoduleFiber]
  exact hp r i

theorem actual_admission_exists_place_finite (b : VecR) (hb : b ≠ 0)
    (e d k : Bool) :
    ∃ p : Place, ∀ (r i : Place → ℝ),
      (actualAdmissionFiber b e d k p r i).Finite := by
  obtain ⟨p, hp⟩ := actual_admission_exists_place_encard_le_two b hb e d k
  exact ⟨p, fun r i => Set.finite_of_encard_le_coe (k := 2) (hp r i)⟩

end DesertOctavian.V161
