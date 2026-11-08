import RankModel

namespace DesertOctavian.V166
open V149 V133

/-- The four actual complex places as an exact real linear equivalence. -/
noncomputable def placeModelEquiv : VecR ≃ₗ[ℝ] Model where
  toFun a p := (placeReal p a, placeImag p a)
  invFun x := ∑ p, placeLift p (x p).1 (x p).2
  left_inv := V161.sum_placeLift_coordinates
  right_inv x := by
    funext p
    exact Prod.ext (V161.placeReal_sum_placeLift _ _ p)
      (V161.placeImag_sum_placeLift _ _ p)
  map_add' a b := by ext p <;> simp
  map_smul' r a := by ext p <;> simp

theorem placeModelEquiv_apply (a : VecR) (p : Place) :
    placeModelEquiv a p = (placeReal p a, placeImag p a) := rfl

theorem placeModelEquiv_planeNorm (a : VecR) (p : Place) :
    planeNorm (placeModelEquiv a p) = placeModulus p a := rfl

theorem placeModelEquiv_norm (a : VecR) :
    modelNorm (placeModelEquiv a) = 4 * normSq a := by
  change (∑ p, placeModulus p a) = _
  have h := four_moduli_sum (Real.sqrt 2) (Real.sqrt 3)
    (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
    (Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)) a
  simpa [Fintype.sum_prod_type, placeModulus, placeA, placeB,
    add_assoc, add_left_comm, add_comm] using h

private theorem modelNorm_add_bridge (x y : Model) :
    modelNorm (x + y) = modelNorm x + modelNorm y + 2 * modelInner x y := by
  unfold modelNorm modelInner
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Pi.add_apply, planeNorm, planeInner, Prod.fst_add, Prod.snd_add]
  ring

theorem placeModelEquiv_inner (a x : VecR) :
    modelInner (placeModelEquiv a) (placeModelEquiv x) = 4 * weightedInner a x := by
  have h := placeModelEquiv_norm (a + x)
  rw [map_add, modelNorm_add_bridge, placeModelEquiv_norm, placeModelEquiv_norm,
    normSq_add] at h
  linarith

theorem placeModelEquiv_mul (a x : VecR) :
    placeModelEquiv (fieldMul a x) = modelMul (placeModelEquiv a) (placeModelEquiv x) := by
  ext p
  · exact V150.placeReal_fieldMul p a x
  · exact V150.placeImag_fieldMul p a x

theorem placeModelEquiv_lift (p : Place) (v : Plane) :
    placeModelEquiv (placeLift p v.1 v.2) = modelSingle p v := by
  classical
  funext q
  by_cases h : p = q
  · subst q
    simp [placeModelEquiv_apply, modelSingle, V161.placeReal_placeLift,
      V161.placeImag_placeLift]
  · simp [placeModelEquiv_apply, modelSingle,
      V161.placeReal_placeLift, V161.placeImag_placeLift, Ne.symm h]

/-- Literal conjugation of an original real operator by the place equivalence. -/
noncomputable def modelOperator (F : VecR →ₗ[ℝ] VecR) : Model →ₗ[ℝ] Model :=
  placeModelEquiv.toLinearMap.comp (F.comp placeModelEquiv.symm.toLinearMap)

theorem modelOperator_apply (F : VecR →ₗ[ℝ] VecR) (x : Model) :
    modelOperator F x = placeModelEquiv (F (placeModelEquiv.symm x)) := rfl

theorem modelOperator_coordinates (F : VecR →ₗ[ℝ] VecR) (x : VecR) :
    modelOperator F (placeModelEquiv x) = placeModelEquiv (F x) := by
  simp [modelOperator_apply]

theorem modelOperator_norm (F : VecR →ₗ[ℝ] VecR)
    (hF : ∀ x, normSq (F x) = normSq x) (x : Model) :
    modelNorm (modelOperator F x) = modelNorm x := by
  obtain ⟨a, rfl⟩ := placeModelEquiv.surjective x
  rw [modelOperator_coordinates, placeModelEquiv_norm, placeModelEquiv_norm, hF]

/-- The entire existing admission submodule, transported without restricting its locus. -/
noncomputable def modelAdmission (F : VecR →ₗ[ℝ] VecR) : Submodule ℝ Model :=
  (V160.admissionSubmodule F).map placeModelEquiv.toLinearMap

theorem mem_modelAdmission_iff (F : VecR →ₗ[ℝ] VecR) (a : Model) :
    a ∈ modelAdmission F ↔ placeModelEquiv.symm a ∈ V160.admissionSubmodule F := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using hb
  · intro ha
    exact ⟨placeModelEquiv.symm a, ha, placeModelEquiv.apply_symm_apply a⟩

theorem modelAdmission_condition (F : VecR →ₗ[ℝ] VecR) (a : Model)
    (ha : a ∈ modelAdmission F) :
    ∃ c : ℝ, ∀ x y : Model,
      modelInner (modelMul a (modelOperator F x)) y +
        modelInner x (modelMul a (modelOperator F y)) = c * modelInner x y := by
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨c, hc⟩ := (V160.mem_admissionSubmodule_iff F b).mp hb
  refine ⟨c, ?_⟩
  intro x y
  obtain ⟨u, rfl⟩ := placeModelEquiv.surjective x
  obtain ⟨v, rfl⟩ := placeModelEquiv.surjective y
  change modelInner (modelMul (placeModelEquiv b) _) _ +
    modelInner _ (modelMul (placeModelEquiv b) _) = _
  rw [modelOperator_coordinates, modelOperator_coordinates,
    ← placeModelEquiv_mul, ← placeModelEquiv_mul,
    placeModelEquiv_inner, placeModelEquiv_inner, placeModelEquiv_inner]
  linarith [hc u v]

theorem modelMixes_iff (F : VecR →ₗ[ℝ] VecR) (p q : Place) :
    ModelMixes (modelOperator F) p q ↔ V165.MixesPlaces F p q := by
  have h (v : Plane) : modelOperator F (modelSingle q v) p =
      (placeReal p (F (placeLift q v.1 v.2)),
        placeImag p (F (placeLift q v.1 v.2))) := by
    rw [← placeModelEquiv_lift, modelOperator_coordinates]
    rfl
  constructor
  · rintro ⟨v, hv⟩
    rw [h] at hv
    refine ⟨v.1, v.2, ?_⟩
    by_contra hn
    push_neg at hn
    exact hv (Prod.ext hn.1 hn.2)
  · rintro ⟨r, i, hi⟩
    refine ⟨(r, i), ?_⟩
    rw [h]
    intro hz
    rcases hi with hr | hi
    · exact hr (congrArg Prod.fst hz)
    · exact hi (congrArg Prod.snd hz)

theorem actual_model_coupling (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (p q : Place) (hmix : ModelMixes (modelOperator (V160.inverseOuterGalois b e d k)) p q)
    (a : Model) (ha : a ∈ modelAdmission (V160.inverseOuterGalois b e d k)) :
    planeNorm (a p) = planeNorm (a q) := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact V165.actual_admitted_placeModulus_eq b hb e d k p q
    ((modelMixes_iff _ p q).mp hmix) x hx

theorem modelAdmission_finrank (F : VecR →ₗ[ℝ] VecR) :
    Module.finrank ℝ (modelAdmission F) =
      Module.finrank ℝ (V160.admissionSubmodule F) := by
  exact LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective placeModelEquiv.toLinearMap
      placeModelEquiv.injective (V160.admissionSubmodule F)).symm

/-- With no off-diagonal block, the original isometry preserves each actual modulus. -/
theorem no_mixing_preserves_moduli (F : VecR →ₗ[ℝ] VecR)
    (hF : ∀ x, normSq (F x) = normSq x)
    (hdiag : ∀ p q : Place, p ≠ q → ¬ V165.MixesPlaces F p q)
    (p : Place) (x : VecR) : placeModulus p (F x) = placeModulus p x := by
  have hz (p q : Place) (hpq : p ≠ q) (r i : ℝ) :
      placeReal p (F (placeLift q r i)) = 0 ∧
        placeImag p (F (placeLift q r i)) = 0 := by
    have h : ∀ r i : ℝ, placeReal p (F (placeLift q r i)) = 0 ∧
        placeImag p (F (placeLift q r i)) = 0 := by
      simpa only [V165.MixesPlaces, not_exists, not_or, not_not] using hdiag p q hpq
    exact h r i
  have hsupport (r i : ℝ) : F (placeLift p r i) =
      placeLift p (placeReal p (F (placeLift p r i)))
        (placeImag p (F (placeLift p r i))) := by
    apply V161.eq_of_place_coordinates
    · intro q
      rw [V161.placeReal_placeLift]
      by_cases hqp : q = p
      · simp [hqp]
      · simp [hqp, (hz q p hqp r i).1]
    · intro q
      rw [V161.placeImag_placeLift]
      by_cases hqp : q = p
      · simp [hqp]
      · simp [hqp, (hz q p hqp r i).2]
  have hn (r i : ℝ) : placeModulus p (F (placeLift p r i)) = r ^ 2 + i ^ 2 := by
    have hn := congrArg (fun t : ℝ => 4 * t) (hF (placeLift p r i))
    dsimp only at hn
    rw [hsupport r i, normSq_placeLift, normSq_placeLift] at hn
    exact hn
  have hr : placeReal p (F x) =
      placeReal p (F (placeLift p (placeReal p x) (placeImag p x))) := by
    conv_lhs => rw [← V161.sum_placeLift_coordinates x, map_sum, map_sum]
    apply Finset.sum_eq_single p
    · intro q _ hqp
      exact (hz p q (Ne.symm hqp) _ _).1
    · simp
  have hi : placeImag p (F x) =
      placeImag p (F (placeLift p (placeReal p x) (placeImag p x))) := by
    conv_lhs => rw [← V161.sum_placeLift_coordinates x, map_sum, map_sum]
    apply Finset.sum_eq_single p
    · intro q _ hqp
      exact (hz p q (Ne.symm hqp) _ _).2
    · simp
  change placeReal p (F x) ^ 2 + placeImag p (F x) ^ 2 = _
  rw [hr, hi]
  exact hn _ _

theorem fieldNormPoly_of_place_moduli (u v : VecR)
    (h : ∀ p : Place, placeModulus p u = placeModulus p v) :
    fieldNormPoly u = fieldNormPoly v := by
  rw [fieldNormPoly_factorization, fieldNormPoly_factorization]
  have h1 := h (true, true)
  have h2 := h (true, false)
  have h3 := h (false, true)
  have h4 := h (false, false)
  simp only [placeModulus, placeA, placeB, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem galoisLinear_fieldNorm (e d k : Bool) (x : VecR) :
    fieldNormPoly (V160.galoisLinear e d k x) = fieldNormPoly x := by
  apply V149.fieldNormPoly_of_linked_signs _ _ e d (V165.galoisLinear_norm e d k x)
  · cases e <;> cases d <;> cases k <;>
      simp [V160.galoisLinear, V146.galoisMap, V146.galoisSign, cm2] <;> ring
  · cases e <;> cases d <;> cases k <;>
      simp [V160.galoisLinear, V146.galoisMap, V146.galoisSign, cm3] <;> ring
  · cases e <;> cases d <;> cases k <;>
      simp [V160.galoisLinear, V146.galoisMap, V146.galoisSign, cm6] <;> ring

/-- Actual nonpreservation excludes the four-singleton block case for every label. -/
theorem actual_nonpreserving_mixes (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (hQ : ¬ ∀ x : VecR, fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x) :
    ∃ p q : Place, p ≠ q ∧ ModelMixes (modelOperator (V160.inverseOuterGalois b e d k)) p q := by
  by_contra hn
  push_neg at hn
  have hdiag (p q : Place) (hpq : p ≠ q) :
      ¬ V165.MixesPlaces (V160.inverseOuterGalois b e d k) p q := by
    rw [← modelMixes_iff]
    exact hn p q hpq
  apply hQ
  intro x
  have h := fieldNormPoly_of_place_moduli
    (V160.inverseOuterGalois b e d k x) x
    (fun p => no_mixing_preserves_moduli _
      (V165.inverseOuterGalois_norm b hb e d k) hdiag p x)
  change fieldNormPoly (V160.galoisLinear e d k (-(V151.normalizedOuterLinear b x))) =
    fieldNormPoly x at h
  rwa [galoisLinear_fieldNorm, fieldNormPoly_neg] at h

end DesertOctavian.V166
