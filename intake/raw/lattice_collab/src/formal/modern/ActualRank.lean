import PlaceRank
import ActualRankBridge

namespace DesertOctavian.V166

/-- The universal rank gap concerns the entire existing real admission submodule,
for every nonpreserving actual outer and every Galois label. -/
theorem actual_admission_finrank_le_four (b : VecR) (hb : b ≠ 0)
    (e d k : Bool)
    (hQ : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x) :
    Module.finrank ℝ (V160.admissionSubmodule (V160.inverseOuterGalois b e d k)) ≤ 4 := by
  let F := V160.inverseOuterGalois b e d k
  have hscalar (a : Model) (ha : a ∈ modelAdmission F) :
      ∃ c : ℝ, ∀ x : Model,
        2 * modelInner (modelMul a (modelOperator F x)) x = c * modelNorm x := by
    obtain ⟨c, hc⟩ := modelAdmission_condition F a ha
    refine ⟨c, ?_⟩
    intro x
    have hcomm (u v : Model) : modelInner u v = modelInner v u := by
      unfold modelInner
      apply Finset.sum_congr rfl
      intro p _
      simp only [planeInner]
      ring
    have hself : modelInner x x = modelNorm x := by
      unfold modelInner modelNorm
      apply Finset.sum_congr rfl
      intro p _
      simp only [planeInner, planeNorm]
      ring
    have h := hc x x
    rw [hself, hcomm x (modelMul a (modelOperator F x))] at h
    linarith
  have h := model_admission_finrank_le_four (modelOperator F) (modelAdmission F)
    (modelOperator_norm F (V165.inverseOuterGalois_norm b hb e d k))
    hscalar (actual_model_coupling b hb e d k) (actual_nonpreserving_mixes b hb e d k hQ)
  rw [modelAdmission_finrank] at h
  exact h

/-- Any actual admission space exceeding four dimensions forces global field-norm
preservation of the outer; the conclusion is for every real input. -/
theorem actual_fieldNorm_preserved_of_four_lt_finrank (b : VecR) (hb : b ≠ 0)
    (e d k : Bool)
    (hlarge : 4 < Module.finrank ℝ
      (V160.admissionSubmodule (V160.inverseOuterGalois b e d k))) :
    ∀ x : VecR, fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x := by
  by_contra hQ
  exact (not_lt_of_ge (actual_admission_finrank_le_four b hb e d k hQ)) hlarge

end DesertOctavian.V166
