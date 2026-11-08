import ModulusGeometry

namespace DesertOctavian.V149

/-- Profile preservation forces each pulled-back zero plane into a genuine place kernel. -/
theorem pullback_placeKernel_le (T : VecR ≃ₗ[ℝ] VecR)
    (hN : ∀ y, fieldNormPoly (T y) = fieldNormPoly y) (p : Place) :
    ∃ q : Place, (placeKernel p).comap T.toLinearMap ≤ placeKernel q := by
  apply submodule_finite_cover
  intro y hy
  have hz : fieldNormPoly (T y) = 0 :=
    (fieldNorm_zero_iff_place (T y)).mpr ⟨p, hy⟩
  rw [hN y] at hz
  exact (fieldNorm_zero_iff_place y).mp hz

/-- Using the inverse and the concrete antichain upgrades inclusion to equality. -/
theorem profile_placeKernel_match (T : VecR ≃ₗ[ℝ] VecR)
    (hN : ∀ y, fieldNormPoly (T y) = fieldNormPoly y) (p : Place) :
    ∃ q : Place, (placeKernel p).comap T.toLinearMap = placeKernel q := by
  obtain ⟨q, hpq⟩ := pullback_placeKernel_le T hN p
  have hNi : ∀ y, fieldNormPoly (T.symm y) = fieldNormPoly y := by
    intro y
    simpa only [T.apply_symm_apply] using (hN (T.symm y)).symm
  obtain ⟨r, hqr⟩ := pullback_placeKernel_le T.symm hNi q
  have hpr : placeKernel p ≤ placeKernel r := by
    intro x hx
    apply hqr
    change T.symm x ∈ placeKernel q
    apply hpq
    change T (T.symm x) ∈ placeKernel p
    simpa only [T.apply_symm_apply] using hx
  have hsame := placeKernel_antichain p r hpr
  subst r
  refine ⟨q, le_antisymm hpq ?_⟩
  intro x hx
  change T x ∈ placeKernel p
  apply hqr
  change T.symm (T x) ∈ placeKernel q
  simpa only [T.symm_apply_apply] using hx

/-- The original norm fixes the scale of matching modulus kernels. -/
theorem placeModulus_eq_of_kernel_match (T : VecR ≃ₗ[ℝ] VecR)
    (hq : ∀ y, normSq (T y) = normSq y) (p q : Place)
    (hk : (placeKernel p).comap T.toLinearMap = placeKernel q) (y : VecR) :
    placeModulus p (T y) = placeModulus q y := by
  apply le_antisymm
  · obtain ⟨z, hz, hmin⟩ := exists_placeKernel_minimum q y
    have htz : T z ∈ placeKernel p := by
      change z ∈ (placeKernel p).comap T.toLinearMap
      rwa [hk]
    calc
      placeModulus p (T y) ≤ 4 * normSq (T y - T z) :=
        placeModulus_le_kernel_distance p (T y) (T z) htz
      _ = 4 * normSq (y - z) := by rw [← map_sub, hq]
      _ = placeModulus q y := hmin
  · obtain ⟨z, hz, hmin⟩ := exists_placeKernel_minimum p (T y)
    have hiz : T.symm z ∈ placeKernel q := by
      rw [← hk]
      change T (T.symm z) ∈ placeKernel p
      simpa only [T.apply_symm_apply] using hz
    calc
      placeModulus q y ≤ 4 * normSq (y - T.symm z) :=
        placeModulus_le_kernel_distance q y (T.symm z) hiz
      _ = 4 * normSq (T y - z) := by rw [← hq, map_sub, T.apply_symm_apply]
      _ = placeModulus p (T y) := hmin

/-- Every real physical isometry preserving the full actual profile matches every place. -/
theorem real_profile_place_match (T : VecR ≃ₗ[ℝ] VecR)
    (hq : ∀ y, normSq (T y) = normSq y)
    (hN : ∀ y, fieldNormPoly (T y) = fieldNormPoly y) (p : Place) :
    ∃ q : Place, ∀ y, placeModulus p (T y) = placeModulus q y := by
  obtain ⟨q, hk⟩ := profile_placeKernel_match T hN p
  exact ⟨q, placeModulus_eq_of_kernel_match T hq p q hk⟩

/-- The (++ ) modulus is matched to one original signed embedding, without a matching premise. -/
theorem real_profile_modulus_match (T : VecR ≃ₗ[ℝ] VecR)
    (hq : ∀ y, normSq (T y) = normSq y)
    (hN : ∀ y, fieldNormPoly (T y) = fieldNormPoly y) :
    ∃ e d : Bool, ∀ y,
      embeddingModulus (Real.sqrt 2) (Real.sqrt 3) (T y) =
        embeddingModulus (if e then Real.sqrt 2 else -Real.sqrt 2)
          (if d then Real.sqrt 3 else -Real.sqrt 3) y := by
  obtain ⟨⟨e, d⟩, h⟩ := real_profile_place_match T hq hN (true, true)
  exact ⟨e, d, h⟩

end DesertOctavian.V149
