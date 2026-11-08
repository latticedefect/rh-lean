import SphereCollisions

namespace DesertOctavian

theorem four_nonneg_product_le_fourth_mean (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have hab : 4*a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have hcd : 4*c*d ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
  have hpair := mul_le_mul hab hcd (by positivity : 0 ≤ 4*c*d) (sq_nonneg (a+b))
  have hsum : 4*(a+b)*(c+d) ≤ (a+b+c+d)^2 := by
    nlinarith [sq_nonneg (a+b-(c+d))]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(a+b)*(c+d)) hsum 2
  nlinarith

theorem four_embeddingModuli_sum (u : VecR) :
    embeddingModulus (Real.sqrt 2) (Real.sqrt 3) u +
    embeddingModulus (Real.sqrt 2) (-Real.sqrt 3) u +
    embeddingModulus (-Real.sqrt 2) (Real.sqrt 3) u +
    embeddingModulus (-Real.sqrt 2) (-Real.sqrt 3) u = 4*normSq u := by
  have h2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hn2 : (-Real.sqrt 2)^2=2 := by simpa only [neg_sq] using h2
  have hn3 : (-Real.sqrt 3)^2=3 := by simpa only [neg_sq] using h3
  rw [embeddingModulus_coordinates _ _ _ h2 h3,
    embeddingModulus_coordinates _ _ _ h2 hn3,
    embeddingModulus_coordinates _ _ _ hn2 h3,
    embeddingModulus_coordinates _ _ _ hn2 hn3]
  ring

/-- The actual degree-eight coordinate field norm is bounded by the fourth octavian norm. -/
theorem fieldNormPoly_le_normSq_fourth (u : VecR) :
    fieldNormPoly u ≤ normSq u^4 := by
  have h := four_nonneg_product_le_fourth_mean
    (embeddingModulus (Real.sqrt 2) (Real.sqrt 3) u)
    (embeddingModulus (Real.sqrt 2) (-Real.sqrt 3) u)
    (embeddingModulus (-Real.sqrt 2) (Real.sqrt 3) u)
    (embeddingModulus (-Real.sqrt 2) (-Real.sqrt 3) u)
    (embeddingModulus_nonneg _ _ _) (embeddingModulus_nonneg _ _ _)
    (embeddingModulus_nonneg _ _ _) (embeddingModulus_nonneg _ _ _)
  rw [← fieldNormPoly_factorization, four_embeddingModuli_sum] at h
  nlinarith

def coordinateOne : VecR := fun i => if i = 0 then 1 else 0

@[simp] theorem normSq_coordinateOne : normSq coordinateOne = 1 := by
  norm_num [normSq, coordinateOne, Fin.ext_iff]

@[simp] theorem fieldNormPoly_coordinateOne : fieldNormPoly coordinateOne = 1 := by
  norm_num [fieldNormPoly, normSq, cm2, cm3, cm6, coordinateOne, Fin.ext_iff]

noncomputable def sphereOne : ClockSphere := ⟨weigh coordinateOne, by
  have h := weigh_normSq coordinateOne
  rw [normSq_coordinateOne] at h
  simp only [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (weigh coordinateOne)]⟩

@[simp] theorem sphereFieldNorm_sphereOne : sphereFieldNorm sphereOne = 1 := by
  change fieldNormPoly (unweigh (weigh coordinateOne)) = 1
  rw [unweigh_weigh, fieldNormPoly_coordinateOne]

theorem sphereFieldNorm_le_one (y : ClockSphere) : sphereFieldNorm y ≤ 1 := by
  have hy : ‖(y : ClockEuclidean)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using y.property
  have h := fieldNormPoly_le_normSq_fourth (unweigh y)
  rw [normSq_unweigh, hy] at h
  simpa only [one_pow] using h

/-- Every rotated actual profile attains the same exact maximum1. -/
theorem sphereRotationProfile_maximum
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) :
    (∀ y, sphereRotationProfile R y ≤ 1) ∧
      sphereRotationProfile R (sphereRotation R.symm sphereOne) = 1 := by
  constructor
  · intro y
    exact sphereFieldNorm_le_one _
  · simp only [sphereRotationProfile, sphereRotation_apply_symm, sphereFieldNorm_sphereOne]

/-- Proportional actual profiles coincide: their scalar cannot be an additional phase parameter. -/
theorem sphereRotationProfile_scalar_rigidity
    (R S : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (c : ℝ)
    (h : ∀ y, sphereRotationProfile R y = c*sphereRotationProfile S y) :
    c = 1 ∧ sphereRotationProfile R = sphereRotationProfile S := by
  obtain ⟨hR, hRmax⟩ := sphereRotationProfile_maximum R
  obtain ⟨hS, hSmax⟩ := sphereRotationProfile_maximum S
  have hc : sphereRotationProfile R (sphereRotation S.symm sphereOne) = c := by
    rw [h, hSmax, mul_one]
  have hc0 : 0 ≤ c := by
    rw [← hc]
    exact fieldNormPoly_nonneg _
  have hc1 : c ≤ 1 := by rw [← hc]; exact hR _
  have hr := h (sphereRotation R.symm sphereOne)
  rw [hRmax] at hr
  have hle := mul_le_mul_of_nonneg_left (hS (sphereRotation R.symm sphereOne)) hc0
  have hcEq : c = 1 := by nlinarith
  refine ⟨hcEq, ?_⟩
  funext y
  simpa only [hcEq, one_mul] using h y

end DesertOctavian

#print axioms DesertOctavian.fieldNormPoly_le_normSq_fourth
#print axioms DesertOctavian.sphereRotationProfile_maximum
#print axioms DesertOctavian.sphereRotationProfile_scalar_rigidity
