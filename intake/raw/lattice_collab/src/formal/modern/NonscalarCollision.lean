import CollisionCore

namespace DesertOctavian.V163

/-- A scalar normalized equal-norm pair is an isometry only at square one. -/
theorem scalar_pair_sq_one (i j : VecR) (hi : 0 < normSq i)
    (hij : normSq i = normSq j) (c : ℝ)
    (hc : ∀ v, V151.normalizedPairLinear i j v = c • v) : c ^ 2 = 1 := by
  have h := V151.normalizedPairLinear_norm i j i (ne_of_gt hi) hij
  rw [hc, normSq_smul] at h
  nlinarith

/-- For a collision with a nonpreserving outer, the actual normalized ordered
pair cannot be any scalar identity. The outer may be any real vector. -/
theorem collision_pair_not_scalar (b i j : VecR) (hi : 0 < normSq i)
    (hij : normSq i = normSq j)
    (hmatch : ∀ v : VecR,
      fieldNormPoly (V151.collisionLinear b i j v) = fieldNormPoly v)
    (houter : ¬ ∀ v : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b v) = fieldNormPoly v)
    (c : ℝ) : ¬ (∀ v : VecR, V151.normalizedPairLinear i j v = c • v) := by
  intro hc
  have hc2 := scalar_pair_sq_one i j hi hij c hc
  have hc8 : c ^ 8 = 1 := by
    calc
      c ^ 8 = (c ^ 2) ^ 4 := by ring
      _ = 1 := by rw [hc2]; norm_num
  apply houter
  intro v
  have h := hmatch v
  change fieldNormPoly (V151.normalizedPairLinear i j
    (V151.normalizedOuterLinear b v)) = fieldNormPoly v at h
  simpa only [hc, fieldNormPoly_smul, hc8, one_mul] using h

/-- The same law directly on unit factors, retaining the literal nested order. -/
theorem unit_collision_pair_not_scalar (b u₀ v₀ : VecR)
    (hu₀ : normSq u₀ = 1) (hv₀ : normSq v₀ = 1)
    (hmatch : ∀ x : VecR,
      fieldNormPoly (star v₀ (star u₀ (V151.normalizedOuterLinear b x))) =
        fieldNormPoly x)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x)
    (c : ℝ) : ¬ (∀ x : VecR, star v₀ (star u₀ x) = c • x) := by
  have hi : 0 < normSq u₀ := by rw [hu₀]; norm_num
  have hN : ∀ x : VecR,
      fieldNormPoly (V151.collisionLinear b u₀ v₀ x) = fieldNormPoly x := by
    simpa only [V151.collisionLinear_apply, hu₀, inv_one, one_smul] using hmatch
  have h := collision_pair_not_scalar b u₀ v₀ hi (hu₀.trans hv₀.symm) hN houter c
  simpa only [V151.normalizedPairLinear_apply, hu₀, inv_one, one_smul] using h

end DesertOctavian.V163
