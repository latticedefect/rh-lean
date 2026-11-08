import ProfileBaseline
import CollisionCore

/-! Exact transport of the complete physical shell profiles to the original
PB coordinates. The physical vector is k/12, the outer is R_b ∘ H ∘ R_b⁻¹,
and the ordered return is R_j ∘ R_i. The extension off the sphere includes
zero by the existing degree-eight homogeneity theorem. -/
noncomputable section
namespace DesertOctavian.V162

open V158

/-- The inverse shell rotation on the original physical coordinates. -/
theorem shellMap_symm_physical (n : ℕ) (hn : 1 ≤ n) (i : ShellIndex n)
    (y : ClockSphere) :
    unweigh ((shellMap n hn i).symm y) =
      leftRotate (octConj (physicalVec i.1)) (unweigh y) := by
  have hy := shellMap_physical n hn i ((shellMap n hn i).symm y)
  have hz := congrArg (leftRotate (octConj (physicalVec i.1))) hy
  simpa only [Homeomorph.apply_symm_apply,
    leftRotate_inverse _ _ (physicalVec_norm_pos hn i.2)] using hz.symm

/-- The exact physical outer, with the middle unit and all parentheses fixed. -/
theorem outerMap_physical (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (y : ClockSphere) :
    unweigh (outerMap m hm b y) =
      V151.normalizedOuterLinear (physicalVec b.1) (unweigh y) := by
  rw [outerMap_apply, shellMap_physical, unweigh_unitISphere,
    shellMap_symm_physical, V151.normalizedOuterLinear_apply]
  simp only [leftRotate, normSq_octConj, star_smul_right, smul_smul,
    V134.outer]
  have hs : (Real.sqrt (normSq (physicalVec b.1)))⁻¹ *
      (Real.sqrt (normSq (physicalVec b.1)))⁻¹ = (normSq (physicalVec b.1))⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (physicalVec_norm_pos hm b.2).le]
  rw [hs]
  rfl

/-- Every ordered same-shell pair has exactly the V151 normalized pair map. -/
theorem returnMap_physical (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n)
    (y : ClockSphere) :
    unweigh (returnMap n hn i j y) =
      V151.normalizedPairLinear (physicalVec i.1) (physicalVec j.1) (unweigh y) := by
  rw [returnMap_apply, shellMap_physical, shellMap_physical,
    V151.normalizedPairLinear_apply]
  simp only [leftRotate, physicalVec_norm_shell i.2, physicalVec_norm_shell j.2,
    star_smul_right, smul_smul]
  have hs : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hs]

/-- The complete return-after-outer map is the literal collision linear map. -/
theorem collisionMap_physical (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (y : ClockSphere) :
    unweigh (returnMap n hn i j (outerMap m hm b y)) =
      V151.collisionLinear (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) (unweigh y) := by
  rw [returnMap_physical, outerMap_physical]
  rfl

/-- Restriction of a linear PB profile to the physical unit sphere is exact,
including the zero input in the reverse homogeneous extension. -/
theorem linearProfile_iff_sphere (T : VecR →ₗ[ℝ] VecR) :
    (∀ y : ClockSphere,
      fieldNormPoly (T (unweigh y)) = fieldNormPoly (unweigh y)) ↔
    ∀ v : VecR, fieldNormPoly (T v) = fieldNormPoly v := by
  constructor
  · intro h v
    have he := homogeneous_eight_eq_of_sphere_eq
      (fun w : ClockEuclidean => fieldNormPoly (T (unweigh w)))
      (fun w : ClockEuclidean => fieldNormPoly (unweigh w))
      (by intro a w; dsimp only; rw [unweigh_smul, map_smul, fieldNormPoly_smul])
      (by intro a w; dsimp only; rw [unweigh_smul, fieldNormPoly_smul]) h
    simpa only [unweigh_weigh] using congrFun he (weigh v)
  · intro h y
    exact h (unweigh y)

/-- Exact all-positive-shell outer collision criterion on every PB vector. -/
theorem outerProfileMatch_iff_pb (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) :
    outerProfileMatch n hn m hm b i j ↔
      ∀ v : VecR, fieldNormPoly
        (V151.collisionLinear (physicalVec b.1) (physicalVec i.1)
          (physicalVec j.1) v) = fieldNormPoly v := by
  unfold outerProfileMatch
  simp only [sphereFieldNorm, collisionMap_physical]
  exact linearProfile_iff_sphere _

/-- Exact all-positive-shell profile-preserving outer criterion. -/
theorem preservingProfile_iff_pb (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) :
    V159.preservingProfile m hm b ↔
      ∀ v : VecR, fieldNormPoly
        (V151.normalizedOuterLinear (physicalVec b.1) v) = fieldNormPoly v := by
  unfold V159.preservingProfile
  simp only [sphereFieldNorm, outerMap_physical]
  exact linearProfile_iff_sphere _

end DesertOctavian.V162
