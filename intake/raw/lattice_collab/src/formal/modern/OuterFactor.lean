import DenominatorBridge
import SandwichPairing

/-! Coprime extraction of the outer single rotation from all-lattice
integrality of an ordered double rotation. All vectors use the actual
physical octavian lattice; no finite classification is assumed. -/
noncomputable section
namespace DesertOctavian

/-- Testing the ordered profile at the unnormalized conjugate product
removes the inner rotation, leaving its norm to the fourth power. -/
theorem orderedVectorProfile_conjugate_input (x z u : VecR)
    (hx : 0 < normSq x) (hz : 0 < normSq z) :
    orderedVectorProfile x z (star (octConj x) u) =
      normSq x ^ 4 * fieldNormPoly (leftRotate z u) := by
  unfold orderedVectorProfile
  rw [fieldNormPoly_two_rotations _ _ _ hx hz, star_octConj_right,
    star_smul_right, fieldNormPoly_smul, fieldNormPoly_leftRotate _ _ hz]
  field_simp

/-- A single positive-shell rotation has an integer numerator over its
norm to the fourth power, at every physical lattice input. -/
theorem single_shell_vector_integer {r : ℕ} (hr : 1 ≤ r)
    {z u : VecZ} (hz : z ∈ shell r) (hu : IsOctavian u) :
    ∃ A : ℤ, 9 * fieldNormPoly (leftRotate (physicalVec z) (physicalVec u)) =
      (A : ℝ) / (r : ℝ) ^ 4 := by
  obtain ⟨w, hw, hew⟩ := physical_star_closed ((mem_shell r z).mp hz).1 hu
  obtain ⟨A, hA⟩ := physical_fieldNorm_integral hw
  refine ⟨A, ?_⟩
  rw [fieldNormPoly_leftRotate _ _ (physicalVec_norm_pos hr hz),
    physicalVec_norm_shell hz, hew, ← mul_div_assoc, hA]

/-- Universal coprime outer-factor extraction. Integrality of nine times
the ordered profile at every actual lattice input forces integrality of nine
times the outer single-rotation profile at every actual lattice input. -/
theorem ordered_integral_outer_integral {m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hc : Nat.Coprime m r)
    {x z : VecZ} (hx : x ∈ shell m) (hz : z ∈ shell r)
    (h : ∀ v : VecZ, IsOctavian v → ∃ C : ℤ,
      9 * orderedVectorProfile (physicalVec x) (physicalVec z) (physicalVec v) =
        (C : ℝ))
    {u : VecZ} (hu : IsOctavian u) :
    ∃ C : ℤ, 9 * fieldNormPoly (leftRotate (physicalVec z) (physicalVec u)) =
      (C : ℝ) := by
  obtain ⟨v, hv, hev⟩ := physical_star_closed
    (isOctavian_conjZ ((mem_shell m x).mp hx).1) hu
  rw [physicalVec_conjZ] at hev
  obtain ⟨A, hA⟩ := h v hv
  rw [← hev, orderedVectorProfile_conjugate_input _ _ _
    (physicalVec_norm_pos hm hx) (physicalVec_norm_pos hr hz),
    physicalVec_norm_shell hx] at hA
  have hm0 : m ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  apply integer_of_coprime_denominators
    (d := m ^ 4) (e := r ^ 4)
    (pow_ne_zero _ hm0) (pow_ne_zero _ hr0) (hc.pow 4 4)
  · refine ⟨A, ?_⟩
    rw [Nat.cast_pow]
    apply (eq_div_iff (pow_ne_zero _ hmR)).mpr
    convert hA using 1
    ring
  · obtain ⟨B, hB⟩ := single_shell_vector_integer hr hz hu
    exact ⟨B, by simpa only [Nat.cast_pow] using hB⟩

/-- An actual sphere-profile collision with a positive equal-shell profile
of coprime norm supplies the all-input premise for outer-factor extraction. -/
theorem ordered_profile_collision_outer_integral {m r n : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hmr : Nat.Coprime m r) (hnmr : Nat.Coprime n (m * r))
    {x z a b : VecZ} (hx : x ∈ shell m) (hz : z ∈ shell r)
    (ha : a ∈ shell n) (hb : b ∈ shell n)
    (h : orderedSphereProfile (physicalVec x) (physicalVec z) =
      orderedSphereProfile (physicalVec a) (physicalVec b))
    {u : VecZ} (hu : IsOctavian u) :
    ∃ C : ℤ, 9 * fieldNormPoly (leftRotate (physicalVec z) (physicalVec u)) =
      (C : ℝ) := by
  apply ordered_integral_outer_integral hm hr hmr hx hz
    (fun _ hv => ordered_profile_collision_integral hm hr hn hnmr hx hz ha hb h hv) hu

-- Prevent elaboration from expanding the concrete shell enumeration.
attribute [local irreducible] shell

/-- Both mixed orders retain the identity of their respective outer factor. -/
theorem mixed_ordered_integral_outer_integral {x z : VecZ}
    (hx : x ∈ shell 2) (hz : z ∈ shell 3) :
    ((∀ v : VecZ, IsOctavian v → ∃ C : ℤ,
        9 * orderedVectorProfile (physicalVec x) (physicalVec z) (physicalVec v) =
          (C : ℝ)) →
      ∀ u : VecZ, IsOctavian u → ∃ C : ℤ,
        9 * fieldNormPoly (leftRotate (physicalVec z) (physicalVec u)) = (C : ℝ)) ∧
    ((∀ v : VecZ, IsOctavian v → ∃ C : ℤ,
        9 * orderedVectorProfile (physicalVec z) (physicalVec x) (physicalVec v) =
          (C : ℝ)) →
      ∀ u : VecZ, IsOctavian u → ∃ C : ℤ,
        9 * fieldNormPoly (leftRotate (physicalVec x) (physicalVec u)) = (C : ℝ)) := by
  constructor
  · intro h u hu
    exact ordered_integral_outer_integral (m := 2) (r := 3)
      (by decide) (by decide) (by decide) hx hz h hu
  · intro h u hu
    exact ordered_integral_outer_integral (m := 3) (r := 2)
      (by decide) (by decide) (by decide) hz hx h hu

/-- The actual (2,3) and (3,2) collision consequences for every positive n
coprime to six and every physical lattice input. -/
theorem mixed_profiles_coprime6_outer_integral {n : ℕ}
    (hn : 1 ≤ n) (hc : Nat.Coprime n 6) {x z a b : VecZ}
    (hx : x ∈ shell 2) (hz : z ∈ shell 3)
    (ha : a ∈ shell n) (hb : b ∈ shell n) :
    (orderedSphereProfile (physicalVec x) (physicalVec z) =
        orderedSphereProfile (physicalVec a) (physicalVec b) →
      ∀ u : VecZ, IsOctavian u → ∃ C : ℤ,
        9 * fieldNormPoly (leftRotate (physicalVec z) (physicalVec u)) = (C : ℝ)) ∧
    (orderedSphereProfile (physicalVec z) (physicalVec x) =
        orderedSphereProfile (physicalVec a) (physicalVec b) →
      ∀ u : VecZ, IsOctavian u → ∃ C : ℤ,
        9 * fieldNormPoly (leftRotate (physicalVec x) (physicalVec u)) = (C : ℝ)) := by
  constructor
  · intro h u hu
    exact ordered_profile_collision_outer_integral (m := 2) (r := 3)
      (by decide) (by decide) hn (by decide)
      (by simpa only [show (2 : ℕ) * 3 = 6 from rfl] using hc) hx hz ha hb h hu
  · intro h u hu
    exact ordered_profile_collision_outer_integral (m := 3) (r := 2)
      (by decide) (by decide) hn (by decide)
      (by simpa only [show (3 : ℕ) * 2 = 6 from rfl] using hc) hz hx ha hb h hu

end DesertOctavian
