import MixedProfile
import LatticeClosure
import SphereCollisions

/-! Necessary integrality for actual mixed-shell sphere-profile collisions.
The lattice, physical scale, rotations and field norm are those of V115/V123.
No finite enumeration or empirical input is used. -/
noncomputable section
namespace DesertOctavian

/-- Homogeneous extension of the actual ordered sphere profile. The first
factor rotates first and the second factor rotates second. -/
def orderedVectorProfile (x z : VecR) (v : VecR) : ℝ :=
  fieldNormPoly (leftRotate z (leftRotate x v))

theorem orderedVectorProfile_smul (x z : VecR) (a : ℝ) (v : VecR) :
    orderedVectorProfile x z (a • v) = a ^ 8 * orderedVectorProfile x z v := by
  unfold orderedVectorProfile
  rw [leftRotate_smul, leftRotate_smul, fieldNormPoly_smul]

/-- Equality on the actual unit sphere determines these degree-eight profiles
at every real vector, including zero. -/
theorem orderedSphereProfile_eq_iff_vector (x z a b : VecR) :
    orderedSphereProfile x z = orderedSphereProfile a b ↔
      orderedVectorProfile x z = orderedVectorProfile a b := by
  constructor
  · intro h
    have he := homogeneous_eight_eq_of_sphere_eq
      (fun v => orderedVectorProfile x z (unweigh v))
      (fun v => orderedVectorProfile a b (unweigh v))
      (by intro c v; dsimp only; rw [unweigh_smul, orderedVectorProfile_smul])
      (by intro c v; dsimp only; rw [unweigh_smul, orderedVectorProfile_smul])
      (fun y => congrFun h y)
    funext v
    simpa only [unweigh_weigh] using congrFun he (weigh v)
  · intro h
    funext y
    exact congrFun h (unweigh y)

/-- The universal lattice numerator for any two positive complete shells.
Its denominator is exactly the product of their norms to the fourth power. -/
theorem ordered_shell_vector_integer {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {k l v : VecZ} (hk : k ∈ shell m) (hl : l ∈ shell n) (hv : IsOctavian v) :
    ∃ A : ℤ, 9 * orderedVectorProfile (physicalVec k) (physicalVec l) (physicalVec v) =
      (A : ℝ) / ((m : ℝ) * n) ^ 4 := by
  obtain ⟨u, hu, heu⟩ := physical_star_closed ((mem_shell m k).mp hk).1 hv
  obtain ⟨w, hw, hew⟩ := physical_star_closed ((mem_shell n l).mp hl).1 hu
  obtain ⟨A, hA⟩ := physical_fieldNorm_integral hw
  refine ⟨A, ?_⟩
  unfold orderedVectorProfile
  rw [fieldNormPoly_two_rotations _ _ _
    (physicalVec_norm_pos hm hk) (physicalVec_norm_pos hn hl),
    physicalVec_norm_shell hk, physicalVec_norm_shell hl, heu, hew,
    ← mul_div_assoc, hA]
  congr 1
  ring

/-- All physical lattice inputs, generalizing the chosen unit-input supplier
from V123. Two norm-n rotations have denominator n^8. -/
theorem ordered_equal_shell_vector_integer {n : ℕ} (hn : 1 ≤ n)
    {k l v : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) (hv : IsOctavian v) :
    ∃ A : ℤ, 9 * orderedVectorProfile (physicalVec k) (physicalVec l) (physicalVec v) =
      (A : ℝ) / (n : ℝ) ^ 8 := by
  obtain ⟨A, hA⟩ := ordered_shell_vector_integer hn hn hk hl hv
  refine ⟨A, ?_⟩
  convert hA using 1
  ring

/-- A real number admitting two integer numerators with coprime natural
denominators is itself integral. The witness is the integer Bezout combination. -/
theorem integer_of_coprime_denominators {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hc : Nat.Coprime d e) {q : ℝ}
    (hA : ∃ A : ℤ, q = (A : ℝ) / d)
    (hB : ∃ B : ℤ, q = (B : ℝ) / e) : ∃ C : ℤ, q = (C : ℝ) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  obtain ⟨s, t, hst⟩ := hc.isCoprime
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he
  have hqA : q * (d : ℝ) = A := (eq_div_iff hdR).mp hA
  have hqB : q * (e : ℝ) = B := (eq_div_iff heR).mp hB
  have hstR : (s : ℝ) * d + (t : ℝ) * e = 1 := by exact_mod_cast hst
  refine ⟨s * A + t * B, ?_⟩
  calc
    q = q * ((s : ℝ) * d + (t : ℝ) * e) := by rw [hstR, mul_one]
    _ = (s : ℝ) * (q * d) + (t : ℝ) * (q * e) := by ring
    _ = (s * A + t * B : ℤ) := by rw [hqA, hqB]; push_cast; rfl

/-- General coprime-shell necessary condition: actual sphere-profile equality
forces nine times the mixed homogeneous profile to be integral on the entire
physical octavian lattice. -/
theorem ordered_profile_collision_integral {m r n : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hn : 1 ≤ n) (hc : Nat.Coprime n (m * r))
    {x z a b : VecZ} (hx : x ∈ shell m) (hz : z ∈ shell r)
    (ha : a ∈ shell n) (hb : b ∈ shell n)
    (h : orderedSphereProfile (physicalVec x) (physicalVec z) =
      orderedSphereProfile (physicalVec a) (physicalVec b))
    {v : VecZ} (hv : IsOctavian v) :
    ∃ C : ℤ, 9 * orderedVectorProfile (physicalVec x) (physicalVec z) (physicalVec v) =
      (C : ℝ) := by
  have he := (orderedSphereProfile_eq_iff_vector _ _ _ _).mp h
  obtain ⟨A, hA⟩ := ordered_shell_vector_integer hm hr hx hz hv
  obtain ⟨B, hB⟩ := ordered_equal_shell_vector_integer hn ha hb hv
  apply integer_of_coprime_denominators
    (d := (m * r) ^ 4) (e := n ^ 8)
    (pow_ne_zero _ (Nat.mul_ne_zero (by omega) (by omega)))
    (pow_ne_zero _ (by omega)) (hc.symm.pow 4 8)
  · exact ⟨A, by simpa only [Nat.cast_pow, Nat.cast_mul] using hA⟩
  · refine ⟨B, ?_⟩
    rw [congrFun he (physicalVec v)]
    simpa only [Nat.cast_pow] using hB

-- Prevent elaboration from enumerating a concrete finite shell. This changes
-- no definition or proof limit; shell facts are supplied by the proved lemmas.
attribute [local irreducible] shell

/-- Both mixed orders have an integer numerator over the exact denominator
6^4 at every physical octavian lattice input. -/
theorem mixed_shell_vector_integers {x z v : VecZ}
    (hx : x ∈ shell 2) (hz : z ∈ shell 3) (hv : IsOctavian v) :
    (∃ A : ℤ, 9 * orderedVectorProfile (physicalVec x) (physicalVec z) (physicalVec v) =
      (A : ℝ) / (6 : ℝ) ^ 4) ∧
    (∃ B : ℤ, 9 * orderedVectorProfile (physicalVec z) (physicalVec x) (physicalVec v) =
      (B : ℝ) / (6 : ℝ) ^ 4) := by
  constructor
  · have h := ordered_shell_vector_integer (m := 2) (n := 3)
      (by decide) (by decide) hx hz hv
    simp only [Nat.cast_ofNat, show (2 : ℝ) * 3 = 6 from by norm_num] at h
    exact h
  · have h := ordered_shell_vector_integer (m := 3) (n := 2)
      (by decide) (by decide) hz hx hv
    simp only [Nat.cast_ofNat, show (3 : ℝ) * 2 = 6 from by norm_num] at h
    exact h

/-- Exact necessary integrality for either source order (2,3) or (3,2), at
every actual physical lattice input, whenever its actual sphere profile equals
a positive (n,n) profile with n coprime to 6. -/
theorem mixed_profiles_coprime6_integral {n : ℕ} (hn : 1 ≤ n)
    (hc : Nat.Coprime n 6) {x z a b : VecZ}
    (hx : x ∈ shell 2) (hz : z ∈ shell 3)
    (ha : a ∈ shell n) (hb : b ∈ shell n) :
    (orderedSphereProfile (physicalVec x) (physicalVec z) =
        orderedSphereProfile (physicalVec a) (physicalVec b) →
      ∀ v : VecZ, IsOctavian v → ∃ C : ℤ,
        9 * fieldNormPoly (leftRotate (physicalVec z)
          (leftRotate (physicalVec x) (physicalVec v))) = (C : ℝ)) ∧
    (orderedSphereProfile (physicalVec z) (physicalVec x) =
        orderedSphereProfile (physicalVec a) (physicalVec b) →
      ∀ v : VecZ, IsOctavian v → ∃ C : ℤ,
        9 * fieldNormPoly (leftRotate (physicalVec x)
          (leftRotate (physicalVec z) (physicalVec v))) = (C : ℝ)) := by
  have hc23 : Nat.Coprime n (2 * 3) := by
    rw [show (2 : ℕ) * 3 = 6 from rfl]
    exact hc
  have hc32 : Nat.Coprime n (3 * 2) := by
    rw [show (3 : ℕ) * 2 = 6 from rfl]
    exact hc
  constructor
  · intro h v hv
    change ∃ C : ℤ, 9 * orderedVectorProfile (physicalVec x) (physicalVec z)
      (physicalVec v) = (C : ℝ)
    apply ordered_profile_collision_integral (m := 2) (r := 3) (n := n)
      (x := x) (z := z) (a := a) (b := b) (v := v)
      (by decide) (by decide) hn hc23
    · assumption
    · assumption
    · exact ha
    · exact hb
    · exact h
    · exact hv
  · intro h v hv
    change ∃ C : ℤ, 9 * orderedVectorProfile (physicalVec z) (physicalVec x)
      (physicalVec v) = (C : ℝ)
    apply ordered_profile_collision_integral (m := 3) (r := 2) (n := n)
      (x := z) (z := x) (a := a) (b := b) (v := v)
      (by decide) (by decide) hn hc32
    · assumption
    · assumption
    · exact ha
    · exact hb
    · exact h
    · exact hv

end DesertOctavian
