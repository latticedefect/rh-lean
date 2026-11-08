import OuterFactor
import LocalCongruence

/-! Exact arithmetic conditions on the original coefficient products.
No finite residue classification or shell cache is assumed. -/
noncomputable section
namespace DesertOctavian

attribute [local irreducible] shell

/-- Shell membership uses the original lattice norm, with no finite cache premise. -/
theorem latticeVec_mem_shell_iff (c : VecZ) (n : ℕ) :
    latticeVec c ∈ shell n ↔ latticeN c = (n : ℤ) := by
  constructor
  · intro h
    have he := physicalVec_norm_shell h
    rw [latticeN_eval] at he
    exact_mod_cast he
  · intro h
    apply (mem_shell n _).mpr
    refine ⟨⟨c, rfl⟩, ?_⟩
    have he := physicalVec_norm (latticeVec c)
    rw [latticeN_eval, h] at he
    simp only [Int.cast_natCast] at he
    have hR : (Generations.normZ (latticeVec c) : ℝ) = 144 * (n : ℝ) := by
      linarith
    exact_mod_cast hR

/-- Norm multiplicativity in the original integral coefficient lattice. -/
theorem latticeN_product (c d : VecZ) :
    latticeN (latticeProduct c d) = latticeN c * latticeN d := by
  have h := normSq_star (physicalVec (latticeVec c)) (physicalVec (latticeVec d))
  rw [physical_latticeProduct, latticeN_eval, latticeN_eval, latticeN_eval] at h
  exact_mod_cast h

private theorem integer_ratio_integral_iff (A d : ℤ) (hd : d ≠ 0) :
    (∃ k : ℤ, (A : ℝ) / (d : ℝ) = (k : ℝ)) ↔ d ∣ A := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  constructor
  · rintro ⟨k, hk⟩
    have h := (div_eq_iff hdR).mp hk
    refine ⟨k, ?_⟩
    have hk' : A = k * d := by exact_mod_cast h
    simpa only [mul_comm] using hk'
  · rintro ⟨k, hk⟩
    refine ⟨k, (div_eq_iff hdR).mpr ?_⟩
    exact_mod_cast (show A = k * d by simpa only [mul_comm] using hk)

/-- The actual single-rotation numerator is the original lattice integer form. -/
theorem single_profile_coefficient_formula (c v : VecZ) (hc : 0 < latticeN c) :
    9 * fieldNormPoly (leftRotate (physicalVec (latticeVec c))
        (physicalVec (latticeVec v))) =
      (latticeFieldInteger (latticeProduct c v) : ℝ) / (latticeN c : ℝ) ^ 4 := by
  have hp : 0 < normSq (physicalVec (latticeVec c)) := by
    rw [latticeN_eval]
    exact_mod_cast hc
  rw [fieldNormPoly_leftRotate _ _ hp, physical_latticeProduct, latticeN_eval,
    ← mul_div_assoc, latticeFieldInteger_eval]

/-- Exact equivalence, at every actual coefficient input. -/
theorem single_profile_integral_iff (c v : VecZ) (hc : 0 < latticeN c) :
    (∃ k : ℤ, 9 * fieldNormPoly (leftRotate (physicalVec (latticeVec c))
      (physicalVec (latticeVec v))) = (k : ℝ)) ↔
      latticeN c ^ 4 ∣ latticeFieldInteger (latticeProduct c v) := by
  rw [single_profile_coefficient_formula c v hc]
  simpa only [Int.cast_pow] using
    integer_ratio_integral_iff (latticeFieldInteger (latticeProduct c v))
      (latticeN c ^ 4) (pow_ne_zero _ (ne_of_gt hc))

/-- The original ordered product is z⋆(x⋆v), with both norm factors retained. -/
theorem ordered_profile_coefficient_formula (c d v : VecZ)
    (hc : 0 < latticeN c) (hd : 0 < latticeN d) :
    9 * orderedVectorProfile (physicalVec (latticeVec c))
      (physicalVec (latticeVec d)) (physicalVec (latticeVec v)) =
      (latticeFieldInteger (latticeProduct d (latticeProduct c v)) : ℝ) /
        ((latticeN d : ℝ) ^ 4 * (latticeN c : ℝ) ^ 4) := by
  have hp : 0 < normSq (physicalVec (latticeVec c)) := by
    rw [latticeN_eval]
    exact_mod_cast hc
  have hq : 0 < normSq (physicalVec (latticeVec d)) := by
    rw [latticeN_eval]
    exact_mod_cast hd
  unfold orderedVectorProfile
  rw [fieldNormPoly_two_rotations _ _ _ hp hq,
    physical_latticeProduct, physical_latticeProduct,
    latticeN_eval, latticeN_eval, ← mul_div_assoc, latticeFieldInteger_eval]

/-- Universal integral-output criterion for a pair of positive-norm factors. -/
theorem ordered_profile_integral_iff (c d v : VecZ)
    (hc : 0 < latticeN c) (hd : 0 < latticeN d) :
    (∃ k : ℤ, 9 * orderedVectorProfile (physicalVec (latticeVec c))
      (physicalVec (latticeVec d)) (physicalVec (latticeVec v)) = (k : ℝ)) ↔
      latticeN d ^ 4 * latticeN c ^ 4 ∣
        latticeFieldInteger (latticeProduct d (latticeProduct c v)) := by
  rw [ordered_profile_coefficient_formula c d v hc hd]
  simpa only [Int.cast_pow, Int.cast_mul] using
    integer_ratio_integral_iff
      (latticeFieldInteger (latticeProduct d (latticeProduct c v)))
      (latticeN d ^ 4 * latticeN c ^ 4)
      (mul_ne_zero (pow_ne_zero _ (ne_of_gt hd)) (pow_ne_zero _ (ne_of_gt hc)))

/-- Norm-two single factors: normalized integrality is precisely three even forms. -/
theorem norm_two_single_integral_iff (c v : VecZ) (hc : latticeN c = 2) :
    (∃ k : ℤ, 9 * fieldNormPoly (leftRotate (physicalVec (latticeVec c))
      (physicalVec (latticeVec v))) = (k : ℝ)) ↔
      2 ∣ latticeQ (latticeProduct c v) ∧
      2 ∣ latticeC (latticeProduct c v) ∧ 2 ∣ latticeE (latticeProduct c v) := by
  rw [single_profile_integral_iff c v (by omega), hc]
  norm_num only
  apply latticeFieldInteger_dvd_sixteen
  rw [latticeN_product, hc]
  exact dvd_mul_right _ _

/-- Norm-three single factors: the corresponding exact modulo-three criterion. -/
theorem norm_three_single_integral_iff (c v : VecZ) (hc : latticeN c = 3) :
    (∃ k : ℤ, 9 * fieldNormPoly (leftRotate (physicalVec (latticeVec c))
      (physicalVec (latticeVec v))) = (k : ℝ)) ↔
      3 ∣ latticeQ (latticeProduct c v) ∧
      3 ∣ latticeC (latticeProduct c v) ∧ 3 ∣ latticeE (latticeProduct c v) := by
  rw [single_profile_integral_iff c v (by omega), hc]
  norm_num only
  apply latticeFieldInteger_dvd_eightyone
  rw [latticeN_product, hc]
  exact dvd_mul_right _ _

/-- Both orders with positive norms whose product is six have the same modulus. -/
theorem mixed_profile_integral_iff (c d v : VecZ)
    (hc : 0 < latticeN c) (hd : 0 < latticeN d)
    (hcd : latticeN c * latticeN d = 6) :
    (∃ k : ℤ, 9 * orderedVectorProfile (physicalVec (latticeVec c))
      (physicalVec (latticeVec d)) (physicalVec (latticeVec v)) = (k : ℝ)) ↔
      6 ∣ latticeQ (latticeProduct d (latticeProduct c v)) ∧
      6 ∣ latticeC (latticeProduct d (latticeProduct c v)) ∧
      6 ∣ latticeE (latticeProduct d (latticeProduct c v)) := by
  rw [ordered_profile_integral_iff c d v hc hd]
  have hpow : latticeN d ^ 4 * latticeN c ^ 4 = 1296 := by
    rw [← mul_pow, mul_comm, hcd]
    norm_num
  rw [hpow]
  apply latticeFieldInteger_dvd_1296
  rw [latticeN_product, latticeN_product]
  have hm : latticeN d * (latticeN c * latticeN v) = 6 * latticeN v := by
    calc
      _ = (latticeN c * latticeN d) * latticeN v := by ring
      _ = _ := by rw [hcd]
  rw [hm]
  exact dvd_mul_right _ _

/-- The modulo-six criterion retains the entire original physical input lattice. -/
theorem mixed_all_lattice_integral_iff (c d : VecZ)
    (hc : 0 < latticeN c) (hd : 0 < latticeN d)
    (hcd : latticeN c * latticeN d = 6) :
    (∀ k : VecZ, IsOctavian k → ∃ a : ℤ,
      9 * orderedVectorProfile (physicalVec (latticeVec c))
        (physicalVec (latticeVec d)) (physicalVec k) = (a : ℝ)) ↔
    ∀ v : VecZ,
      6 ∣ latticeQ (latticeProduct d (latticeProduct c v)) ∧
      6 ∣ latticeC (latticeProduct d (latticeProduct c v)) ∧
      6 ∣ latticeE (latticeProduct d (latticeProduct c v)) := by
  constructor
  · intro h v
    exact (mixed_profile_integral_iff c d v hc hd hcd).mp
      (h (latticeVec v) ⟨v, rfl⟩)
  · rintro h _ ⟨v, rfl⟩
    exact (mixed_profile_integral_iff c d v hc hd hcd).mpr (h v)

/-- Norm-three integrality at every physical input is exactly the integer criterion. -/
theorem norm_three_all_lattice_integral_iff (c : VecZ) (hc : latticeN c = 3) :
    (∀ k : VecZ, IsOctavian k → ∃ a : ℤ,
      9 * fieldNormPoly (leftRotate (physicalVec (latticeVec c))
        (physicalVec k)) = (a : ℝ)) ↔
    ∀ v : VecZ, 3 ∣ latticeQ (latticeProduct c v) ∧
      3 ∣ latticeC (latticeProduct c v) ∧ 3 ∣ latticeE (latticeProduct c v) := by
  constructor
  · intro h v
    exact (norm_three_single_integral_iff c v hc).mp (h (latticeVec v) ⟨v, rfl⟩)
  · rintro h _ ⟨v, rfl⟩
    exact (norm_three_single_integral_iff c v hc).mpr (h v)

/-- The corresponding complete-input norm-two criterion. -/
theorem norm_two_all_lattice_integral_iff (c : VecZ) (hc : latticeN c = 2) :
    (∀ k : VecZ, IsOctavian k → ∃ a : ℤ,
      9 * fieldNormPoly (leftRotate (physicalVec (latticeVec c))
        (physicalVec k)) = (a : ℝ)) ↔
    ∀ v : VecZ, 2 ∣ latticeQ (latticeProduct c v) ∧
      2 ∣ latticeC (latticeProduct c v) ∧ 2 ∣ latticeE (latticeProduct c v) := by
  constructor
  · intro h v
    exact (norm_two_single_integral_iff c v hc).mp (h (latticeVec v) ⟨v, rfl⟩)
  · rintro h _ ⟨v, rfl⟩
    exact (norm_two_single_integral_iff c v hc).mpr (h v)

/-- Extraction and exact congruences combined for the actual (2,3) order. -/
theorem mixed_integral_norm_three_outer (c d : VecZ)
    (hc : latticeN c = 2) (hd : latticeN d = 3)
    (h : ∀ k : VecZ, IsOctavian k → ∃ a : ℤ,
      9 * orderedVectorProfile (physicalVec (latticeVec c))
        (physicalVec (latticeVec d)) (physicalVec k) = (a : ℝ)) :
    ∀ v : VecZ, 3 ∣ latticeQ (latticeProduct d v) ∧
      3 ∣ latticeC (latticeProduct d v) ∧ 3 ∣ latticeE (latticeProduct d v) := by
  apply (norm_three_all_lattice_integral_iff d hd).mp
  intro k hk
  exact ordered_integral_outer_integral (m := 2) (r := 3)
    (by decide) (by decide) (by decide)
    ((latticeVec_mem_shell_iff c 2).mpr hc)
    ((latticeVec_mem_shell_iff d 3).mpr hd) h hk

/-- The reverse order extracts the norm-two factor, without changing the product order. -/
theorem mixed_integral_norm_two_outer (c d : VecZ)
    (hc : latticeN c = 3) (hd : latticeN d = 2)
    (h : ∀ k : VecZ, IsOctavian k → ∃ a : ℤ,
      9 * orderedVectorProfile (physicalVec (latticeVec c))
        (physicalVec (latticeVec d)) (physicalVec k) = (a : ℝ)) :
    ∀ v : VecZ, 2 ∣ latticeQ (latticeProduct d v) ∧
      2 ∣ latticeC (latticeProduct d v) ∧ 2 ∣ latticeE (latticeProduct d v) := by
  apply (norm_two_all_lattice_integral_iff d hd).mp
  intro k hk
  exact ordered_integral_outer_integral (m := 3) (r := 2)
    (by decide) (by decide) (by decide)
    ((latticeVec_mem_shell_iff c 3).mpr hc)
    ((latticeVec_mem_shell_iff d 2).mpr hd) h hk

end DesertOctavian
