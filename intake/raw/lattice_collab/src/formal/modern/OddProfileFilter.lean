import ProfileWitness
import LatticeClosure

/-! The two concrete mixed profiles cannot coincide with any ordered (n,n)
profile for odd n. This is a component filter, not a signed source count. -/
noncomputable section
namespace DesertOctavian

/-- At the physical unit witness, every ordered shell profile has an integer
numerator after multiplying by9 and the exact denominator n^8. -/
theorem ordered_shell_profileY_integer {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) :
    ∃ a : ℤ, 9 * orderedSphereProfile (physicalVec k) (physicalVec l) profileY =
      (a : ℝ) / (n : ℝ) ^ 8 := by
  obtain ⟨u, hu, heu⟩ := physical_star_closed ((mem_shell n k).mp hk).1
    profileY12_isOctavian
  obtain ⟨v, hv, hev⟩ := physical_star_closed ((mem_shell n l).mp hl).1 hu
  obtain ⟨a, ha⟩ := physical_fieldNorm_integral hv
  refine ⟨a, ?_⟩
  rw [orderedSphereProfile_shell_formula hn hk hl, profileY_unweigh, heu, hev]
  rw [← mul_div_assoc, ha]

private theorem odd_int_mod_two {n : ℕ} (hn : Odd n) : (n : ℤ) % 2 = 1 := by
  obtain ⟨r, hr⟩ := hn
  exact_mod_cast (show n % 2 = 1 by omega)

private theorem odd_fraction_ne_forward {n : ℕ} (hn : 1 ≤ n) (ho : Odd n) (a : ℤ) :
    (a : ℝ) / (n : ℝ) ^ 8 ≠ (1 : ℝ) / 144 := by
  intro h
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : (n : ℝ) ^ 8 = 144 * (a : ℝ) := by
    field_simp [hnR] at h
    nlinarith
  have hi : (n : ℤ) ^ 8 = 144 * a := by exact_mod_cast he
  have hm := congrArg (fun z : ℤ => z % 2) hi
  norm_num [Int.mul_emod, pow_succ, odd_int_mod_two ho] at hm

private theorem odd_fraction_ne_reverse {n : ℕ} (hn : 1 ≤ n) (ho : Odd n) (a : ℤ) :
    (a : ℝ) / (n : ℝ) ^ 8 ≠ (121 : ℝ) / 16 := by
  intro h
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : 121 * (n : ℝ) ^ 8 = 16 * (a : ℝ) := by
    field_simp [hnR] at h
    nlinarith
  have hi : 121 * (n : ℤ) ^ 8 = 16 * a := by exact_mod_cast he
  have hm := congrArg (fun z : ℤ => z % 2) hi
  norm_num [Int.mul_emod, pow_succ, odd_int_mod_two ho] at hm

/-- Equality of actual sphere functions is excluded in the x-then-z order. -/
theorem mixed_profile_forward_ne_odd_shell {n : ℕ} (hn : 1 ≤ n) (ho : Odd n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) :
    orderedSphereProfile (physicalVec mixedX12) (physicalVec mixedZ12) ≠
      orderedSphereProfile (physicalVec k) (physicalVec l) := by
  intro h
  obtain ⟨a, ha⟩ := ordered_shell_profileY_integer hn hk hl
  have he := congrArg (fun f : ClockSphere → ℝ => 9 * f profileY) h
  dsimp only at he
  rw [mixed_profile_forward_value, ha] at he
  exact odd_fraction_ne_forward hn ho a he.symm

/-- Equality of actual sphere functions is excluded in the z-then-x order. -/
theorem mixed_profile_reverse_ne_odd_shell {n : ℕ} (hn : 1 ≤ n) (ho : Odd n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) :
    orderedSphereProfile (physicalVec mixedZ12) (physicalVec mixedX12) ≠
      orderedSphereProfile (physicalVec k) (physicalVec l) := by
  intro h
  obtain ⟨a, ha⟩ := ordered_shell_profileY_integer hn hk hl
  have he := congrArg (fun f : ClockSphere → ℝ => 9 * f profileY) h
  dsimp only at he
  rw [mixed_profile_reverse_value, ha] at he
  exact odd_fraction_ne_reverse hn ho a he.symm

/-- All odd natural shell indices, all ordered pairs in the complete shells,
with the original physical lattice, actual rotations, and actual sphere. -/
theorem mixed_profiles_odd_shell_filter (n : ℕ) (hn : 1 ≤ n) (ho : Odd n)
    (k l : VecZ) (hk : k ∈ shell n) (hl : l ∈ shell n) :
    (fun y : ClockSphere => fieldNormPoly
      (leftRotate (physicalVec mixedZ12)
        (leftRotate (physicalVec mixedX12) (unweigh y)))) ≠
      (fun y : ClockSphere => fieldNormPoly
        (leftRotate (physicalVec l) (leftRotate (physicalVec k) (unweigh y)))) ∧
    (fun y : ClockSphere => fieldNormPoly
      (leftRotate (physicalVec mixedX12)
        (leftRotate (physicalVec mixedZ12) (unweigh y)))) ≠
      (fun y : ClockSphere => fieldNormPoly
        (leftRotate (physicalVec l) (leftRotate (physicalVec k) (unweigh y)))) :=
  ⟨mixed_profile_forward_ne_odd_shell hn ho hk hl,
    mixed_profile_reverse_ne_odd_shell hn ho hk hl⟩

#print axioms ordered_shell_profileY_integer
#print axioms mixed_profile_forward_ne_odd_shell
#print axioms mixed_profile_reverse_ne_odd_shell
#print axioms mixed_profiles_odd_shell_filter
end DesertOctavian
