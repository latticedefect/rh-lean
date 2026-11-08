import CrossShellFamily
import HistoryMaps
import Mathlib.Tactic.NormNum.IsSquare

/-! Literal members of the complete physical shells 18 and 90. -/
noncomputable section
namespace DesertOctavian.V204

-- Keep finite-shell membership abstract; all membership proofs use mem_shell.
attribute [local irreducible] shell

theorem witness18_mem : familyXStored 1 1 ∈ shell 18 := by
  apply (mem_shell _ _).mpr
  exact ⟨⟨familyXCoefficients 1 1, familyX_lattice 1 1⟩,
    by rw [familyX_stored_norm]; norm_num⟩

theorem witness90_mem : familyYStored 1 1 ∈ shell 90 := by
  apply (mem_shell _ _).mpr
  exact ⟨⟨familyYCoefficients 1 1, familyY_lattice 1 1⟩,
    by rw [familyY_stored_norm]; norm_num⟩

def witness18 : ShellIndex 18 := ⟨familyXStored 1 1, witness18_mem⟩
def witness90 : ShellIndex 90 := ⟨familyYStored 1 1, witness90_mem⟩

theorem witness18_physical : physicalVec witness18.1 = familyX 1 1 := by
  simpa only [witness18, Int.cast_one] using familyX_physical 1 1

theorem witness90_physical : physicalVec witness90.1 = familyY 1 1 := by
  simpa only [witness90, Int.cast_one] using familyY_physical 1 1

/-- Both actual shell maps have the same profile on the entire sphere. -/
theorem witness_sphere_profile_equal (y : ClockSphere) :
    sphereFieldNorm (V158.shellMap 90 (by omega) witness90 y) =
      sphereFieldNorm (V158.shellMap 18 (by omega) witness18 y) := by
  unfold sphereFieldNorm
  rw [V158.shellMap_physical, V158.shellMap_physical,
    witness18_physical, witness90_physical]
  exact family_profile_equal 1 1 (Or.inl (by norm_num)) (unweigh y)

/-- Equality is at every original real height, including zeros of the profile. -/
theorem witness_sphere_clock_equal (h : ℝ) (y : ClockSphere) :
    sphereClock h (V158.shellMap 90 (by omega) witness90 y) =
      sphereClock h (V158.shellMap 18 (by omega) witness18 y) := by
  unfold sphereClock phaseClock
  rw [witness_sphere_profile_equal]

theorem witness18_profile_at_one :
    sphereFieldNorm (V158.shellMap 18 (by omega) witness18 sphereOne) = 49/81 := by
  unfold sphereFieldNorm
  rw [V158.shellMap_physical, witness18_physical]
  change fieldNormPoly (leftRotate (familyX 1 1) (unweigh (weigh coordinateOne))) = _
  rw [unweigh_weigh,
    fieldNormPoly_leftRotate _ _ (by rw [familyX_norm]; norm_num [familyNorm]),
    star_coordinateOne, familyX_fieldNorm, familyX_norm]
  norm_num [familyNorm]

theorem witness90_profile_at_one :
    sphereFieldNorm (V158.shellMap 90 (by omega) witness90 sphereOne) = 49/81 := by
  rw [witness_sphere_profile_equal, witness18_profile_at_one]

theorem witness18_profile_nonidentity :
    ¬ ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap 18 (by omega) witness18 y) = sphereFieldNorm y := by
  intro h
  have := h sphereOne
  rw [witness18_profile_at_one, sphereFieldNorm_sphereOne] at this
  norm_num at this

theorem witness90_profile_nonidentity :
    ¬ ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap 90 (by omega) witness90 y) = sphereFieldNorm y := by
  intro h
  exact witness18_profile_nonidentity (fun y => (witness_sphere_profile_equal y).symm.trans (h y))

/-- The rational norm ratio 5 lies outside all four proposed squareclasses. -/
theorem ratio_five_outside_squareclasses (d r : ℚ)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) : 5 ≠ d*r^2 := by
  intro h
  rcases hd with rfl | rfl | rfl | rfl
  · have hn : ¬ IsSquare (5 : ℚ) := by norm_num
    exact hn ⟨r, by nlinarith⟩
  · have hn : ¬ IsSquare (5/2 : ℚ) := by norm_num
    exact hn ⟨r, by nlinarith⟩
  · have hn : ¬ IsSquare (5/3 : ℚ) := by norm_num
    exact hn ⟨r, by nlinarith⟩
  · have hn : ¬ IsSquare (5/6 : ℚ) := by norm_num
    exact hn ⟨r, by nlinarith⟩

theorem witness_norm_ratio : (90 : ℚ)/18 = 5 := by norm_num

theorem witness_norm_ratio_outside_squareclasses (d r : ℚ)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) : (90 : ℚ)/18 ≠ d*r^2 := by
  rw [witness_norm_ratio]
  exact ratio_five_outside_squareclasses d r hd

end DesertOctavian.V204
