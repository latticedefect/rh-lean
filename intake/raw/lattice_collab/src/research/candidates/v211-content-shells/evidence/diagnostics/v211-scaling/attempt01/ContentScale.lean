import ContentDefs
import HistoryMaps

namespace DesertOctavian.V211

/-- The original integer lattice encoding commutes with every integer scalar. -/
theorem latticeVec_zsmul (a : ℤ) (c : VecZ) :
    latticeVec (a • c) = a • latticeVec c := by
  funext i
  simp [latticeVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The literal physical k/12 lattice encoding respects the same scalar. -/
theorem physical_lattice_zsmul (a : ℤ) (c : VecZ) :
    physicalVec (latticeVec (a • c)) = (a : ℝ) • physicalVec (latticeVec c) := by
  rw [latticeVec_zsmul]
  funext i
  simp [physicalVec, castZ, Pi.smul_apply, smul_eq_mul]
  ring

/-- The actual integral shell norm is homogeneous of degree two. -/
theorem latticeN_zsmul (a : ℤ) (c : VecZ) :
    latticeN (a • c) = a ^ 2 * latticeN c := by
  have h := normSq_smul (a : ℝ) (physicalVec (latticeVec c))
  rw [← physical_lattice_zsmul, latticeN_eval, latticeN_eval] at h
  exact_mod_cast h

/-- Positive proportionality preserves the whole actual sphere homeomorphism. -/
theorem actual_shellMap_of_pos_proportional (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (i : ShellIndex n) (j : ShellIndex m) (a : ℝ) (ha : 0 < a)
    (h : physicalVec i.val = a • physicalVec j.val) :
    V158.shellMap n hn i = V158.shellMap m hm j := by
  apply Homeomorph.ext
  intro y
  apply Subtype.ext
  apply coordinateEquiv.symm.injective
  change unweigh (V158.shellMap n hn i y) = unweigh (V158.shellMap m hm j y)
  rw [V158.shellMap_physical, V158.shellMap_physical, h, leftRotate_pos_smul a ha]

end DesertOctavian.V211
