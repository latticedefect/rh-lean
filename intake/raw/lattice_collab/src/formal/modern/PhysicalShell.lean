import CollisionExtraction
import HistoryMaps

namespace DesertOctavian.V162

/-- The original stored integer coordinates, with their actual physical scale. -/
def physicalQ (k : VecZ) : VecQ := fun j => (k j : ℚ) / 12

theorem castQ_physicalQ (k : VecZ) : castQ (physicalQ k) = physicalVec k := by
  funext j
  simp [physicalQ, castQ, physicalVec, castZ, div_eq_mul_inv, mul_comm]

theorem physicalQ_norm_shell {n : ℕ} (i : ShellIndex n) :
    normSq (physicalQ i.1) = (n : ℚ) := by
  have h := physicalVec_norm_shell i.2
  rw [← castQ_physicalQ] at h
  change normR (castQ (physicalQ i.1)) = (n : ℝ) at h
  rw [normSq_ratCast] at h
  exact_mod_cast h

theorem physicalQ_norm_pos {n : ℕ} (hn : 1 ≤ n) (i : ShellIndex n) :
    0 < normSq (physicalQ i.1) := by
  rw [physicalQ_norm_shell]
  exact_mod_cast (show 0 < n by omega)

theorem physicalQ_ne_zero {n : ℕ} (hn : 1 ≤ n) (i : ShellIndex n) :
    physicalQ i.1 ≠ 0 := by
  intro h
  have hp := physicalQ_norm_pos hn i
  rw [h] at hp
  norm_num [normSq] at hp

/-- Real unit factors are introduced after retaining the rational shell data. -/
noncomputable def shellUnitVec (n : ℕ) (i : ShellIndex n) : VecR :=
  (Real.sqrt (n : ℝ))⁻¹ • physicalVec i.1

theorem shellUnitVec_norm (n : ℕ) (hn : 1 ≤ n) (i : ShellIndex n) :
    normSq (shellUnitVec n i) = 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [shellUnitVec, normSq_smul, physicalVec_norm_shell i.2, inv_pow,
    Real.sq_sqrt (le_of_lt hnR), inv_mul_cancel₀ (ne_of_gt hnR)]

/-- Both equal-shell normalization factors combine to exactly 1/n. -/
theorem normalizedPair_eq_shellUnitVec (n : ℕ) (i j : ShellIndex n) (v : VecR) :
    V151.normalizedPairLinear (physicalVec i.1) (physicalVec j.1) v =
      star (shellUnitVec n j) (star (shellUnitVec n i) v) := by
  rw [V151.normalizedPairLinear_apply, physicalVec_norm_shell i.2]
  simp only [shellUnitVec, star_smul_left, star_smul_right, smul_smul]
  rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

end DesertOctavian.V162
