import ClockGeometry
import OctavianLattice

namespace DesertOctavian

/-- The physical octavian represented by the original scaled integer coordinates. -/
noncomputable def physicalVec (k : VecZ) : VecR := (1 / 12 : ℝ) • castZ k

theorem physicalVec_norm (k : VecZ) :
    normSq (physicalVec k) = (Generations.normZ k : ℝ) / 144 := by
  rw [physicalVec, normSq_smul]
  change (1 / 12 : ℝ) ^ 2 * normR (castZ k) = _
  rw [normSq_intCast]
  ring

theorem physicalVec_norm_shell {n : ℕ} {k : VecZ} (hk : k ∈ shell n) :
    normSq (physicalVec k) = (n : ℝ) := by
  rw [physicalVec_norm, (mem_shell n k).mp hk |>.2]
  push_cast
  ring

theorem castZ_norm_shell {n : ℕ} {k : VecZ} (hk : k ∈ shell n) :
    normSq (castZ k) = 144 * (n : ℝ) := by
  change normR (castZ k) = _
  rw [normSq_intCast, (mem_shell n k).mp hk |>.2]
  push_cast
  rfl

theorem physicalVec_norm_pos {n : ℕ} (hn : 1 ≤ n) {k : VecZ}
    (hk : k ∈ shell n) : 0 < normSq (physicalVec k) := by
  rw [physicalVec_norm_shell hk]
  exact_mod_cast (show 0 < n by omega)

theorem castZ_norm_pos {n : ℕ} (hn : 1 ≤ n) {k : VecZ}
    (hk : k ∈ shell n) : 0 < normSq (castZ k) := by
  rw [castZ_norm_shell hk]
  have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  positivity

/-- Scale12 is only the stored coordinate encoding; the rotation is that of k/12. -/
theorem physicalVec_clockRotation {n : ℕ} (hn : 1 ≤ n) {k : VecZ}
    (hk : k ∈ shell n) :
    clockRotation (physicalVec k) (physicalVec_norm_pos hn hk) =
      clockRotation (castZ k) (castZ_norm_pos hn hk) := by
  exact clockRotation_pos_smul (1 / 12) (by norm_num) (castZ k)
    (castZ_norm_pos hn hk) (physicalVec_norm_pos hn hk)

end DesertOctavian

#print axioms DesertOctavian.physicalVec_norm_shell
#print axioms DesertOctavian.physicalVec_clockRotation
