import ScalarBridge
import HistoryMaps

namespace DesertOctavian.V210

/-- A prime-unit coefficient cannot satisfy the square identity for coprime norms. -/
theorem coprime_square_obstruction (p n m : ℕ) (hp : p.Prime)
    (hpn : p ∣ n) (hcop : Nat.Coprime n m) (c d : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) (h : (n : ℤ) * d ^ 2 = (m : ℤ) * c ^ 2) : False := by
  have hmul : (n : ℤ) ∣ (m : ℤ) * c ^ 2 := by
    rw [← h]
    exact dvd_mul_right _ _
  have hnc : (n : ℤ) ∣ c ^ 2 := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one hmul
    simpa only [Int.gcd, Int.natAbs_natCast] using hcop
  have hpz : (p : ℤ) ∣ c ^ 2 := dvd_trans (by exact_mod_cast hpn) hnc
  apply hc
  apply Int.natCast_dvd.mpr
  apply hp.dvd_of_dvd_pow
  simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp hpz

/-- Coprime actual shell lifts cannot be proportional when one original coefficient
of the first lift is a unit at a prime dividing its norm. -/
theorem actual_not_proportional (p n m : ℕ) (hp : p.Prime)
    (hpn : p ∣ n) (hcop : Nat.Coprime n m)
    (i : ShellIndex n) (j : ShellIndex m) (c : VecZ)
    (hc_eq : latticeVec c = i.1) (hc : ∃ k, ¬ (p : ℤ) ∣ c k) :
    ¬ ∃ a : ℝ, physicalVec j.1 = a • physicalVec i.1 := by
  rintro ⟨a, ha⟩
  obtain ⟨d, hd⟩ := ((mem_shell m j.1).mp j.2).1
  have hcoeff := physical_lattice_proportional_coefficients c d a
    (by simpa only [hc_eq, hd] using ha)
  have hnorm : (m : ℝ) = a ^ 2 * (n : ℝ) := by
    calc
      (m : ℝ) = normSq (physicalVec j.1) := (physicalVec_norm_shell j.2).symm
      _ = a ^ 2 * (n : ℝ) := by
        rw [ha, normSq_smul, physicalVec_norm_shell i.2]
  obtain ⟨k, hk⟩ := hc
  have hr : (n : ℝ) * (d k : ℝ) ^ 2 = (m : ℝ) * (c k : ℝ) ^ 2 := by
    rw [hcoeff k, hnorm]
    ring
  have hz : (n : ℤ) * d k ^ 2 = (m : ℤ) * c k ^ 2 := by exact_mod_cast hr
  exact coprime_square_obstruction p n m hp hpn hcop (c k) (d k) hk hz

end DesertOctavian.V210
