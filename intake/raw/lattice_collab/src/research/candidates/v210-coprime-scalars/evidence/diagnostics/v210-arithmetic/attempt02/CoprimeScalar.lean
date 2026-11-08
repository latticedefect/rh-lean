import PhysicalLifts
import HistoryMaps

namespace DesertOctavian.V210

/-- A prime-unit coefficient cannot satisfy the square identity for coprime norms. -/
theorem coprime_square_obstruction (p n m : ℕ) (hp : p.Prime)
    (hpn : p ∣ n) (hcop : Nat.Coprime n m) (c d : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) (h : (n : ℤ) * d ^ 2 = (m : ℤ) * c ^ 2) : False := by
  have hnc : (n : ℤ) ∣ c ^ 2 := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (show (n : ℤ) ∣ (m : ℤ) * c ^ 2 from ?_)
    · rw [← h]
      exact dvd_mul_right _ _
    · simpa only [Int.gcd, Int.natAbs_natCast] using hcop
  have hpz : (p : ℤ) ∣ c ^ 2 := dvd_trans (by exact_mod_cast hpn) hnc
  apply hc
  apply Int.natCast_dvd.mpr
  apply hp.dvd_of_dvd_pow
  simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp hpz

end DesertOctavian.V210
