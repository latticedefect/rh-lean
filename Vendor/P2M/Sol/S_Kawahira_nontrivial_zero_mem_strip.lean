import Vendor.P2M.Definitions.Def_Kawahira_zeta
import Vendor.P2M.Theorems.Thm_riemannZeta_neg_odd_ne_zero
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_Kawahira_nontrivial_zero_mem_strip -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)

open Complex Topology

theorem solution (s : ℂ) (hz : riemannZeta s = 0)
    (htrivial : ∀ n : ℕ, s ≠ -2 * (n + 1)) :
    0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra hpos
    have hre : s.re ≤ 0 := le_of_not_gt hpos
    by_cases hnat : ∀ n : ℕ, s ≠ -(n : ℂ)
    · have hs1 : s ≠ 1 := by
        intro hs
        subst s
        norm_num at hre
      have hfe := riemannZeta_one_sub hnat hs1
      have hzero : riemannZeta (1 - s) = 0 := by
        rw [hfe, hz, mul_zero]
      exact riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by
        simp only [sub_re, one_re]
        linarith) hzero
    · push_neg at hnat
      obtain ⟨n, hn⟩ := hnat
      rcases Nat.even_or_odd n with heven | hodd
      · obtain ⟨k, rfl⟩ := heven
        rcases k.eq_zero_or_pos with rfl | hk
        · have : s = 0 := by simpa using hn
          subst s
          simpa [riemannZeta_zero] using hz
        · apply htrivial (k - 1)
          rw [hn]
          have hkcast : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
            exact_mod_cast Nat.sub_add_cancel hk
          rw [hkcast]
          push_cast
          ring
      · exact (riemannZeta_neg_odd_ne_zero n hodd) (by simpa [hn] using hz)
  · exact lt_of_not_ge fun hge => riemannZeta_ne_zero_of_one_le_re hge hz
