import Vendor.P2M.Theorems.Thm_Kawahira_nontrivial_zero_mem_strip
import Mathlib.NumberTheory.LSeries.Nonvanishing
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_riemannHypothesis_iff_zeros_in_strip_on_line -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
set_option autoImplicit false
open Complex

theorem solution :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
  constructor
  · intro h s hz hlower hupper
    apply h s hz
    · rintro ⟨n, hn⟩
      rw [hn] at hlower
      norm_num at hlower
      nlinarith
    · intro hn
      simp [hn] at hupper
  · intro h s hz htriv _
    have hb := Kawahira.nontrivial_zero_mem_strip s hz (by
      intro n hn
      exact htriv ⟨n, hn⟩)
    exact h s hz hb.1 hb.2
