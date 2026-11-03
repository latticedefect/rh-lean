import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner_Mellin
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_Dobner_mellin_mode_approximation

theorem DeBruijnNewman.Dobner.mellin_mode_approximation (t : ℝ) (ht : t < 0)
    (a b : ℝ) (hab : a < b) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
      ‖DeBruijnNewman.Dobner.normalizedMellinTerm t s n
        - DeBruijnNewman.Dobner.zetaTerm t s n‖ < ε := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_Dobner_mellin_mode_approximation.solution

