import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner_Mellin
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_Dobner_mellin_uniform_majorant

theorem DeBruijnNewman.Dobner.mellin_uniform_majorant (t : ℝ) (ht : t < 0)
    (a b : ℝ) (hab : a < b) :
    ∃ C Y : ℝ, 0 < C ∧ 1 ≤ Y ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im → ∀ n : ℕ,
        ‖DeBruijnNewman.Dobner.normalizedMellinTerm t s n‖ ≤
          C * Real.exp (t / 40 * Real.log ((n : ℝ) + 1) ^ 2) := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_Dobner_mellin_uniform_majorant.solution

