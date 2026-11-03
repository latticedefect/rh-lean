import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner_Saddle
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_Dobner_mellin_contour_remainder

theorem DeBruijnNewman.Dobner.mellin_contour_remainder
    (t : ℝ) (ht : t < 0) (a b : ℝ) (hab : a < b) (n : ℕ) :
    ∃ C Y : ℝ, 0 < C ∧ 1 ≤ Y ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
        ‖(DeBruijnNewman.Dobner.mellinTerm t s n -
            DeBruijnNewman.Dobner.centralMellinTerm t s n) /
              DeBruijnNewman.Dobner.gammaT t s‖ ≤
          C * Real.exp (-(s.im ^ (4 / 3 : ℝ)) / (40 * |t|)) := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_Dobner_mellin_contour_remainder.solution

