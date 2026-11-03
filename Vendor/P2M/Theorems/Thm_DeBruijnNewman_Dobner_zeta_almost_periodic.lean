import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_Dobner_zeta_almost_periodic
open Metric

theorem DeBruijnNewman.Dobner.zeta_almost_periodic (t : ℝ) (ht : t < 0)
    (a b : ℝ) (hab : a < b) (ε : ℝ) (hε : 0 < ε) (T : ℝ) :
    ∃ τ : ℝ, T ≤ τ ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖DeBruijnNewman.Dobner.zetaT t (s + (τ : ℂ) * Complex.I)
          - DeBruijnNewman.Dobner.zetaT t s‖ < ε := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_Dobner_zeta_almost_periodic.solution

