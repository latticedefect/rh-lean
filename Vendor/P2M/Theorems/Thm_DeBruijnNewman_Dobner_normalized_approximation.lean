import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_Dobner_normalized_approximation
open Metric

theorem DeBruijnNewman.Dobner.normalized_approximation (t : ℝ) (ht : t < 0) :
    DifferentiableOn ℂ (DeBruijnNewman.Dobner.normalizedXi t) {s : ℂ | 0 < s.im} ∧
      ∀ (a b : ℝ), a < b → ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ,
        ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
          ‖DeBruijnNewman.Dobner.normalizedXi t s
            - DeBruijnNewman.Dobner.zetaT t s‖ < ε := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_Dobner_normalized_approximation.solution

