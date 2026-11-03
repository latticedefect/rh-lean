import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_Dobner_zeta_zero_disk
open Metric

theorem DeBruijnNewman.Dobner.zeta_zero_disk (t : ℝ) (ht : t < 0) :
    ∃ (c : ℂ) (r δ : ℝ), 0 < r ∧ 0 < δ ∧
      DeBruijnNewman.Dobner.zetaT t c = 0 ∧
      ∀ s ∈ sphere c r, δ ≤ ‖DeBruijnNewman.Dobner.zetaT t s‖ := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_Dobner_zeta_zero_disk.solution

