import Definitions.Def_DeBruijnNewman_Dobner
open Metric

theorem DeBruijnNewman.Dobner.zeta_zero_disk (t : ℝ) (ht : t < 0) :
    ∃ (c : ℂ) (r δ : ℝ), 0 < r ∧ 0 < δ ∧
      DeBruijnNewman.Dobner.zetaT t c = 0 ∧
      ∀ s ∈ sphere c r, δ ≤ ‖DeBruijnNewman.Dobner.zetaT t s‖ := by sorry

