import Vendor.P2M.Definitions.Def_DeBruijnNewman_core
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_H_entire_negative

theorem DeBruijnNewman.H_entire_negative (t : ℝ) (ht : t < 0) :
    Differentiable ℂ (DeBruijnNewman.H t) := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_H_entire_negative.solution

