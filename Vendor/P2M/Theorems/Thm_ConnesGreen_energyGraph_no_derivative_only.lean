import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_energyGraph_no_derivative_only

theorem ConnesGreen.energyGraph_no_derivative_only (t : ℝ) (ht : 0 < t) : ∀ h : ConnesGreen.Physical t, (h : ConnesGreen.Ambient t) 1 = 0 → h = 0 := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_energyGraph_no_derivative_only.solution

