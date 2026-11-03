import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_supported_source_pairing
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.supported_source_pairing (t : ℝ) (ht : 0 < t) : ConnesGreen.TestPairing t := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_supported_source_pairing.solution

