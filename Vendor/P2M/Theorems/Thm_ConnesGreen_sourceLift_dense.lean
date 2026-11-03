import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_sourceLift_dense
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.sourceLift_dense (t : ℝ) (ht : 0 < t) : DenseRange (ConnesGreen.sourceLift t) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_sourceLift_dense.solution

