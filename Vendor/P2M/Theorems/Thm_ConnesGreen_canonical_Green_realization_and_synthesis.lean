import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_canonical_Green_realization_and_synthesis
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.canonical_Green_realization_and_synthesis (t : ℝ) (ht : 0 < t) : DenseRange (ConnesGreen.sourceLift t) ∧ ConnesGreen.ColumnRealization t ∧ ConnesGreen.TestPairing t ∧ ConnesGreen.RawSynthesis t := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_canonical_Green_realization_and_synthesis.solution

