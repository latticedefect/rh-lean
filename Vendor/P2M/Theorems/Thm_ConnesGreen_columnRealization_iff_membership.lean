import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_columnRealization_iff_membership
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.columnRealization_iff_membership (t : ℝ) (ht : 0 < t) : ConnesGreen.ColumnRealization t ↔ ∀ ρ : ConnesRZFrontier.CriticalZeros, ConnesGreen.energyVector t (ConnesGreen.greenColumn t ρ) ∈ ConnesGreen.energySubspace t := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_columnRealization_iff_membership.solution
