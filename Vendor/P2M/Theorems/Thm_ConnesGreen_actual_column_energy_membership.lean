import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_actual_column_energy_membership
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.actual_column_energy_membership (t : ℝ) (ht : 0 < t) : ∀ ρ : ConnesRZFrontier.CriticalZeros, ConnesGreen.energyVector t (ConnesGreen.greenColumn t ρ) ∈ ConnesGreen.energySubspace t := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_actual_column_energy_membership.solution
