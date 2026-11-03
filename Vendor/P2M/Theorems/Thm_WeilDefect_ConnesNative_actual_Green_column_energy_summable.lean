import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_WeilDefect_ConnesNative_actual_Green_column_energy_summable
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem WeilDefect.ConnesNative.actual_Green_column_energy_summable (t : ℝ) (ht : 0 < t) : Summable (fun ρ : ConnesRZFrontier.CriticalZeros => (ConnesRZ.zeroMult ρ.1 : ℝ) * WeilDefect.problemOneDirichletEnergy t (WeilDefect.ConnesNative.actualGreenOrdinate ρ)) := by p2m_exact_reverting @_root_.P2MW.S_WeilDefect_ConnesNative_actual_Green_column_energy_summable.solution

