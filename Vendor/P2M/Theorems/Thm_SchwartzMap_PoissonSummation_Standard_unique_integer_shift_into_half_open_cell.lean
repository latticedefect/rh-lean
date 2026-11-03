import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util
import Vendor.P2M.Sol.S_SchwartzMap_PoissonSummation_Standard_unique_integer_shift_into_half_open_cell
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators
open MeasureTheory
open SchwartzMap
open TopologicalSpace MeasureTheory
variable {d : ℕ}
open SchwartzMap.PoissonSummation SchwartzMap.PoissonSummation.Standard
open UnitAddTorus

theorem SchwartzMap.PoissonSummation.Standard.unique_integer_shift_into_half_open_cell (x : (EuclideanSpace ℝ (Fin d))) :
    ∃! n : Fin d → ℤ, x + SchwartzMap.PoissonSummation.Standard.embeddedIntegerVector (d := d) n ∈
      halfOpenUnitCell (d := d) := by p2m_exact_reverting @_root_.P2MW.S_SchwartzMap_PoissonSummation_Standard_unique_integer_shift_into_half_open_cell.solution
