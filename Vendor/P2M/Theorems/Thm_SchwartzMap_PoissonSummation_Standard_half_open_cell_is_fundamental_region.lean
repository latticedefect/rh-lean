import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util
import Vendor.P2M.Sol.S_SchwartzMap_PoissonSummation_Standard_half_open_cell_is_fundamental_region
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators
open MeasureTheory
open SchwartzMap
variable {d : ℕ}
open SchwartzMap.PoissonSummation SchwartzMap.PoissonSummation.Standard
open UnitAddTorus

theorem SchwartzMap.PoissonSummation.Standard.half_open_cell_is_fundamental_region :
    MeasureTheory.IsAddFundamentalDomain (SchwartzMap.referenceIntegerLattice d)
      (SchwartzMap.PoissonSummation.Standard.halfOpenUnitCell (d := d)) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by p2m_exact_reverting @_root_.P2MW.S_SchwartzMap_PoissonSummation_Standard_half_open_cell_is_fundamental_region.solution
