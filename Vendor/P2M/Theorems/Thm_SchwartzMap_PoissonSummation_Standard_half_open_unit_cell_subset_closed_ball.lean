import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util
import Vendor.P2M.Sol.S_SchwartzMap_PoissonSummation_Standard_half_open_unit_cell_subset_closed_ball
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators FourierTransform
open MeasureTheory
open SchwartzMap SchwartzMap.PoissonSummation SchwartzMap.PoissonSummation.Standard
variable {d : ℕ}
open UnitAddTorus
variable (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))

theorem SchwartzMap.PoissonSummation.Standard.half_open_unit_cell_subset_closed_ball :
    SchwartzMap.PoissonSummation.Standard.halfOpenUnitCell (d := d) ⊆
      Metric.closedBall (0 : (EuclideanSpace ℝ (Fin d))) (Real.sqrt d) := by p2m_exact_reverting @_root_.P2MW.S_SchwartzMap_PoissonSummation_Standard_half_open_unit_cell_subset_closed_ball.solution
