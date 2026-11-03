import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import Vendor.P2M.Theorems.Thm_SchwartzMap_PoissonSummation_Standard_half_open_unit_cell_subset_closed_ball
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_PoissonSummation_Standard_half_open_unit_cell_volume_finite -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "SchwartzMap SchwartzMap.PoissonSummation SchwartzMap.PoissonSummation.Standard" -- rule WRAP: the root namespaces the file works in stay open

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
namespace SchwartzMap.PoissonSummation.Standard
theorem _root_.P2MW.S_SchwartzMap_PoissonSummation_Standard_half_open_unit_cell_volume_finite.solution :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (SchwartzMap.PoissonSummation.Standard.halfOpenUnitCell (d := d)) < ⊤ := by
  simpa using! ((Metric.isBounded_closedBall (x := (0 : (EuclideanSpace ℝ (Fin d)))) (r := Real.sqrt d)).subset
    (half_open_unit_cell_subset_closed_ball (d := d))).measure_lt_top
end SchwartzMap.PoissonSummation.Standard
