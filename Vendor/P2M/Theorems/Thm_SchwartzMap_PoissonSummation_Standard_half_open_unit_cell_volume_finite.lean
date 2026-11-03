import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util
import Vendor.P2M.Sol.S_SchwartzMap_PoissonSummation_Standard_half_open_unit_cell_volume_finite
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

theorem SchwartzMap.PoissonSummation.Standard.half_open_unit_cell_volume_finite :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (SchwartzMap.PoissonSummation.Standard.halfOpenUnitCell (d := d)) < ⊤ := by p2m_exact_reverting @_root_.P2MW.S_SchwartzMap_PoissonSummation_Standard_half_open_unit_cell_volume_finite.solution
