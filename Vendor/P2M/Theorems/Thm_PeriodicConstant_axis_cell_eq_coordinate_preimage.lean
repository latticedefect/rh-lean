import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util
import Vendor.P2M.Sol.S_PeriodicConstant_axis_cell_eq_coordinate_preimage
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped ENNReal
open SpherePacking EuclideanSpace MeasureTheory Metric ZSpan Bornology Module
open scoped Pointwise
open PeriodicConstant
variable {d : ℕ}

theorem PeriodicConstant.axis_cell_eq_coordinate_preimage (L : ℝ) :
    axisAlignedCell (d := d) L =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹'
        (Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) L) := by p2m_exact_reverting @_root_.P2MW.S_PeriodicConstant_axis_cell_eq_coordinate_preimage.solution
