import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_PeriodicConstant_axis_cell_eq_coordinate_preimage -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "PeriodicConstant" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped ENNReal
open SpherePacking EuclideanSpace MeasureTheory Metric ZSpan Bornology Module
open scoped Pointwise
open PeriodicConstant
variable {d : ℕ}
namespace PeriodicConstant
theorem _root_.P2MW.S_PeriodicConstant_axis_cell_eq_coordinate_preimage.solution (L : ℝ) :
    axisAlignedCell (d := d) L =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹'
        (Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) L) := by
  ext x
  simp [axisAlignedCell, Set.mem_pi]
end PeriodicConstant
