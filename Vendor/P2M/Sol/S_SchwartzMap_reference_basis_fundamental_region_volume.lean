import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import Vendor.P2M.Theorems.Thm_PeriodicConstant_axis_cell_volume_formula
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_reference_basis_fundamental_region_volume -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "SchwartzMap" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators FourierTransform Real
open MeasureTheory Module
open SchwartzMap
variable {d : ℕ}
namespace SchwartzMap
theorem _root_.P2MW.S_SchwartzMap_reference_basis_fundamental_region_volume.solution :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (ZSpan.fundamentalDomain ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis)) = 1 := by
  have hdomain :
      ZSpan.fundamentalDomain ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis) =
        axisAlignedCell (d := d) 1 := by
    ext x
    simp [ZSpan.mem_fundamentalDomain, axisAlignedCell]
  rw [Measure.real, hdomain, PeriodicConstant.axis_cell_volume_formula]
  norm_num
end SchwartzMap
