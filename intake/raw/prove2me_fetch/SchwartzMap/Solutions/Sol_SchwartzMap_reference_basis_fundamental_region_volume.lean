import Mathlib
import Definitions.Def_SpherePacking
import Theorems.Thm_PeriodicConstant_axis_cell_volume_formula

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators FourierTransform Real
open MeasureTheory Module
open SchwartzMap
variable {d : ℕ}
namespace SchwartzMap
theorem _root_.solution :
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
