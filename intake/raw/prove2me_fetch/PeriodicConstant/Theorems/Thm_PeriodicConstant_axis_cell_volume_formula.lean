import Mathlib
import Definitions.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped ENNReal
open SpherePacking EuclideanSpace MeasureTheory Metric ZSpan Bornology Module
open scoped Pointwise
open PeriodicConstant
variable {d : ℕ}

theorem PeriodicConstant.axis_cell_volume_formula (L : ℝ) :
    volume (axisAlignedCell (d := d) L) = (ENNReal.ofReal L) ^ d := by sorry
