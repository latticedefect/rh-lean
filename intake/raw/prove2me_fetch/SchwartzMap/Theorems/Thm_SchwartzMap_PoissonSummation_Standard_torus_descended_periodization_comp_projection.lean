import Mathlib
import Definitions.Def_SpherePacking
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

theorem SchwartzMap.PoissonSummation.Standard.torus_descended_periodization_comp_projection (x : (EuclideanSpace ℝ (Fin d))) :
    torusDescendedPeriodization (d := d) f (PoissonSummation.Standard.euclideanTorusProjection (d := d) x) =
      latticePeriodizedMap (d := d) f x := by sorry
