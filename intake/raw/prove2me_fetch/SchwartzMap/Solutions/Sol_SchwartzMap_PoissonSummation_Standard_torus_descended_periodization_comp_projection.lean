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
namespace SchwartzMap.PoissonSummation.Standard
theorem _root_.solution (x : (EuclideanSpace ℝ (Fin d))) :
    torusDescendedPeriodization (d := d) f (PoissonSummation.Standard.euclideanTorusProjection (d := d) x) =
      latticePeriodizedMap (d := d) f x := by
  have hcomp : (torusDescendedPeriodization (d := d) f).comp (euclideanTorusProjectionContinuous (d := d)) = latticePeriodizedMap (d := d) f := by
    simp [torusDescendedPeriodization]
  simpa [euclideanTorusProjectionContinuous] using! congrArg (fun g : C((EuclideanSpace ℝ (Fin d)), ℂ) => g x) hcomp
end SchwartzMap.PoissonSummation.Standard
