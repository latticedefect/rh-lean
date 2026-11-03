import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex MeasureTheory Set ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical Topology Interval ComplexConjugate
noncomputable section
namespace WeilDefect
attribute [local instance 1100] NormedSpace.complexToReal
open Filter Set Bornology


































































end WeilDefect

namespace WeilDefect.ConnesNative
open WeilDefect










end WeilDefect.ConnesNative

namespace ConnesGreen


end ConnesGreen
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative















end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

instance windowMeasure_finite (t : ℝ) : IsFiniteMeasure (windowMeasure t) := by
  unfold windowMeasure
  infer_instance



/-- A smooth dual probe of the energy graph; this is not a replacement for
the original admissible-test class or a change to the physical carrier. -/
def derivativeProbe (t : ℝ) (φ : ℝ → ℂ) : Ambient t :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then windowL2 t φ else (2 : ℂ) • windowL2 t (iteratedDeriv 1 φ))









end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative











end ConnesGreen


