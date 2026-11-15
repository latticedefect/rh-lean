-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_pole
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_pole
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- **The pole density.** `D(y) = 2 cosh(y/2)` on `[0, L]` gives a matrix satisfying `SpecialQ`.
On the path: the `SpecialQ` hypothesis of `theorem_6_1` for this density, the kernel shape of the Weil form's pole
term `2 M₀(g)²` on even windows (that identification is not part of the statement). -/
@[blueprint "thm:rh-connesvsquad-specialq-pole"]
theorem specialQ_pole {L : ℝ} (hL : 0 < L) :
    RH.ConnesVS.SpecialQ (qDensity L fun y => 2 * Real.cosh (y / 2))
      (fun n => deriv (psiDensity L fun y => 2 * Real.cosh (y / 2)) n)
      (fun n => psiDensity L (fun y => 2 * Real.cosh (y / 2)) n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_pole.solution

end

end RH.ConnesVSQuad
