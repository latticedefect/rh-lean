-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean@a5dbafdd (whole file; commit a5dbafdd, Berry-Keating on the throat: the generator, the Mellin spectrum, the semiclassical count) :: RH.Plans.BerryKeating.hasDerivAt_dilate
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean; laid out at the pin as module Plans.Nov02.BerryKeating = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_hasDerivAt_dilate
import Definitions.Def_RH_BerryKeating
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating

section
open Real MeasureTheory RH.Thesis.Throat

/-- `H` generates the throat flow: `d/dx (U_x f)(u) = (U_x (A f))(u)`. -/
@[blueprint "thm:rh-berrykeating-hasderivat-dilate"]
theorem hasDerivAt_dilate {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x u : ℝ) :
    HasDerivAt (fun y => dilate y f u) (dilate x (bk f) u) x := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_hasDerivAt_dilate.solution

end

end RH.BerryKeating
