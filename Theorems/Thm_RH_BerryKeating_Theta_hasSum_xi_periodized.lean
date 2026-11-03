-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKTheta.lean@72a9cb8d (whole file; commit 72a9cb8d, the periodized ground state in the critical strip via the theta kernel) :: RH.Plans.BerryKeating.Theta.hasSum_xi_periodized
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKTheta.lean; laid out at the pin as module Plans.Nov02.BKTheta = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Theta_hasSum_xi_periodized
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating.Theta

section
open Real MeasureTheory RH.Thesis.Throat HurwitzZeta

/-- Positive-integer dilates of the ground state sum to `2^{1/4}(ϑ(u²) − 1)/2`. -/
@[blueprint "thm:rh-berrykeating-theta-hassum-xi-periodized"]
theorem hasSum_xi_periodized {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => xi (((n : ℝ) + 1) * u))
      (2 ^ (1 / 4 : ℝ) * ((evenKernel 0 (u ^ 2) - 1) / 2)) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Theta_hasSum_xi_periodized.solution

end

end RH.BerryKeating.Theta
