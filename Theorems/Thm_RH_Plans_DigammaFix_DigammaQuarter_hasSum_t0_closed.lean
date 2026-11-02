-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.DigammaQuarter.hasSum_t0_closed
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean; laid out at the pin as module Plans.Nov02.DigammaQuarter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_DigammaQuarter_hasSum_t0_closed
import Definitions.Def_RH_Thesis_CC
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Plans.DigammaFix.DigammaQuarter

section
open Complex

/-- The sealed series for `k(0) + log π + γ` has the closed value `−π/2 − 3 log 2`. -/
@[blueprint "thm:rh-plans-digammafix-digammaquarter-hassum-t0-closed"]
theorem hasSum_t0_closed :
    HasSum RH.Thesis.CC.t0 (-(Real.pi / 2) - 3 * Real.log 2) := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_DigammaQuarter_hasSum_t0_closed.solution

end

end RH.Plans.DigammaFix.DigammaQuarter
