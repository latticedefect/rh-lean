-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.hasSum_jumpDensity
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_hasSum_jumpDensity
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory
open scoped ArithmeticFunction

/-- `jumpDensity L = 2e^{−L/2}/(1 − e^{−2L})` for `L > 0`, as a convergent sum. -/
@[blueprint "thm:rh-zqswitch-magicmap-hassum-jumpdensity"]
theorem hasSum_jumpDensity {L : ℝ} (hL : 0 < L) :
    HasSum (fun k : ℕ => 2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * L)) (2 * Real.exp (-L / 2) * (1 - Real.exp (-2 * L))⁻¹) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_hasSum_jumpDensity.solution

end

end RH.ZQSwitch.MagicMap
