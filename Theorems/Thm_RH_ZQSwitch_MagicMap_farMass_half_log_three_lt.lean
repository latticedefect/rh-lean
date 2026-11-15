-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.farMass_half_log_three_lt
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_farMass_half_log_three_lt
import Definitions.Def_MagicMap
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- `farMass ((log 3)/2) ≤ 6 · 3^{−1/4} < 4616/1000`. -/
@[blueprint "thm:rh-zqswitch-magicmap-farmass-half-log-three-lt"]
theorem farMass_half_log_three_lt : farMass (Real.log 3 / 2) < 4616 / 1000 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_farMass_half_log_three_lt.solution

end

end RH.ZQSwitch.MagicMap
