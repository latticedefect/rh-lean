-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.rungMass_two_neg
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_rungMass_two_neg
import Definitions.Def_MagicMap
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **The rung mass at `n = 2` is negative**: `rungMass 2 < −24/5 − 97/100 + 2602/1000 < 0`. So rung 2 does not close by the
diagonal alone: it needs the Poincaré inequality of `widen_core_iff_poincare` with a strictly positive constant. -/
@[blueprint "thm:rh-zqswitch-magicmap-rungmass-two-neg"]
theorem rungMass_two_neg : rungMass 2 < 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_rungMass_two_neg.solution

end

end RH.ZQSwitch.MagicMap
