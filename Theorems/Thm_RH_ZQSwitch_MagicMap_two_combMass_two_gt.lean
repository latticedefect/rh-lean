-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.two_combMass_two_gt
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_two_combMass_two_gt
import Definitions.Def_RH_Thesis_LevyEnergy
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- `2 ∑_{m ≤ 2} Λ(m)/√m = √2 log 2 > 97/100`. -/
@[blueprint "thm:rh-zqswitch-magicmap-two-combmass-two-gt"]
theorem two_combMass_two_gt : 97 / 100 < 2 * combMass ((2 : ℕ) : ℝ) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_two_combMass_two_gt.solution

end

end RH.ZQSwitch.MagicMap
