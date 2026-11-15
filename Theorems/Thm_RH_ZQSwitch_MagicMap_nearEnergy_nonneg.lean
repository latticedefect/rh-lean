-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.nearEnergy_nonneg
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_nearEnergy_nonneg
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- The near archimedean jump energy is `≥ 0`. -/
@[blueprint "thm:rh-zqswitch-magicmap-nearenergy-nonneg"]
theorem nearEnergy_nonneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (L : ℝ) : 0 ≤ nearEnergy L g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_nearEnergy_nonneg.solution

end

end RH.ZQSwitch.MagicMap
