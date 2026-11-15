-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.photonFreeMass2_neg
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_photonFreeMass2_neg
import Definitions.Def_MagicMap
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **The photon bound does not close rung 2 by itself**: `photonFreeMass2 < −24/5 − 97/200 + 2602/1000 + 9/(4 · 173/100) < 0`
(here `2 tanh((log 3)/2) = 1` and `jumpDensity (log 3) = 9/(4√3)`). The rest of the gap must come from finer structure of
`A_g` than its cosh-average and its pointwise bounds. -/
@[blueprint "thm:rh-zqswitch-magicmap-photonfreemass2-neg"]
theorem photonFreeMass2_neg : photonFreeMass2 < 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_photonFreeMass2_neg.solution

end

end RH.ZQSwitch.MagicMap
