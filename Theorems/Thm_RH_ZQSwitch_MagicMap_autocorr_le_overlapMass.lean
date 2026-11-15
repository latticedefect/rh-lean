-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.autocorr_le_overlapMass
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_autocorr_le_overlapMass
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **A shift reads at most its overlap**: `A_g(u) ≤ overlapMass u` for `0 ≤ u ≤ log x` on a level-`x` window
(`g(w) g(w+u) ≤ (g(w)² + g(w+u)²)/2` on the overlap `[−a, a − u]`, and the two halves agree by evenness). -/
@[blueprint "thm:rh-zqswitch-magicmap-autocorr-le-overlapmass"]
theorem autocorr_le_overlapMass {x : ℝ} (_hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {u : ℝ}
    (hu0 : 0 ≤ u) (huL : u ≤ Real.log x) : autocorr g u ≤ overlapMass x g u := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_autocorr_le_overlapMass.solution

end

end RH.ZQSwitch.MagicMap
