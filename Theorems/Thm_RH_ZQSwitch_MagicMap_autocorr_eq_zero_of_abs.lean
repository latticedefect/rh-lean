-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.autocorr_eq_zero_of_abs
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_autocorr_eq_zero_of_abs
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis
open scoped ArithmeticFunction

/-- On a level-`x` window, `A_g(u) = 0` for `|u| > log x`. -/
@[blueprint "thm:rh-zqswitch-magicmap-autocorr-eq-zero-of-abs"]
theorem autocorr_eq_zero_of_abs {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {u : ℝ} (hu : Real.log x < |u|) :
    autocorr g u = 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_autocorr_eq_zero_of_abs.solution

end

end RH.ZQSwitch.MagicMap
