-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.sq_integral_eq_interval
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_sq_integral_eq_interval
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis
open scoped ArithmeticFunction

/-- On a level-`x` window, `‖g‖² = ∫_{−a}^{a} g²`, `a = (log x)/2`. -/
@[blueprint "thm:rh-zqswitch-magicmap-sq-integral-eq-interval"]
theorem sq_integral_eq_interval {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (∫ w, g w ^ 2) = ∫ w in (-(Real.log x / 2))..(Real.log x / 2), g w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_sq_integral_eq_interval.solution

end

end RH.ZQSwitch.MagicMap
